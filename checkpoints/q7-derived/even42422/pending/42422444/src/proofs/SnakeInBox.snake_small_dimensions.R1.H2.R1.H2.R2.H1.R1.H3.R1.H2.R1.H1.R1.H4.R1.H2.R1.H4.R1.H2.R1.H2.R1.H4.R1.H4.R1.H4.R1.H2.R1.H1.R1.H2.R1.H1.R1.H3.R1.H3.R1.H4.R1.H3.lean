import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s38798 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473693) (lf 1107975676206366756) (lf 90119)) (node (lf 122606218076303) (lf 9298113859841822457880) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 9298140915524447191126) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 7748380183268449107976) (lf 14832853197) (lf 14832853197))) (node (node (lf 13624270987) (lf 3227987) (lf 9076897070334237114436) (lf 13624270987)) (node (lf 32438613270539) (lf 8043681221830785957916) (lf 32438613270539) (lf 32438613270539)) (node (lf 1646789) (lf 1107974028415385612) (lf 1646789) (lf 1646789)) (node (lf 1925291) (lf 765688909849247756) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854093) (lf 6420169578360718196752) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780147877691534) (lf 9150566932148176764958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436465169) (lf 747687708901818404) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 9076707889463073259534) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 9371900831738748370960) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 7822338320538517733428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038103) (lf 1107996569813041226) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634616894) (lf 7453223280784909303834) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543626759) (lf 3506473) (lf 9076680881059448520742) (lf 1543626759)) (node (lf 29140078370853) (lf 7895918118056491204636) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 17247879201) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 9224254817156718952456) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787531) (lf 3441009) (lf 9076897078030818508882) (lf 112709673787531)) (node (lf 1417261) (lf 9298275991627431346204) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 78072707817486) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957100478636) (lf 1125976880844750860) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 14161207443) (lf 8855148803294062952464) (lf 14161207443) (lf 14161207443)) (node (lf 11879653521) (lf 9372080988917983051816) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 1125990077601628196) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1117028513516011702) (lf 693636813369327638) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10404224882845128286218) (lf 9297861658262689251352) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711622825) (lf 9371873831031705026614) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 141303619682414) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 9002776804577094483994) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083120300038) (lf 3506487) (lf 9224480013630762303526) (lf 9740205152083120300038)) (node (lf 3691323431) (lf 7822194192156302082076) (lf 3691323431) (lf 3691323431)) (node (lf 1450145) (lf 1157540562082611208) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 6051171644292049518604) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234445) (lf 9297942726354516951070) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493458444) (lf 765700457405693974) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974449) (lf 9002704740385986658318) (lf 1974449) (lf 1974449))) (node (node (lf 30238247673863) (lf 7527055287578597376016) (lf 30238247673863) (lf 30238247673863)) (node (lf 133053390700690) (lf 9372080991117006307372) (lf 133053390700690) (lf 133053390700690)) (node (lf 5973385299) (lf 1125991177113255974) (lf 5973385299) (lf 5973385299)) (node (lf 68727731871803) (lf 9002758787979561713686) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043492070650799079562) (lf 7379472332187444281368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 9371873833230728282170) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072694811) (lf 6051171642093026263048) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211529) (lf 1107970178648227866) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3424585) (lf 1107978974741250090) (lf 1006739467)) (node (lf 92919941079177) (lf 9150395794262824747036) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965060) (lf 738678858970333196) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 5756068777307456864272) (lf 96216999387275) (lf 96216999387275)) (node (lf 61027123585063) (lf 9297996769550045495326) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 765700457674129434) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 9076545759876487626766) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118208171532435) (lf 9371783738148436525072) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437260579666835849238) (lf 9150512897748741242926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098997070630109380) (lf 1157536168062566468) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732084797) (lf 909809595483504662) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224602) (lf 7822257240352062128152) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 7231817306008113594376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 765702103988781092) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 9224480012531250675748) (lf 1204363)) (node (lf 8191210140627843104910) (lf 9371927857734559154200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 9298239996915272777818) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 9224119709167897591816) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 9002956974950468698186) (lf 7453250302387237781643)) (node (lf 1342104577880973322) (lf 8043699236229295472668) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14564270217) (lf 1157507577135939598) (lf 14564270217) (lf 14564270217)) (node (lf 16980517099) (lf 7748515293456293724172) (lf 16980517099) (lf 16980517099))) (node (node (lf 82209907429036952849072140) (lf 7600761199080276983824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288703017) (lf 7527046293573482151976) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 1157532867380150308) (lf 7583965257) (lf 7583965257)) (node (lf 8523800663) (lf 1098956382189502478) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576584) (lf 9372026932528314974224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639541) (lf 9298113875234985246772) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 115456103563297) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118423230) (lf 9224110711864247484442) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 9002920926362240368678) (lf 13745036271623)) (node (lf 160532187676709) (lf 9297870667660967264284) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564861) (lf 1157502079175065608) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 9076707886164538376200) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720901) (lf 3539313) (lf 1126034055449444462) (lf 86321394720901)) (node (lf 24741897609229) (lf 6862945487022662680606) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 1098966829294845966) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 3557007385) (lf 6346436645261274316816) (lf 3557007385) (lf 3557007385)) (node (lf 12282405011) (lf 8043618180232095678508) (lf 12282405011) (lf 12282405011)) (node (lf 120410953392339) (lf 882796797234806822) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 6272631657866327261206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 6420178589958019465240) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232299) (lf 9298140897932261146678) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711884953) (lf 1157560360539963508) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 7748515301152875118618) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 9002893906963499352106) (lf 92919001325701)) (node (lf 100617059377319) (lf 7379481341585722294300) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 141296371875848) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 9076437672385918910476) (lf 2105567) (lf 2105567))) (node (node (lf 17043571204107) (lf 3309947) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915460010125) (lf 7822230222052832739358) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 945844442500841494) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007283) (lf 7231862345302922264590) (lf 2007283) (lf 2007283))) (node (node (lf 47830836371463) (lf 8855220860888101011472) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622757) (lf 9371765740242601426990) (lf 12416622757) (lf 12416622757)) (node (lf 7852433491) (lf 909820594022334506) (lf 7852433491) (lf 7852433491)) (node (lf 140204713140467) (lf 7453250300183650320406) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8043618172539877081226) (lf 9371720692151699734552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001260044443) (lf 8043744288718243676218) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439131) (lf 7453124191697502322696) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 9224480007033692536858) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812062219) (lf 3162443) (lf 9224480015829785559082) (lf 1812062219)) (node (lf 101716168335497) (lf 8043600157037493141532) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430101705) (lf 765700456734605324) (lf 14430101705) (lf 14430101705)) (node (lf 974887) (lf 9076536751577721241612) (lf 974887) (lf 974887))) (node (node (lf 113811198713999) (lf 6420151563962208682000) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 8043681222930297585694) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534031) (lf 909815645750247450) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664576213) (lf 765690009360875534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191877664914) (lf 8043681215233716191248) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16577405111) (lf 8855419035764380090414) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254295) (lf 1098986072023400516) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658288700) (lf 945838392502534166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 7896107267041817853976) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 9372062994310682837068) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 9076491713382424199176) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 7748515306650433257508) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 13221568645) (lf 3195173) (lf 765703203500408870) (lf 13221568645)) (node (lf 270365) (lf 6346391615862070296604) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 9372081028500401651824) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 765686710825992200) (lf 6376087639) (lf 6376087639))) (node (node (lf 42333143965709) (lf 3440993) (lf 1107996566927294538) (lf 42333143965709)) (node (lf 129205167038635) (lf 9150539909450900865052) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 747686058359308302) (lf 1663051) (lf 1663051)) (node (lf 16980467885) (lf 909804097925365772) (lf 16980467885) (lf 16980467885))) (node (node (lf 97316511015049) (lf 6198817656675055681552) (lf 97316511015049) (lf 97316511015049)) (node (lf 7583703081) (lf 7379508369780556333096) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 1157540563961659428) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538359) (lf 9224470993237368012814) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 32437673631771) (lf 6198808653873847435288) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 9371927873127721943092) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 1098993768604794962) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 7748380193164053757978) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852209159) (lf 3375405) (lf 9002956955159259398182) (lf 40133852209159)) (node (lf 99517413499013) (lf 6862945485923151052828) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 725164211529007112) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 9076743914961557405704) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316686594672459788) (lf 6862963501421172195358) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1053955576194228362) (lf 1125988427059118094) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8523735119) (lf 675618016813301774) (lf 8523735119) (lf 8523735119))) (node (node (lf 151736094523416) (lf 6420241635954756255760) (lf 151736094523416) (lf 151736094523416)) (node (lf 12550856851) (lf 7822338316140471222316) (lf 12550856851) (lf 12550856851)) (node (lf 133605092909203) (lf 945847192018108454) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130777) (lf 738672809643114518) (lf 16712130777) (lf 16712130777))) (node (node (lf 102814874558603) (lf 7600770210677578252312) (lf 102814874558603) (lf 102814874558603)) (node (lf 67624193450011) (lf 9372080996614564446262) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 6124949611188743929864) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 9224254827052323602458) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 909820590599782442) (lf 110512261177481)) (node (lf 12215238823) (lf 8043564128240474112028) (lf 12215238823) (lf 12215238823)) (node (lf 178125984563269) (lf 1157560353292206088) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105565) (lf 7748308127873434304524) (lf 2105565) (lf 2105565))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 8043600158137004769310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 1107974029086474262) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 9076536752677232869390) (lf 16846315731) (lf 16846315731))) (node (node (lf 10256777044238889312262) (lf 7822230214356251344912) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16443154597) (lf 8855274920576303972398) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 141298653577258) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204578660539) (lf 9224137731262988501014) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025421) (lf 9371729699350954491928) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124077) (lf 9150566947541339553850) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 6051207670890045292552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375377) (lf 7748380198661611896868) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033385995) (lf 3293515) (lf 9224281871739832057924) (lf 5033385995)) (node (lf 11879653541) (lf 7822257242551085383708) (lf 11879653541) (lf 11879653541)) (node (lf 1753294) (lf 909815644810723340) (lf 1753294) (lf 1753294)) (node (lf 16711753897) (lf 7453232280287582666764) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 7526956208386795044880) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 8043708244528061857822) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448523) (lf 88521021702170) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028021) (lf 7748515294555805351950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1677910025) (lf 7600977371862391160848) (lf 1677910025) (lf 1677910025)) (node (lf 12819292311) (lf 9298239972726016966702) (lf 12819292311) (lf 12819292311)) (node (lf 16577667287) (lf 1126007669787672644) (lf 16577667287) (lf 16577667287)) (node (lf 16980549853) (lf 1098960780236013590) (lf 16980549853) (lf 16980549853))) (node (node (lf 52228882915343) (lf 7822338305145354944536) (lf 52228882915343) (lf 52228882915343)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 7231862342004387381256) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 7748542328248197529636) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 882795696314450053) (lf 3326245) (lf 7453367402570055188518) (lf 882795696314450053)) (node (lf 1319069) (lf 7379409283991684235292) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 88520216551438) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 7453367386077380771848) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887797112474236461066) (lf 3539297) (lf 9224480033421971603530) (lf 9887797112474236461066)) (node (lf 837765199746654346) (lf 9150566931048665137180) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1486230763086635018) (lf 882794047180668942) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16174915757) (lf 9002956940865608237068) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879702673) (lf 7379535391378320605224) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1157559255659610148) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 6272586621870053474326) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673615371) (lf 7379400274593406222360) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416622761) (lf 9371846809433940754486) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 1126015363751493665) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 9224119719063502241818) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 1107976775717994534) (lf 40134926016521)) (node (lf 98967590576260) (lf 6862963500321660567580) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105533) (lf 882794046778015752) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1125974681821495304) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 7600842271570151194654) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 738678859641421846) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323012656) (lf 6272586617472006963214) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1237015) (lf 7822194185559232315408) (lf 1237015) (lf 1237015)) (node (lf 102266796671122) (lf 9298140892434703007788) (lf 102266796671122) (lf 102266796671122)) (node (lf 1089990970819895442) (lf 1098969577201500198) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812229816) (lf 7231871356900223533078) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073901723) (lf 6862945483724127797272) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 9371864826031473524794) (lf 12685107355) (lf 12685107355)) (node (lf 52232909840411) (lf 9002641686692668473352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 9076707896060143026202) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631236) (lf 3227973) (lf 9002956957358282653738) (lf 900812294115631236)) (node (lf 10920724719606218145800) (lf 6862999529118679597084) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 112713432342661) (lf 725162012774154252) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 6125012663782550487052) (lf 1777825) (lf 1777825))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 7896044219945569435678) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 738678859909857306) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 7453232281387094294542) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118207768879251) (lf 9371765723749927010320) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 9371864819434403758126) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1157560355573907498) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372081034554964132026) (lf 9002893895968383074326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 9297969744653746339864) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074909) (lf 9372026955618059157562) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 9076473698983914684424) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 9224119724561060380708) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476770955) (lf 3490125) (lf 9224317900536851087428) (lf 11476770955)) (node (lf 12416524425) (lf 9297996768450533867548) (lf 12416524425) (lf 12416524425)) (node (lf 1477229061658451976) (lf 88520082178060) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16644636840) (lf 9076545758776975998988) (lf 16644636840) (lf 16644636840))) (node (node (lf 927837191354318991) (lf 9371630615761105649680) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855780697969082534) (lf 9371873817837565493278) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14966972559) (lf 1107974029354909722) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982863540) (lf 9224254820455253835790) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 48929945346057) (lf 8043708236831480463376) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577388695) (lf 9372080992216517935150) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 111061479833674) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243729007) (lf 9224480004834669281302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664369572614550798350) (lf 7896161310237346398232) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 9372062995410194464846) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 9224110701968642834440) (lf 8389369933) (lf 8389369933)) (node (lf 3326235) (lf 945846089083928612) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 17314168838) (lf 3490077) (lf 1125990074984284196) (lf 17314168838)) (node (lf 7010483411371519295630) (lf 9371900836136794882072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 9371927891819419615318) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 747672312316477448) (lf 16980353243) (lf 16980353243))) (node (node (lf 11476885643) (lf 3277139) (lf 9224471022924181962820) (lf 11476885643)) (node (lf 10994520702001000833034) (lf 9150485866255372320796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13490495625) (lf 1125988426924900364) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 9076563773175485513740) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 6641530507245635469328) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 9298140884738121613342) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 765702107411333156) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 945833994456023054) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302635278472) (lf 9371909838938003128336) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 1157560357721391178) (lf 16577650839) (lf 16577650839)) (node (lf 115457138711704186097745982) (lf 7748371185964799000602) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 9224254833649393369126) (lf 2617368583)) (node (lf 1315079681447624741) (lf 8043492070646436053020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 134151224172660) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 7748542312855034740744) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293049483) (lf 3457393) (lf 9224471030620763357266) (lf 95118293049483)) (node (lf 26941055131685) (lf 9372062967922403770396) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 88520216395790) (lf 129207314784459) (lf 129207314784459)) (node (lf 138554170245292) (lf 9224470992137856385036) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1269907) (lf 9150296708473952649232) (lf 1269907) (lf 1269907)) (node (lf 16174686377) (lf 7527055302971760164908) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 1157562554194542628) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371592886) (lf 9076491721079005593622) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10404368998033204142090) (lf 9371648634557661675544) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16711622809) (lf 8043735279319965663286) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 135250735710318) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 9076563780872066908186) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170950) (lf 3359035) (lf 7453367404769078444074) (lf 9740205152083657170950)) (node (lf 2751782919) (lf 8043555121041219354652) (lf 2751782919) (lf 2751782919)) (node (lf 2105521) (lf 74774172934152) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 6124958620587021942796) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 9371729702649489375262) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493409292) (lf 1157518572789252118) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577896691) (lf 9076491716680959082510) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830433718279) (lf 7600842263873569800208) (lf 47830433718279) (lf 47830433718279)) (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 1157562554328760358) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243499579) (lf 9076545764274534137878) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043618172539944263826) (lf 7527046284777389129752) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12550758555) (lf 8043735281518988918842) (lf 12550758555) (lf 12550758555)) (node (lf 67626072629275) (lf 6124958618387998687240) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 1125984577426145306) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1812045835) (lf 3457353) (lf 1125993373519167530) (lf 1812045835)) (node (lf 11342766245) (lf 9297969746852769595420) (lf 11342766245) (lf 11342766245)) (node (lf 112163609419908) (lf 1157515273583230988) (lf 112163609419908) (lf 112163609419908)) (node (lf 1982698) (lf 6272631652368769122316) (lf 1982698) (lf 1982698))) (node (node (lf 113809185431691) (lf 5829855753602429288464) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049777679) (lf 9371783745845017919518) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 1157518573057687578) (lf 61028331806795) (lf 61028331806795)) (node (lf 1675405039931916340) (lf 9224119712466432475150) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782145171) (lf 7527172381168909221904) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544570728486) (lf 9298086850338686091310) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269653364932) (lf 945863684692525124) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727731888189) (lf 9002920917566147346454) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939724) (lf 8043618169236979400728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 9371873843126332932172) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 7453178234893030866952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 9076563786369625047076) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 9799024772) (lf 3490079) (lf 7231889380094826070054) (lf 9799024772)) (node (lf 8191210140627843072142) (lf 9372026936926361485336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9372026973210245202010) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 7231889363602151653384) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3318163) (lf 9076743951245441122378) (lf 1155085)) (node (lf 102816082665643) (lf 9371864809538799108124) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646729) (lf 725164211931660302) (lf 1646729) (lf 1646729)) (node (lf 16175161549) (lf 882782500161093644) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072136) (lf 7822122127965194256400) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 8043555127638289121320) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 909817295487451172) (lf 5436416017) (lf 5436416017)) (node (lf 8523800631) (lf 1107963581578461198) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878685320454280) (lf 9372062961325334003728) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825541145) (lf 9371900851529957670964) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 115459526344786) (lf 5973401625) (lf 5973401625)) (node (lf 1153061708849987774) (lf 6272640667264605274138) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 22541129293831) (lf 3260715) (lf 9076707902657212792870) (lf 22541129293831)) (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 725157614459142152) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 9224281838754483224584) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3277173) (lf 1126035154961088622) (lf 95117487743109)) (node (lf 33538124898317) (lf 7379454321087469649950) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314768011) (lf 1157559254183215118) (lf 129207314768011) (lf 129207314768011)) (node (lf 69826572574799) (lf 6272568603073497448462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704491033) (lf 6420223621556246741008) (lf 5704491033) (lf 5704491033)) (node (lf 16308953269) (lf 9371783753541599313964) (lf 16308953269) (lf 16308953269)) (node (lf 118211795902611) (lf 1157532867514368038) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259286072) (lf 7231862349700968775702) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120407194837147) (lf 6862900447727854010392) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624059232283) (lf 9371927874227233570870) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 1157562559563251828) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 882790196742488090) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261111941) (lf 3440961) (lf 9076680883258471776298) (lf 110512261111941)) (node (lf 100067236446375) (lf 7527055294175667142684) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734412161093) (lf 1098966828892192776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 6124994649384040972300) (lf 1826977) (lf 1826977))) (node (node (lf 25839664226315) (lf 3342715) (lf 25839664226315) (lf 25839664226315)) (node (lf 12684992677) (lf 8043591150937750011934) (lf 12684992677) (lf 12684992677)) (node (lf 13758980293) (lf 88520753266710) (lf 13758980293) (lf 13758980293)) (node (lf 16846348531) (lf 7453223274187839537166) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447049751) (lf 9150368766067990708240) (lf 47832447049751) (lf 47832447049751)) (node (lf 16443187381) (lf 7600896323561772761134) (lf 16443187381) (lf 16443187381)) (node (lf 7852433477) (lf 1157536166317735978) (lf 7852433477) (lf 7852433477)) (node (lf 139105067229371) (lf 7748398205363540017174) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 9298122885732774887482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 639585921259388936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885804043) (lf 3195211) (lf 7748542345840383574084) (lf 2885804043)) (node (lf 12416524455) (lf 9371765730346996776988) (lf 12416524455) (lf 12416524455)) (node (lf 14362984648) (lf 1157518572118163468) (lf 14362984648) (lf 14362984648)) (node (lf 16712081609) (lf 9224110704167666089996) (lf 16712081609) (lf 16712081609))) (node (node (lf 96217938911371) (lf 6641512492847125954576) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 9298059819944828796958) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556239) (lf 1157536165243994138) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576181) (lf 9076563774274997141518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 9150485859658302554128) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 9298140893534214635566) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 1157559257807093828) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025499227422780) (lf 9002956946363166375958) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696870935) (lf 8043681219631762702360) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 9372081008709192351820) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 9224065665972369047560) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 882795694300626980) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 11074117765) (lf 3227941) (lf 9002776811174164250662) (lf 11074117765)) (node (lf 270361) (lf 6420178592157042720796) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 9372081032898448162936) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 9002776794681489833992) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217707533) (lf 3473761) (lf 1126010965705211978) (lf 42334217707533)) (node (lf 102816082649227) (lf 9298113862040845713436) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033081294923) (lf 1157516373229092878) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772262573) (lf 9076707888363561631756) (lf 15772262573) (lf 15772262573))) (node (node (lf 114908697043081) (lf 6346391609265000529936) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703057) (lf 7822230227550390878248) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 90170758905892) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 9224480000436622770190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029859676187) (lf 6346382606463792283672) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 1157559258746617938) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 747682207921127450) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134925950983) (lf 3391789) (lf 9076743931454231822374) (lf 40134925950983)) (node (lf 98967590600869) (lf 7379454319987958022172) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548473) (lf 738678858701897736) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 9224317867551502254088) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 7527046288075924013086) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173263995018) (lf 1157562552718147598) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8523735087) (lf 9076473702282449567758) (lf 8523735087) (lf 8523735087))) (node (node (lf 151738242007064) (lf 7379472327789397770256) (lf 151738242007064) (lf 151738242007064)) (node (lf 16308986039) (lf 9371864818334892130348) (lf 16308986039) (lf 16308986039)) (node (lf 1089990970954121427) (lf 91270270533670) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130745) (lf 9076536757075279380502) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073885339) (lf 7822131139562495524888) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924883483) (lf 8043681238323460374586) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978075) (lf 7231754255613330292744) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 7748542322750639390746) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 9076707904856236048426) (lf 110512261243017)) (node (lf 1384489) (lf 8855220867485170778140) (lf 1384489) (lf 1384489)) (node (lf 178126521434181) (lf 1125988426656464904) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810593) (lf 675616917301673996) (lf 1810593) (lf 1810593))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433647) (lf 7379535385880762466334) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1157560354231730198) (lf 13758980237) (lf 13758980237)) (node (lf 2056435) (lf 9224110705267177717774) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044239291965446) (lf 8043591143241168617488) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702591025317) (lf 9297996778346138517550) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 1098971778372239402) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034555501134042) (lf 7453367393773962166294) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 51129237069837) (lf 7379508360984463310872) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 9298140900131284402234) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 6124994647185017716744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 747687705479266340) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033517067) (lf 3342667) (lf 945863681269973060) (lf 5033517067)) (node (lf 12416524453) (lf 8043618171436002656284) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1157536164304470028) (lf 1646665) (lf 1646665)) (node (lf 16644964552) (lf 7748380185467472363532) (lf 16644964552) (lf 16644964552))) (node (node (lf 783713206245908618) (lf 7600743184681767469072) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015105904783) (lf 8855364983772758523934) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448463) (lf 141297579835418) (lf 14027448463) (lf 14027448463)) (node (lf 136905641074869) (lf 882783599672721422) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3825410071) (lf 7822338300747308433424) (lf 3825410071) (lf 3825410071)) (node (lf 16577454263) (lf 9372026949020989390894) (lf 16577454263) (lf 16577454263)) (node (lf 14564384919) (lf 1157562556342026308) (lf 14564384919) (lf 14564384919)) (node (lf 16980549821) (lf 1107967979624972310) (lf 16980549821) (lf 16980549821))) (node (node (lf 52231030431771) (lf 8043699234030272217112) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091053) (lf 9150666037728258162766) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 7748371176069194350600) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 909817292064899108) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1006706695) (lf 3162407) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 1319065) (lf 7526983236581629083676) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 88521021857818) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 7748515291257270468616) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887797121270329483274) (lf 3285391) (lf 1098993765584846930) (lf 9887797121270329483274)) (node (lf 1053937981860438154) (lf 9298140883638609985564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1486237360156401674) (lf 1157532865903755278) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16980222125) (lf 9076743917160580661260) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 8043618178033072422952) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1107975679092113444) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 7231817313704694988822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859659787) (lf 7526974227183351070744) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416622745) (lf 8043699250522946633782) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1126015366369067090) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 7231889373497756303386) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926082057) (lf 3408175) (lf 1125991174495911974) (lf 40134926082057)) (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 1157532865501102088) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 9076897037348888281096) (lf 761945) (lf 761945))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234469) (lf 8043564129339985739806) (lf 11611234469) (lf 11611234469)) (node (lf 51132458688581) (lf 1157515274254319638) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323012656) (lf 7231817309306648477710) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 17044108140551) (lf 8043555114444149587984) (lf 17044108140551) (lf 17044108140551)) (node (lf 133053390700724) (lf 9371927868729675431980) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089990970954113170) (lf 1157559255793827878) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 7453232285785140805654) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 7379454317788934766616) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 8043708259921224646714) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626341195803) (lf 9076428662987640897544) (lf 67626341195803) (lf 67626341195803)) (node (lf 3547567) (lf 945840591525789722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 3260741) (lf 9076743933653255077930) (lf 900812294652502148)) (node (lf 10920724719606218129416) (lf 7379508363183486566428) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117111478853765) (lf 1157507577001721868) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105553) (lf 6272586616372495335436) (lf 2105553) (lf 2105553))) (node (node (lf 81605370651179753903570950) (lf 3359103) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770743823) (lf 8043618172535514284062) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758931085) (lf 1157515274522755098) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867061) (lf 7748380186566983991310) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 7379535378184181071888) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 7822347324439237607470) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 1125993376136511530) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298289549712696230074) (lf 9076680872263355498518) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 7379517368183718068248) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107765) (lf 9372062984415078187066) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 9224047651573859532808) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522833) (lf 7231889378995314442276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624254603) (lf 3457359) (lf 1098986069003452484) (lf 13624254603)) (node (lf 6789194545579406164104) (lf 9371783744745506291740) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101460473106039078920) (lf 141296640311308) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549610152) (lf 9224119711366920847372) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 927837191354310794) (lf 5829873768000938803216) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 792729753094504590) (lf 8043735266125826129950) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999913480378728590) (lf 1157560354500165658) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1117027414004367540) (lf 7748542316153569624078) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3825410057) (lf 9150512881256066826256) (lf 3825410057) (lf 3825410057)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650899) (lf 141300801060938) (lf 16577650899) (lf 16577650899)) (node (lf 69827243663455) (lf 6125057707475405668378) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664369572614550765582) (lf 8043735262827291246616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9372081009808703979598) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 6272640657369000624136) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 9076743930354720194596) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 9076897052742051069988) (lf 1138821)) (node (lf 8191075032088930599054) (lf 8043744270026546003992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 9372026971011221946454) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 9002758780282980319240) (lf 14832853149) (lf 14832853149))) (node (node (lf 13624369291) (lf 3293523) (lf 9224480030123436720196) (lf 13624369291)) (node (lf 1342097980676988938) (lf 7600977378459460927516) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1712329) (lf 1157562552583929868) (lf 1712329) (lf 1712329)) (node (lf 16846250155) (lf 9224137725765430362124) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 6862891436130552741904) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 9371927861033094037534) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 1157518573728776228) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 9002956941965119864846) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711134344) (lf 9298140877041540218896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120639543) (lf 8043735278220454035508) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 1126010968322555978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061709118619870) (lf 738675008666370074) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 2617434119) (lf 3162411) (lf 7748542329347709157414) (lf 2617434119)) (node (lf 160531650773029) (lf 8855148809891132719132) (lf 160531650773029) (lf 160531650773029)) (node (lf 1056817) (lf 137449759055994) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 909801898902110216) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093899) (lf 3482023) (lf 9224480037820018114642) (lf 112710479093899)) (node (lf 26941055131661) (lf 9372080982320913285148) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221707) (lf 78073983516686) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554572898476) (lf 9224479999337111142412) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14161240211) (lf 9297870661063897497616) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 7822203208151649861676) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 765703206922960934) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050111280234678) (lf 9224065673668950442006) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10404369013426366930954) (lf 6198817661073102192664) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 141303753916526) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 9224137733462011756570) (lf 3227907) (lf 3227907)))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 7748515309948968140842) (lf 84122371432581)) (node (lf 3154436103) (lf 9297933718055750565916) (lf 3154436103) (lf 3154436103)) (node (lf 2105505) (lf 88519813742600) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 7453124193896525578252) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582788) (lf 3244411) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 6862999530218191224862) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082885) (lf 882794047717539862) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846332147) (lf 6125057700878335901710) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447000599) (lf 7822203192758487072784) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074917) (lf 9371756733043346669614) (lf 4094074917) (lf 4094074917)) (node (lf 64327135158341) (lf 882798996258062378) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702428837122097210) (lf 9224119716864478986262) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8043618172539944263818) (lf 7822194189957278826520) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16845856939) (lf 9150539925943575281722) (lf 16845856939) (lf 16845856939)) (node (lf 121510733439179) (lf 6272532570977943535624) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 9076897047244492931098) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885787659) (lf 3490121) (lf 9076897056040585953322) (lf 2885787659)) (node (lf 97318121824393) (lf 6863008536317934354460) (lf 97318121824393) (lf 97318121824393)) (node (lf 116561655931012) (lf 747686058225090572) (lf 116561655931012) (lf 116561655931012)) (node (lf 974959) (lf 7748371178268217606156) (lf 974959) (lf 974959))) (node (node (lf 96217938927759) (lf 6198790635077291409424) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 7822320294045380313118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 882794047985975322) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675407238955171892) (lf 7231889366900686536718) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118209782210711) (lf 7822320286348798918672) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639143) (lf 9371873826633658515502) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716100) (lf 107762944950340) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 14020102025499227619420) (lf 9076707893861119770646) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224588) (lf 7527172385566955733016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107373) (lf 9371927886321861476428) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 7748326140072920563720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 9224137738959569895460) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 9463472261) (lf 3522847) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 1318945) (lf 9372080980121890029592) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 9372081016405773746266) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 7453250292487068925960) (lf 16980353229) (lf 16980353229))) (node (node (lf 15944059559947) (lf 3375457) (lf 9224317903835385970762) (lf 15944059559947)) (node (lf 96218878664843) (lf 8043708243428550230044) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502109321) (lf 1157509776159227918) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175161517) (lf 9076680866765797359628) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849055752) (lf 8043483056850111528976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 7600842277067709333544) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 1157536165915082788) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672243) (lf 1125977980356378638) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1269787) (lf 9372080975723843518480) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 8043744285419708792884) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 115457378861138) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 7231871359099246788634) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3309867) (lf 9224281855247157641254) (lf 40133315338247)) (node (lf 95119098552453) (lf 6346436651858344083484) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564849) (lf 725162012505718792) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 945830695921139720) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787525) (lf 3309941) (lf 9224480056511715786868) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 8043537107742221467678) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053962173398221003) (lf 1107974028549603342) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574767) (lf 7231799294908138962958) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687641) (lf 7527028265980833103888) (lf 5704687641) (lf 5704687641)) (node (lf 16308986037) (lf 7527172396562072010796) (lf 16308986037) (lf 16308986037)) (node (lf 133605361361107) (lf 909818394999078950) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710125068344) (lf 7453223278585886048278) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 102814874558611) (lf 7379409281792660979736) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 9372026953419035902006) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278171) (lf 1126035157578367094) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 9002893898167406329882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 9224254835848416624682) (lf 92919001391241)) (node (lf 11678318759) (lf 7600842270470639566876) (lf 11678318759) (lf 11678318759)) (node (lf 1459212463857270853) (lf 1157559253780561928) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 7231799293808627335180) (lf 1810649) (lf 1810649))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611185293) (lf 6863008537417445982238) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 141297311399958) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 7748371179367729233934) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856673923078) (lf 9371729694952907980816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058213) (lf 7822257252446690033710) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 945849391041364010) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139105067032763) (lf 765694407407386646) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1946378253) (lf 7600842268271616311320) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 9371909862027747311674) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 9076437670186895654920) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033287691) (lf 3244363) (lf 909834884250943556) (lf 5033287691)) (node (lf 11342766217) (lf 7379535384781250838556) (lf 11342766217) (lf 11342766217)) (node (lf 1687752) (lf 882794047046451212) (lf 1687752) (lf 1687752)) (node (lf 16712081577) (lf 6272640659568023879692) (lf 16712081577) (lf 16712081577))) (node (node (lf 113810124955787) (lf 6862873421732043227152) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524477583) (lf 7600977379558972555294) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330831) (lf 945844442769276954) (lf 61029271330831) (lf 61029271330831)) (node (lf 134706483601589) (lf 9224137726864941989902) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386419859607) (lf 9298059812248247402512) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802102669479) (lf 9371927869829187059758) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 1107993271278157892) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020102025498824769596) (lf 9076743922658138800150) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915351) (lf 9298059816646293913624) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058205) (lf 8855419053356566134862) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 6125057697579801018376) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 9076680879959936892964) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13221601413) (lf 3260709) (lf 9076563787469136674854) (lf 13221601413)) (node (lf 270353) (lf 6641539521041959993372) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 88519813898248) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 9076563770976462258184) (lf 8523604059) (lf 8523604059))) (node (node (lf 42334217805837) (lf 3490145) (lf 9076897073632771997770) (lf 42334217805837)) (node (lf 129205167055019) (lf 8043744272225569259548) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060747) (lf 765700456868823054) (lf 50032947060747) (lf 50032947060747)) (node (lf 16980517069) (lf 9224281840953506480140) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674566190327676371080) (lf 6641539514444890226704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702701) (lf 7379517376979811090472) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 141298250924068) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 6051225692985136201750) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029725442059) (lf 6641530511643681980440) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1108000967859552338) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 9002758790178584969242) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666230281) (lf 3457325) (lf 9224317884044176670758) (lf 22541666230281)) (node (lf 94569275629700) (lf 8043537106642709839900) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548465) (lf 747686057956655112) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1098953083654619144) (lf 778333) (lf 778333))) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686315) (lf 8043555122140730982430) (lf 11879686315) (lf 11879686315)) (node (lf 1053962173398212746) (lf 725164212468531222) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449731119) (lf 6051225688587089690638) (lf 7449731119) (lf 7449731119))) (node (node (lf 151738242203672) (lf 7527046280379342618640) (lf 151738242203672) (lf 151738242203672)) (node (lf 16308953235) (lf 8043735273822407524396) (lf 16308953235) (lf 16308953235)) (node (lf 981902380739747986) (lf 141298385141798) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114393) (lf 9224110709665224228886) (lf 16712114393) (lf 16712114393))) (node (node (lf 102815008776331) (lf 8043492068447412797464) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104751533025091610) (lf 8043699252721969889338) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905995) (lf 7453115184498247565320) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 909811794506760218) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753156) (lf 3178821) (lf 9224281857446180896810) (lf 756688309946753156)) (node (lf 31338833174565) (lf 9150368772665060474908) (lf 31338833174565) (lf 31338833174565)) (node (lf 178126521466949) (lf 1157562552315494408) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777873) (lf 9076473701182937939980) (lf 1777873) (lf 1777873))) (node (node (lf 25840603750407) (lf 3473789) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 7527109338470707314718) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432077) (lf 1125988427595989014) (lf 14027432077) (lf 14027432077)) (node (lf 1990867) (lf 6272640660667535507470) (lf 1990867) (lf 1990867))) (node (node (lf 87421443301523) (lf 9371756716550672252944) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 9371783754641110941742) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 1157559256062263338) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501134010) (lf 7748515298953851863062) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6241361933) (lf 7822230218754297856024) (lf 6241361933) (lf 6241361933)) (node (lf 8389107771) (lf 9371927876426256826426) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 7231799291609604079624) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 9002758795676143108132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 9002956971651933814852) (lf 9597722763)) (node (lf 11342749833) (lf 8855274910680699322396) (lf 11342749833) (lf 11342749833)) (node (lf 48933166948361) (lf 945844441829752844) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644964520) (lf 747674511339733004) (lf 16644964520) (lf 16644964520))) (node (node (lf 927828394321764490) (lf 7822104113566684741648) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015105872015) (lf 9150512888952648220702) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966972619) (lf 1098966830100152346) (lf 14966972619) (lf 14966972619)) (node (lf 139104664330421) (lf 9002893891570336563214) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5972893719) (lf 9371864802941729341456) (lf 5972893719) (lf 5972893719)) (node (lf 12282290327) (lf 9298276001523035996206) (lf 12282290327) (lf 12282290327)) (node (lf 14967038163) (lf 945866983227408458) (lf 14967038163) (lf 14967038163)) (node (lf 9445872513900345000124) (lf 1125982378402889750) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86440483642843358226989070) (lf 9371864807339775852568) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091037) (lf 9298239990318203011150) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 738665113061720072) (lf 8389369941) (lf 8389369941)) (node (lf 3277083) (lf 9076707901557701165092) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1543577607) (lf 3309863) (lf 882796793812254758) (lf 1543577607)) (node (lf 1319057) (lf 7600770212876601507868) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 93469293944874) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 882780301137838088) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797121271134789642) (lf 3375473) (lf 1108000964973805650) (lf 9887797121271134789642)) (node (lf 1053944578930204810) (lf 9371927859933582409756) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1486237360290619402) (lf 909815644944941070) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 138554573144268) (lf 9224317869750525509644) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 10403111059) (lf 7822131135164449013776) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 7822320299542938452008) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1107975676944629796) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822294) (lf 7453178242589612261398) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50031738740763) (lf 7822122132363240767512) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9298077847537477845046) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1126015364221583442) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 7748398207562563272730) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740061028098951421958) (lf 3359031) (lf 9076897053841562697766) (lf 9740061028098951421958)) (node (lf 25841275035655) (lf 7527046286976412385308) (lf 25841275035655) (lf 25841275035655)) (node (lf 1515681) (lf 909815644542287880) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 9224479997138087886856) (lf 761937) (lf 761937))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 8855220868584682405918) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 747686058896179222) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200477232) (lf 7453178238191565750286) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 30238650343447) (lf 9371720687753653223440) (lf 30238650343447) (lf 30238650343447)) (node (lf 133053122248850) (lf 9372026947921477763116) (lf 133053122248850) (lf 133053122248850)) (node (lf 1744981) (lf 1107976778603741222) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 7748380190965030502422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073868939) (lf 8043537104443686584344) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325099) (lf 8855364999165921312826) (lf 12819325099) (lf 12819325099)) (node (lf 67626072694859) (lf 9224002615577585745928) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 9076743924857162055706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 9224317886243199926314) (lf 900812294652559497)) (node (lf 97318121824421) (lf 7822230220953321111580) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 725164211797442572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712289) (lf 693631315811188748) (lf 1712289) (lf 1712289))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026049810447) (lf 8855274911780210950174) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 747686059164614682) (lf 14832738445) (lf 14832738445)) (node (lf 66528305913909) (lf 747675610851360782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 8043618164838932889616) (lf 118208171548823) (lf 118208171548823)) (node (lf 65425170161687) (lf 8043708253324154880046) (lf 65425170161687) (lf 65425170161687)) (node (lf 990910679573217476) (lf 1157562554597195818) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372076526007534436538) (lf 9224254824853300346902) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 121508719730829) (lf 9371765728147973521432) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094009373) (lf 9372080998813587701818) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 6125012661583527231496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 7453250307880231714852) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403045515) (lf 3162451) (lf 1107993268392411204) (lf 10403045515)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1098966829160628236) (lf 14027399365) (lf 14027399365)) (node (lf 2056427) (lf 7231889365801174908940) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 6198808649475800924176) (lf 1187857) (lf 1187857)) (node (lf 855780697969082510) (lf 8043744273325080887326) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436465229) (lf 1125988427864424474) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 909805197436993550) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972893705) (lf 9371873810140984098832) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322663) (lf 8043618184630142189620) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134423) (lf 1098989370558283850) (lf 14430134423) (lf 14430134423)) (node (lf 69827243663423) (lf 6272631660065350516762) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 87421577519247) (lf 8855392002071987912728) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 7231871349203642138632) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 9224317882944665042980) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1204357) (lf 3408159) (lf 9224471005331995918372) (lf 1204357)) (node (lf 8191210140627843104918) (lf 9298140881439586730008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9372081014206750490710) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 9076545756577952743432) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3342675) (lf 945866979804856394) (lf 13624500363)) (node (lf 1342104577746755594) (lf 7822338307344378200092) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1777865) (lf 725162012908371982) (lf 1777865) (lf 1777865)) (node (lf 15772246187) (lf 7453367388276404027404) (lf 15772246187) (lf 15772246187))) (node (node (lf 82208726765350394861289480) (lf 7379400270195359711248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 9372026940224896368670) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 882795697723179044) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 9076743918260092289038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 9371927853336512643088) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825639449) (lf 9150539922645040398388) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 1157562556744679498) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099733975230) (lf 9076536759274302636058) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3195179) (lf 909818391576526886) (lf 1122313)) (node (lf 160532187643941) (lf 9150296715071022415900) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 725156514947497992) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 9002920909869565952008) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552835723) (lf 3506545) (lf 1108019656671527022) (lf 112711552835723)) (node (lf 33538124898341) (lf 6346436652957855711262) (lf 33538124898341) (lf 33538124898341)) (node (lf 129206375243915) (lf 141296774529038) (lf 129206375243915) (lf 129206375243915)) (node (lf 8523751535) (lf 6051207674188580175886) (lf 8523751535) (lf 8523751535))) (node (node (lf 1728659) (lf 9371657637358869921808) (lf 1728659) (lf 1728659)) (node (lf 12550856885) (lf 9371765739143089799212) (lf 12550856885) (lf 12550856885)) (node (lf 185823505596499) (lf 1157518573862993958) (lf 185823505596499) (lf 185823505596499)) (node (lf 2039929) (lf 6125057705276382412822) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501148682) (lf 6346391613663047041048) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 33539064422427) (lf 8043744286519220420662) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564270233) (lf 141304022384750) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 882798992835510314) (lf 110510650499205)) (node (lf 10846928735012546469894) (lf 9371720694350722990108) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 9445588753034933305504) (lf 74775448633352) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 639588120282644492) (lf 1827025) (lf 1827025))) (node (node (lf 1171471) (lf 3277179) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 7379508364282998194206) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082829) (lf 909815645481811990) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 6272631653468280750094) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 8043564121643404345360) (lf 30238650327047) (lf 30238650327047)) (node (lf 7852171301) (lf 7600878309163263246382) (lf 7852171301) (lf 7852171301)) (node (lf 5704933445) (lf 1157532867782803498) (lf 5704933445) (lf 5704933445)) (node (lf 1702429936633724986) (lf 7231889371298733047830) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8043618171440365453450) (lf 8043555118842196099096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845856923) (lf 9371900854828492554298) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139091) (lf 7231763262812585050120) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260685) (lf 9224470999834437779482) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5033271307) (lf 3539273) (lf 9224471008630530801706) (lf 5033271307)) (node (lf 11879653543) (lf 7379517370382741323804) (lf 11879653543) (lf 11879653543)) (node (lf 116561924366468) (lf 1157516373094875148) (lf 116561924366468) (lf 116561924366468)) (node (lf 909351) (lf 738667312084975628) (lf 909351) (lf 909351))) (node (node (lf 113810124972175) (lf 6346364587667236257808) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 7896107270340352737310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 1157532866709061658) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320629) (lf 7453250295785603809294) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 819742003801809042) (lf 7896107262643771342864) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639127) (lf 9371900848231422787630) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 141300398407748) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619388) (lf 9224281846451064619030) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 9372026965513663807564) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 693629116787933192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 7453367401470543560740) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 11074084997) (lf 3178789) (lf 7748398214159633039398) (lf 11074084997)) (node (lf 270367) (lf 6198817663272125448220) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 7748398197666958622728) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957921293) (lf 3408225) (lf 1098989367538335818) (lf 24740957921293)) (node (lf 102815948431499) (lf 8043735265026314502172) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490495625) (lf 738678859104550926) (lf 13490495625) (lf 13490495625)) (node (lf 16980467917) (lf 7748542315054057996300) (lf 16980467917) (lf 16980467917))) (node (node (lf 79724190736521) (lf 9371648630159615164432) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 9371729708147047514152) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 945846092506480676) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538391) (lf 9076897040647423164430) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 17044376608779) (lf 5829873772398985314328) (lf 17044376608779) (lf 17044376608779)) (node (lf 8120639513) (lf 9150566944242804670516) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 141301337931858) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 7453232287984164061210) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666164743) (lf 3326251) (lf 945847188595556390) (lf 22541666164743)) (node (lf 99517145063557) (lf 6641584557038233780252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564833) (lf 1157507576733286408) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 9002956938666584981512) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3342709) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316686594672508940) (lf 6420241643651337650206) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 981897982156300426) (lf 1157560353694859278) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856700463) (lf 7453160223793056235534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704687645) (lf 8043537100045640073232) (lf 5704687645) (lf 5704687645)) (node (lf 16308936851) (lf 7600977387255553949740) (lf 16308936851) (lf 16308936851)) (node (lf 133605361377491) (lf 1157536166049300518) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130805) (lf 7748371183765775745046) (lf 16712130805) (lf 16712130805))) (node (node (lf 120407060603027) (lf 7526983234382605828120) (lf 120407060603027) (lf 120407060603027)) (node (lf 67624193450027) (lf 9372062982216054931510) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626206978123) (lf 1157562559697469558) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326211) (lf 9076680874462378754074) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 7748542331546732412970) (lf 110511187435657)) (node (lf 12215189671) (lf 7822203199355556839452) (lf 12215189671) (lf 12215189671)) (node (lf 1459212463857270853) (lf 1107974028146950152) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 7453160222693544607756) (lf 1810641) (lf 1810641))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992653) (lf 7379517371482252951582) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 1098966829831716886) (lf 14832738507) (lf 14832738507)) (node (lf 2023667) (lf 738668411596603406) (lf 2023667) (lf 2023667))) (node (node (lf 10256777031044749778950) (lf 7379508356586416799760) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16443220149) (lf 8043618181331607306286) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 93469293789226) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578791611) (lf 9076563778673043652630) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 6241361947) (lf 7822203197156533583896) (lf 6241361947) (lf 6241361947)) (node (lf 4094124085) (lf 8855419042361449857082) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 9224011622776840503304) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244303) (lf 7453232293481722200100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2885902347) (lf 3260747) (lf 9076707919149887209540) (lf 2885902347)) (node (lf 97318121808009) (lf 7527109337371195686940) (lf 97318121808009) (lf 97318121808009)) (node (lf 1753288) (lf 1157532865769537548) (lf 1753288) (lf 1753288)) (node (lf 16174882985) (lf 7231871351402665394188) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198697611) (lf 7379382255796850196496) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904807) (lf 8043699237328807100446) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322848423588720623630) (lf 1157540563290570778) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028053) (lf 7453367389375915655182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419851410) (lf 9371846788543219826704) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292327) (lf 9150666020136072118318) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 1157560357318737988) (lf 14564384979) (lf 14564384979)) (node (lf 16980599029) (lf 9224317875248083648534) (lf 16980599029) (lf 16980599029))) (node (node (lf 34636696870927) (lf 9371846792941266337816) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 6272631650169745866760) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 9224254832549881741348) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 13221798021) (lf 3309861) (lf 9224137740059081523238) (lf 13221798021)) (node (lf 1319071) (lf 6862900449926877265948) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 88520082333708) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 9224137723566407106568) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887652997286160605194) (lf 3514795) (lf 9224471026222716846154) (lf 9887652997286160605194)) (node (lf 129205167022219) (lf 8855419025868775440412) (lf 129205167022219) (lf 129205167022219)) (node (lf 12175256455500821782538) (lf 1157518572252381198) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16980517037) (lf 945832894944395276) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 9371765736944066543656) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1098968479837356068) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 6125012669280108625942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1157560358258262098) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 9076545766473557393434) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133852274697) (lf 3506477) (lf 1098969576329035814) (lf 40133852274697)) (node (lf 98967322140804) (lf 6420241642551826022428) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548449) (lf 765700456466169864) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1107960283043577864) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1157509776696098838) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 6125012664882062114830) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 151738242203676) (lf 7600833256674315042832) (lf 151738242203676) (lf 151738242203676)) (node (lf 16308986003) (lf 8855419034664868462636) (lf 16308986003) (lf 16308986003)) (node (lf 1089988771796639890) (lf 1098969576328445985) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712114361) (lf 6272640665065582018582) (lf 16712114361) (lf 16712114361))) (node (node (lf 120407194820747) (lf 6641584554839210524696) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107371) (lf 9298077849736501100602) (lf 12685107371) (lf 12685107371)) (node (lf 67626341195851) (lf 630578722004631560) (lf 67626341195851) (lf 67626341195851)) (node (lf 3482023) (lf 9002920919765170602010) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 3195205) (lf 945849387618811946) (lf 900803498022609028)) (node (lf 22542605918217) (lf 9371729701549977747484) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 725157614727577612) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 6051225687487578062860) (lf 2105561) (lf 2105561))) (node (node (lf 43432789794823) (lf 3506557) (lf 43432789794823) (lf 43432789794823)) (node (lf 25841409253391) (lf 7822257243650597011486) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 1157562553255018518) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 7231871352502177021966) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 7379517363785671557136) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675520925860) (lf 9371846805035894243374) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 1107978977626996778) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501002938) (lf 882787997719232534) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 85837127663781805736280076) (lf 9150395792063801491480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 9298239979323086733370) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 675614718278418440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 9076545771971115532324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3457357) (lf 9076743947946906239044) (lf 10403029131)) (node (lf 11879653513) (lf 9150422815860589019164) (lf 11879653513) (lf 11879653513)) (node (lf 1477229061658452036) (lf 1157540562351046668) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16107765928) (lf 9002758782482003574796) (lf 16107765928) (lf 16107765928))) (node (node (lf 927837190414786698) (lf 8043465042451602014224) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7010555477762724118670) (lf 9298086841542593069086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 1157559254988521498) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863572) (lf 9076680867865308987406) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 31337759301641) (lf 7822347307946563190800) (lf 31337759301641) (lf 31337759301641)) (node (lf 16577388711) (lf 9372062977818008420398) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 1157540566511796298) (lf 135804653068499) (lf 135804653068499)) (node (lf 2089087) (lf 9076897045045469675542) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 8043708241229526974488) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9372026966613175435342) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 9076536749378697986056) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 9224281854147646013476) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 2617319431) (lf 3424553) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 1351717) (lf 7822131141761518780444) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 111061479989322) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 9076680864566774104072) (lf 6375989279) (lf 6375989279))) (node (node (lf 95117487743115) (lf 3408241) (lf 1126015363751723090) (lf 95117487743115)) (node (lf 1053944579064422538) (lf 9372026939125384740892) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410416455883) (lf 945844441963970574) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144236) (lf 1107962482066833420) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1237139) (lf 8043492064049366286352) (lf 1237139) (lf 1237139)) (node (lf 11879686289) (lf 9372026945722454507560) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1157560355171254308) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822262) (lf 7748326147769501958166) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50031738707979) (lf 8043483061248158040088) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416524441) (lf 9371864823832450269238) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1157562557281550418) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 765696606430642202) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143287027277830) (lf 3424567) (lf 9224471006431507546150) (lf 9740205143287027277830)) (node (lf 3154452519) (lf 7600833263271384809500) (lf 3154452519) (lf 3154452519)) (node (lf 2105529) (lf 945844441561317384) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 5682236762817187397644) (lf 1056849) (lf 1056849))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12684992683) (lf 9150368773764572102686) (lf 12684992683) (lf 12684992683)) (node (lf 100344237589254090412032012) (lf 1157516373765963798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974481) (lf 693632415322816526) (lf 1974481) (lf 1974481))) (node (node (lf 47830836387863) (lf 7379481334988652527632) (lf 47830836387863) (lf 47830836387863)) (node (lf 133053390684306) (lf 9372062976718496792620) (lf 133053390684306) (lf 133053390684306)) (node (lf 48933972369477) (lf 1157560355305472038) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979451) (lf 747680008897871894) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6862900449933387776138) (lf 6420241640352802766872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325083) (lf 9298086856935755857978) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 5534662808028219293704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 1098962979259269146) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3342661) (lf 1098971775352291370) (lf 1138699)) (node (lf 101716168335525) (lf 8043591149838238384156) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 1157509776025010188) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 9076491715581447454732) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370723245044522893318) (lf 3539327) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 9150422816960100646942) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1157516374034399258) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 9002758783581515202574) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 9297996761853464100880) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 8855364992568851546158) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 909834887673495620) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2072701) (lf 7748542320551616135190) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228684) (lf 7379535382582227583000) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 6272586614173472079880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 7748398213060121411620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3195219) (lf 1126007667170328644) (lf 11476787339)) (node (lf 32438747504683) (lf 7896107269240841109532) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270277) (lf 1157559254048997388) (lf 14564270277) (lf 14564270277)) (node (lf 1925323) (lf 7748398199865981878284) (lf 1925323) (lf 1925323))) (node (node (lf 9346855575561) (lf 6346382602065745772560) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780697969049742) (lf 8855419026968287068190) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 1157562553523453978) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 9002920913168100835342) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107210760) (lf 8043735258429244735504) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135801968320663) (lf 7822320306140008218676) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716439) (lf 1157559258209747018) (lf 16577716439) (lf 16577716439)) (node (lf 69826975227999) (lf 7231862351899992031258) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 105014032031887) (lf 9150539907251877609496) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 9372081013107238862932) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 7453232278088559411208) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 1098968476817408036) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p38798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c1668b27061a0f7c1588833106a1ecc3db889f11aa1db431e86bc92b32dec33f86610f2e1e6c3ce8bad0f322ec43c6865b0ca2111421c81e514d617f41f0876d119e1ecc44f89590dee46dc8c286a5173e08ac2828b1706221af24acc79708721944222895896f719843cb879b175e1e645d88651088a10e45bd86f90db646c44accc7f03ca43ac4ac51b78f361e7433951b5832e46ce3a08cfea36319f4340866101161e5c3cd8baf0f3a2eb43cc8bb10f1a195c3288877043e0b3459386a5061a0f7c15884db106a15943db8ba511aa1b642fa876c90ef10fc21c843106ae0cf419d81230795028e3cb879d175a14143cc8bb101161e6c328844508721bdc43b8a6b014602cc8d7c1e1235b048c00548778bf21e3432b8651087210c410883e10eda235446b87b70f7221dc40184c303ae11240c6855d079643228d5c6651b4132ae3cb879b175e1e645d8879d0cb61944221843905a21a7c35286610cfe19cc26f84570dee2e9436c8caaa3531e743cc865b0ca2005c34f86a50cfe137a875d0eb14d5468e328844508720792875c123039a33da4acc95919ee31fc3cb8651087211140f181cd14d525663cb8651088a10fc21c81e514d6256400590eb06ae32ac8cfc3c3067143ae3cb8657088a10fc875800f174a062c09589dc9957355463f8797088610e48d18d1892b331fc3cb865b088a110c21c8cab010601f408b919f049e2564130808f05a22c9a8d1c2d105522c9a655cd3b0f2e110c218808300fa355465582f705ae2d228cfccab0f2e196c2228443189a046407f8958a3371b4c1e3812306814366036849894ab1b2486c48c180fa0722441c5271053000c441889b0f51203e0fe81c08fbb05c43e1c00300861eb43cf47bf90361eb646087be8f4b465c3d28d7a8f4f15f423847a58f3a1e6434e867d1b4e19846a880730d4a0a8414288290f4e220441287a1101e215441687ad10e2466c6b3919f0f4a1f743e18da10f321e7435282a10cae1944222843923423454166801718f6079400184670abe468c29e8a55039a33cc8d3c125234b01f400551a3888610c465382fd0046006c69a8c4904c2093252ac79b088610c404b8137026600a41a186db189208dc52a826105f146861a38228a33f1e6c3cc86f70a7a15546c7919d8b7a14928cdc79d0f321a7435282a10cc201cc3cd919b1b421be41a190d9045234528cdc79d0f321a7433e8da70d4a0a843cd8797233234541668c7b097a126c22a873d0db22fa28ccc79d0f3608941298674a32f1e743cc86810d3906d620681b50411465618e822b04f529168ca83d507a229128caca3907be29e28c9c7930b12184432051918862192410441b1843207820d6c1b1035a002a8c7c077017d46361f68219035e07828c5c24905fd462606980d11351071603b800a8387071400481c2a2fb18948c1917ca30f31b46378446a30b115c30384dea30717fc3008466936326c406789cca3032124213517f867e1b54364855ea2fb144423f865ea2f7099c1c05179870245de367833ea2eb01dc05d51738f7622628b8c7b5116d0ab621382ad109245be46888329113234444448958f722254320516d87be45ae2fc82b1098620dc43cc89710f1236e46e88da8fcb230c3f2516984a209ea8b3cffd0b7e3fda8b2c52522c7069c8b0c8810fe722c43f9515f80f2002a8aec67d0d45456e18e83eb0456318e6318c61088d348e18e83eb04560b42690cd211a46111a8acc21b0312195c22351578ce21bda8aac6cb0cc5454e1f5831d088d060e10d8182a2a319f4331514f8f72213a8a6c217043626928a5cd251a4e111a885d10b0fc945263fa889b1055435624c886ba1aa0a1a0c4c21b0311080e10b840d04051f363e688c310d5451e4368880a28b1fdc8a1c88b119145063428662a27f1a1c331513d91621f3a89dc687096944e63429138908723744215139878a0a7a89bc4b7093544d646887fca267109c45188a5109944c644088c591622312897c48108d544b603c82b9017544ae3678662910b149444286e50f5a22b23f3c89b0fcd44a63ce87990f2e2fec3568bf4992f0b641718c96a24f1944324812702461782892c65b088a110c0588116a247438424e51218f4a000a88fc073223b127488dd0d50511446603582d70511445e86f87f2a22b01d487747b18f6220ba889c82d0f57000c3d687aaa223127486a90b8a21f230c3e6510d8022002a885c8c310fd21b6458886ca21320a411287a7102520663d88818a20f1b4c33150f58cfa43d433150f18f3a1e648785105802a13342335103a1ce2092880d0cf10f943de3ce879921ed430600190c1045143fe46087dca1fb018c0e681a4a1f7222c44250f99136220a87bc2bb0d3d43d636590b0a1e7120433950f189961a72877c015001543b60e68136a1d7195c32880170ac943a6005828f0471439e460880ea1cb23043e150e389364386001886d21bf22c43d250dd80ea03da86dc073093543663cd879906a21be286bd0d108a1435641690d3911621c2868c869219f230442a50cd8f361e5c2bd871ca19701d408780f6a193049c1a050c7823e002a862c2272187000c860c80f11821e7a85fc1cd013942f600690bb80ea002a85cc06f051142de4588828a16b1984859c57d0a7542c633486671b49330e66682d9198542be03782d90511) (ReplayFast.packedGroup 6 0x1dc03d8c9321ea0f2c2f18cb317b21d046054bf7855a1e5c3ce87b91416196c3248445088610fc21880c704162c1c09f813d03d230140518cbf1986002c009800d04f604648f2898901a211a45fb4cc380f201dc671920719bd32fe3ce87970ca2111421c83291977048c5c98c2f83c20b860948a9e855b110c21882ad05fe1ee4170800d021e0cbe245805685c3330c03c8c2f00260ae400586810cc60b561978238855b330c13e8cbf0f2e1e6c3ce8c0f0f72282c1c7821301161e64608878d16e6333417182e105aa322465d8c2f043e0ae459e83df0559330e65f879d0f2e482c6618b72a417110c21882f8a40f1e743cb84430862031c16b82f716e532ee06387970f361e7460787b914160e3c2cb82130116009c087817f13121fb418287b50faa041a617cc2f197e1e743cb8443087e09ec65d8257163d48163f688b90fa92f9e2e18c0a8f73480408f9203240204e4045879d0f2e19443248445088610fc21c8431001601e403a807700f62f9c8c88a9f160e481490380a302be301430e87b90326302c2f190f506ea0bdc649914b16e6482616e8d348f731e643cb879d18220f842fe82110f1a10e421881d70ff6200c3de87b9100a235c0fb876907f61cec1e58bd8a40f1e643cb879d18220f842fe82110f1a19443248401240e075c3fd88030f7a1ee440288d703ee1da430b873b0bc6302a903c4010f2e1e6c3ce8c0f070a1e6460883e10bfa1e3432886490326302c2f1873b21ea1da41b088cd11ba20f2902c7970f3a11148c88b070f3230443cd8c0f0cae194432486d70db21b6c5fe8b930abe1b542be816f0a760dd419385e317b243d40c88cdea407195c222843f001a062a5f3c651088a10e45f35201888a10fc32b8186a3ff1e743cb865b0ca21114221843909be129404080850942302c08b81e323222fdc4c48a9f160e03440c98c8ca3fb225c3f851fb9a8e359c16c8d2aa3f3020400549dd8db627728fbc79d0f361e6437b86610d3d47d632081090f6e224a8f9d1f111191f5e32087ed117222423dbc7b70fad47c646e8804836f06dc00551eb8f361e5c8f551ef89f611c28f6c077232147ae2c1871ca3d3198437b47078f361e643cb8c130e0e301a8f3c38f21d547963ce879b0cf5478e2478462a3c311548efc877044d47763ce879b04da19d28edc2f1049947663dd87daa3a71e6c3cc86570ca21be437f86c70ab9473e03b8be9824e002a5f3c07703c12e0e32d84450886014408d4b598f3a1e6c131867493eb348c33a40af93ea02bc3cc879d0d4a1e6c5f1822b0ce927d605789f50f321e7435287970f362fa45f58b8312ea1b6c5f182bb046e098c6d08d550f2e110c21882f91a760b645ac4be38f321e748e786a497731144545c877044925d63ce879b0f321be4330869c815f1e6c3cb8be90f322fac05786db23a62e0a057c7990f3a1a94160808b0f2e2f9c3c6865b0c92110c218869d0cfa19fc5dc8a8b015e25d410a83130a1a1af445387b90fb2042406382fd09f62d640698be297731e5c3cc8beb0f1a19443248439086208442fe83e10eda235c3dc880303ae06341e585e31772065c5f248a38f6e228a8ebc09f0015474e3cc843f0f3a1a94166843923a31b5c1ab49f58f321e74352879b0f2e2fa45f5878d0cae111421f843923a202cc545800d0316474c4fa8b830b2e0e3c87586d723ab004c1ab51d38f361e5c5f483890f322fac36d878d0cae111421f91d101662a2c0c590eb0b2e27d28e8c79b0f2e2fa43cc8beb0f1a195c3288445087e10e48e7800f04622e0c0c581e50db60e244fa8a8b0b2e43aa8e7c4430872465c16851cd8f3a1e6c33a80530ce5472e3cd87970e3d218e4528862a3931b3c38f51c788e646da8e2c8a10f6a218423c51c38026002a8e0c00d001546fe007800aa37b11ec224856490471eec41151bb84ea08d28dcc657088a10fc8638186974b1e6c3cc8ba4a36308ac1ab4d778afa05aa5d7c0b700152eb608e800a974b1b2437b4b9980f6002a41ac72d0dae15922c7c657088a10fc0c545098626143408640a381461e5c3cd8baf0f3a1e6432b86510d3a20d4284858f0b262e945cc84570ab92c5e2e18d7694d70c4c28686bc93bb0f6c3b64509906a1e743cc80a30d3a1a7c3cb8651088a10e48d8850914d602e40f245098f2e1e6c5d7879d175a1e645d8878d0cae111421f85fd07c21db487588cf08460e341c787b3162e277444f818b0d7a014c2848b98a3631e5c3cd8baf0f322ec432b86510dae1b642af8ba4a1d70f842fe872d0eda32ae45a8ba191a2233a5cfc65b088a110c058811a964f2c9c22a4b7b8f361e7433a4b2790be20641144877902e2176445885c906b028c419c6d50cc50c3606382fc814720cc186879b0cc21e64340867d10ee1bdc36b87970f3a195c32886750ce620d42ae84db0d4a028c5cf483581161b5c21c8431024e0d041e58077106a012e025800a906b06343cb879b175e1e645d8878d0cae111421f818b13ba084c1c785970e5a22d445b87b30f6a1ff446788a1106a06cc53589598bfa0f840eb48358f2e1e745d6879917621e345d5853b0bde11a43b68ba1084213fc35e48338d0232ac186c7970f362ebc3cc8bb116f60c3436b86d923622e9433f879d0f361e6432d86750ce608ac8c286a4861b256410f87970f3a2eb43cc8bb10f1a)) (q (ReplayFast.packedGroup 6 0x19fc25984cb0aca295430ec2d10d3d0ffe1c283ff084d06d602681390f3a1e643cb8649088a10c41038b07036a302c0c982e1141604f405181291726187467f8683064e1d6230ec7990f2e1e746088741064e2f620dac04d02721e5c3ce8657088a10fc0db87970f3a10c4324804d027211141038b070f32195c328813f027a301405181b502562ff429485e10b0a1a0c38c8754836b1e5c3ce81b502562ff220ec2e10256282a170c04d027248020dbc187141506d63cb879d086219240268139088a081c583879918221e6c607878d0cae19442cb838f027e04f460280a30a5216142f087010e7606d436d8327172506d61f085fd0ed232ac39441af8a5215720d6c79d0f2e004422e815517f9056e21c844305a2040e3ce87990d4901363cc87970f3a30441f085fd0f36303c3c6843f087201343d988cf020627743b691d11725040e02687b3119e1e643cb879d18220f842fe879b181e1e3432b86510206056c3b686d70db22ff424185648353021c005418980fe002a0aec07d1759056e081827523c9040e3ce879702aa2ff408187970f3a111421f86570316282c0948b930cb6110c04f811b13122f7c8f2815b0456023c59e41558f3a1e5c32b8445087e04ac0aa415b8f2e1e7432d8443088a027c08d89890cae10fc614803702ab062c505410396b21e5c3ce865b0886111404f811b131201343d988750ffa1e6460883e10bfa084432886490206112422b80af0122141c0eb8c67097e063487a8491190a178c5f341038cae194452a8564809b1e643cb879d18220f84108809f0f36303c3c6865b0cae194422284430fd622d40818b93009a282c2cb838f02fe009c095811b17fa262401a8037163e2f7c027821f04562cf404788350616112422b80af0a0e45aa027c78d087e10e40d4404d8cae111421f8187013e1e5c3cd879d0cb6111422181551312046c026804f0cf505563cb879b0f3a303c0ae8c0502062e4c0c4815b071a055458f415b8f2e1e740818b9302ba301442482110f321e5c3ce8c1107c21e3445a879b181e16240c48427111e195c222843f0872062c0aa815b001e06a61ab86d70e59056e222843f0cae062c07e805923721e5c3cd879d181e16243cc8c110bfa084404f878d02b62c1c30e86410a0e02bc24191fe82b71e743cb8649088a056c05183f707fe2f645b980eb03690556222843f0cae062c01387970f361e746078589111e1f4c3cc8c110bfa08443c6805300922f7c28586412326042c30e8c0b018e2c1c0aa81b72321062604f879d0f2e195c222843f061e0c2c1828b1f167a2dcc691828d031601248dc415d8f2e1e74424879918220f84108879b181e1e340ae815902be2c1c05183850802109c3cb879d02062e4c3cd8657088a10fc0c5818903522624026867a8353027c3ce8797061e0c2c1828b1f167a2dcc0248d23051a002a0c4c79d0f2e013c0298989061e2c7a081c849100e1e643cb879d18220f84108809f0f36303c3c6865b088a110c1c48129141606a431b85890b2630145ef920102ba057c58380a30802109c0fd80c7022e2624081879d0f2e195c21f841d061e040458f81fb00a62c1c0ae818882071e5c3ce879b181e06a42c98bdf0b12301431b812914160e2442488070f3230441f08211013e1e3462d815d02be2c1c0518401084e07ec1878103163e014c61441a98f2e1e743cd8c0f07121e6460886db116a1e34396409f8f2e1e743dc8a0b197e2e4c170809f0f6a1e5c3ce81a9160e1ee450582130ca2111421c81e1031a01dc0d68c2f00162f6446681af07f61ef460588050c2e07da617c7990f2e1e74608879b181e32fc5c986db07b61ed43c68077035a002c5ec81af181617bc3a08768813f1e743cb87b9141606a4583813f180a04e465f8b930f6a027c32b86510c92111421c8cc30b0a049c0058077185d337e0c991b299871e6c3cb8377239132fe04f843f08722d641ab879b0f3a1e6436b86c90dee19cc24087b50f2e1e6c3ce8c0f0f72282c1c785970f3230443c686570ca2111421c855d024e002c03b81e121d62a7a65dc79b0f32155436386f6916704740e2483d884e05fc42587ed91721fb23dac7970f361e7460787b91416004c00a8cbb0dae0e3c2cb878d16f61cb445b87b5109622cc3de883d23a606a4583809f047632fc051813d08020d8265dc7970f3a195c328843f0872330a0d4c2ad0f2e1e744ac800b002a004c3dc8a0b0cae194421f84390352330a4acc649088a10c408f8123040d06a665d86c90dae1e5c3cd879d181e1ee4505838f0b2e1e643c686570ca219242228431000e00545bd872d0dee22d445b855d0f661ed43fe884b197e0d040d48d77040d06a63cb879d0f72282c109808b0f3230440c681a912b22a7a65fc09f0f2e1e6c3ce8c0f0f72282c1c782130f3230443c6832704922f645b983d507f2109c1828303131202ac59e4cbb8d921e6c3cc86f897ef212c21342ad888a01d48f6409f99be0ab4863879d0f321e5c2228443086201e403a8077197e0bdc8c88b73160e033c4c480a1013e1a92156c7970f3a1ee450582ad17ee32fc66f800b0ca2111421c8cbb0f3a1e5c324844508620ca409180a3040e04f45834cdf8f3a1e6c221843f0026003413d8674998715941ab8bfd025a2e4a65fc7990f2e1e7460886510c9210e4218807900ea) (q (ReplayFast.packedGroup 6 0x192421c808b1166078455285fb0c8212fc24885df181a16d42dc8cee814b1e643cb91b708b6111421f865703162834328843917fe119c0958aa503c20794052884888b7116c5d2452b8a5646dc3cc87970f36304c36b8445087e195c0c58a0d071e1e342cb872d116e22e4425889104260134221808909022dec00991d304f61b2466186f70f6a1ee43838bb1064e09245ee8b79060e0fe421383d307a22a940598b408f7301343cc87970f1a11a42948bfb181a13fc30986410be217b455280b517d514ae8db87990f2e1e6c60986d7088a10fc32b818b141a0e3c3c685970e5a22dc45c8891042601343288439011212043dc846917f613fc36486f70aba14a42958c0d0016184c03b864103c217c455247b9a36e120404487990cae1e6c32d86510c9211c436486f70aba049c005807b00ea13ea253c2f101f503be2be816881131ee4081808901de129c424c79b0f321b2409186f708ba002a3dec01123c5129e32d865109be19fc25347078f321e5c38387bd180d20d646b8803912e200a406c6c30cc51ee652a87b88f7b051466947b997c61a4c0b0c6c90cc503be21c843101de1d541e586c902c11d56362915082c32124148866281df194421c844503c602243cb80ef0eaa1ee43de8661053a0a7c150880d096e05843d982bb10a91ece41a8a9d14f6067451541618cb6194432484450862081c8c880f10f6611c423684df02c2116400548558f3a1e6c66d86750ce6094c23984811772339a41ac83515c6064c5ea480d8f3a1e6434e47bd81de1eee34086628eab1e643cb86c50d0a1d523dcc0ef0ca219242f186870bc2056e363866281df03bc3cc87970d92056c33e875482b710e42218a5505a219443ce87990c92178c35284a3094d03be3288439088a078c04487970cae192422184310f72295416887bb0f7a2f5453d819302b62b8c103895923ee03bc005845d0ab91ef621c844314aa0b44328844503c602243cb865b0f7a2a7441a815b232225643d9800b23ee117426f47bd8872110c16887990f2e10fc2188197154a291c3a08d5d190a0aa469047bb8872110c16887990f2e317c6718cff19b60aa45a08b3b0e822caa3dcc7990f2e1b143ab47b389ee19fc25a40ef82421b1c8594089888610e4044807f0f7203ba1ffc19d19fd0e163cc87970ca219242f185df0cfa1b443aa41ad8f762032077c089010201fc0638651087211140d681e3000a1b5c3ce879b0f321e5c32d86490862129c33086f70d4a19f426f91850bc60f2c65d846d08de038c07680ef0e321ecc1ff838518e631ac62f8c7704fe16fc5ea43858f361e643cb878d0cae111421f83850316023c4c5898d12de23e42c991e687ff1e643cb8b41156e2cec66f8b2a870b084402683070f361e643cb878d0cae111421f802700ae061c0af80a3070a1434047810b16822cfc3ec83e1229e0ffa1c2c79b0f321e5c3c6898b131a25bc1c2859321d5129e3ce87990d3d02260d6879d0f321ef40448103094e1a7a044c08910931e743cc86810d3d1ece02687990f2e1e344878a450a1a0c4c42488cf0f66227c35e48498f321e5c552878d0ca219243b687670bde1cec2f18a9c871b0e343fed1330d791ef632d86490f7a021c27d87fc906b065c0c88b048ffb1e743cd867508da120432d865109be2f8c11591d28f7b10e422187b994aa0b4238cc7970e32295a3d0c3b3050d1c663cc879716f22db48da8b5485c3065c67f41ad8f3a1e6c3cc8083035a25d44fa86a4836f06dc4878095127906de0488093148d06b6042865b00fa00140d691850cb619240dac4fb08d906b6328865b09be027e2408464809b1e743cb8651088a10e404f804d03ca2a7a082c48300ad013604f87970f3a196c2228443087e10e4218804d027206b408d91591312282c08280af012205c46144155a32e348a082c7970f361e746078443086210e421f804d027206b48ac8a0b0cb6111404f811b131205543cc8c11020a06d436c86db17fa2e4c8c28bdf23ca00dc614808f23622cf20dac7970f361e746078443086210e421f804d027206b48ac8a0b071e165c3cc8c110f1a43aa082c65b013e055432884df0f2e1e6c3ce8c0f088610c421c843f009a04e40d6915914160e3c2cb8445023626243cc8c1107c217f4108878d0cae192436b8cbb0eda233c3d9888f116a1ca43808585180a15ac2b68c771882041432041ad82aa013409c87990f2e1e7460883e10bfa027c3cd8c0f0f1a196c32b86510c9206b45fe82e11416165c1c781b50dae06dc057918509be15543b688cf0f6622d43948701083b161423741b7813e12dc0da8a5517c506d63cb879d035a2ff432b86510aca00448f187970f3a06b45fe86570ca2159422b91c717bd06b63cb879d0839055602681390f2e1e7432b8445087e05545fe812b036d05560aa81b50f3a1e5c38c8c0b0bae021432b8651035a44342ae41ad8bb6449a0aac1b50f3a1e5c38c8c0b0bb6449c3ce879702aa2ff40da8085001614f43cb879d088610c421c843f009a04e48ac8a0b0cb6111404f811b131206d438c8c0b0bae1ed45ef8037185231040488525015e21f40d687a11876215422a47b58cae194422d855c8e3316ac0da808503961c6409181c68e3316ac0da8085009a04e404f879d0f2e1e6432b8651088a110c21f84390786061c505812b17fa) (ReplayFast.packedGroup 6 0x22de10e88b68fb3086c3ec4bbd8c0a46325ddc0872275207e45c881e90a3109c320917310a1211e423842690a7109c4298850953f07f407a48dd80ea043c05f48c1823a07f4460430180fa2a7a17dc2fb085a0c0241cc8dd1071129e03f84a6909301fc42448718e8e450c4384bb78d020b0414e47a98f52000a5d8c2f104a1295e199825094ab295453d8a56975b01343ce87991759295e3cc879714ad2eb65de873f17e92e9607f80dc927b01a449e4abf957e03444a54af995f2033c4be4af595ea033c4bd4aa59b0636bc5528d58888b111432d84430232003408b4b958bae12d25b3c6d916cd231e44d88c6972725340688ac296e72dcc16b82e31aa12dce9048d26808b05a402280f2962f2dcc58b8cee96e717042de8cea96a3194432485e3024a17725a0c7790f652cfe3ce8799009a302439f8bce95171e643cb8a8b14f62f3439e8bca967b1de43a34b3980e2170c24e4a8b8f321e5c5458bc8808b480c222865b08860112595cbf916c21ab45f94b2186ea05ba58fc07322212c1e3a391310a4d2aee08e81fd02dd20be4178747108a232a022c04502352ade5a8873f16e12a9603987990f2e2d945b1873f0e7a447254fc1fd01f52a2e600873f180529ee3a187410149295e52a8bf10e7e2fba52ac7990f2e2eec5e0873d177d294e3cc80af176e1cf45da4a4780e64352515c797014a2db43a08b5492931aac4a480d1157925be3558b6887ff110c063843105fa1244328864908720f2c2f183ff12de2d2c5dd82dd13e925be24886510c92178c22280c7232213ac4fa8adb01b22d3a1ffc4910ca219242f18445018e46443cc879713120b74275896f16ca2d8c5ae873f07fd2836594873f16710b861708a0b8d6e1abc02642e18f3a1c643558b5114a61d0c17049f599e6170c6d3498999e60ecc6d34975928225c406c891a928f25d448f80d9128d25d606880d3157525be3ce879715f22bcc3568ab8927b07a401080df0f9f000c86f87ce91a31ba433148cf863e045a45bc51d064a0462402c1f9100a23743e887fb021210840eb48b58a2e180432f46bb8f2a1aea35cc3070d71228637a86090ee921d63cc839d0de21ce20f2c21903c9219e093853a90ab0f843b547d982be0e5408147b58b3618ac288865e8c3b19048f981fa8b6b16d44a68307131116d6189830516e5163e3c885f50dbe1db2295c003222e0682081c59f030d029621c843f0ca2195c22287970f32029408187f10a5601fc2c785b5141a159430e8bff03ca2a940978b9506ae003c8dc45b58fe202943cc8797088a195c32884390aca18742da458f8fe202943cc8797088a195c32884390c3a163c50685650b6b07942da452b8a5618763cc87970c3a040c03a885508721944222861d020601d48d7461d8fe2003400987b48a571fc405287990f2e110c21c861d0fb2003c168852b1682346463f82a91aa91f66328865b0fe21f6426f810301021e643cb91a310ab2a943f880a50f321e5c32b86510aca2ffc09591b914191f663cc861d0f3a110c21c86a505a209d45bd461d8f2e1e6430e8beb0cb6110c222811b131a08543f88103018e01343ce878d087210c43528a6b05a21a744538b590cfe225c17c87d916f205548fd84bd1a9634bc16c8d7a8c3b196c221844502361fc408187990f3a194421c843109be020433f84f701ee0be45ac861c9097005c005484985e20a7a2dac5b517fd1fc63ce879b21e51f6e54584528f730b4426f86a48207040c8db848b09021ed605287990f2e111432b8651087e10e41ab818b0aca2e54506812d17fd16e634090f682071e643cb879b0f3a111432d84430206263408c81e1891619ca081c1030916040c00780fd04ea0162081c10300260782284c6cd219907863cc8797011614245f08445087e195c0c58a0d014a19440f08aa502562ffc24085648a131e5c3cc8445087e195c0c58a0d014a1e6c609804d006e16e42848c4c82071e5c3cc8445087e195c0c58a0d043e0294328843903ca2a94095812917fe2e542b28103011e2d041158b7a820711243cc87970f36304c026843f086230a42dc803517c22c8422b915b02051c1e266807b017916e62cb850d0626085401b810d08f61f6c429886683c31114328843903c201dc8d645b582562a92284c0a50f321e5c32b86510892152c284452b814a1e643cb879b1826195c328843f08720d5c2b28b950dba2ffa284c56517fd12fe453845b912e1f620aac3130a1a0422052c6d70f321e5c3cd8c130f3a1e348db8155014a28341c785970e5a22dc45c88a108b62e0c33a445b809a1e643cb878d14d62632052d1cd0149055605287990f2e05548e68a0c82ab022c05280270dae1e643cb879b182601343c68213071e165c39688b711721f540aa8509131905563cd80a5236e1e740288674814b1e643cd84450cae1944221843f031614ac052808916f60554003801304f61b241ba86f702d60ab62be855c82ab1e5c3cc8a0d088a195c328843911660784552812b17fe1574090857d00160ab40b440a58f321e5c3cd8c13088a10fc32b818b141a165c1c786d70f1a1cb445e88970fe2084c295813902fe46dc45b88b9112222d446888750cb619442218439089232ec22d80a508ae2fac25f81e502362a944c68129006a2e545908155020512fe02685050f321e5c3c684450ca2)))) (q (q (ReplayFast.packedGroup 6 0x4a063ce87990cc21a7c34e846d08e24a04128824d250601445cf52838c9210c407b80f900fa0594103528188da1e743cc86610d3e1a7432d8651088610fc5bd87f10916137c166827aa4ff0b7416c8c92a4fb048c0d8527b92b203ea5f6c4b70d492f265e4879d087210c4356873d175a49ec5f64b4b8f322d8c3cb8b65087210c439f873d16962d7493dc3cb16a206f40055279a16e0a225b7ca0b0f3a1e6c3cb8b6f0d562dda93bc79d0f3212dc25e86a5059a31ea3dcc79d0f32196c328844308721ee293ac67f00f6134c258527380ca0a12146c79d0f321a9422184310cfe12c414682fca4e319fc258526f86261434936c8a70d7949ae2ff85e2a4d3005c2315267890e11bc2ce8672a4cb09ac127526385f60bf418b824ea4c3105c104405380a6497e1cf818aa4bb16842cc846a9937326464d865ea4b7007c0128dd4a4b303ec07a92578632046a92ac47308dd494e2b58ceaa4a31b14912524f82ce167c0c5524d9cb201d475b524b8ad6148a924c01d2225491e8898286a48b098c1275243839a0274920c7c5224133fe67f885e84bf097c1b2824ea47f1ea43fa81a2a47b081c07d523b87d60c542234c7798ee31d4223523999de33b422352378b56436a91ad113050946462a286e4889b113442c886d093213848c88470a467168c0c35231a2e21cb2917c359067548b6289846ca457007c3d7522990da126a913c11f1ead48961a8833ca447166c3178584a443004c85d444d889a11cc23791918ace464290fc01b1c05487613a848b0ced486e291921988e6485e2b3846ea42b098c12652138a1e13ea893d12710e530062408c008b9f15f43d3846f0a22173a908c01d2241465e16982888b9f11bc8cb84870b9d483e00e8c03a24246344368c02818b031400280c0a41b1b4429c85370ade173a904cceb1ead481e20882fca4030e5c39c51ff890a11b28fdc127067d47ce40991eda16e0a1a8f3c48308dd47962d584b721b5478e2408462a3a716ac29c853d23a335dc22a51cd8aaa119a8e4d1b7102d46e641691b790ba434c2288c0398061262431c863111d46d600a80111b6d173e2e385cf0cbd46ce00a8462a35f15548d4c5372347001c23351978da214ea8cac26b0499464e8678450a323148c440887d10da433c24c8c03089930be6178526a31b35dc228436b84d60dac1275189803a1ea28c2c49d22e7451c292516b8caa16128adc267049945660108c28a2a7006c756514f838208640ec865ea28715242914c4d8b7e313289dc7390ce944ce4148522a25b11cc226512997fa159c238846f09c211cc86b8498a24f1ec4142511d8022120c2325117871e2142888c47d08d91d66240846c8eaf1d643308756a213095c11250f78cca3f4a878c56721bd43be4058426a1d7138418050df890211ba86ac6770ce60e84866c59d0e7142d688182849aef433c0014d4b86860e9419d4d2f85ae0a12693c3591a43094c1274cff80361eba675c171003a339e0a887e70f51337e00d87aa99b71ebc4398498997f146408c47498e92198a65dc3a5050d097612e824c9957104c1054c8581fe026a639c253044931ae24e8c678ace317e270847098b716fc236846f09c2159c626c49d228e22c2620c5bf116230be8a390da9853448400190b721ce0a1c45cc229074a22e2609c46d11021384436849c982300743d54c0fa1f6205a603c251049e0b4c1298bfe980b0b4c1284c0388e63006270846c97ff44241424bfd8a8e26c25fdc01b01fe44843e2809a97f30dd41284bf58da6047c1ba834097e70dd48cd4bf184a60b4c1264bef80ee43ba5f5c2a104712f9e2a2852297c7005c2334be18da60f1c5cac123067d277600b82389363148c4a4d10108a9230e36286629167004c45948b986860cfa458c5bf0a4d22ae869849c914b1aec402c8a3111d0e36108880485c316ac170431186220e3244dc6b712910ffe13e83fe91331e448754897a31226c2449c08517291ae63ca86b890ab1e4442a488b8f262772432c39922a51cb63c9872c8e571e4c39541d78422075a3c0c78f0f011e0e3c78782820f085408347298f261ca23b3c7910ecd043610a810c8213085408446bd8f2a1af20bfc21302fd1da63c887688edb1e443b647658f221d923b5c7910ed5211644b88649017225c40547af908a1eba3fcc8450ff11fa642287e88fc721143f147cb908a1f2a3fbc88b0fed1f8644587e08f93222c3e4487b914a21ea430c8b910c120fe45c883e9123226c45547f591361fd23efc89b0fbd1f1645887c48f83230c3e0464191321902447c8930c8122364488640909f223c320484d911a1902213c84f084d1e7e426842680071e7c00147af8f5e000a3d1c7a3000507de10781f683f3083c0fc41f5841e07d2085c215021507ee10781fa91431e6445048cf843a233a383c0150e0d040e10d810297bf005c232458f87b6163a0aac21502a929ae3ca8a6a97bb004c8d44bd9873246525e6c51723092f2e009912c9793282c894411b843a046a08ac21d0229046610e8118822f087408b41df8432077a0f1c21903c5082e10b820a840f085c103418b8436062a0c2c21b0309061e10d8186978319fc878478b8f2e1e2a39cc79b0e712efe09090b4840b085c1024209842e08223c4c7970f111e1e3cb87868f0b1e5c3c247758f321dd25dbc079176d) (ReplayFast.packedGroup 6 0x196c2218117088a0712055c6490862082c32d8443087e0cf41c0824d08da02ac05a8051023102d63cb80b517262d9205ac79714162be2055c665195d022639d8431087201141e580e7064e194432485dd0246029402687f10f361e643cb86570112031c03e800b0a62022c2ae86ff015602b405a84c314d626044aa812f121d130e453889f08b62e840aa89810b1e2552055c08b014a01343ce87990f2e1a9405780ab0bf214142da86bd114e116c43c8155098620e44c045318f3a1e6432d865109be1ee429886a489ff01f4005865b088611b494180b30927011c08d4089824602943f887970cb6195c328864909f6256423884ff0b0a0ddc38c80b316da2d145b284df01121b6c05784931afd13fe4ac80a5009a1e5c3c6837502be059438c89d115862db45a28b650426165c30f85ef111613fc2adcba1109d039e39d8431087201141e581230fe202c4128833d0166039c5bd40b3888610fc03b800b00260034172404581621e6c3cb897b008a1c7c1a090c90246047c45d404592f61cec3f880b10f3a1e6432d86570ca219242ad8045049a0dd42c485dd0b0a11c427d88bb024601f419f800b038e02cc07348bb8ca21cec32485dd0cae16145458797162e2f541d98cfb19de15ac65b4589808a0dd4126897b0fe202c43ce87990cb61924218812723f6039c0d58385040e28ac5058a5509f601d4079800b097f02ac05686a483571fc412680e70f3a1e648e781ab016702cc05a86a483571fc412680e700ee192421881c7037e013c10540e78f3a1e6432d865109be348c352404f8ca21cec32485e3031a093402687f101621e6c3cc8797087e10e406391a7045e1ee4045920306ae1bdc2948471124e039c0d58589009e260c53584bf02a91626052804d0f361e5c5ed8aa313160ea445d404f814a01343cb8589009e107c1c789a311f222ee2fe81d714d6228c400404f887e10e41ab86d7014a01343cb8899009e243c45d88a314d5249e03e81bf015203ca022c55b12f61cec32d86510c9210fc2188381023e249c16c8a2b0bc617743d3857d09f601f40fe8045234d156e39d86510c92156a4bdc0b1088610fc21c843112f6472c1bb8667229525ee3328d5892471ab4491455b8a1217742ad8a2a92df12dc29e8be292b32dbc3ce879b0f2e2caa4a5c5bd0a4d248686990b7093a29ec14340b980e61262058c0b90162156e35986a9009902c63f880b10172156c3678d6f0ef21b4c6b9455b8ab60944058879b0f2e02945bb89210d9235aa490c6db06562d122adc92101621fc43cd879716ee029432b86510d921b546b5855b16cd248649086cb0172199c493c6651a7d248605c892101721b3c3bc86671a7d24965a789238e7e2daa490c6671a85225e24f85dc9073152c2a38d928ec7018464242e196b20b420f1cbb91a3107860308bfa81631e643ce86610d3a02c434f82e10942078c15d829f06662dec3ce879b088610fc0f0916883c702c417084f70f321e74330869d0942127c36486d50da61b3c26980b90d3e110c21c82d103c6048c298800a8e33110c21f84390862325c93f914a83c71e5c3288649087210c40f183cb04121c643b182dd19c61e0c3d94763886219241048797196632bc5a08c8c8e3310c421c83cb0ca2078c22486570ab61c643c187631b561de46d447839aba1de46ac47638d721de46cb8cfb0a8a0ecc5a646b98cca36ba170c6510892195c36486d50ab61b4c3cc879d0cc21a7405884d3017210e421886b9010a020404384a503c60f2c1708a551b3e35746d58cb30a8a0b745ad42e18f3a282c170896f0e311ae636a86490cae1b3c2388585023e1b4c3cc879d0cc21a74269869f0ca2110c21c84b50016178420282d10a6308b45bd440587860a7a058c4490f3a1e64330869f0d3a196c32b86510c92137c05880b7014e002c20286cf12b2047c079858523dd1016005865b0c9210c48e785310242081c238830781e613ea172c27b16f502e63cc879d0cc21a7405c8d7b1782359c25b86cf0d921b546d28da11b1e151422a885b21f20b9469a825106ea492c66642e58d9e42c205cc6cf09221e743cc86610d3e1a743cd87970cb619246d28b9f09f6329c89292810476094423892870272057c0b280b905ca252c381894c85cb1e643ce86610d3a1a7c32d84910c922e7c27d8ca7224a4a0411d825108e24a1c09c815f02ca02e4610879b0f2e1e3418384e509d203644718921124e248c4928405071e165c17243078f321e74330869d0d3e196c2488649173e13ec6539125250208ec1288471250e04e40af8165017236943cd879712f61c0c4be42e5860e1ae444e88a71152236c3b140b998420a8425b879d0f361e643cb878d112e02e40698af915ea101418280cf071e2bcc57b850d0d762274454883910a60b941ea8a46817330843ce879b0f321e343c184e509d22afc068838f0b2e2af456083130d76229c8fe889502fe17f407f8a13017231ea3c1c79d0f361e643cb878d16ca2d7c5b18b610a1a0c4c35d889d114e22a446d8ab9071e165c31084070ec7214c44a87630f054a1e32b86490daa1612940d2871b492e7e6d2849125022e7c943c6691a692e7e126826d0f3a1e64330869f0d3a2e7c942928700ea02dc079928992b2002a943c4910f3a1e64330869d0cb6194486f84dea50b1e743cd84690ce5)) (q (ReplayFast.packedGroup 6 0xa360f480de809b013468a41e388e214bc5dd40af8f3a1e6c05784730ce502be33f879d0f3202bc34f40b589ee49d2057c0450f3a1e6c221843f086202bc17c85b916f619cc245827a815f02bc33f87990f3a1a7426984b70542011422184390cc61b2c5bd8b5923ba094c12482d103c62ec43328c7b194e078462440af8cfe1e643ce869d09a60a840228443087210c405782e105f102be33f87990f3a1a742698045015e195c32485b90cc60c4427b846d08e22eec29780b50b0a1c041464311896e0c4468a845110be20648cc428d888610fc5bd848b051a09ea188c79d0f36110c218866505fe19cc146c4b70f361e5c5bd82530492078c28487230ace11a45dd85ab08a2217c42d881921f208940518d1083c72ee468f40af978219fc022879d0f361e64221843101ce35ac05784f705fa16e45bd869d0d3e19cc12984b7054211cc0f140af81ce19fc5e08d6b008a1e743cc8443086202bc17e828d0b7212dc2368d1908e6114442f881916f61a7c172c25305420892057c0af01ce19fc6d09275008a0b9417886671a750b96238846d010212d42d58da118fe1cec16986570c92110c2188d5505f201946618da90ef206ac1d98cf70bae02d42c241ab905e0a22073c6c9016102d632d86510c92110c04084b50bc205740fe849301e902be33f80af118602c436180b38d72369a058c67f0cc502be3cd87971b5646ac6d486cb0e3e43d41bb8d3a815719946b3404d8cca347a022c0450cfe0132052c0690f55028e2a28520808b02c43dd804481131a0416080790535013e25e8bfc808b011433e804d8162198a022c04f009a0114058879d0f361e5c221843f1b0e35740398b7b0ce6122c62a827b04a20d643328daf23d61c7466b856719d5013e02680450162198c33e866716b2350a026c045016245446d340458fe201146bd8d511ace013c270804d1a2a028c05282a1011102960398225102e248440940a384a62dea044c79d0f321a9425b80b910d2433c22a853d0a9647dc6d0404d8cb6192402784fb011201d404580c709c201340228d7b1aa201cc3f88d670e761e5c21c8431043e49dc00982cd0172002c437887310da2d443fa87b1014633cc4c489f50796069414381a717aa072c1ee83030806188405d82b1021e20c462491f1242207ea051c01300ea46b2044c65b0c92013c27d84e10fe201146b38d511af61cec058879d0f32194463d84df0f7212f435282a1148e0e944c4807d02461114005404f8fe2028c0278b590f71013e39d80451aa235ec0278ca707fe028c238825106b2354403983751986159c32b8649199a161467591cf001a3122027c0a308e211b412682510fe24a0c0448b8300ea013a051c04d0fe201146b38d7b088610fc5b98ca7014649dc3dc90cb05c9028e3ce87990fe201146a8804d16e6329c05186a5054234d46bd80730e761944324843f086202bc05285ab0bc6177424d83010a1221cc66683811b4a1ec41af8b9d0e7e0a1a052c7f1008a35440268b73194e028c39d84390862029405583cb00fa02cc298800a815711c439d80b114a60d0427f8988814b002493d40a38cb6194426f90dd00ea02d4027d28901f501360228d7b1aa201cc3f88d67016202ac052804d09c21e9425b804f0b5629ec2de82891b1e20b4093853910ba14f4896846c809f01140588d51009a028c05580a50f4a12dc27087971af601cc39d86510c9210fc2188b6d0936178c2ee8b5110de1e9c4638747074a0d0419f81ab070101363cb80ab0f362ddc052804d008a35ec6a8807318421cec3f880b10f3a1e643c6865b0ca21924221843f16ca13ec0738b6d093a178c2ee8b5110e6469c3d88089050a0a244a682a107be0e941d7850d0d4a2f7418884df161e0cfc006804f04f5039e32d86490f2e02ac5b284fb0f362ddc02680451af635440398c210e761fc4058879d0f1a16ac4fa8a7b0b6e16f42d782891b1e20b4093853b234e434c234808909322d5c2da85050b262292055c0451aa235ec03980b101460e140558da50f361e6407343859b4a1e6c3cc873d01cf1c0c5ba40ab8e7e1e9414484b7105a434c24d40a39af61cec3cd87990f2e194432485090e3a17746c785670b7a30bc5b584b70f4901161c28123008a1cec32d8649015613ec0738a0b0e322f241288cc306ea028a073c0450cb619241c280ab09f612fc09180e70ef21cec3ce87990ca2130c3558b710e7a2da42ee81b90a12226c65744c38cb619241c280ab09f6048c02287790e761fc40588b4b154a14c48e58377016512fe3bc873b0ca2192425f84c30d56295455285090bb9130e3ce8799156d12fe50586ad17590e16022873b0f3a1e6421c843107960e1425f8a7b0e7a2f5c3568b52897f1e6459f86ad12462d3a222c00704620cfa055c7f101621e6c3cb812300fa002c04480f301ee07f405192850e39028e02287790e761fc4058879d0f321e0c6b78d8300e6334c0518013001a347c628801d1852300c1508bec81471fc429840898cb6110c22240458e761fc4058865b088610e421880450796022405191a70156111605a87b9001e046a05ac79d0f3212fa055c73b086210e402283cb01620224051807d024603cc07b81b9250a14ea051c5090e7610c421c83cb0246196c32484fb0f4e082c055832704a2028c07380b5192632bc1af8c8881cf) (q (ReplayFast.packedGroup 6 0x320a68fc00702e22be268ac00700be10f410b8219086e1104217821b1a2a005c00a8c6304f6309c632825714662aac4dd818f02e204a462e8c59162206fc68cc32702cd3456003805f0cb210f410b8219086e194c220842f0436461c6948c390026341c13d825714662aac4dd818f02e204ac6728cc5163a07040d7816898a314546284d1187320e441274d0d8fc221743d581350062114a684c013059a08e2682c5c10a4d33ee1dc844699ef01f40fe88c1023a33ce0df860503c933be245846c8dcf19d433b85a5073a1b9c367873899c734b41af8cc699af016c02a859b0a36197a669c3130a1a1aea446c38f0b2e05fc902810a8e5312e425d888c8af30e3c3944203824e1b5466b834104061034104857919a5335e36a812708262cfc1048cd38c5214ea666c5c10a49330e3308251049e0cf41a0840b062e0e641a78446996f16842cc846e996717942f18625195f15d423842cb8c86193c27d42c985960b1422342c385860b242234ca78a46325e8808452992701d417a80f308260942646c08109ee12c2644c68322a90dee1bd8250990b1f8c42f4c7f82e204c263dc24f08220e440224c6f872a093a62dc46d08e2166c2c24c5585723152350c2bb0d41315614d829d14162eb2628c31901d2045a624c545157930ee31387510f0d308634384110812110a5fdc631082a1e1a5f6c01708ce12cc93485a10c4a17fc288865e97bb1a1c5ba8bbb116b11b4238862311692f6e15d86a297af18bc9304bad80260ae41888b89175a08e25e4c5bd23092f06041829c975b0f8c18b8446973f183c0f24b9d90ae114a5c9c60b03c92e2615c801306220e6411c4b838ff221ca5bdc0ff00812dde303865e96eb021c2584b738c621e225b8c57b0e492dbe318878a96d3033c01e4b6782e2010a5b1c5bd16a92d2e5a5884896bf0a7c1f2829a96b709b41264b598ea2295245ac59b11692d5e275849c96ab12745a8d1470a4d03061608bb7018206ce1f381b303612d3e264847f0cbd2d36043868708862d2e126829b08122d161c98b1e96830a7c58f829a967f104c0b2862f04152cae209863309f6082c288816508dd1f36275849d0f9a037a222c68708892c7e18e83e5088d2c5e2e187469627152c2294b0f997230b4571c21d04362b8a57ccc650c92316257bc1cd19b92b8e0078ae28c93085c10d864895eb085c10c8af3878606fa571c26100a92b6610e821715812af655e845495870f142f04ac185e203ca55fc06b0f5d2af68808524956f087410b80f2956b1b5429b460d8c1a1dd2558c62f04092a96315865e95471b4c19f4a9f81021a0c2594a9ba4021c448a84a8b8e2e480253dc5990a52161253cc3eb07ca47ec2c24a638bfa2e8489a916f0ed6075c1d982ae906b17f404a81d7106a1daa52ac62d082a1c6c3c34a53899649c251dc00100520262499ca3b012202544994a3b9476024c4834a3d864a046a517c5a9030d28ae2c18470936f26dc589812b145d284e26d91b2941701e414d840b053927d630086070a7127c6010910f0fca037c633815293b309ac1b6824e808b011491d45cf808a173a4e8c045229d26c6022920c916b011445a47b5808a1ed24c5c04522f9219602288648cbf011432f4447808a111a4c4c3ed24f9260e15a829a930335dc229497d8d06441a4bdc2d916a91a7634e8b0292b32e244ec812b14c525560c98a78929b2d4c5aa873d169d249e042800a924743ec4564921981e149246ed1df08a522ee2a289b0914b1884203885090d71b448a048398d964502418ca8915de06445da482f824a17640e046518ca228f23f8ca11156a065c55847dd81a2033c21847b9821e015a3d2c68507920a723cec12913e11e6e3db88008f33138443680b88f2f005c11a478d803a1f723c1c49d09c202bc238471987660a2237fc85d08a51ae603e8a9e8d3b2f4c0c88a9a8cb7020c09181c88caf170c1d98b1e8ca3064c559464986ea059a2dcc00d11b916de2df85248b6b21b42d7c0710939164e23984528b1f1514229458980e621ac86d4531a1f21482284c06b01b914163bc8b0689ff439c11444c3810a175c259414595b22b340a289aa897f1cf45714445810e0a72056c0ad0235110e043829e87ff01c462d43118572004c11a41ad8e021e02059c1ad0c8102be2b38526808b471c02240ab803e444a026c347044d01163f8804d096e1e6c3ce8675008a110c1ff824916b202bc3cc8797016635846a38d0900e6301c150869f0cc21c7c05540b38f361e7433a804507fe09245ac8253015e1e643cb84c305421a7c330867d0e3e114442c90b710da02cc2228311097d130e057804505a6130c5dc8d0d00e60a1422890cf1049130e5dc8d04809b1e6c3ce8675008a110c1ff824916b2094c3cc87970d4a1a7415086610e3e013425fcd590cca3542026c0af009a11166c186651af5013602282d300e60a1441290e7044a0132055c0ab1add110e057879d0f32196c32886810d3e1a7421fc2c109bd10c6039843088730d0c19e4431a24e12621ffd20b00890e16867845286230114169879d0f3201cc1428289054229ec89b86a485c3444c14440af808a110c21880af0b722d6417c40af978219fc0578d67008a1e743cc865b0cae194432484430872199c6958b7b23ba1a7434f8249187612dc26982a105a22ec463781e11935) (ReplayFast.packedGroup 6 0x87410b8219043607d401a8361025604a4229885f103208a415080c504c230b40b4881f101629fc61a86690b06313a40fc007006a052c0068c2d103e008c3248c34903f00d4187838b020e1f5440f824304b109860a5821d043200140038013001a206c1b081290256114c42f881904520a8406283dd03ea0c3c01a8af90cb2085c3298a67186a29fc405813b04c200840a18ae5158e2b3c0838ae70aca1bd419387d3035e1b5c5758ad317422ba42fe87410ed129fe10e8217043229fc61580f5158230dc0378073186230f424f81c094ff000410b821914fd299e00280070296004c00681f5006a299a53fc069157e30c45798c3694cf199c6224a49843a085c16980cb01e630aa420c43d086e1b3c19e83570e5e19e21b0c005000e052c009800d03ea0c3c01a838b103610f410b8219085e28641b08a49185a210409d813f02ea0e044058a7f0e021c5c0648a83020e1cac8b887d494930d843248379186a255e3348c4e9083086410b8a19043a30b409d880b019230ac07a8ac1186e01bc0398c31187a34ac0e0480b843a08643d78003231a217c87384b708a6031409682a104510d8610c82171432086c0b38a67027a30b20fac81b087a085c10c84410436350c6a38a19146609ec11d89570492059c533813d07061004616802906c2000c420880b0192321c5d88cc100de07d24adc6c90679255e10c8217143208740798a49019e30ac0b88649190d206e21e821d042e0864220821b186605c401a8cb902ce206c50c8a3304f6092407989571491206e10d8217186605c465c8167006a10f410e84410252206c5888ac704f609240798b4312af033c647481b8436085c0b3843d04321104324832704f606fc58c8aab032233620a5caf9087a087410b8219086e11042178c6d163a052c48c8a191a422aac0948d43158e08bc63147bf849203ca0a5c007163a052c09d8c59043208743df8d51120d1efe003821b042e2c740a5813b18b2059c002821d019a00a462b8c2701e6017412486ff98ca199c63c414b963a2be46368007000a10f410e8217043210dc220842f02960e945bf81bf120e1bfc62e8d21184e06640078d230005052e58e821d04321efc483895b029604a44ab8327129d1efe58e8af918da10f421b8441085e2c546908d1f18ca1efc69a86ff06b2309c123800f1036348e6a38c629a3f2c746908af918da10f410e8437088210bc10d8d1f184e2b8c02e8c631a86348c1248d349a3f08ec68f8b1c9aa319243df4d47a19e439c229812d044d348610e821b04a600d402e8c26963b086410d8b1d13312e7627080f496ff001c002821704320e940c881bf18b92c763df814b0436276c6a880070c9619241bb846f14f6087410d87bf0296276c4778217135a2c544e5824900ba2be463689e70a9604bc6aa801882971efc003821704360d640b38c5904c234840a54261842e086c0a381411359052e003821b042e0d640b38c59163a1efc57c8c6d029609841178c2702e2010c4e987c1025e2e720a5c0070436085c1ac816718b21efc57c8c6d087a087421b8441085e318c6a188ef135a35440a589e9035e279c0978227102e1eac0648b7f18ad350e095812911b92dfe002821d042e03d45608c6900e613dc6384b1d842e086c555813d13752c56002821d042e350a3dfc21d04361efc02e8c2718ca2be46368659087a194c21780191a8e2c5458e8d59070219e43978b7e9ab32c746a887bf043a086c02e8af9003231b4003821702d206bc4f3854b025e355663e835113a506be32c8653035d354610d8217135a001c0028219038227ac0c98c5c963b1efc10e821b00ba309c57c8019000e196410b8653025604a40b88c5902d2354401a82ad855a2c726a8c659043a194c4b2894f06a2159258ac21d04362c544ed803512ad351e57c8c6d000e196410b865304360d640b38c5906be05c464086cf067a0d445bfc56518fa152c4f347bf98ca001c325843d042e10dc217821b0f7e0d640b38c5906be3204367833d068208bc1ab880d0e5e1c7c3a7c74f0f111efe1298005043a085c10d8b7f11de26b43df8d4385a6033c69fc0f318ad1efe57c8c6d087a10dc220842f0f7e309c0078c631a7e091c012866918b211bc2c18c809a7f207440d885d21ce114c09782268f7f007c02187bf048d2dfe1298af918da001c32c843d042e10dc3298441085e086c095812911ba318c007822f184e2dfc0b8855d01de316252dc12b0a451bfe0138af918da10f410e82190882086c4838999005200d45198d2305a634d41ac824904f63194117824714b6207409686fe9a6b086c10c8999042e2864003816714ce04f462c4d238432085c50c821d120e00146914af9800e001421e821d042e0864220821b002e004400a8c2715f2241c50c899902e200d462c8a3302ce09ec1248d2381e634fc5244af980220054613842f088210f421b801718c62be412982571a46319257cc011002a309c69a817115f134fe0678c5695f3001c10d8217002a31640b38af906f234ee3348c809a6b004400a8c27002e001c002843d043a085c10c8441043623bc4dd89ad04f6192462c801d00861f043d180c9031e315c62e80f515820704634807318e234ae254849f1919348e00a842f04761964325821b0cf2093c68f837719024804364866318f21e2c33e89ef0ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x194c220842f05fa0a2c0df91070bc1259e40d849f095210f421b8441085e017c6468967192201a40358cdd076a452a4b3c81b093e12a4646805f0cce328c034806b19e20ed46a7496592ca01840348c5c92cb315c0318c8a903719fc40d426184c231a40358c568147151464b80a2929f31640328cc09037058440d49198c96194c67091390bc1210e2b381689037206c02f821d042e03d402f881f903e315c034806b18ba0ed4634481f80be018c032806119160ed464a481b80be12c425b81f5043a085c10c85ab0e0e207c07a881a903f087410c870700be202c0fa85ab103e35a4420c5471579207e32981f50cb2192c32e805f0b56312464d8069076a339240dc81b1892354c0358ca890371964325865d0ca6326c0358d4484c301940308c9483eb017c130880104c207d403180610f7d07d60fa826118ae01a43e1480b843a085c07a4801843a085c3fdc4f701e91efe64f85d719150ed60918af483eb09841da805f03e91bfe67c866519e10ed613086ff076a1efc0378065016a1f0e21e8437088210bc63b85d718b91efe37f83b504c235342eb8ce100c602d463446ff84c201a40358ce10bae35321dac261193e32542eb806f1915098613083b50c7318e4039806d192918e66a4806b19390ed6130805f076a35d464e80690c7233a21dac26100be01c40368c8b0c72327a130c3b5043a017c10b80f3088210bc37f82f8835f09840d746ff86be192c10b8219085e017c37f80731a9a353c41786650f121e6e2968d568dff192c10b8219085e35d46bc882f0cca1e246c0852d8daa0ddc5b843b580be2b641b08071076a14b437f8cdd0cce33c237fc05f0c73049457a452d8c96194c67685dd07922eda1dac0670dfd0d8669686671af103be10b821b024203ba1afc35f1a9201bc674435f80e201cc67042ad8e5e1be2130c07300ca31c20d7cc6900ce35220a5c6590c9619743298c9b0a8e327a015c659043a085c10c86530436001c57c814b002600ac48388ef123204ac0948965129e159437986f50dae25ac4b6838f0b2e0f842fe8261035e25a40c981d724621ffa130c21d042e246410d88ef0432241c0b48967027e32e46628d4304a619e2124c621080e07e20fac21d0ca6134c060402b8296003457c80050cb2192c10e82170cba194c10d81f5135a00ac06482491a2a326c56080f51a8a01cc27b8d5e8493086c10b81f5135a08644cc8af9029600ac0c780c90026001c002821d0492336464781c1037e03d407985ab074a1384169826113ce151c68785d70786342c88f8d0284c3087410b80f305a603d42708219037e0e940e085ab0cb2194c2ae85d71a16447c57a8d028493086c10b81f5135a08644cc8af9029600ac0c780c9001a001c0028659043a194c1248c2b1862292407a81c1037e13842d583a504c2279c2ae85d7187a447c57a8c3684c30e942d58547187e175c1e18c3d223e30da124c21b042e07d44d6821913322be40a5802b031e03240008007000a09240e081bf04c217dc09789d3064e276c20082ad07ba0c2c0eb87fb100247c43db81f90c720422156c21b042e07d44d689d30296004c19389db0802001c57c8219133200ac0c780c9000210bc4e08229016e20444f287c10a0e010c1c682530c4227bc4208c3a84c3114c42b885f0f821f8c0218135061e0f6411089c1016e27942fd850703ae1e6c08442498436085c0fa89ad0432266457c814b0056063c06480010cb2194c124826113ce114c2ae856510ae217c36387c10fc6010c09a825304422704331868d0ced098610e8005042e086c0fa89ad0432266457c814b0056063c0648c8b01e603d40038437085e14f42fb854b025e151c67a89d319da1b1c29c832713b6100413081d707c20f744f689c10e9a0a2c1e542618436085c4d6842f0ff647c40fc862113de1d445b942498436085c4d682191332001c4ef83fb07a6092429e85f70a96151c0eb8cf519da1fec3638ab523e2210c1a081f9076a188439d8a5513dd092632c86530436279c229885f0fc604d41a1917e8057086c10b89ad043226640068013000e001410e8261049206fc4ef819118623364156802b003e007406689bb19ba32d464587bf02cd0926002800700260034130821b042e26b410c8999049207044f58193186233641568007003e007466e864919690ab64058003025e0e12124c2610436085c4d68219133219643298361055a0d0c09789e70aba06bc29689e9049226ec4c08149005630b2124c21b042e26b421e821d0882094c13d833d049203cc4e580cf1856321c00e87c2855b0e9421e84370882086c4e983570d920c9c1568cb9185a0d7c1299169044e0b4c4098663216e0a541448cc086bf086c4dd8257049e32f2156c21b13b6085c4d6814700061eb487382ad04a6202c1278d0106be210468d480b8006439c10e8219231a08a425b82a101890ab602182271865098661c8d0704c20ab41b08cc5003a000c3d6804304a6095c694824f06b2485c6754361843608644cc821702d2059c0d789e7025e0c9c4e942ad8436085c4d68219133206fc4ef819119c9098610d8217135a08644cc81c113d6064c67241f5829600340098af9000e085c10d81f5187205c401a8cc502d2192461c8171198a196421e82190ca6110413d8a3302560ab20fac005000e052c009800d1036) (ReplayFast.packedGroup 6 0x1b3c17c868986ee4324858430d842e08640e18cfd061a33e43bc82170432070c678430d842e08640e18cfd04fa110421786cf061a0be46d5912a861b09f4220842f061a0d8e380827d042e08640e18cfd086e194c220842f04361ddc45080af0eea1a241d7873f140e2c0c31081f9101220fc17c823b06ee2ea41c183628d13085c10c81c319ea2b6c5398bd3080e18842fe876103f2201c89a81d7011e02445948bb50d2644aa1d4c70317a102be36489531142085c10c81c3015e25ec331868b0d1a257c59440af92a6228410b8219038633f413e83a9042e08640e186ab0e7e11042178cf10ef202bc67c872f0e3e0ddc66e82f905b22dac34486628d571b5c10c84370882086c5048a9d0cc61aac60685fd0eda04a446b8b9110060d440eb808b011e0b4459d46ab842e08640e1821d0d1e1a445f280c5036e3172057c2170432070c678897b0e7e1de467c8663042e08640e18cf10d5602bc13f86ad166e1a4460446ab84fa085c10c81c30cfe0d7c674821d21b6127425b86ab18122a5c34880911af502be13e82170432070c33f835f087a10dc220842f10de21cc87c87b1050a263417c837721921c940579238931b0a8410b8219038608745b58a510d1e023c6bd497b842e08640e18bd5179e198c33f8ce919e21ab4355911e92a709f410b8219038633f421e8437088210bc3648da919ba254c4bd873d0cc619fc6748cf105f216f416c8b53131a48e24bdccdd04fa11042178cf105f225ea4a9c2170432070c67e86c9087a10dc220842f12a6085c10c81c319fa1d043a18da90d9210dc4c68cdd04fa11042178cf105f20b645bc4da9842e08640e18da919f942c621e8437088210bc4a94daf8b2e445a6d4c6c9042e08640e1843d086e11042178da90cc536ae10b8219038610f421b8441085e36a633f8ce919e216f491c90c906ee360a4c2c67f00f6134c259495f8542087410c80c518ba024c0478a6e9143085c10c81c319fa087421b86531142257c3ba86c9086e085c10c81c319fa0874450895f087a1104217898d12a748e42de80b119d1228610b8219038633f410e84370436243447b895d130e1cfc4c28953114204ac4bf49538436087447b8219121a04a44a9498d824e47ec450853892c3192c32e84fa92bf257c3a0873d12c1257e4af87431319369e10e821b04ea01526d2c21d043604126d0d11324e535ce040821d042e35ca6cfc64b085e1e226cbc72f0ce5364e39786749b1f33746c3c37704a12d465a8849a9b07199467c443189d60b742184d7f8f1212fe25f87410e7e2c1225fc4bf15b535be169821d042e13846b74d7b818a31726b7c0f91add35de03a880a9ae70b4c0794d6f81a6322a6b5c219042e086c4c7858b0b2e28843898a26825b287c0968a149aab47646aa4d698a1a142c56e866b15a5359e0948ac49ac31bbc3788a71025a29620aac1550a1a0c4c0e7885082ab0c4c0aa41f386260e3c1f08d6102ab07cc0f8842708b605526b0c3e10bfa14341898597071e214432081ef23b20552200c21715b6086420384010f661c545cb4d5988b63562669c217071619c455648df8cb210f410b88df11b21e0438087390dae1bbc6b047138c9610bc389878a87ef085c10c83f707fa2b4438a87b28eff0e2c1878035084e116c6aa4769842e08640c887150f66087448f850d07a619641068875240234ac58187570dae36b43b488d511ae228c44a877f19a51c56325842f0e2a1e2a6b0c769160535760958afa9ab300dc2858d55839a04326a9c6f10dde354652f812d151d350e38187809a6b1bcc5474d2f843a085c48b831315b92c0610b821915be064c53b4955842e08644aa4997842e086410d8997032626aa0aac1cd02a92a6654c8191160134ae0c885fd1605348e10b8219043626d40c8899e9a3f04f41c190ef03f5345610b82190e861cfc34e4ae1842e086439e895592aa2b8264dc39107013136136824f00b619e41ca8a2e987732dc32f4b7f825e11525bac46d08e22dc62398567194d16d62da8880968b048c1dc833e96870aa41124b1d80d634ba58cc39b0b46062a0b2c1650c5e081a58ac68716e92c4603487ae8ab3155c2ac865e95f3132c2594af580de1eba579c07118992aae0368aaa95d711bc288847095cf1b2c33e875c95cb34142e09162959f12cc28784b48d8b19f4362876f0eb52b1e3ba83e9069a47ea555c01b09d6448a541c8730939203e0038005101d28ee51d813294ff151c533c45310b6292687c89e694670f0c22249f986a21b2437e4893824a224c2eb86610a750bae17982eb088d27be09189ed867e0e441a0449593ce125422a49e9881208e45a2823693cf151c29249e58af611c24efc7df1029276e2de89d38a4a44c43a249bb94a61894259481b8d8a45020fac6530c9607d428f881b0bbe26ec2ee49cb890219da4ddc05f0432085c4d6c3c712d7048c0df4967800e02f240fc2f901e5206e02f881b103e017c400481b80be200440d49198ad6141240dc21d04321c1c0fa851f0cb2194c40d849f00be02f42ae800d000e259c325821b1232052c615896b0c920944643837702e232b42c2856b13f124664b3806b00d2206c24f805f0432087405e8007095207d428f821712d6094448c81bf12db0ccc331496b8c96206c24f805f0432087405e8007018a12a40fa851f042e)) (q (ReplayFast.packedGroup 6 0xe0c1c7838715a2254c56587150f66074c34e8d2b0eae345442a88d7119a236c0f9861b15fa1c5c4b4876912f507ce10e8217015e05540c8891f041a2254286878112f61c044b441d38cb210dc32988750de22b9c3ba41d1843a085c05781550322247c1e98d23041a08643cf9181084e228c6ac81d10efe074c0f988511a5617ec41886950ffa25ea0f9c0af02aa064410b8aad15d207cc35d866f12f507ce0638217015e05540c8864b0432197421784ed15e213ec33f846915fa186c3d987890f161b2c401875a83a708340aa83d32302074442988d90f3e1edc10e8217015e064448f864b043210bc0e981090c6a023c04887f110621a6c34e876b0e7635fa0e8c21d042e02bc0aa8191123e0f4c10c85070a1a20c44bd86950d321a743f8808f14c50556057821d042e083410c821b15b6278c4ae81d104460f6420089530f26165c0f986c51b3e1ecc20381550dd62f3a0e9c79f10a21edc0e9810883e7086c4f1840112a6165c3c983d903a208744ae821715b602bc1068219086e194c4478bcf03e605545e984070eea253640187b2911f085c56d80af0c960864217888f080e1ecc44cc78912761e2a447c21b13c610044a9859707b2088c0e8821d12ba083437548378bfa1db2375c79311321cb45e988bf0d2e214c1858b2888030f6411181d1043a257410d89e3015e083420086eb18461ff45e7866d0cd62c6c02e803518951bae057840107b2088c0e8821d12ba086c4f1821715b6083410c86c51b3e1ecc3c786eb179e0c4c0aa88530c76164446c8bc30eda1bbc5e946eb842e086405786c51b3e281c3d943d98436278c1c7838712a62df41ec86f302562f0a1ecc21b13c60e3c4a98383129a0e2c58d84230cb210dc329866d15362f3c3ba83d90d39088e21b86530dae088c5e987750cfa086c4f1865902562f0c2af82b18da2198a111c88f12a61b645e186db16fa086c4f186eb043a25741118b29011e0c2c36b81d1015e196421e84370ca60d5c2b2821f08ae0ac45d98d59106d223e10e895d04462ca418583d9179e1e440e8821b13c602bc10684010cda19ac58d8bb30716356421346eb843a25741118b2906160f645e7808f0436278c10c8bb5018a1bac4a9866d0cd6348458d46eb843a257428382231652023c18586d70cb210f421b86530db61b645be8bc306ae159410f844922d9088e36b821d12ba10f421b82230d3a1bac187831316362f3c33689530db646c45be46eb84461a741ec8bcf0d1a086c4f186590ca604ac5e188330abd0f662fe879103a208744ae821b13c6085c56d80af041a08640f9850d12a6100453588a71152228c22d8853141a0e0c58d894d0ce21c545d987b30b2a18844474223886e194c3488a9683a302bc10b8adb031e10dc329842107ba07441ec83e116522f4c34b8691179e1bac11186d7152f441c3ba46eb843a2574286810d08b649b2111cb290d222df410e895d0436278c01a802916361eac11588170446198c3758d168ab71db4283855a8ffb0c4c28687fc931b086410e890d14e602bc185831314861a5c4bd46e9843608644cf86e90dd63542402c69515c11d96286880514d504b6057812d132e1b1436b82170432367c3d98d61042e086450b84070c2e087448289970436255457085ef0eca233446a88db11461e043808a6b14ea19b4335898d146104b636286d7015e087410b82190436065c0ce88fb131e367c3d987430c2a0ff40968a2907aa1d9c46688d511b6228c3c0870114d62894336866b131a283a096c217043608644c786ef0de204b2532c217043202bc3628d9f0f66348c6a98d1492f7085c10c8a9703222bfa4b4c217043202bc325842f0f0e1ecc691821d043619b4335805d14ca25ec01a803b12d1299610b8219146a06445564a078e5e281a506c035071604340e88852940f08744ae821b13c619b43358b1b131b017401a897b98a6313c3bc8c4492a702bc4a98bd08d3b02bc10b82190d3925e61fe878092bf43b487f800292a7085c10c8a98929b02bc10b8219172e2b340c98a6492771b2c8a84925842e086c0038168815f02bc450c6d322a120fe33e875b0eba200e33e87488ec3087410c893b0122290a356c6ab19b902be10b8219038602bc37f46ab8cd233e21b1c66719b902be10b8219038602bc670830d8d0244aa182c21d042e2bc44bc80cf16b909fe0109122815f0c3410b8219038633f432584370ca610bc3c488a1015e1dd413f83050d5625343a183628d5733c421e821d042e10dc220842f05ba322c6b98ce901e616f400492390d131b342bd853a86c725343a08b78860b085c10c81c30dfd09fe10b8219038633c46c182170432070c67a82170432070c67886cf04fe2db458282d90d560ddc66e427f842e08640e18cf104fe0b74492427f842e08640e18cf10ef61df460d820d043609fc4a68adb13c62f4c18282d90ec2347c66e8377172d09fe10b8219038633c439f8b6b04fe1ab45068c090d1a44aa186c27d042e08640e18cfd086e194c220842f1b3e02bc3ba830d0d121d0c67882fd0ef2031c1b18cf88d13085c10c81c304fa1bfc10b821903861b3c4018c0d0d12110421782f890071b3c10b8441085e1d0425f86ab06ee0be2355c21b1412085c10c81c306822eac08f813d19690c3610b8219038633f46cf827d088210bc1868bd50dfe) (q (ReplayFast.packedGroup 6 0x11ec2f685eb019a47420f9c107015e087410b82190436067447d898f144a28642868a6b0b2a00dc8e241f1908a11e20e9c107015e085c10c86150c221ecc3898a2083a3085c10c8b01033a289a0ccc1070cb210f4096873882130864084866d14ed042608380af042e08640ce866d144d041e057821d0432041c539890d02120c3c1898a3512f60abc0838109015e0864539821d121a0c4c4bd8199131a1a741858a430d322a242fc85070d1a108c21282171446086c4cf820d0b2e07440bf813d03da29a444a88d711160cac52f41d1820e04244c6869d04320874486830b148602bc539831312f61a6454485f908421fac5d081d10ed506b60f481f10fae05fa0ccc219043a24341878a350436267c01b866f1501042610b8219020e288c10d899f043a243453980af087a10dc084819903d20eac0d6841f07a20f3c5218a5f0d22074c4a9859703e605fc01a8a3504560d5c374866283e70864083810914e606b405783d114861a5c4bd81f30fde228c35e41ad842e086405781070212066451183ab0f661e3c1c181f103d229cc1fd821b133e196421e820d070e0ec44a981ad108e2fdc46d87ed0f0205fc38085910e721bbc54743b18b2e0e3c41e43ab8c9610bc1d3c8030f110e1e1c18219020e085c511821d121a06640678a51015e07c4063810914e60fec10d899f041a00d401b8a35150219c44a98793071e211c5fb88db22e20e1c33e83a70e921eca1d3c219088210bc3c0870507610e0e10c8107042e288c057810914e60fec10d899f041a10dc32983828333042410c810714e602bc10b8a2307f6086c4cf820d086e194c0cc83838e760eac3ba86d71b3e1ecc3c78a6512a6165c1c7923117ed06660848219020e29cc05782171446066410d899f043a24341c18027006a00a451a87ab102e0f4c1e883a7079e290c1128a5f0d222f641158c8f1092340a1e9c21b0432041c4cf8109043a24341c18035146a00dc540867112a60e3c3c98a73042e288c1fd820d17ee45c41c3867d0e920eb633e86d30eb90e1e10d8219020e267c51a8a810ce2254c1c78597086e194c3ba86d70e590e0e08481f30432041c539821714460fec10e890d0cb210f4106810b08b60e0c1c389530e7206b443a86c514be30941e78426870f086410e8107121a07cc085845b021229cc10b8a2307f6086c4cf820d0f260e3c4468427027a0f441e78a691486297c348832b8656198a1c1c219043a041c48681f302161f4446d845b14e6085c51183fb0436267c05787010706254c446813d027e07b45348a950f021c6c3d94383821208640838a73042e288c1fd820d035a0e0c21383d1079e290c52f869103a61c343314383843202bc10b878f129a30920d6c21b0432041c4cf8383070e29a452f871503a504260f98219020e29cc0578217144606641fd821d121a1a741d686350bf217d44188a8f03a204243d9875707a60fe408587d107b2236c0d643f9843608644cf821d121a00dc0148a81231a0fde22b8d7087b3074410c810714e61a741ea8791042e288c1fd821b133e196421e820d0fa6116c5d084270ece0e3c36b873912a50f4e0848757042e086405783ad03a2041c34e85f5151e17e44188a23043a243432c864b0cba194c06381e901a2335454684fb01de132c2ae43b1a31629a2084c219020e192c2178109151a2dbc3c486cb107d042610c81070d3a0eb42fa8a8f042e02bc2fc88310c6a29cc1ea879103e6288c1fd821b133e0874486820d01a2347c534871512a60e3c3cf87b710f6042c084803701162a045e6849109dd0eb634e83ad03a31cec325842f042e0864057869d020e074453943ad8432041c53983d50f2207cc10b8a2307f6086c4cf80af0cb210f4106876b119a235c46c88db10a60e0c1c7838714d2254c52f87150f6618843c088950e02164469a873883e708640838a73042e288c1fd821b133e087448680af041a18fc31e85070a1a20c44bd86990d2a1a7452281f30ed62364429838b071e28d4157c66d12a507ce057864b042e0864217873b03a31cfc0aac7890f65041e057821d042e05546918191123e07cc1ec81d108360ec41fc83f712a6165c157869d1a56215446988d511b21fb43db83ad1aaa05fc0e68501127a041a1d6c0af02aa064410b821d123e348c0f983d903a20ec41578d2b0d3a215446b8d5915d223544518035155a19bc535897a855f02bc0aa8d23032207cc1ec81d107ee254c2cb821704320ff43d983ad043a247c1e9864b041a1974200897b0a1a0abc3f8869b15de02442fd858b114e116c43c88950212130427480c7092213ec578458b843a085c48f850d0d790abe286808f055e45bc44f86bc8803085c10e891f0c96086421786950d2e2bbc06287890f16024441c8c6887b3087410b80af02aa064448f82190f2a1e444bd8b030d2a1a5c57780c50122305a0f9c21d042e02bc0aa8191123e192c10c842f06160c4c3f8897b0d1a1a5c0f987890f16088e365875a83e7087410b80af02aa064448f831312f6086418587f10d322bbc04886970d3a1a34691843d086e1d5c25f8c83059a04a43318acb0d920d5a0e8c217015e05540c883d31a46083410c84370ca6074431b863b0b1616442cb859515fa2bec4a98ae90e26334c3d9885311be1cec68a86ef0ee9074610b80af02aa0644691821903a2) (ReplayFast.packedGroup 6 0x28943f883d10ff9043605781070216065c0ce810d07fa18543a18109042e086c10c898f0b2e1e4c106884d11b6350a086c219043a085c47d85070a1a286c34a8a24821704243c98107015e087410b820d0432265c2cb810b0dae1b1408681930be2245c6cf87b30c2a04b401b850b0332051444a84210616235c3b687f10d2e2552096c107042e0864057810b0d8a04340c98d9f0f66185410e89170be21b5c08489970b2e1e4c106812d0a0e225445e8154825b041c057810d0326085c10c810b0d8a367c3d986150be204244cb85970f262b5409681450d1604a4562812b0cc61bb456b4145842e087448b820d15ba34bc286816c825b085c569821d122e165c3c98035028a2aa2086c10b0d8a02bc0838997043a085c10c8905142e066c0868037005229b409685ed0bd616cc537918d07ee29c2096c107015e085c10c8a17043a24144cb810b0d8a367c3d984070c2e1b5c084838f0b2e1e4c106812d033e22f445f889510a6141c2868a6f14ea1a6434a8a44833f165c0aac7030af104b610c821d120a02bc0838997021a00dc536803514620c4c3378a74821b085c10c80af02161b146cf87b3020e285c30b821d120a1b5c0848997071e165c3c9820d021a04b453a815508420c2c51c86990d2e29bc2ad895482ab08641068997043a241410b8a170c2e04b453a8407035a141c0cf880514dd04b6189850d0359043610b8219142e02bc08586c51b3e1ecc2038107043a24144cb81090f2608342f785ed0bd616c42d981d312aa29bc5388d8514ea1a6c37a84cb088a0c4c51c8a591ae2356c1eb84550762217c09d8af48217086408380af025a064c0cd8997086e194c0aa85ef0bda17ac2d6895514de29c43ba868f03a202bc08381550bde2554096819304320874482810d14ea14341898109132e0e3c2cb8217021607a40bf87ef0756228c3d986a70d75074610c8a6f043a241401b802914da463433184570da2358a085c21d0432241428683130216116c9374155843a086408380af025a064c482810d14ea185c08489970b2e1e4c1068764821b086408380af025a064c30b8109132e165c3c9864b042e083421781d303a228c40f98641112a476446b81ef14720434537869504b205544aa41ef83a6086421e84370d2e255444591b114b1043610e8219120a0c2c049810d006e07ba12cc1d304321a6434a8a450ed625520f9c107015e04b40c9821903a228c410e89050a1607be3378a6c83a302bc083819303a6087410c89050c2e04244cb838f0b2e1e4c3258217041a10bc0e8850714de1a544aa81ef02ab1cec39e815483df064c10c821d120a08344cb861703a607442838a6f0d2a255434c8a45006a0c3c0cf876b03d6234c3f6817e83a708642f785ed12aa1a5453741d1806a0c3c0d6c1ad0c824764085419f843a0864482820d0c7a141c53786990d2a29144aa885311b21daa096c0af020e265c32c821d042e08643298917142e04b43d981d1033e141c2868ad515ba1a6434a87f10eae023c641812b09b6159456b412d842e04b4554821d122e042408380af0c9610bc0e985070a1a2b5456e878b0f121a2c34a822283a7265c10b821d122e00d41878219142e17c42cb8793041a10dc3298d5511b219042dd885512aa200c3ba412d842e087448b80af0432074c697830b0fe21a6456a8507025a07420e9c107042e086450b85f1043a245c08480af132e165c3c9820d025a1ecc30a8199028a2b4a0e8c0af020e085c10c87b3033e185450b85f10212265c2cb8793041a10dc329889511ae21544aa83ad0ee9067e21b86530e761dd45704145842e087448b820d0cde05120ccc0370a1605b66aa8640828b1d9456e412d8c9610bc44c4109820e02bc10e8217043604240c98197122e26ac56f812d0ce219b45698add1a5e29ac6ac88a6825b041c05781090326085c0cb8adf043626ac554812d02562b5c3798d66825b02bc0838109032e086c10b81931356087448b8035061e2b7c32c843d04321ce46b4812d021a023c04887f115aa1a6c349866312aa1c34388870f0d9612fc0a2816d19a904b610b821d122e19646b4821b135600d418786530faa116c43088a702561af456b8add0cd62b4c2ca91bc8213041c057821d0432074409681990212067c4cb890503de074c286850b14ea19ac53641d3843a08644828a31006a0c3c0e9810a83df087410c8905146200d4187838b042e285c21e820d086e07a40f781f314ea1e5453587fd1152208c12d821f068a0d5c52c41f3843a086c335805d185a07c62c1846e83a7087410c8905146200d41878217142e185c32c820d0ca6086c3ea845b23b2218445386bd14ea19ac02e8a6d182a165423d8641089217ac2b28a70833f10f4083812d03321c04057821d042e086421b821b033a23ec4c781d3141e0e2c1878035033e2894335805d1432312c0f8882104b6087c1a38357142907c610c821d042e23ec285821b131e16540f8419f842e086c10c80af020e06744c7821d11f600d4187838b033e08343ca850d14d6227445388a911b6116c411810b021a096c12c80230f5244843ef87c503e635ac3d9874312f107ce44a85ed0bd643b4110809c821302bc08381d1021219c40f9821d042e083410c8997120a285c53a8a6d0336185c3ca83130a1a29ac2ca8037114e116c42288950216)))) (q (q (ReplayFast.packedGroup 6 0xaf414c4ac58da64502560c48b189907460e88678957b007c6014ab58cd23e4a556c4f719dd2aa690a8263046e31ec11a4aa58cce19947cb4a9d9a22011254dc66520552a6600e80251bfd1056390871d082a11c254bc753151f103c3c54a8d803a2d9a545c1231f392a26004838310912a0e27590d885631a0c1584a818ebe27e20efc3f103bd29ee2758a3c94ef01bc8578025222529d67b086671e7521d6011887494e7048c7904a7182463c72537c1271ed129b60938f5e94d710645b946978a8e1a5a2dac4e10b69299e00d8dd094cb199c7f04a638cce3fe252fc1231f752976239853d08a529660488a5c8fe3048c7c844d589aa1fc251cc1711472462240ac4bd102920d60b88834948b152c430c17102691ffe43087fe948719948454a3d85ba24f251cc7df026928d616e8288946313e4279865e945f15fc27c8470945311cc1ff4a278c5e03d224ac85d21f612523fdc7fb08a91d462df8750944b16fc03887af0ea3221c43988b10ace1d422dac5bf0b6a279a510c7af129928660108a178f5e28562a3894c90f321e41284a0f80c63912506caf51299281e3338fce93bf199c7da49d1803a370243ac7ab10e926ee01291d09357002423d49978042263616e923492f71fd40d3497989160ffa4b4c64907fe21a4239919292bb104417b447b84b611ea4aac4f704b62f724a9cabf129b221c42f87d4929319947c3492380422c4248bcecf1a26245a48fd2792421245e27b8bdc920b008455f48df8e42105620a8b72916b127c45a48db890e15c4237473d8ae21cf223dcc8d09ee11ea445c127111519260388648917b049c45e48d98a92149246bc54b23a1219e08f886691ab047c7a948a7824e229a469c12702463eca466c4b70b7122fe2a285b6902b205487648bd823e3cba454c11f1e95229e08f81231e3d2296093811f1ca1228e31982069133152c44c489f80c6490a44ec2a923412266031834712bd225603187ae911f0fc414e445b90be116c4f340dba21e036a446c2d309c224f2445c11f1ea921ee2ed84b490f30b4c85c4875905a2c72433c1231e352156588888690930bc45a58bb0908f1514533484580ae01542398253177120fe1a38549106920f6607804c906b04d44ef804c884f16fc038842690631524213482380e216fc2f38a8290430d1c2a58135102b321422a4805876601bc923480386ee2ec2400c02505b248d23fec417040d1fee9148858817f02ec05f860f03611fc626e865e8fdf189493547eb80e601c475c47d790ba43ec3ead21b08a51f4e2be846e8eff1dfc77047d1886e10f41ab47b98cd2199c78547b7822613ea3d2c3cb06811e7e1db83eb05391e5625a84b10c4618042f04781817632fc061477f8cca3b723b6c0070916016a3b4c219043a02ea3b3c3e3033d1d961e2829c84970ddc1254423841e108a3aec41100891d5e5de80c28ea3317c2d7474ba4920a1a268c4190e3d131e26384d08e9313d4657474384da093a38dc4090e351cf6244846e87d31d341f487748e5b12d45678aa48e37102c12847158c8619142b24713872a061a388c0bd07e202fa376c5370dda14ea386c41704151bd63818b8a8de70c6408c46ed8bfe1592375c56f090e11ba374ccad0cca328a35ecf090cca3c3a35dced10cca3b3a353c85f08a91a7620c87888d3704dc0e580c2859f0bf412642c7859e0b1c223463f824e18fa34bc5bf07fe14942398c968d2b05c41a381348cb70e945db46498b7e126a31fc377067918f6136805a88b7116c22a46358c6a3b7a31dc6691e1518de01285e68c6b199c7844627824e0cf230dc3b3215d1856243857308dd17ee18a82fe8bf31c9c37145ef8cca3b822f5c5ff0c0e12ca2f3c0710f5d17962df85ae8b63152c65445ad929214822bcc85f0af11646245846e8b1716fc03890e28af349542294563905233322b0c3c31729156e2b1864d0ac11436372889110291346268865e8a0f1784057450192461b8a277c4b1098312d425b85ab1579116e2d5845a897f12c423dc8b50969116e25b84b288af072c15080c2888711cc8c6442790521492212c2131b5d108e3c788a48843102467d441b80ee2742202c00f1b4d100636a8ac6818301e406043fd88162eb21fdc47d169d0fe65f684b0828b143c0a243f7899626ea1efc07b156d0f66177824c87ab0f7c41a43d3969a09421e7c2e904b90ed600687b8876319fc57c43ad8daa219a16ac00705a90eae04087fa8717048485943878c4629ea1c1c07f15b10cae08f8648862701fc560430b8786196a157c083080905563438154820f103c08341658826059212dc0811001096604183b48447167454541f38a3a28f20f7c0830f49074e0938ab483a30e8c51741ad8d0e110a029c5a700a5067e36a90c8833b1b548fd416d8a2a045a0aac087096505162888462825b179c32185e4821b1b2437d410b87d21d2c3ba410980260b3411a41078ea2189c3c440af8c96085c10c842f015e041c3d981090f121e2c33e82228213085c10c80af020e0eac3d94107821202bc083810b032e085c10d8219033a263c1c78597043a23ec3c9820d0e8618541fe810d145217bc1ea876b11ae236444a88530a0e14341858a1b144a1a643f8410d82160ff40838109015e065c10b821b043206744c7838f043a23ec3c9820d021a17b450d86950d36) (q (ReplayFast.packedGroup 6 0xcdc270829d053e0a8416982e5142a20644aa891723422bec49e86bc95f73ddc3328f70922f255457d893d16fa245a57dcf3315bb199479842e5942a20640918a8905ca2a92544c9491f0929c608f8159158a2b044d581230d02198c3648009066e0a741508bb715122b7450a881915f6138414f82d30a8e24f45388b1b23423bfc6b08f1096373b4c6b08eca94e305645628ac11356048c34086630d920cdc5db8a7115112b7650a881915ba468434b8f6295bb1a5c7964a89942a002414e82a1151220642a38add2342395c7c48f8115c3019c6574add9f6e354c6578fc695132a245524ac182b20b5634082bb05aa198a538ca890d2e305a4d5c30d02b11bee34082bf07760a720acca1515f61bec4d58a711246056433f84f70cc63ba436786651dd505664d58ac115f61bec5388a1512463b9c82887e30a8e048c09c86670cca4034829815906ee24ec46d8e0d04a204b482a8185003a05c407885c1136a1ebc0c7813295831a5c37dc9ab024629c4224800719c2151c50a87e31f3e199c7c58aa902b23df46ef8171026a2f4c1a183470d9e236c37d8ae0941b0d4411c49ab94e22d7456e8b730cc61b3c3698a0d003a00840128547135619945b6904102b238f24d5c139000e2c6c4d58c251582372a5b9ca0d003a00942a3813916e62db433f867d179e40b25b6c06f076617045b6814922c92f3e0038ac11c552dce33f8b1b800e3894560902695bb285448281231636198c3678add0cca3ee44d58ec295bb2b744d58ebe9637048c57d8a151032001c330867f0cfa3ed46748bcf0cca199c7dc8b1b15520ddc12782511f02094c17a804d16e62d9c7db4b5d8d2e01cc0918a7116ba198c36786d30a8e32bc7e486651f852d7603981230272001c2a38a15195e1ebc012801d0cfa3e645608dea969715146574757930a134c16687571a112bfe3168784896719fc25944158d861052539c5bd13cd29c6539811f14e23d347a4867f0cc61b3c574c6651e9d29c6538811f142a1ec457f86670cca2ba433f89ab0cc61b3c7a181591b5d2ba608f8b4b189a0ddc49d825115d23d9a57fca150f62047c7b0867f12fa26ac3318f7515fe2d7419a8c050e3129c6538867f17a2198a893c77903552bc61a88d0894e71a5c5394ae985a61c62539cae900e6151c6578a7312762bc2892c021222f01b43d54159800e056456050c9a1923fea883c4d30d45440616b8f02a1eb199481750dd8cd2416a865cbc320b543263328ff8a17319a4859c667200142c687b8fd6a15f199481d50398cca3c327d0c66520113e5e16e87189ea70b7403582e09e4b008478cc06d1a85056613681590b213b568b090fc952f1dbc54b86c4991b151c27744c18a8e13dc2608c8c9d8313d42384ebd80462afa4f8c1e913e11db600e817102a107460e8859104ea05660ac876c9d73177c0574e5184c608d2722c6651ec936be6ec8f4f169a3aca6d5cd250cce353a6d4c6c30df5369e340880c9b3f199c7124d7f804a350a531ca631fa135ee16684d50b7135ce3338e2c9ad707a40d34d69897a300a6b3c5bf22e619226b0c071195d35662df8c6a9aab13ac5e44d539f6e01b476045cb8a8a2532259c4f109ea197c26785cb0965354625e844c9a8716f4635c7af18d534d62c88cef0b7a01cc697c56709c22d52635c88310e631aa695c4bd055216223eac5450fa9348e1a18d08882b1cbc20a4d218cce3f0a68fc0730939345e3338f4c9a2b1ec43a84c9780363822423c5c1108d22fe2a28c97117d33ee2de8aaa99a716fc816438588e60e1265fc547195f2bec2de84e1230931ee08f8f6c98bf047c79e4c4d823e3d92612c547207215ac5fe8523096e221c64689231db910661289263085210ac38d841906761c7c611c72f06ad1c660378718983718b43c44c179536303e333866921212a6e54d9026981b2fdc604c6670cd241825fbd0110cca40525f6c6690cce42725f2cad5205d2f66333909297ab199c8434ab58cce4142552caa5156a3f025e9cfa3175719947cf4a7394e619945d542e5a27e0cd419b824f05ca11125e8ca730cca1b3c5d546fb8e5e1bec37c86090ab92f3e0918ebc95d3047c5744bcd868643125e1c66520ad2ef63339056977313dc2384bb580d200840f4815382a61ea25d9c66520c51c2638487468f2b00243ca4487890e1cd43394bad8cce423a4bdc667212121d6035887491bf01a401081e912f61ea238ec8df0e392eae091811f1e452ea60918fc094e7047c5394b978a8614fc4284b958cca3f5a0a9c7e702a52df63328ed096f31b3c89f4b75823e3ca25b7c6651fc52db61d985c11a0a2c1c44090b70d6642e25b5c6710e3d2d768088b5d1db92d9e397871e96bb241479f4b53a42a2d3e217844105f92d3600d8abe9697047c79d4b3b8ad6220a59bc07300da3b52594c06d00ce390a58dc1231f1d2c4608f8f2c96071b0c37d4b018cca3fd257fcf4d1d62008c5064afb8a8e2dd2578c11f15e12be603180691c8d1bee39786fa95e3048c7924ae982463c62538c11f14e12b9e034922a95c3048c7d04adf82e20d0c09a4add82463ed2506c54714192b6e6668923110d2b6615c82388f2b1e5423841d184ea122c0e8876c95af170c24d416382c6093a56ac66520652b4e0038263049e0ca411b4ad18b9612ba566c6651ff52b2e3338fd0958f) (ReplayFast.packedGroup 6 0x101415d87c3094216ac0fa849f175e1a646298687096e198c236847308a211c442d81e30ace43e42938c3e98a71a1c04384b724f249f46468c53102e089412986770cc611cc8c6801b03c6327a93ec087101549e621e8437088210bc63181e124ef096c6474c538f9221743d58451003600b404d8c56975f1f0c2028087175d1f0e2028449087f1974329843e89431014057828f175e1282387c3c518a5128620282bb089200640d4440588920a8425b8217043210dc32e8653085e029c26f84050e1e127c25080af24f202bc1d2843d043a085c21b8441085e05643e1811d024a332461f8c771a9a00740f080650f56327c41680f305a60a0a3e1c0af086e10bc93b470f880a10dc22080a70d26194c32e844909be0a8425b843d043a085c217870f0012056425a80f50f8649f42ea8c3f193e078463b527d8c96194c09385e08f87063409287bf0f86078461f470f8d26058493e8441086e029c168822d0d321a4c32c843d0cc619d439c870f08e14a0600d8023186949fe1438c94a4fb194c32e8449014e137c21b842f0016249c2529277015d49ee32586530cc625f436a85e0a4f3070493bc97d079549ce8958c9a880b029c2208437080a0b42938c21d0436015a58ec0af0cb2192c10b84370cba10bc58e525580de01ac64551039a6235346c58cc914ee33b258ec3cb016f048c20d40a7814e02dc58e84d324a92c7622482a10cba194c24884df059a0b0434980b7014e440c58e526f850e49b62d583a5015d10c66658cc10862321a19bc6590c96085c21b865d0ca610bc36986d50bba02bc19b841b0795440e331800b02b2049c6a68d0f00e60cd46034b1d8ca61974224849109be029c05b82c1059a12dc58e50b5a1c202e258ec21d042e110421782f901e60a8421e8441216a49b413d8b1ca16b340c6898431191d2c76325865d092213ec31c8441085e0be421e8437163a353c61b914b192a13ac171825716192c7685a8431188a34cc8849103163942d66518c2b19220b6485a9108a4db0a844225255801605640938d74908b087410d88448f0743ec8698782a4871b3c19e52258d92489291dcf8b2336405a91ac39f020548c6303855ea45b18ac2c25229a416094420b8446863f0d44086426f802e09bc18f805ca43712f43fd518b8daa049c206918aa42f43fc4304187a40a061a628cc5100b91d9e1bb87670c7d48361bb920b849e0c5c128520785da0932902c59f0b4614da901c321023547f62cc86090cbd47ee03b807b0bc547de208840b085610a41ab86c90681104e209816b040947be18e82d0847b08f43d551eb88120e028efc319053514765a0824c864b147419251dd80f20ae414c49e98d920d444f4431f863e08d28bed241012d44e61f681e497270fb45c947658aa645f212ec2ed04b91d761c887650eba44e28ecc6c9067d2f668ec8bd9205947661318d85049e08cc1b2836f0591473e09386d519d646241ac87df15be0cf26b5c0691ad53ec67d891cf0b7e170483851cfa0f2170c8354fb19f623ea42de8fa6a2cf459c7c48f830b7a3e028b3d1670b8617047f84b2b965618cc9308250a3970dbc1ba8206853f1a1c04383bd05de0a7a8e3c017046d334e66990351f22170c8124cd399a617042de8f8e99a7334c7cc51c58daa049c29c472d8bd61cb25edc68117b546f6300849f0bc546ce0438687053546c61a88232a35f1b3c2c183790e49464e8c9812ca35b1b3c1bb87249643047c5904c9b833e326c0ce488f8106223c0df51aba356406c2a4901ea357152c2a39030a33316142cd846ca32717843008b14a317104c1a042b7856e0d3414e86610472001c19f48a381e6228c07b46278daa189a8c3c681053d461636783408363182c0d851818786020c14c517f810646b2192c325022d1e1e1de83c50f0d27a64f4833e9a8f1eb412b8d47008545f63638538a2e7104418d8446a2df098c34682328e5b1664396516d8bfe1664311865ea2d3019c25e849aa2c711cc33c516187220e5c37c46499162451c324515d8c5613ea5bbc46508c616645bb514f890a48b433945f98bf219e2266c4cd08c5450616b82dd205d44de2e088de974b44f45d25135855221d222dc54508b5084e27b821289670214259463f8d9a18fa3f5c06d0fd51d96342876487ef19fc1fb410580220412898c6c7235d084e04282128df7020c37d4199842a0662896c085010e3e2a82ac41705fd037e06f85ab074a079c0e44f118b56072250ac905142921263d788871e210e0e1c1807f10913f1e3ef81329efb16ac46f4f67891619e27a4d19701e53c462a385229dcf19947124e578cca3842706ccef0b22122c136862b0cf216742c24ddf99de09b4126874309ee481a6d7c6651c0535863338e3698ab01e462a4d538cca409a626c667215530968619108980b151c2134bd184ea003c11b4bcf924628525b9c07f0539116e443845a96db199c80b4b5d8cce3f6258dc473194d2bee27b846c88f7020423d42ad8d860ab23b7c76f22b91d5e00380090ead21ee3af82a10d45084e341887a84230844109813295831a048064a7186fa0bd4128469d84a21c7c390862d0d3926ae2d58984922f19fc406410b8f422edc4c2860302151e8634382c1220d1e5603787a085cb17840aa41598a3e056400489ab023e048c5628ac114e21a1c89f87950d92))) (q (ReplayFast.packedGroup 6 0x95c13d89b696a7095c8624b498b5607d44414b4789f61d62586c21d043203fc0e68902957336543328d8a94c302140df49d794c204ac4eb4a97890207c24a3c007000a192c10b82190ca602bc0df85de926f12f446b4901842e086c45547db843a085c3ed89371202025448980d91261240610e82170432240406c88fa926f085c10c809301a2024450847db894202443ed44a1843a086449b809512110a0e1418947094229361bb9244928f12841418ae3043a085c10c8947149a2a5c294807d024a03cc07a81bf03820cac16984e1074a16ac0fa8ab9223e12746608c3710da484255cc2170432251c54b852900fa293409281c103ea16ac0df83a5043a03cc16984a1234e08c46a48d8117b2449c6bc4a978e0a29364a388a11457192c10b82190ca614a42ee8123143b01f40e049cd82e230f24b3cc8719d630aa4a3c4a116a60a0a4a1c7c10f4522ae1bc8166913712dc2c445d9878e176405748778c96194c21780af1936177a3edc217043229340678a1c8e0b1b448a8428385061a3645085298c9610dc329842f0d190a0e1418529050634cc14182a10e091f0e3348d568e0b21d46a74529843a085c220842f05f2328c218c07d01e50a0e32584370ca610bc294828300fa10c436a86630cfa1a361e585e3015d10c6294828300fa10bc21b864b0ca6177c05788a107950a0e14184308a530a0c220842f05f2087410b80f30863199c6484283888210bc17c864b0cba031c27d84310506279429480af060a0f1c3ed45298c96194c2ef8be10a52466a141c4310c96197406384fb13ca10bc325865d018e13ec2188a2b14ae1f0c31c844105f20a8432985dd015e0c141d29113050635246a685bd1ab510c6325865d018e13ec38284310d1a198c32c864b0daa161423847058c96197406384fb088210bc17c8217043603bc08f81670a521c143c583050fb60f1c3338d2d1a6216f46a047db8cce34b469885bf19b91e2e32586530bbe0f1c2ee47058c96194c0578aa30bb914a63e180c70c721284150821d043608c411580550a520a1441690d3064e199c0578d2d0b562d5a218c42f0c961e2c3e1865d018e13ec22082f909420a8432c843d043a085c10c821b070221dc4e68943149a2ae45b28b47027a331c2188cd1096e0244382877918b22d8466a874b24a21ce23e1c43d086e110421787da8a53192c32e80c709f6110421782f9087a10dc6a48c37229613ac17187c28943087410c843708820b44250874b066e00542944877887a10bc1c0821d042e13ac44d8d8119c62d223edc2dd05c6452a3e1c21d043627344a1803516191d2e10e82190012259a19bc4a1088210dc168821d04320cdc294c40501790c1610e8217128e0c1219bc441086e0b441508005001a0cdc3e1887703ea14a46a4833703ea192c10b82190ca6454429385dd037e03bc1d2874b198d14a6220843705a2001419b88770b560a8432582170432197432987db0cc64544348868d0a4e06fc1d288ab16fe13ec23885dd0b5614a42bd86fd06862a5c143882d104a434c873849d175e08a46894baf8cca13ac6564b7f843a085c07a80f309c211a41698415223e2a5e6a786651aad22ae325821d042e1974236867709c213ec129849d01e621a416990e7223e089468147db888210dc168833710ee196432586530fb645442ee88138af61bb23edc43d088210dc1688357001a001419b88770b560a841e487c30cb2192c10e82170432194c39c91510a4e17740df86ed074a159c19e83590cc61a34339867508e611a412980ef01ea22ac11287db102647b46a748ab99d632e23edc7db044a16c440b84eb115521de220843705a2454458e47c3866e30cc61e8c37188a01cc3e188770452205c40990d3216e49bc24e4877986e01cc3258343068e312c19f83a5050e20b4869849d0b562c7433e9155152d1f0e10e821709c213ac07a8c2a8b27164c02b43c98942110421b82d105420f24202c0770a4e19f4202469389d635921e4cd5f1a8a01cc10e8217043202f400383370cc619f458e85271aca16ac0df83a5050e20b4869849d09c213ac1e445278c96194c2f18b1c8943110421b82d10d26101619b8662879303d464c432f8c96085c10c8653038206fc1e485dc851f192c329828f01063ae204ec4b7080a0aec04e811f05420cbc2508441087a09ec0ac80070432086c8bf8127187e343c6988cc919da05c412b9109229a264440b818f182112860ac80070542087410b821904360c4c8bf8127187e343c64f8cc919da00740b8892300d207a442f90c116fe263a197c00703c7087410d832e813b10143e1808705760a8425b82170432086c0f184a1013a02bc0e0828b0a4e059c19987ba8a4f0e9410e821700160034079896510ee149c52b8c91004a321a52bc023004232f243bc965087a10dc220842f1a02323c66c8cb918c6008c3e3c1e9039a14aa34cd1a10a961a6204ec4050f86021c04e800a8d3321dc22a4527843a086c8c6800308e6439c639805c813b078c20287c3093e0a8425b800d010e202c343866303ea16ac36a8687010e323463a8c9f013a0964293409d843a08640e6809d0f8e1f143fa91210346033406b8908894310143e184a1093e02bc1458a570f7512860438687096a096425087ba8a4f323467644a18c962b1436a919288a3007c61241e38542) (q (ReplayFast.packedGroup 6 0x1e410e82191796022c027811f0656096410b821b120205a40058015005611a4405814b1a7a33e46568d6d1a36007c03485208297047c05580790016005410d821702d2159c077825902961c3c676414b815601e410d8217023e05a4045800b005611a440580150ace03bc10e82191796013c195814b0cd234a20a5c14b1a1e340464785470a46007c42a414b83ee052c2a3801b00d234c4290cd47000507de229885f10b643e42918d3115ce327a027c04f0a42249400680150ace30e40778651187d013e08f80ab04b2192c21e821d042e10dc329821b01de05a42b3804f0b5a25940fb8617020a003c34680af0bc22a8c3e1c81b06ad1a3619580ab04b2192c32983a5078a17843468d311ac631d4011918d096e12f40aa8d748d1b02ac12c868d0e1f1944672468d81560964195821d04321a342e08ae511060334011890d15ee3192346cd710ca3151c6534617865602ac12c8c31187e4a0444185ab0b821c3c05745ad800a085c10d811f02ce03bc055821d01e6096c4a3833305270a5433141f78436085c08f81690ace03bc10e8c9f1856041464c814b194d013e10d8217023e05a42b380ef01560964325821d0cba194c0d4800b0bbe01fc14780af078a0a4c0fb9271020a11a426f85ad009e315a2d6c43d086e11042178531060a31dc63885bd190507de055811f001601fc02f81a90436085c0b4856701de0cac12c8c31187e30d461e81f71855148608f915f01550f7629e81d28607199469942df843a086400680bc815716b408f832b120229f410e82190b5a0a0c05580c5096e197432585210cb2085c08f841b043605a42b3832b05be349466e80ef188234c216fc11f12022f620fbc5bf0046220a055c11f12020cac05581e39a763192055c21d042e110421780ab0656207c19581f7000a078a11ec217043228720fbc441085e0be410b85ad023e02ac04581af0d1a0a0c290843d043a10dc220842f01e601f448081f70f86452a0fbc21d042e03e42708441087a09ec0fb8d010cd2346a0fbc0af074a086415481f705be30d461881cd050e28dc11e882c85bf087410c821b04ae2bdc47f8035132507de05783a5043a085c10c8b0b154e28b449480910326291c67440ab8b5a022c0d7868d0a4202bc1d2884303ee30ac6478c9506560aa464880ab050d07de421868d0b5a0a0c2908139087a087410b820d043210dc220842f04360cac17b827b0ca230748a58c371a06095c07f892f11fa2394488892b12520f740c9861706060b7c0fb817b21dd1946220868d087a210c195827b085e0bdc49686510b5a022c0d782830a4202bc1d2821d04361f746808c3305ae03fc49588e90076120449f47dd843a085c10c82a9050e20b43e48933186a0b5c4988aaf146e02443ee49338552087410d80ff0ec6239c49484b700761204499484390861942496c6510d1a16b4141821d088210bc6a48c9d1a160cac17b8d2d05ae292c61e884380223692328c08b0d1a16b41418521015e0e9410e865d0ca6110421784df06560bdc32888430a6213844a0892d1a9234b461e89351a1524b625e892c928308746a28d291872341c49ac2d7149524b6220843d04f608744968d011866340c16b80ff128124b621e821d086e11042178935229630dc12b80ff125924d61548a469087110421e827b0ca6197404584df050630ac6478c91192a327464c82a904ae12f45844651888210bc19582f70ca619742d6808b09be1a34141811f0a4202bc1d2821d042e08644218c8f192a327464c82a91a5612f44228935164619445238005038235ba421c5ad088210bc19582f70ca6197404584df0506192c3edc4fb0a61013e64e8c99009e327a346c2170432047c29087db03821a323edc5ad0506047c29080af042e086c00287da8d1b16b434647db9a3208e22d6c11f0a4202bc10b8437085e086c0b383330b5a02148a883ca8b5b1484057842f086e085c10c811f03820f2c341821b12da059a290c21d042e1104217832b0a4216b4040881e8f171ea43fa90fc8b5b03bc08f82170436210c220842f06560bdc32c843d043a086421b865304361e2c3ed8105001e00342ae82d115da16b46a68c9f18ee343c16b82a9164a26fc0958a368b5b194c32c855d0b5616b40118b488b5b110421b82d1043a086464a8c57191e32640a582a912ea16b2576c441086e0b4432986590aba087410c8d311a4a31946948d010a8e0aa45fe89759482024449c47db86561f6c4ba8023003e30aa4bac32b12ea1f6a525c0ff055224c24bac11f12022d243348d948fb707d42d58d3119224a04441478b8a42047c33f892724f514c610e821704321f6c4ba85311646023c5254531819e034c5764521823e0cac0fa85ab0c96085c10c8653088210bc10d828301de177c2ee878b135a466c4a3807d00ee0de40b482f70ace29f4612853d0a4219a46ca8d57195a3204596853110dd2cb60fa85ab16591486220842f05ee34c46488d2518ca1484440886d165930962d58bd91a6234946328c2f096e12f42338d2897b3199c3348da2965b436c24e84e10fb529f66c086691a59258e06284b70ff5029e10e82190ed2029c05e4933843a08644998a7d12c6023c5964baf8c96194c04181a90bc52dfe14180c496cb085c10c808303812d86265846288bb117429c49b7887a0864220821b0476) (ReplayFast.packedGroup 6 0x3fc3d78a57019a02ac58741e38a4205fc36b86590cba194c0f1808b0aca16b42ea825b09bd175610c821b17021e7454345ad805605fc66281e3097a0caa290c02b02fe152c66241e3805605fc6628c5900ea07ec65c834704b6078a1c7c09d0ed107ee00980a683c700ac36b817f0cb2194c2b28cc50a960c0c03a821d0432086c4ea81e300620a0c05380c50026003425b8cb9185a00d48f041e38056331c0bf8cc50dae152c32c86530aca087410c81e319822c7414180730b56258a0f1c02b1a1232e403a821d042e0c4c1608cbd0ed200344db8c2c82ff00ac10e821903f6321c0bf8c59002a01d426d80bc82ff00ac0fd8c8703c633240bf806700c6331c2ea8cb48327085c10c819282ff022c2d6802b011614840bf853d043a086410d8cb521da07343ef8903132a1ea4014838e8bab04942eb823c8a4300ac0fd8c8703c6332421b842f068e32e40ce81270b5a005c11c818907960a0c2ea84cb153d0cae12d8cc683f700ac0f18cc9018e0f5c1958521068e32e40ce8627238e005c11c81fb074a0d6412982a118b216b465a81cd00561eac001852b103a439404b80ff019e2c3c1238cbc8a43031c19583d702fe14f4015852118b216b42f6c95f196916b60158c5903c633240ce83a504b233042cb8cb9002e08e414185d7010a0ec22cbc89d055247ca290c02b03f632e410c821d018e0cac1eb90c10542136c06241fb802a086410e870704722f2c141417f8056078c66481fb02fd128e10e8219043623ac095890287af00ac10e821b00360e3e0828c2c865700ac643821d043201840a5870718b107ee36b8219033a189c0e991c5044607ec19586dd025e1b7c550432b8432086c4ac86d913ad07ee21b86530e9a1dd20c9c07d037d05fe015832b0436275410b8ac903260c0c0f18cc90dae1b540ce862703a647145ac82230b5607d45c58b870c42101c1c7859703f620243f6817f005200d400187af21ce21cc0268cb917c6198c25b84a30936331a195c02b03c6332436b82190ca6086c1a38cb9033a189c0e991c504460cac1eb812913fe100636d8a0087af2a4436d8a9286571d3420041938056078c6648193198e086c10e8105185a47142d58aab1995064e015821d04321c1c0c98c588613175c0fbc0850381064e015830301fe064a0f1c02b0dae1964329851f0a92157c0f1830303ee064a183c47317bd07de06385490056087410c801b01fe3164383801503ee052c65a800322ea439c150828323422f2c65c4303843a086410d8951121604a447a41e38ca61b5c32c851f0abe00ac2a48c8703c60c0c65a825917c2096c5154303805630b412d81f7831a147c015864b043a194c10d8cc70bbe16fc213897f005227ea0f1c6530dae196428f855f2239065609191a48327447461641918e0e0a0a0becb0f14ad05ee3658720829700ac643806d198d03be015801f004a30b2055c3471591013e94088df0f5633746188cd9102e442201dc02b19ca326446f8cc480730aec11a4031843a085c189825b006100de342802b0cb2192c86f915510d61612018c02b107209641e28876805b1b4c1e283408057192c32980ab04b200b40188037004600ac01d83c5007202bc615880b09ee03bc2ef402b806200dc011802d005611cc055800500fe49c4615403b81560964325865301de178405782170436047c0b38333015644fc08f89010076052c0278d790cca36020a5c11f12022ae2027ca29005500ee08f89010156096437f4037823e085c10d88ab006200b401b8957007302ac1e2811f154600ac239843d086e49c400787c2806f00c4016802b08e600dc492927112ad00de2b3802d005611cc0558259006e33e46278dad24e2003464080630f5e221c68280ef1b2900de33480318656047c48083031a7900b6015821d0436009c01b8031006600b40bd88e4806f0cac05582590076337401b80ef007100de0158441065610f4013814b04f605f40558259007633746808191006e04a402790c4832300ac0be832b0156096466e864b042e194c10d89a5032606444de89b9078a03bc2f0414b865602ac12c803b004e00ac10e82191796319457b817b02f900ee01d80ab04b200ac23981f10d5500ee013802b08e6047c10b821b01de07c40b48567007205ec0be803b006e052c4d2417d843a086410d88fd006e26420bdc2170436047c0b380ef005611cc19580ab04b2192c21e821d0cba194c220827b08da2b142f080af064e0ccc874913f0cc6001414a8306807703bc01c82170436047c0b381690ace00ac23981f101560964325821d0ca600ec0a58ac50bc202bc19381291229052e0c781930cd2220c6ca403b843a085c10d803d11c61f040c787a2807300ac05582590c96087410b82190ca6086c01c803b11c2238c0c9819111ee2b0c476404f83ea087410c88fd032a24ba015c04f023e0cac0558259042e086c01580ef02d2159c0a5817b12ca327c6458c912456007c44388831a0a16ac65883c5015d05ee08f80ab00fe16b4005414b823e240419580ab04b21ab401580ab04b2031c4b2811f12020cac0f1804f0036085c10d811f02ce05a448080ef01560964325821d0432194c07f81cd11f62384483800302f605f423487ad21ca24240208097013213f418484b7162a177c057890d0f0e0c9c2f6890f161a0f5c211402b8156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29820a3c7af08b5050601a8217043605040a389ae83ef04ec3d5419189c2448a077c64b0ca6147c2de85dd0609035e5d29120813b352464a84bd0133008487140358056026401a8cc502b2049c664403581de026400380d7096e00ac01a8ccf0c9610dc329842f239a048c04e83cb0a0d02764be80ef0056035c25b8035199e0a0c3b7409983ee0964015809d05c6321c06b84b70322119c00a8c59002230b407f809905420f5c1158cb5039a45f20c8c09903ee00ac04e82e3190e00d46678191198e08ac32586530a7a1554664828f065e32d42ef85bf015e0a2c18284e117922b1466a409983ee00ac01a8ccf01ae12dc34086a311a200ac04e8035199e064466380d7043a086425b80c518b21dbc0fb868119aa02641718c8707ae08ac2338005053a0e943c58259196907de0158035199e02740c880d7096e087410c8cc10506031462c81f7055232e41a889dc83ef00ac01a8ccf01ae12dc04e81910506331c10e8219018a31643b78cd50c96194c0fb800508ce155466485dd0b7a1d820fbc191005600d466780d7096e02741418cc7043a08640628c590ede14a466a82e3190e33041158217088210bc0fb81c1105a434c17bc2fd165902760158191198e035c25b821d0432331425e8c59018a0b3404e42e3832203bc0158035199e035c25b821d042e0a0c3b78529145601f42aa913108be11a407a42318bc202bc0aa83ca8457035c25b802b0cb2192c10b865d03ea08ac3a5841b196a01a4038832b190d08ae0fa80d7096e00ac62c894f00ce055466341f78056085c10c82870f2a0e940df8cb481af00ac06b8cc7032319fc0c841e3824607020c8c02b0321032609280c8837b0aa41424191806a0584667417f8d9244fa0bec00d071e0b7a06bc02b01ae00d43aa8cce81af124407782830056330401a8ccf042e086429480d7163a316409181c1000a05fc07780d7015e00ac1d28cd5198201cc01a8ccf0b12291c14385bd09c220b4664885d238a11b429e855508e6113c66240d781de1244294802b198201cc325821d042e0864329821b0b56177486d812510d221cc87287b102fa06fc0c9800523f6321c62c80d705521d8c6168845020a331206bc0d70f5d05f601585291982087410b83a5037a0a24169817d01e6321a0bfc2a9141a32e20bec02b05ba332a077c02b006a333c053c6c90f75026601585ab0b8616f465a8cc9024a2d9201ac02b087a087410c84370dae00d404c8c59014e2f2c1ab40a7843a0864015809918b21b5c01a80ef014e01ec14180c5096e01d4643805f087a10dc1ab821f01ae235c26d8cc481df10f421b91d4814f00ac10e8219014e1da40c88cc4813300ac04c8c8704b600ac36b803501160d0c32c821d043219743298cc701de33142b284df0a9612f440a8973150e32d4047825905062cc2077c02b198e05f465a803501de16ac2e180af19aa0cb48a840ef82fa1b5c21e8035086e0d5c0158cc70686052c11580ee8297005c11a8039050503be015801700ce46ec7288c2d197a48ac0778873029625bc24d417d8dae10f401a843706ae005c0158099032a321a06bc02b003605f2055c47311b902660558061006a1b5c015843d086e0d5c06b853d0a92152c6648cc503c60f5c5f18cb5096e0734920809881af1b5c01a817f0156031c1a18659043a085c3298441085e035c12c81e30abe247406c82fd1289035e0158061043a085c10c8cb50296073406b88fa83c7049c0bf802b0192331c2758cca82ff00d41a180ab02fe14f40fb86d70ca619642b283d70462005c030814b03c63942118c02b00c232f466582e30f9e03720fbc0350dae1f420bfc0350dae10f421b8357006a05fc11882a101560184015821d0432078c65a81cd1216025c2a587c5198a0f5c89041e382460964493828282ff02ac10e8219043605fc01580ab00c2022c10e82170432197432982f703c6073449c8cb5012a048c12c897319820c0c26f849f03ed0c0e01583d709961ebc663887301710bde055821d0432242c0f1c02b0a92152c6648cc503a611a45ef417f921223cc0958976815700ac07f8c2d0dae196410e8653043602ac0828564829700ac2f640c9842e086418440ab805603fc616821d0436041401580ff185a1b5c21e8035086e0d5c5718a5700c20864662854b01561ebc42f84550122024c52040ab8056152c36b843d006a10dc1ab8ae314ae087410d822b00ba11cc4c040358dae00ac32c82170432194c220842f02fe14840f18c87006a02ac62c80c9043e052c11c82bb0aca0c0c04880ff143e2c3c06782f7149d0c0e32c86530aca0c0a0a5c02b0cb2194c0078565185a03fc18140c9805632e401580ab18b200d4290817f0dae196410c86530aca0d1c52c8302815705fc01a80ab096e00ac0f18c870a42331436b8659043a085c10c865300f603142b281fb05be0a841818cb9185a0d1c8d08ac9102e032468640ab896e00ac662821d0432331c25e8c59018a1d2c684809d85820cda01ac02b03c6321c290817f198a1b5c32c82170cba194c01a814b0aca0c0c2ea845509be217c6848cb9068e2b2406687ae806b1484015817f198a1b5c32c86530436159418185d508aa027442f88190156316403d876903f6003465c8c2d068e013401a89d4815700ac29086d70cb2194c0bf85650606078c643821700c2) (ReplayFast.packedGroup 6 0x3e417b8035043a085c04c8313020233a467e8cdd097a009487185bd19da471429e89ba820307e404e852905ee03e404c821d042e0c4c32586530bc600d410d8101027e05040a182f91b3616fc09d42f98b86438a0a1c64b0ca6178c01a821b004a34c46698649028627ca0a0c21d042e0c4c01a802b087a10bc09386d50a76471429e91d1004a05046a0857b0b860e045cd413f85ee03e40fc809d0a52026410e821706260d8209dc88315de04fc4f94101897a0d8204cc035013212f46748c9d00421f1a04cc64b0ca6178c01a843d086e11042178101027633a467e8c8b247216f404c413b8436066464e8cb10276170c4f94199806a06646ba84311b35066601a88df226e16fc6c2413b806a327464f86490286162a080c64b0ca6178c01a821d042e086c8e2853d0276307c6c28ce9193a07a446f8923004214ac4d7891b0b7616cc42f8101089e16540cc413b8c96194c2f191c50a7a00d410b821b05f212ac64585c315de27cc09d90e28863170c46f42f9806a10c4658409d83f2022c0db864b0cba11042178259050602743c482f9192a0bf43ed42f984b2353c10e8217088210bc03e80f305f219943cd44ab806a10c601091d0813b09646a481af1ab628ac6a685bd013907e60db82f7042e08640fc836384b2048c0648085038216ac6ad8d4d006a10bc6a789191aae36ac1bb825b24c609420fcc25b03f108c632584370ca610bc11841f9836e192c329842f03f233840aa85e10f1233c41b182df8a5a360a0fcc1b705ee00d421b842f03f20f2c64a8f7d015d07e6045896505ee192c32981550b56178401a88df0c9610bc3c48ca303f23244012878a83f314b43328cac81f306dc17b8d4504b20b7c63680f902aa16ac12c81f881f3339403180351ae2192c10e82170ca6357c2f185c3015e00ec1898d29004a1ebc89088730fe6127424d81a509c2025407c828b0ec10b7e0db8d4504b233946b882f70c96087410b82190ca6031403c82df1abe178c2e180af00760a2c07942df82aa16ac0fcc25b007507de0f48c98836f0bdc01a864b043a0864329827d036e07dc63680c5163a47ec15081f505be0a1c9248c3883ef06dc13e82f7043a085c0fc85291abe048c0fb84ff19310f7610e82170f5e0b8443982d3093a138407c41f7836e0bdc0fb4337843a085c10c8ab31422024448941f783ee12aa168c0350042019406c82e083f300d40db82f704b63264010806505c207de16e8d64836f09f417b821d042e0cdc03281b70a520b440fb8c9d145601f40ca80f501e60b4c144882d104a217487383dd03f230f21eec21d0436003c6858b4304a60174239845308d20f720fcc065182200d20fbc27d0a520a0c03284bd03ee07e405c853110e610c43d8919683f312f4091818d00ca087410b84e103f208f407c85ab05a6446c19741f98552019401a81f9191e0a244168c1118560b845718025192107de01a821704360a1c4e18ab303ee20b20fccc19006a087410b820d04360a941558593011e23c40fc891a8b2700d410b820d0432086c50d899b03f3100c30f81f902e643ba298c21d043225c4597808f150910c613e8529043a085c218896085a306dc13e8283066e019417b8035004212ac16982d70a62138416884bd21690b46696824d04a60b4490a8d0a85a3019415491f3168506de19b806505ee00d40db82d104b6328c3328cad0b131b3c05844ab80ca00d4168c02105c106de169825b066e192c217878909560b7416c8cb1192209441bb8cad0ef24854045827d043a086421b844105a2323c0db82a9166512ae169827d0882328c16b8d33049a094c2558ddf188912ae01a802101fe12ac290c171007912ae01a802100ca250a19bc2f7066e12ac62b850784fa087410b825b0a5231c409184ff80fa08f407a80f30b561384169911e895709f401a864b043a086432980c5163a47ec150828303ea05f412d8c2b249249fa19bc035004201ac17b821d04320cdc062838f8542491a19bc06b006a0084195c7ab105a0a2416e8c788613087410b821b01b2034c47142f7806a1964325821d0ca6086c1d280af0b5607d411581270daa06740cf8359061200148fd8baf065603240c9809d05ee0cdc1c78c6118ae0d443768c7d0ace152c4828ceb10be164c613438f874a02bc115819d033e192c329830923f6049c0028baf065603240c985ab03ea027417b833705060e3c25e832f10e612ac64783510b621fea255c90500690e3e1d2822b033a0d0c0cf86d5024e02bc0fa80350cb2087410c8d85193a342c01083510dda35f452a88d70a9624140db88af0e7e1b9219bc28306b21b5409381f5006a19642208c6d1a0e32646af83510dda159c4828ceb10e630e45968ae312b90bde1d280af0b5607d4115812706120014325865323f62ebc19580c903260274141819d088210bc19b8c6d1932357c15482f7068613fc43443378192192c32991fb068607d42d5833718e20e3c62b43d78e4e19e21c7c035120a21cc24e84eb18f10cde06486d5024e07d42d58035055208a440b90d3065e456464e432f897a436a04ec0351a8a0274634432b874a02bc184864b0ca6178c25583a5106608aa184c64b0ca60e940578217043208ac09381bf0bc60c0e36a80b085c700840f4923e851f338416c8cf0845702bc32582170432194c2f085dd0246)) (q (ReplayFast.packedGroup 6 0x3be367803b0c96087421b865d085e086c0dd822b074a0f2c895913f052a0a5c55b819b09f603bc0cc8c9f193a04140fb8d5881df33f46768ce901de322a0ddc437085e06ec057830d079506ee09386cf0c9610dc329842f0bc606ec1bb913f0f4906ee32586530bc61b3c89f842f0c96194c2f18437079600ec015842f24e615ec254912e836f31fc01a41b58b7a126a0cdc19b033201c464e419b99d201b4645417da1be00ea07cc00708b902de01d804f8af6437a01dc17d0cc61b3c07c804f016e085c10c80850246070424f880b0c9600ac32c80c90b0a07d401d84b719de11ac09f844282fb19fc05b40f9816e19fc33186d501f200ac32c864b02fa107207cc0b7009e096c07c803b096e11cc245813f2319063e0b891890fbe04c20bec589016d03e605b80f904b6259207cc0f900be02dc027803b096e00d40be81fb186233640b8825b1042495467a817f19c103e602f80b7009e00ec25b803500de01a407c817d03f649dc0c78c9518561a1c0b8882119522034374418f84b602da07cc06f00c631a463c80b716f2199464040b7816e06d40fa80f9036e00ec329865d009e137c02f81fb0cb2063c36b8565096e00d410b821b0a9605c441089fb1366066c66c41b7986201c461e41b58076063c05b86530cba013c26f84b7006a06d42a588d708aa007409f8859186e30f43cc8d76836b063c01d80b7009e12dc0fb88d6831f063c329865d009e137c03b80f9037606dc10b8219037e0e9410e803b03ea02dc25b80350c960bdc61e8d49003a4634170847305a606d217bc18f01f207d42d5804f096e126c0c786530cba013c26f807701f206ec0db8217043206fc1d281f5016e0bda0dac0f303690bde43987b110da00d410e82172422448461b8f49027d06de12c818f831e06dc3dd42df8b7a21020fbc035043a085c012801d027e0c4c61a41b7809e02dc25b80350d921b546be8cf51896364400e858a831f1974329804f09be149c33e835f1186013c05b803b096e00d46be920f189504fe09f8034816f1974329804f09be00ec0be8079080900ee0c780b7036e339410b8219007616ac0f1c05f03c506de0db804f00c6134c63641b7807616ac6af80f900e233920c7c04f006a087410b865d0ca6009400e80211a5230e464c8ae304b60c4c1e484df001a01d43b440b7807616ac10b8219016e063c07cc04f0cb2192c10e82170432197432984df05f2106c0039174816f02dc270804f0cba194c07c84df1abe35dc3498c9881f3339405b84e1007616ac0578437085e2eec1e58683096a01ec04081f718d902de329865d009e02dc26f81b704b603e20dbc03b0b56068610b8219031f02140f140f9993202dc07c8c6c816f02dc0d08d5e816f013c25b8cda8077013c25b8035007631b405b8c9900ea06dc6af82f91aee1da4270800d187200740c781f505bd063e01a803b18da02dc64c8075009e06dc17c8769001a30e400e8171000e35dc2708d5f096e196432582170432197410d841b136a267c672818f0bce21cc24b4231874a0d0c0ce40b7816e06de01d8c6d0343134c02740b7806a008402784b71abe01b4871403b8076358c329865d009e022c26f80c919ca096c0d08c988077194c32e804f0076022c26f851f006a06dc0428081094a339464c81e9016d06de329865d009e00ec04584df04b600ec64c8061036e03e607c8ce4836f00ec329865d009e022c26f81b703f3085c10c81e283ef03e464c41e18552078201dc04f0cb2192c10b865d18da00ec11881f905f207dc00382f7083633920fbc035043a08648ba876919ca01d40fb42f9887e0a0a17bcc6d006a08c40fc81e9193201d401d8d5f00e2013c25b821d042e003407a8c3909c2007416fd0e1092d08c6329803b18da147c32582170432177c2ee8077135906ee10e8219000e06ec8ba8bb7050507e628f80b6807700ec63640b78432085c511821b136a1964329855d1ab900ee12d81f90cb2192c10b865d016e02bc1d2803a83f3013c24f81f91aee32620fcc04f036f127c0fa80350042220c2b38470834301a407c4143820204ec0488141812a239a09dc21d0432086c08089930126238207cc1cd006a00843d487f501f1013e450804e813b027419b41018432086c4cd821d0436270c04788f081f307a40d0926d05c5027610e82170432027450d808f1235027610e82170432025404988fa8133003c8dd404f843a086417b81b70132013c07c809d020204ea09fc01d004230aa09dc035043a085c6418c710b86237c62b831300fe319401285e710e62e7459c40f9827e06dc07c8099009e063401a813b02aa16ac17b88df04b6315a09fc1b701f20264027818d006a04ec0aa85ab010e08c436a812705ee087410c80c5179605f446f9277027e007412d8c2a827f0a840fa90c100060d0c873833f044a0a2c12983df185644241268c90827708c401a864b043a086421b8653085e31a41e580c5163a47ec0fd817d033a0a840fa8d03186e0d0c00e90c0809f06dc17b8217043204ec1b18099027603e40db82f7006a192c10e8219085e08c462e8ce10a3e031403c8bcb02fa055415085ab03ea096c3df878919e20b7c027413b813206dc10e8219013a096462e81018582031204ec21d04322dfc634409983f2027404c806700c633a204cc64b0ca607e404e85e30a52) (q (ReplayFast.packedGroup 6 0x2c7a09ec02b07f904ee01583fa825300ac5ee410780560f4a080c02b07f10116015804481b300ac2e740d1805626c2067c02b0f690326015898a816f00ac43240b38056197a057c02b088d027626580ae812b16f45a840938e8618f40ab8395246502461bc9184811f01f41009258807b00340e2403b822e233c8ef403783fa2aec01ac16900630e540c5402b816e00ec10c821d00561c1c03b801501760964141402b816e033c03e803101060214141802b012a00ec01a821d043600dc6a48c9d020a30f44e680ff11ce1e8c15487c11a1600f4129814a806f00dc05b80cf010601f464a8031012a1ebc4398091096e12642758d4e806f02dc067807d006202543d788730f5620b401d8091010a020c141802b096e087410b82190436436c05c85ab03860e94143828905560aa41528037191e27740a5834304a6023c0828c2a811f02dc067807d006202543d187c10f521f7c015803502e206dc047803c806f184c01d8035043a085c10682190436139416d80d901a60c2447d817302e205d42f88851020a3052015c037016e00ac03e80310126315a015c03718d200d404a80b70076087410b8219043600ac2d581050386309c1d2801d05c2024c1698d3e812300dc0484093812a085c10c80b7005616ac0e183a5065631a2048c0b3005616ac10b8219016e070c1d2821b0076087408280930062025401a809118d2309c0b891890f460b843f387c105a60b5c6328251049a0d641298b6902990246059802b0b5603441418217043202dc0e183a5043600ec10e81050126192c32e809d019230dc16884fb0121032601585ab01a20a0c059803501fe05c410e821b0202050409d40b3805616ac068821b00760874082809318ae30ac06480b3193d03460d080b68193085c10c80b70b56070c64e85bd078e32c2059c0b7006a087410d80c9050605c40a140318076087410d8030812702dc03e82170432034405981c08123086429884a10126024451f40cf819e03462d5802a819f07e405b40b3800e478c01d409583ea02dc10b821903c500ae015856702f900ae01b80b70056032401d8219043a1c1c01a821b020a096c09f82610166033c0b88094816702dc064803b04320874383843d086e1104217888318ed025605b80c904b6086c01d821d020a04fc10c870704c204f407f803b04320874383825b04c2086c082813f016e23dc2ed8883016e032411583a50432086c10e88e100761c1c12d8261020a04fc6a6838f11ce025426588f0806f096405b4031820a04fa015c031005600dc01d4031805602dc10e8217043202cc018807d035e20bc06887af10e603d42708883093a35d2068c0b700fa00ec01a821d042e086c00e80f509c2041461f8b551879033e4418c3e816700d431c802b016e00ec10e821b0bb2466c1ac8ceb020a30fc09f8882805700ac01d864b0cba2d1a057c48108bd00ae05b80af024a00ec01a821d042e086c03e823d032607d41d2802b020a273407a80f309c20b4c24e911f10da066c0fb9120805702bc01d90df016e01f410e821701ea049411e8193020e0e94063803b005615ec1c3852f08d2033c141911501a202cc2838c6881a300ec5ef851f016e0634224843d043a085c10c8437043623d447c88ef11c623842fb858d025e128c1248357100e1b5c444854c816702dc0c68217041a086c06881d5011e269c4e489c513821e3c31082490b1a142c05940d1816e063410b820d0432086c4d1898f133a266409d878f0c4209242c6850b23e2213433185f50d1e2682067c0b700fa087410b8125047a14bc0798293032502be05b818d0076192c21e821d042e086421b8653088210bc10d85dd015e0e9409480cf136a267c47b80d1018e01f4515823d01ea03cc003846905161e244f59175138e28242858465011e101c310838d0a7a31c46418c770bfa276a068c0cf043600ec10e864b020a194c2ee80b7027e034409e82590c71034610e821b11ee085c4da864b0cba034427d89f6827b220c64f40cf8c96194c2ee8199043600ec10e8659020a197410b80b70246106c12c81af019e08f409f8035139a1ebc443813d03220c1452d8c9e832302dc12c8b4e827b086c01d821d0c96196408286530bba02dc091823d027e197410b841b04b206bc0c840cf842e086405b8123047a096401a802b043a1104511890d027a29a41bb895d14a2033c4b341298c96194c2ee821b140a00d410b8afd027a2e9c10c8a95025202ba0ccc0af006a00ac32c864b042e086410d8585140a2bf454a813d174e04a61938129171900c601d801500ea00c41418768816f192c0158659016e06642c2817c833300ec21b842f0e0a20cc07783cb0a5202bc254875881df1a0441940b7816e03bc36781fb033203bc32586530bbe02bc1e28ce106be0e9401a803b043a086c0828c31003a0b84169828f1b1d066601a80ef007600ac325821d0ca6086c0cc82950bbe35d40578071074a0f146a6910306ee041412881bb187d0a5664480ee83331b3c077819903f71a0c331419981de192c32985df015e0f141af80af078a0e9401d8035043a086c0cc8d491af229dc6968377020a094461e81bb85a6247a0ccc0af078a0e9401d80350c96087432e821b0b7e066427084fb020a066c88f83dd05a6009400e8d871869066e01a8c37003a448a0ccc7590075) (ReplayFast.packedGroup 6 0x1a8668a87948d2741dc33290728d1f047c7a3468d8cca412a342c11f1eb11a0e3328ef68cbf01c4675465d902e43ec8a146598cce411a329c4b71acd192e0048471144e173a31fc5c5016518ee29383408c73493c0b7462d86aa09cc13880ae836718140d944d585da0db426a4093867e024c9214145828a444220ec01108390b6e03282da8613048418442e380d20b8a312c06b132d00fe00e803e8a73049429c42c380de0b0a310c06d0f990996037826484d301bc1344037823a00da047c647011d165e03285968943047c250448d802212322edc5490bb5187e0388ad6837b019c0de40d9824203622d9c40b02e511762d9845c815b145c05646178246467a147c123051d133600a84cc8c2718948de42b7876e0ada259c6cd09651176300845c87d3180c1f44091823e02421f7c72f0d861bdc1f78b028bff1c84316871e86ab0d543b982ac8bfb01cc89145f785d2125a0bec0af02fa09c43cb403f82e200fa2fac00f035100e600b803924d11446003825a8413001c00480fb01ea144410492568a230024288925882a305c43e087e5151a349c0a8457185f60c6450582fe88ef112c2f9886308ed146620b841102cd045608a8056881b144c27d41578c763b7208bc57101650456059859f022e045419081568413146423141b98c5210340dc82088be318b454744df8c9a195426f45ed8af611aa246c48d17be168c02b45318c7e0ddc298440581060f0c1578405053912861bc86cf01221284331437d8b7e2aaa1b6c37d06da02ba2f5c34b069e02ba2f1c06913e10c162bd84f5060a11ba2f0c85d21f61f522efc5c11daa3332161c79507660b0a295c52b10f6176e49091a08947021c1fbc52f07620fdc251809c80f701ec0098757001504f65db813d0111176625e8c488b33048c36783c3084114ee03a810f114500e634080390cde1a8229cc5d7010a130c257866109ea13c429c853b071e166430580b28bab120433984870e620f2212dc48104b5173e07a87fd01ed16ee2dd8f590a8e3daa2ddc5490a963d522d9c6450c9a225a2d8c00500ad0b2670e854b1c690b1e16482c720b102b602380ac8b5b048c01545a9802e07122d2c1210daa0dd42c9c5310679131626280b28ab3008c6e243238e5e365c33c832304f5153631385318a4e067a297c4f1222107de27a84f103ed103e390871f081e306a293c3e30e36482c2934031824e15f401881d28a5b15d42a880b28a5715241a388848a53018c3c545279a2202ba288c5110a3603d228ec3591769096e237825b08d9142e237922d08d9141e31980f10e1903e62aa86c708be03e423243e78fce053a01fc943007d0e361c688c107ce07921afc11f06bd058e0b1846e87e313841f844ff8f5e172a21ec5150879136e3328df489ab29c490580ae898f0bd41bd44bf8692011202cc26d00b112d60368b5681b7018400d80ff01b61e8a221c6d3088512ce00384ab8af612a629d84a58a6e11c45758625094717fc0fb44a18cc211c43928631081e1d3a24fc6cd1025125e340898288bb189428780b2827f169439c40e18022164488e87bd19de1664303862b028a02ca049c409047208dc1c9813e80b309342478011223a1ef404980590a32002c07080a107c1113e6778d2f0b21111e0358a3488870f14210c33f08420d02183c01713ba08d41a1825310c22a3429e8306888318bc3198892887f07240e083e7173d10f607486f2886f261493a862509a600545b0814508ce16848c180b2885f13ac25e90d888430e440d68445184201121b8c11f06e20ef419c441d80b648cc5ef43c1a4c205ba1c7c1c1071e071a1ddc083053a0a6c1e083bb05d202ba20dc57b0afa3d92209c0630f51085e1d682172389101e1a083390cc202dc14e440582460cfc4f7804487fb1b4c041919b041a15821fdc04924bd0fe6214843505f90fc6241846c87c30c6408b43df8c4a13ea13fc4eb00da09fa1eec55108be11a48d1853487a712bc0028466879343cc4e583a1219a437a015c02b24490e8e1f08836872b1cd4059438f881a082a1c6c80f02b90e1e28b80b286ff003403a85b907e202f21b1c5a907461ce21b0cedb2282403a1afc375066f1b240a186628193294c1d880c916c10cae28a9202862710d421482ff05310c26567857d09ea14d42f581f6860b169428880b285f3121405942f789b6119a175c6671ee50b6e1548da085a3104c10442c98a96152482242c78a8e4122161c82d0fee0692155c48b03e10a5e3338e8a852b1894238403182d205bc2d1803081b31e9c1c5857d01b21854312825915d61724059429380e60194738417b86fe160c0bd428f87860d02141c3bb111d05ee238846f04a2093c338817b14d61c8a134c77907660b640d54265876606aa130c26504d202ba12dc62b08c6143c10e42598a6e1fbc29d4249801a026413a81d123ae08f62458058805700ac4f4422b80562a7210ec02b16ed086e01591fc843300ac8b9421780561cb2106c02b0eb907ee015916c83f300ac28e41f7805630ea0fac02b2451078e0158d7a83ab00ac26a41c580562aa20ddc02b096506de0158c54835f00ac45a41a1805612fa0cdc02b1461066601584c6832700ac1634191805615620bec02b058505d6015842082e700ac16441578056335a0a5c02b05d5050e0158cc2828300ac5a0413f8056)))) (q (q (ReplayFast.packedGroup 6 0x10543dd8f8a882b01cc7cc85bd01223c5c20a85671296220c609801d09163772250c57f1f222a942ea84a08c5b15ec20a420d80da019c75b91151cb100b6106802c8bff007c5a9457f8cce17fc2bf8aa500b21b3c8a88f851f8603842d185bd1bce3efc12b86ac8bff15fc5528667009e3eea0b4c48f02d1168e070848101d9103e367840f068104461db81108aff168c2bf40918e5e1b0c04845a38baa168c55286cf0f7617fc02c461380e620a48ce45ff8bfe16f469045ff86f2199c7908f9f004a01cc3e444a1824e17fa1bcc583094102460488379081d168e2d18aa48bff1b342bd825913c9168e2d181270cce297a2d1c82f0b45175649d8aa48b47199c7dd457f8cce3eaa2aac00504b503e6240855501f21d64309845e8ae712dc8f144d1897a019c8db420d878a083419f44a5908a11ba246c57d0716048425243ef897a47420b5c16717ae05aa02cc82500b2293441942ad84be05cc8d840599f020ab441283ef1f6e20cc02c8de31082437c0bd85671e3a0d1c8a18549242e21f21f7c2ad106620941cac72f0d86437c1ca914f13b215fc133836d03220fba1d3c48106be058428585570baa1a2c22f43958eb2437c3158481139619e4289839503220e6626b845e855b3e9c156882486db0db405784d104a10ab6419884104df056410ec6cf06ee18ea0c0c5eb23b105160088483028905a6008805b0302118a0a2c46f028a15fc10e40ed8d861cbc191867908560e4c1cc85ff0e3e0e9c15640a18022120c88e87bd08c615cc24685a308d60284137816901da05b213bc73d0e5e122c6d4867904ee17aa124c00f04ea33bc124921d047a038c192435586aa18b405786c11b25215643087df21fe216c43e87d4909f236c6d445b384c6097c1a891b1033a16cc90a484d8a961b8a422c80708d9210e09386d50afa12941c548419f66234c42045938daa164a420c6d50956209241ec57b060120de00b825a904b20947dc483393be3e3a417c6cd095520963328fb48a4f149c19e482180e617f46338882903f45ec05748158afa048429a481380ca0aa4923480b99e60722404c07316c5201e2b7819a8f6b1ed480c47858c621e123e4ca490f510b4616881688e3b0aec5b94551813e12dc29e849b893614e68a3919c8987437c3ac856709c22d8a0ccc073051106169028184819f155489880cf08bd05be0cc816e88ff02142eb84c3095e2efc29c43018daa049c25441998a9e11fc22f416f82de14bc0cc85cd09ea0c020b7c3d30cc246a42a7855108de11f476080b2806b00d40b746018c02181c29a45cf8daa049c21044c5839a0b0a182c6cd060a1c72256c2d9224d0f4e1e985750ade131427884690a5a117a1e9d1110aea15bc262852d0b9a0f4a0ccc52f0b9a12b208dc0810b9a02cc257819913ea049408d455f80262e6229cc4f70a71118614f80ae82273d8c0b88e26820b15bc2be8575090611840598113246a0412230c0150aa21182287c64f0caa157c23e845f0a1e444208bc57f022d03e624080f8899320b43e490be8237173c08d9257085a48f2262c4c9098912c633f8085037612c237bc3b30e3245246b546bf8d7e4352249c0b30aa61dc437b41f38236480c0f9843b22750f7633f809d099614bc0fd83b1095a00142348b6086030f74059415d82ba01f418080f50632124a31fc3b30c7d1ff63b6910b228518fe2e08b0687c70d041f1833c8b9b173431f47ef80360b6a3f6c06b00de3ad21c3c46d08e216041c347dd882210248c3475d80ca430c3ae43838d020e0a3edc11f06ea050a3e8c1cb01890dfe087837e8f9f0d0c1138253049e09341b782ed0bd51f361118397027e11ba18fc6c906a20c7c912833f16061cdc8f547c788aa2c9c42c8343216e32ec0ce47c384522c9c40b853d21a648dc8e246dd8caa191c36e44658e720d8c2ce816a88c7119491884628f7f0ef405747b5a04616f480d47a580d2390a3cec07100da38fa3cdc7910f3319a43338e9e8f231e4473c4111815e052c03f811111451cfe3b0873e8f23199473a476b85d20edc05745018a8a14045f3472b80be4312394c0210dc10a562c0829487230cfc1a08c9b072210a41ab46e18a8a15ac8994217810e085a20fca5517f611c21edd1c5024a06745c981c6870b149443e838518250e263c884b90e52213c8b88ba107b61cac20f83890ed61b921edc6e30dc20f6c3b547918f221e4c370422184422a32225c01d096e430451c818f0542112c0e5803f0f2f03f4062478f897a01cc3c591b704a620b412682d303791e2e03984bd23922d0a3c3c00d17311da62b588ba8c7718ec19e439b8736062a3b1c0470a36046a3b0c3930732189a391c7e3039a28ec44a40bd885a1c8a05dc0bb017a0a8444d475d85b62fc45a1474fa49a01f403b8e428e9b13ac16e911e8e970d94057473f84ee02ba39ac47f0ade11ba1f3c1e900d205c41f391888e5b0e7c0c1472799d638ea391c32111450a36034802105191c8675b80711db11c1e38384d9804a1362383c7071d52007c6df470780460084383470f8cba0132102cab1040a18cc238439f873e31ba383c01b1ba51366010801d1b85118626c84608dff13ac57946f388da18ac0a284fa8dd3159c8a146df9a2a1c6236ec1d50d491b6e83f866521091b6633390728d97199c7ab46ad907a2362355c6672031) (q (ReplayFast.packedGroup 6 0x70c1dc881f049a086433a4463824e164c1b7836506022cfc2ba856f105e169436a849108d213ec2898463240219ee33b881f069e2d12231c4e10a2619ec129881f07722d141a183ed044e070c40b85ab08c523be02783c891db40ec45a8edc91d700844e848e98cca3cca473cdd900363aca472c6651ef1238e39c920124c923868a98dd49187049446148dd8cca3d0a467c60b071d230e2e4876491771acc32b48b5876610c21e4d0df019f1d642ba82cb242613ec28980cf0791076603b81250c8607642e4838e91571d547ff489b89e6444244bc11f1e65225608f8dd0911f047c79548899eae445472948859c5a42f474b47538ea638923ffc15d23311d6e03e910c8ea742f474846d19c5242f47494609823e29b220ac5750829181e15484bd164d0346677848b01a10f1e88a83c68be3019c6b4415d83fa05722cac34317c108fe032823e88f3181c2ae423f8f56205c11f41d780e61ebc3d490c123a2217c3ef82a7097612e42298135026e16540eb87ff08f10f1e1e38be100fa07f467b83ed1359171e00f8d72899301c415484c90379034627986d1094a15ec06885c70c1219f43a985f10eb521ee3d78873097a474c8b440ab86460d0c0554877a0964454741487186f23032435c07f005908fe16d823f1685219603585fe90c7079c788476f81c238922fec4e10bf91b1636291e50edd0e2625d8388908302e4868845490730de460b453781b2375a24fc57b0d12127c29b865507be4972419c66720f9194e8f18653013d201e7738e288f6f199c83646d38c9a142a11ec00d19de164411e862b0f6d162e00a825a88cf109c29e8467096e162a016c6d300591f6e3338efc8f8f12041ff46538a7a194a3dec6671d211dce3d7884088f32d4c23c473180e201a4507443f83ce10fa38ac2d301ed1c4e3338e808d3b0d0c2ff429b8ae20a6a31ec01f0046371a2bbc6670cd241f22acc01f0ab114ce2bb87150a651756033912288c7434c68f420d80e60aa425e87c682b70aa461440f980ce01cc72d405782b6083407c871300ae1b3c1bb869d0c7a1cc41bb821d049e001c338846280af083407c87130baa015a07cc20d02b6015c38980f88e6b1ce4900839d067903e63ac90df0c560e0c39a84fb0ee603e48b547358792437c3ac851322b91c4e56280568c7b1b0c397869c8aff16f446c424b84a6092a02bc05702b6083413bc5110439038e1a38a3880af0164450815b041a038c7d18fc900e6015c7de85bd0afe09dc7e2457f9f923ef42de8fa300e61b2407086631bd21f6c79183e1803a31aa02bc5a5024e0c042c98f2300ae159c1ac83e081c7056c450805901c62f4c03990df0eb2159c270866516c63f0a1d3c07304ef12043de41058ad6252a071c8a102b6083407190df09021d6435f862b09f6041422f84d7100e15fa082d0df196e14b42bf40e381f20e9a02dc2a90451015e093859306021cd4008848317d21c4c236805700b60c84071810502d9056e106805902b6147c31e883304ee20e47d8817b1e36200c7d5827f1d7520e613b88390c7909de4198f9b0c7a08344198f7f02b60ddc12782530d9e198c0bd8f1b00b201cc28f867d1f623eac356827f1f5a31ac75d801d14e209dc6f048458b7a448a420c87322d120ce0ad863d04de0832414c2ed22b518f631e84928f9f006c0368c6a8ee7047c3e7449389263eba31ec15b1142056410680590c7a0e0c05387cf0ee63c8c7e48ec31f8220962de827e8ee701643b9806d0cca3afa3b9c77300b11f3e1b5861506ea2fe43a1818b02d518f60ad88a1041a016431e8fa31f9201cc2de87cf16963f123e7c51f06be38347918de90f870074410463d80b218f40398bd28c7b0164106815b114218f43b9c6651f862d2c7df463d8c7a01cc5d5463d8a3e0d7c70686651f86379c79085bd0a4f15ac00e888282b7056c293820d0c7a3e0a3b3c73d145e07542dc463d80b20c347ce807306ee05ec3a18f1f1bca00741bb86cf049e094412982d3218a352c17045d5824e0ddc3b3819f081e0ef439980af0ed6099c125452782b614c410643e5823e1b4c1ba852717e9088e03c91c082b7175410683e500b2056c36a81270b4a0c043dd85930ace088c7d1835900e618f436ec26d1ecd18f679183e199d637a20adc0590d8e1eec7d180730d8e0364791815b024e0c040a1856706b20d940c38ceb1bd209b45ad848b19de017431e851501d200341f043e587ca124e3328faa87cb03bc544820d104a0f9402c81270b4a0c042c985670aea088c1ac914f0cca3e7c7908073046239743b984fb19de1b72118c073097a0aa48dc828704621f0a1f2c6c701b2198c02c81270602050c2b3857506b20d943328f9f1e4201cc1f2818719d6379c136848b19de017428a84fa87cb3e7c03986eb060215d424981270d8e198c0a183590ace0f948db84bd1cba1dce85e86dd99d6379a1f2cf9f00e6049c363866302860dbc18085750dd6205c41687cf033a0e941e58199050e1dcc1f282d305521bf41268e5d0aa619b436e80b289271b1c8a78492904b1c142eacfbd0aff19947dd44a190e2347a20ac0b3090a1292106c059154a15fc2ea841509423e6428885a31f2a083424085bd0f7b304c46c44158afe3dec7c680590baa2a942508f990b7a10547ca854518922d2c25b80731f161a0429544158d86) (ReplayFast.packedGroup 6 0x17b633290988b8b0ecc53b43058b8a0c142f6925d090a173238ec66921551bbe33385ee8ddb199c7a2413f827e19d2363c3b305c11aae44681068d231f6c76c45a18d5641b2235ce451ec10f8e836866520dd0f7e3328efc879719947b043919dfa19947804103873e040a0cec19d08120e0421983ca8373049c36a8390833b0cf41f1835708560f2a086cceb1c3d03663339002819f19946db40458cca41fa018c045127600c2022c3df006301143dc883d024e036402280cf00560d44007819d021a1b541c581b900610436093922506a20674204823b0daa0e043b09161072e46c4086869111a1033e067804501b2168423585768b43049c36a857d03a61bb42d087d288d71b340368023047619a433390a703a218742a58e370f36348c51c40d99142049c41786ef01b2049c36a80450d8e029c03680230922302416b866705c242ac1d9805720020b5c0368023047644d433382e10f360e9403b833f23820d0c4328e3684b3096423540d9808a033c85c86d50922036402286cd0daa011436387bb0e3a3024333802320fa42ac1a3861d0a9622d40eb471d8cce429a378c0671c810f7e248804f809e0f7a377c7b900891b3633482ea819f033c86f46c78cd2011235fc6651e9919ee33d8ceb0cca372a310cbb70a9e02222d3cceb1c6d14261e1808306160adc67944d980da01cc77244b385ba1882235c1d314ba11aa124c4910491127e77180211e8906c62d382d0808b01140d8846984c61bac922824d038a12cc36a85b304be198c471867522de0d3410c41b1808a12440d8804f093d06c60d88045106e14da0d8c449008a124424f81b11086067a0d8c449008a124424f804503a21364234877f00e6448489e87a90fbe1ebc43986bf0f2234245788013059a0d0c1a686c705ba13ac13f8a830a1216ac25b80fd238a463c0d880c48d8f380c52290368d7f049c36a807310f511a60228449092211a424fc6cd0966049c015849e8d1b138459c4683906e402a124c06d0e4107460e882488ce735a472c4249801e0924005462d8ace0f9a313c1cb0265140e180854d0ace1472022c705008911de2818476884b1e4c21240cf87a6033a30ec067126d148600e85208b470e4c40f40bd862e02f2049c6cf01250c2618487a68437190c10d43c7823e0f1a1cac3950b45153e177876a8a5b153c29643e780360f9a07cc07101f1182e340871c8b1b019c3ce42178d0e085a295c5490a5511de2c6847682a300740a8420f841e18722fece030cca381a2e8c6c7118612a420ac56f0829033e02780ce881b10343ac43df8af61b341ef45a5955637422c9c6651d6114ce4728f7487bf2794575862d07be14cc27d4565a0c61994834451599d63852289c665208d0c4e1ab83eb06251016147840508220aba255c5c304fd070e8579040808b1b5409384ab008a070c234c6d508d219943dd901488d31b543dd9010863b199481042cf824e164c18085750dd620bc36a80d901060b3c13d41c38922070c02b831d024e20bc36a84690cca1eec77544698daa1eec774442d8d063bca18ec3010ace049c2c98359176a20bc24886d501b20c7433287bb1e9d0c763dd8f4c85f33d5c3328f5a84f702cc242827a8387049c2c983010aea20bc24886d501b209ec093859306de0d941808b3f0aea1bac41784910daa036424280b30b92230c4fa821b0616238c0e142cb8d1a411a13dc60b08d908365748f4c830f152c8e74045808a1b5424880d9030e3b147ec8f27116a015c24886d501b23c9c7628021041a0eb417c85ab0bf908362bd90b0830f124436a8045024e061c02b84a90daa15ec24880d9033e23b453d85ee833f237479f41878daa049c2548045041a11a42bd857509221b5406c84fb0596484c28a85130aca049c33986770e6e0c7413d803d030e067c31383bf0bd5061e59f8175030d0c76216831d07021a9437886268acb011410684910aea13ec234857b0d7d14de81083c98cca4072106c759041a0be60e983ad08d616842e885c905f10836677820d08d90b3e09385c9119e4712106c57b0aea15bc2b384910daa03640398485016617240ec91c50a7a0b3c106879a859f3ce48e78dfc8387070c33786c1059d070e352867514f2064c8f740458386124402280568437180c10d91c4808b049c2c9836f06ca0c042ba856f105e169436a84910792011423484fb0596484c2898cb3238a14dc8a786770dde207c53c86a48a6f0c042b78564808b1244093882f0792164c1b78365060215d42b785670daa11b46778485016627d429b81610eca154c30186fd23d2455c335824d008a1a9229bc1270b260d642d280730a6e23c44728bb519d6373a478cf75176a3c3229bc1270daa11cc2c983590b4a0ecc2e180730a6e1d343328eb30cf733ac6e6453788c614dc7588ceb1b9514de24884311ee214dc67f8b1288c7482470e41c388c601cc33d8759038519ee0938593060215d441785a50daa1244234860b89f6144c35f836f06ca19ea2d8cf3319d637da0e1c1270b260dbc1b28301167e15d42b78567105e16942368cef08e6121405985c9238a14f430581c3074a0ee440f824d05a60a24416885d08a63cac8e78df0830f1b54093833f2272061c2d881be88c7049c2c9836f06ca0c0459f85750ade20bc2d286d508c611b424280b30b92230c8e287350c16))) (q (ReplayFast.packedGroup 6 0x18ea02dc0310daa049c254841502361bac06781d1217a122c15880d101f206e402d897a8373049c36a8735033a06e40ed83bf0e7e19e202dc12700621b5425480cf023642f40e884150c9e086c15880f9106633bc27081250eca154c37e80570b560d0c2d781f310d221cc87386371e66016c72a41d7804a38ec1a3854b03ad0b3e7148ceb1ec9080e72a8ceb1b7507ce7a78e830c6e228425e88730c3e41a2086d04b20de01cc0868f5a833f01cc0338e8281f34054810902b1fae08c473c40cf8cd21b543dd819f0062049c06792210daa1bac08d81d10952198c2b384150c9e05e414981f3040603e403e85c9238a0f6c29e83a5064e0b3c7258f37097a0bd2193c07300ce39b2167c031059e12f48e78dfb05eb46e4420819909c21c5207cc031024e488408d81d10daa12a42b386eb0cc610540bc829304061c1407c83271e8a3c5c72582f51e810c9e36a81270952159c16784bd064e0074908867311ae21b430f903e864f38246ee8e0505eb170c2a5921a859f36c40c38e76859307340c74293824e154c18f425d85264032101ce71201a019479d8dff030e40a20eec07300ce39f20cfc6690062049c06792210daa1bac08d81d10952198c2b3841502f237f479c8e6f033e019c80c419f803a049c36a91cf19d614f41ac91c5068216ac2e483a50a523e320bcc25f04c6485412e85b30e7219d417a80af069a45ba077c5c3076643f2067c0ef019d05de1a5833c819f19a4067811b059e1c140bb80310daa049c254841502f207742e48daf033e01cc60b419f8daa049c2548567238a14f48e7819e83bb00c436a81270952105408d864f0436067410b8daf0aa61bf41a186651e7e3f4c813801d0462300c2258e7482f3033c1e44177981a033e167870500621b5409384a9082a193c10d85e90ace046c375863b06b20dbc20f8301079a0c0c39a820303b6015c1978217019e1b5409384a90ace05e40bb8ceb15b905e63328ceb1ec105de36a81270952159c0ee86650766170c0bb8f710a960d1c68688ad11921b8c381874682ef170c1d9801d182230a4673912118062324151817702f21fcc25c87470846069a0eec66519d63dd2067c0310daa049c254841503b6015c77384db024e1b54018863b095210540ed85752396193c10d830302de033c0ee834f0cca0ecc2e18e3505920d1c1c5926b071e0c9c5c88703171d0e3e1d487b287170e2c19386f5170d0e2e5e28703178d0d3e3328e38865f1afc72b865f0611076e093807d0b920ee40ed81c68613199482842038406144a181c6d50aa60d3c37e43018c760d942d19207015d067609386d5033a06e2168c2ed017a0932101c66504050b3e3348127006242f408d82b10f360f246a98c0d046243da158c48b19de1644018854d027709b45ad87d902750a6e0098ad884f700c444d848121be14b422f84d70949096657f878508e1085e039806f00b1082e3bc8b16840741b4039846282371bac01884f708f62ee41678cef0cc215d408d41f78a96038a0ecc01d0c39049609285d10061074e03980651d2506ce33f847a83631ac435a8264830b0634087864b1926138429d82d30cad05be25e878b17e213220abc4bd21ae45a209dc0e900b9048619784bd21ad00c609081b103b2074c552812103a605bc01881b102ad00c609d81d3036205bc0188127030a1a1c2e78087042e17d41d281b30b561c1c0fb88df0a52394a0c2c069030a074c0d8816f04061c1c1058f3f1eea1c847a6420b830a074c0d8816f04061c1c03487ab105a082c60683b311be44642d58e030c5a0eb2101c1d10275074e0e9803082df06c437781b1006205bc2e78217074a16ac46f866711b907de15c829b179505be09d8185036200c410182fb03a21c1c0b781f704b230320fbc06903ee1aac606425984f61bb20fbc1e916da0b7433389a902e238220d8c13b006209641808127105e153412f8263242a16cc1fc8219219a19d2090c03103ee04842be813b03a218540d88aeb0fa61d242e682d1102a2c64029823684171c7481d41f78bae02145df830883b300c42eb847f024a0764449860103ee14d20ecc031010a049423f85d70ade15d41c7860f016613c428b846c830b0ac4018416f824e1b540c2404f8cca414a018c031027611a4382804f182d04ee0ec813b11de076209dc3d302de11bc23884f50275076618181d884071b54101918b0882175c1c5820a860b199c83141d38e0a049c2bd8689060a074a167c4f123fd09ee1d98f5284b31b54093863b06ca173c2a7810683b3210c01881d91fe6281c0188ff30a622c020ecc259024e00c40ec882f21210766333803103b20964093876084b3106c0ecc0310a620e44298803104b209ec7b28021059e414c035853100620b3c82983010aea15bc36a81270c76056c0ec8e9284f700c412c83cb0062008433282cf20a201ac01882cf20a20c042ba856f0daa049c31d853102b63a440ecc1d904f5096602b803107be140c34885a100ae29d4491885f114209642bd90910cce40aa12cc1270daa09623b0c82f2055140e1ef841b80621c0460b43df806214c418083df1e02140c20d43df80620f7c18086d5024e18ec1ac856700622ed41e547378cca41b2390c2d70d8d1aae16e86c6891b1aac09441b1800e00142be848d15d61f4c3d3866109ea0c242eb81b10b99) (q (ReplayFast.packedGroup 6 0xeb47c391371da104563f68f351d4e3c5479983b305ba1704893409d886e045427188eb077223ac3f6856b226614f404e44e39e6a3a9c78a8dd1076611ee00d8f5287570594091821d1602048c10e83ab16dd0f7e10e8b6e8757048c107821d07ee383410e88e911d619946fb852d1fda3b4403589051ea628e4443885f074a0d0c3ea91d92009083e1ba8bf924c61c6c8fb833882cb083c0b2815907563fdc7ee805722ce2c447f383b304ee24647fa43ab823e2ee427b847b23320f7c31783ab094911ee27b846d08f619845dc837714e2093c60d8b6a87bf2ee42b384f702b2466431783ab07be3fba1d5c4f701c210dc1044165843a02b47fb8fdd1fea015c8b383b30ef2099448c82d317f23cb2056c21d23f211ec5dc84f701021984236863b0b360dd40b2858505a20eac31180ad095d083e05481230403087458040a98246087403e819508f62ee427b866108da03d431d859b008e0dd42c285d30402023c05481c0839f01c42de82d90766186c13286570e9a20b43be877b09c61fdc87d81a5034e33340e785410b8a083a1ddc3bb199902de17880b70cc20aba2bdc01d08cd15d60918926840f191c103405580aa0e7c05745718a2244522b7c5c30aa745a45c190fc877722044628b3c858316f43e78ec913ce22044628681176e0b041d283bb167a276476843e18b7a0f8206bc01b01ad153633290b91fad14ee7698ff71bf2006c21b8107025239ac16984e101ad14d62a38fcc8a5b151c7f6452980e6130a28bc6050bb90f761ee90de8a2b299c75343f7810a0fda289c01f003a3c9a282c6671f9510ee215843a861f0c3c8fa40b785e20a3c2b0918106de02dc8ed431381060f0c2b089ef0625140e03686f087a71a041e944db802a457a21dc43b06ce11a21bdc68706f500d6322862b0c6600d21bdc9850582134c0448571018107e61b58687010e0dec0fc44d786ea2ec2264c6c9200d12d632686450bb912a63438087085210d417f8b5e81af018406b44a59fb605647ef43df9fda0f7c7bf44418ef2170c22044a1a28a43f224cc5451155121673490bd1da111fe76290bd1cc111a62f5895a88c701240b340dfa16e21b406f444780ae3ff48b3877908830ecc250443980ee037a212c6671e4d108e1b5837503fa493c55d441f9f06106e03786c6882b3e1c7cb8ed087d30ecc2ef43df8ef218fa1edc3c3176d0f4e5db84d3130a0b041e6c3e90d450ee68048f871cd20eb42e08528875b40241d98f8682ef0da40bb43a99b9600846eb438f9b8e0084470434f8f5e221c439848121be1d642b384e1069d0e2e03384c286ff01b400d834b8f5e44cc439834a869f148c1a5c4990a7a12dc22f433d869e38f2197d06303b63a02181c6b10355067e0cf906903b23a0a180c5bd0f9d0bd616e87ee82bb12140ae42eb8b7a1de42828c6709410b3e00d91168563199c84d40df80e612d427582dd01be111a149c6651e0509ee033801b01b6218c891423d9ad206c2118cf030cca3c1a068c1b901a1086e3329086822b0044241803123ce04542364203807a015a0f9c86d22d10456315850b0caa04520f5c2a9050d067625e819c83b7019c0ecc5bd097a055c90c809483af05e40dcc5910e861c5c36e41b180623a5a0cec0672251061e25e912881eb01f401886b908e203d41009198822b167c326811482f3046c068413b8b22160c60b412583aa0dfa08dc591091633bc09d8742821b46ac22a40f98cd24292068c0310b22122c6778e0d0e8609b45ad815f047a3142067d05f0cca4192018c8430061013e027905080b7007c71c4031907a09ec36a87bb00621b5409384a9082a159c08d86eb019e016c06892210cc605e414980f920a641bc7148f65212a074c0c340f981a200c436a8127019e046c254856700b6488420a86eb0cc605e414980f9033e20cc1758025021a1b5409384a90ace199c8e7854b214d04366dd861d1c7503e607c8e792056381c7a181d92079034602d80310daa049c25484150c9e086c08d80cf01a20434829906f1c523fd47b28257024a42541a3854b1069049609285530dfa085c34e410d81a21b3406780d10e0a08ec02d8031216606c40458067003204348d3819c8363034411d81b100e630320d8c6d5024e033c06888330e0a08ec02d8031095210542b3810d033a06342e491c50a7a06c48e781d6836341940fb8e14821b009401886d5024e12a420a864f043627d40b087650aa647a437e85ab0686448c86084e1054211b433586a481a3016c36a81270952159c08d80cf021a00645f4805f036240ac06882ce8363016c086801917d2017c36a8127019e046c254856701f206c473c8e071e86007443d41b18062016c086801917d2017c08d91a700ae1b5409380cf0952159c07c863b06b2080c2d881b102de3d3a0d8c2310a29043636a8127019e046c254856700b603e408690151fae40ac7038f4300e600746758c0306b210e4225410d80621b5409380cf023612a42b3805b01f21c1420a864f043617a431d836f06b20c041e681db0606015c0869053042e0b3a086c0710b6204347a78dd91eee3de47b983470a9634340dc882d0d6a1c62086c0710a2a1c9c2d3810d003a38f42e181b103730ecc2e188bb094104360388c290bce300c6738153054622bc25c81eb03da10941a3884c81f3408408680d186b2) (ReplayFast.packedGroup 6 0x2745628019013a02e47668ffd03e63fc427581651f062ce4439866512463fec1bc8f2e83e7006404e868722562b3205cc8031599006604e8ac50cce07cc00c82010922015c038828d04ca0a540ac81d701710a5624880571d9213ac579856708e22bac59584fb164218c479591ad0ad63fb2146c201092207cc14682010032124402b81f30172001c08f846711d60b0444a40b98402124400c81f322ce124402b8071017231ac1ff88eb052a1452160c01b1d4d0a565fc8375049e014c0b540b99bda0df4762404380e633ac01fc073003a000c3d6921110da05c42b3856d0ad211c423784e108e602e401f8043097612f425c830e851b120c00882838de6479a13fc1e9096509ee24090df0eb2142c315840d24cd0276450809c82a715ac0a98863167508060f98019013a09ec13f8fcf1fce0564100427f84fe0a0c14682951d8a3c9c29a8ada852b021c343810703420b4c270912b11d224f45be428d9ef63dfc0ac821d12910a0e7c48ed31fb2123479a427f86f22e5408f82698352021c343810703420dd40b584f5049e0124134427b84f63f3c13b8b0084f7128c04e4269823e041c1ba816b24c20e7c31c41f38cce006404e895500ae459c134827b00e207cc13f80511f9a2e546d38b4b1fa9014603f82f105a2476c5d883ff232a0dbc05788a3076e146c0288ac7240509fe1c18fd883e70de426b8fd907760e940f9427b9f9e200c5804269803202744aa805707061f1c7e740198cce006208bc2950a2d006604e83c3022e00647ec81f31f9e16645ca41f39f9a14d42de919d176e22040f98e608033048c05b821d039e45fc7d081c91602006403685030582088c6e040198b7a31ac0bc801911d60b046e841c9839e048c0838687053e28cc09482e90456141c30b82830e95045e04e81171fb2072476283dd1f9e16f403684eb179214f488e8aab1bd907267ec812312aa44547e7838b1cc1045e04e80830786048c88680b717de045c0e485bd0a06073c63588eb0b4a3a9a0e7c0830786048c1ba8bf9049e0bbc20341c9824608741fb8b00822f020c8868bef1da637e4735853b09d609ea04ec09d159602747fe8fdf03923e0c1d981cf1fd209a476681171ea6008445e42699ffa3e0c1d981b31fe2459c2a98e650cca3fec1bb817b043a0944797818505a637cc104c01d0835073e04e8fdf1ffa07247c181cf1d9a0b747cb8827221e19947fd8277152e3f44797820907e20a320e7c09d03923f7c7fe81cf1fa20b6407082099be6007c20f41cf9fbe09dc7fd81cf1fe2300422341cf89ee02b40708437177211b4104811f2445072604e8acb013a05960918117843a2b3204ec09d0a0a059404e811716ba199c7bd8ec5076644dc0e78f2682cb045c04e81650a0a01cc0e4866704cb3f6429a8d551d8907265ae86670b7a3b143328fd7152e09fc7934165813a141404e811702ca199c0918fcf0a6a3f34762808500d6073c5ca8f270d9e241401088871ea6474429283a5096e16ac1a081c9095e13d465541cf86f22e520b2c09d0cce0f747e74117813a045c0b285050922459c02b80c7039e099409c8b5d07661d443fc87b10c3614d47e690fd084e056423f83ac84cb09a41ef837904c90f7e1d9866707773f5c29a83ba84d33f6479a8fef023e151c6b38427097a007c73590bd1bf1073e248916700ae073c09c8b5d07fe1d4424187b10c3637b42898af4839f2d740e78a9704cb1d4479387b10c35073e1d9826504d234740e742659e4e3f5c08f9115167a12847304165813a199c0d98fce822f027428281170246031c04e807302ca04e41ef8b5d0b7a31ac01285130a6a3f346f6919d04ca11fa1efc13900e6048c3ad8b5d0b7a31ac01283ad8a2637b20b2c09d02ca0de42124265a28e45a20b2c09d0a99045e04e854d140e065403e84f7177211b42b38473022e199c29a8ca71f99045e297845915a2045a04ec09d092205941d6805722ce099476383df0ea2248c5ba42658922015c132841504ee0ddc10e825102b20b4c7f786f71d91105624880570ea21ec421184152011108e1dc856b0dfe3b4a1d6c123043a083c1d68fe51d8e3f8c794806d09d615ac5b143ad8246083c10e80730cca3b4479990090042350a0b2c09d0922059402b916700e20eb41ef84a516ea09dc0708fe30a4e37ba1d6c49122ce015c13283ad02b2108c231827706ee3fbc12882d30dbd118e0ac85111fd9108e0ac856b07720ffc4588fef08e621fc07081511bf10eb6248805722ce031c10e87510ff219941d690fd090a1f0c6fb43b987662462132c49100ae099408f8159111e3cd413b83b305d6225a132c21d04ca3cd479983b305d5099610e87510f622fe416987191f41059604e8123043a2dbc091821d032a01cc13281650cca402429685bd233a2f246358c1309c2007407a80471bed09960398115024608743ad911502ca0eac270826520120f846fb42658ad62d8c13243ab88e2023c8cc42658ad637e4675801d06b244cc31d8549099105960918115043a23a208ac1950246108c1ba81fd08c6093a04ec165075602747658ff71fba015c8b3806905ba0ecc13286f7224e1ddc79691af1fe902761d58165022a0274252827716dd02760ac811f013a223c7648fef1efe0b742e086f6813b09dc04e4115843a2dbc0b2820f043a0eac08a86652012))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0b882510662278a074d0791116386c1048fa8815b00647fc40958b86187c25b80fa80a300a40ac8165012a255408f81231006015c02883e2812b05940148159000e00240b381b300ae047c1688175015a28bc53883770d9e1e24128824f0e3e1c941d085670b3a02bc338811b08da0ffc270819b01d241c482188d5012a137438840ad805205640b282cb005205640b281b302ce015c7d8811f0db605d410b814903021d440c287b1015906060ac906d20de0ee446a4149876605640ba811f03020ffc3a8878318d61fe43d888c9034e02b438c80fb0e8a0b4c25b875f049a09443248d670ce20cd419481490df216ea0c0c1591c3241bc29388d482eb00647f54167824600a2061c007001207540c980c282cb144401441418032400a08ac8cd21b503ee0038009076601bc3ca8457034903ae74b80eb1d3502de03f82f111460cac9018207094d02b61d981f305d607ac74540a9a0ba3a743c7908c812b02544048e86812b01943ae8b63003a386202ac4bd00ce0252029c26100a900a6014804789ae02dc03f82f11762476c8ca836f017a05040578661076e0cfc1f582988053087401490cb043a09640548029018e011c6c6909f1b123fe484e908700a6015c09683b30b86080414a8885217a445483980ad1ed21cb40b880430e162822056d0730152421c039821d213a2fe41ba84c705a60bb423481ab2136156c385854b1745014e054908700e6087484e8d891b1a031c08a8f6900a641cc3c78885008607dc1ac83372135014e7b491150eb63a5c0c08e2c808f02a4014801900a6015c0968217008d012e718801d02e21b1c89186b71411011e10e8259008e012c2e18201015a03ac7b68e9b217a38c400e86c70d6a448a075c5c307661de4220912709c21abc169846d02ca302a056c5c307662fe416983030cad014e08a821d008e01cc02986651eda41dc3c78e9b217a38c40fb828d2141014e08a821d222a1d6c3328f6d1d360604718404b843a199485240478152087452140298152011c02b812d043a096405680fb02ea16fc03883ff08e61594014906100963d342b585270ca23844070904680972fe41ba84c705da093c23482530d5a417a014c5bf00e231ac1ff821d005219947a7801d1c2a038485e819f209500a610e8bf906ea131c176824f08d2094c02986ad02ce419407580e50ef2012c4c38a090052384a0bac21d009d03ee11d8057043a031c10b81750b7e074c1d986a104021d4463582a30ff21ec40d381a50e320b4c201824d17f2094c35680fb05ce20ec5d083a30e8a274c464854721f622240a488b081f71d443d8871905a6079c1d982eb01f6052431f86b715e503ee72a8075222a03ec2da8f5a83a7015c10b81750b7e08740e981df0cca0ffc6358f7508e600742b58e390ca20836070907e83bf16fc7bc81df210a1e3c2a38ea5217a38f400e842683bf3de488a80e11d4a1cb471e82a9039a05c44e381df133d074e2df821d17f20dd426382ed049e11a412986ad215a19948544175843a05d42e0820103a611ac10683b90a4e1d4a106c6d11d26462488a90f913ce41ba0e9c3b30b8208745fc8375098e0b4c176824f08d21c64129882b0d5a231c84a8b3d211d05d610e82e8808f0454054821d015a011c0ba85650b7a08340e982810ad6199482385470ca20cbc23990bd08da142c3968e1109f2193465b81710bba27ea140c5bd043a412c2a3819f13ce42f443e8e1521fe20a44308143068e41920e9c5bd022a087422491150eb60eac27081d30ad619945b180671d01074e70a8877003a17520bac21d0152013a023c0ad02ea01cc0ca821d03a616f46358281003a130c18780470ace15ac238907d09c2151c5e440478b7a252c5b18c1309c211cc07a8651008e3872187c17500e616f4635801d098602a433281d7043a387c5a5828d1c750a0603981150a520a047ab8b4b051a3dc2140c0730cca045410e8f5b16960a347bb41d382ea01cc10e81d305020c3c855907f0ad61e3c2a38ea1226642f400e833c861f074c10e830f0cca38f484290bd0f1e3a92187c073043a199484281f71052050c85642818eb605d408a821d067a4454039801d02e2462463587e70b560df20e9c115043a14ca0bac0a903ae02a4187821d022a096439681d3100e05c41c181750ad6199483685470ca2492c239887f0a161f9465b876d0e16280a0bac1710152087483785471052050c2ad90950bc20d1c41f88170452275412982811a22093c0ba89e0870700741c1856b226619942a3906c8707087483781f7051a42520e9c0a9061e087408a9115075a00740e9838b0b56149c1c141d3843a074a1d6c21d100d0e2e88a801d02e246243f3837c87071d74749437d80fa120486f850b0ace32dc0a7843f08bd0c3e08a821d08d50ba62f69092815b00647f09003043a02a47f980730b7a02b402b83b30ea21fe43d890fd0e32399c16990bd17f237d4410801d1e6102b62de9001022a0654798856b16c6149c4a584e11bea304c02380f4815302a405642c1910242dc43c429584023a5a146c82902850996521908683a7074c03286651d21080615484c483e73a3484282a90f2907ae03281ea82cb19bc126414382c205940a14181803a1d720adc06502b505961b78365027f05d40c040b9827e19da04ec55708bd006601880191596) (ReplayFast.packedGroup 6 0x6a682d80a72141069e10e905b039212347de40c5818a01ac33280e7030b426c06881f71c5903163329057039212347dd40a38d9e0ddc0c240538d0e0abc1858507177501160148159043a0114014815912fa028c02980c50303083c75940c5818a039c78740c58a8a25343f180d10d2a3732029cf1302b207240ea810702523b0c36484f50b823c3c6248053108d028e0148159014609f40628665041e3ac2062c1590ad619940628f090d9218ec1ac80d103e6372a062c545129a1f8c06886951b95028e014897d02b2028c3328ee9020e3ac2051c159027215ac3328f0d1dd207240ea81291d7e1b2427a85c11e1231240518053896e11cc36981de809315141d982c119990116014897d018a0124073804504fa05641078f770a8a25340c08abe808b056402980450d9218ec0ea83751e9d014e0298bf906ea093c905810705fa3e8c30a851907f615d2083c375049e2fe4043829f039e101c083816a80a73c8c0e48f4e808b05640c6804500a6178440b818117f20dd40b5824f073e094c113834306721c6c2a792628303034447340459eee01148324049805225f4062804901ce09f40ac86650302083c2a2894d034e2afa0c0c27d041e3dc20afc06b0cca057c02985450bc2006c41681810766170438c80d522c906060688e3882bf01ac7b890a906ea06043a1801b1c690126014897d018a056402486c90c7607541ba86be809300a44be80c502b20124332815f03923d345fc83750c2a498c3a1818b8e3614641cd833882bf3e7c1348f20820f0e7c2a74049805205640c6815f00a6006c332804901a23842024c18d02b2041c09481a909ea01242e08847189211cc25b81df0c9a011428540499eea38e41ba816b0092093a0afc6651ee209a482f40c5942a03120a1c905110e151c92540c582be00840ac8bcf03563e8c0428a1903161e1c70a854702e225343f187e910c204cc1a18347039641940a1895b04ce0d64126814d06320c540f380c5035e07020d5c02102b2021c34381c903aa1b247e2845b0f5e01841e98e5e82bf06ac2b5815903a6018433281ed03721b2431d81d506b2057c72b81f38a8e1db43f4894c83db19942b581390a8a1da44a68ca7096e1f8c239846f08da142c315864d03be057c34a8e1083bf072417241d58c760d94083854f0841074e394866501ce06e682f81c91f7d06ae2b5802100d221220d3c01b01a20ea20c2d24306820d0c1d28184831701ac0308e8281d7029c85640d181d603420b3cf131e020f846e640298052059c0d38ef91de210b4367817b06ee062c0a781b91d5a0a3c7778dc7003a015c0388d42834f09dc04ec3dd0139059e0b3893b0859059e4be8166830b0b8486282d3049506061d985c10f56220c4648708829f0ddc367841881530dd41b58251049e0bbc2a784070106053a022c087053e047c1ba818103f100a601480d1008a1c043678377043a2764906827704a2093c091825300ae01a40548185033f153c074cbcd067502a600d80e8808b00a404e8693114200a4068809d01521cdc02285bd0cca1f3c70e40a9a0fa41bc8428cfb1c3d02763ac848121be02a43159213013a0d7c2c2419b8d020f0c04186fb055e0a742fb82ef045602bc1b2861680530f740c580290d25062e367912b06ee2764906868704a2061693183f90e360db4611833a80530f7407580b10d920614014818b1eb6064e08f820e83171994913820f1ead00a633f818b20fa387c825908105ea3a344c284d30051062e01082cb00d619943ae8b3b13563a2a0c2c29f010e0724083812905a61384249893d05f2047c1ba818186d6093c2a7840682df047c1ba814e82cf0f9413b827a82cb147402b40dfa27a037a0b1c2190171057e740905702b21e1a064c085019105462e190fc829f09440b5839f031619142cf83c08293400c76783011be9049626580290761046e03485628207437c3ac856709c20d2a07dc88711b103ae01881b90b2209b43a1848b1c1a058c0af805d0cee1e1c19240e9871e05ec70f40c3802a0bda05ec5670e1d02de00c8ece815300c486f87590a1e4572029c06909fd01462e18200809707f40df400991420022021c0191fc100fe00c9000805316ac2954009807e00a4091811f05e200245d891db232a0cc41b780bd053202bc15e826d016d00fe028802902ca02b401f9045151622a40d9904f00e2432c5178a7106ee1b3c3c4871f0e5e41640fb811b1c1d00fe014811f0246059402880ad0366085c02b80e90086014c01f8a2f14e20ddc367878904a2093c38f82d30d8e1c64338801d105a046c23690d30d1a388a01fc12d042e096413285c30f1e03ac0c2872d007e012c84e403f8cca36346c4803f1c59014e021802900a2059405681b30246015c074812d023e3da47af816f0b8619944528c7b145e29c41bb86cf0f120944127871f0e4a0e842ce872f09aa030c7b585bb0ab60fb41a38b84808700a40288165015a06cc091805701d2085c08f8d991b3a42340548f6f008638cc0fb803f214642943648a2f14e20ddc3c48b66808700241688007021e324c325805309f20494244846f02060ed201fc0c7003a05c48c4803f00861e8c60187e7029e0d641ad835d02a212ec25c844b03da301c23a834505462142074c123025a047c83c906b11163ec41d982011d12061439680e91c36)) (q (ReplayFast.packedGroup 6 0xc4287404b823a012a074c32704b90376091850881b31b0c0bb40d180123f42014c21f005100260048048816f08548fa40a3816e028c018804914c5028e02480a3003300647e940a38146034400c80d910363f8206cc97d00323fcc16b806d00460b8443a9121074a0a8443686c481a3028c06886c9003202c47f940d181a201b401187af110e050453981748147028c49d90b881a301b4011834e818b48ac07d40a38146199c062806d01b23fac5a58ffe819f25e410140c5814601b40118d430f5e437c80388870dd102a62de855123c5028e3338ff30b1242e204ec6cf080901561ac83388093015401882770091015602a80310091015602a80290a6202b202ac02900aa09bc0ba40558a3e012601486bb01a200a405680a300aa027401480491bea40047f58ff3003601b40a48bf31e6215ac24c913281470154091809d0052072405480a3219102a61ba8bf924c618540c540a3839200646fa8f3120023fac7f0801b0ad601ac424405582de00a40248f851bea3cc48008ff90ad60f9a024c029003101161ad8b96805300c401486cf0f76053a014c029009208c2014c8a100aa01240228029014602a40bd8377225608747b78f6904a2229c27582d30cae1a047a540a9809201540148f6d18f6083c06880a881473d7c1bc908a8053228402a8049008a00a401080a300da031406786cf06ee4834128824f05fa094c38d80e8819f0084051806d20b6427406e878f00ae3a6c0918077007a037c9088e30818b0114024805511420084051806d018a1b3c1bb8251049e2764129819e818b427485284ab0189028e84590872256087409181a10d02413a02ac04900aa042c053819b0052011402480550e02015c051801b0cca05e471640a3814619947b4811f06ea2fe40b5839f0c42226474b40a38cca426a02ac0a300da00844508049008a00a4067878f01ba015c0918c0300aa1b2431d8c2906de0d9409f84350f461f0409c87010cca3a5c01e85a30d8238b433b844b08e6088206ec8b514f6427a067c049008a00a4067805703362f0a067c06d0042300c25e8bc30cca427c74b865b0861028e0248045043501563328184809300a4024805502b2087406e827d030200a4022804900aa228405180dd00e6033a06ec02902b20874022804900aa228405180dd1d663bac7898375039e18ec02b86c900e22d2c78740dd8052011402480550146056406e807100ae03ac1078eaa81d7073c2c940dd808a0124450802900aa028c067d03916961994784835f1d61028e7578379072101560148159043a012402a804511420e4403980a303ae059a051c56b00aa00a4022804911420e4403981590f1e028c02b80cf0d9218ec1ac86651c8e00f433d40cf80e619947868b4b1e11028e2df86650a4e03446e540558052056410e80cf014601240148159008a01547758f1303b63924111816700e203160cd805680ab012406780a3005205642b586651dd23c34082805510fe391c3f282231b9600743b683590189033e02480dd0cca033a06ecac51dd5033e5628ee8814701240148159008a08741c840498052056410e8029008a033c02480dd1142028c0ac80eb0d9218ec1ba8f791ee633ec0688dd881d701b40758545169628847bc801b06ea1d0c19e40eb9eee42b4853837519f61d0c71d40a380da056401080a3004201b43d1910f224a20b4482887302b21e3c79290ab1d4a008453d843900ad0126067802902b2011406e806b020e285410e90991eca0dd431d8c070d920aa40758e930a8a012402b803d1c52006c4a9410782b2041c1f2821d1ec9041e0358159004213fc3aa80eb843a4252067c029008a033c4508143020e015c075802902b2057c107878f02b219947ba8e530b7a00f46eb801b1041057e022820f0795041e01480cf1142050c022802902b2057c364863b06ea075c08340eb84fa037602281d7019e011401480dd01d6056410e820f1e9d03ae0108159043a414c0368f250f52000c83490f9219e1f543aa906481bb033c06e802902b2011410e88a101523d944738f191ef1037606788a10052056410e802101ba01b479287a9000643e486787d501d503760148159043a228412c8021018a0d6402290912132066c010813900ae0814096806903d217043d18b050d66178a067c0d101ba011401481650e02056435f837506be0dac5fc8465049e0fe4931914f04a607d438d8b21067216041a184fb044e11b440b847310ba163c06741658052056402280a90336015c083c3cb0b7e19943e78dd681bb00a402288a101ba0084184806d1a862eca06ec56b02b200840cd8165018b094412782ef04a609ac2a78339080e0d0c3954045818a011406e85891e0d03760228293018b031402280dd020e162463d4107808a041c13e821d041e3db2083c10711522de463d4107843a3db4083905a81bb031402280dd04fa042e33281931ed1037606280450cca3da482b811f020d0316022802912fa0314085802101ba048c0d081a78b1242720d0c06b0f5620b47a983a503421b3c1bb824f0676094c5e641a1a14a3e5c7de40dd843a427410e90a500d6008416e86c71f7a039c042867f034206ec32684e10cfe0b7403580210c4a1e8c16d82a1221e3a6c88380dd09a61dd41fa8796821700840d381230b12416c0d4913f014e042c74d88991f79) (q (ReplayFast.packedGroup 6 0x105c05784bf0c2e0d9c65585d300a5039e073814b230102fe03c82b70572004c0db829b17120c443308179017e0c8405783bd23ba0bcc208878102320d04327898882730f0c0918083038d039e36782b30522074c057400f81ce003c11d81138cfe44ac60640ef86a22f42073c00f01ce1d5c007855f01cf003c07380ee82130e34326803681df0744084811301de007c0af4113821208ec032879a81df20dc08480ef0f5e19a433385770b96429a084c589001d041e3348667109e4272077c00f006219a433381a6818b008c08d400f81de2ad408380c502260564015800f002603bc41b854702723a140848e168273151c0ac922506a2476420483a50056004c364803113b61d7c4fc86f922c2064c0b986a50cda46c2089c10715e203bc018810706a239fc089853d16064372089c0ef020e031425e806700620424707800f005626ec4544109897a019c91586a6820f042400980c5020e05640778031106e0b1c089906721763bb403681dc8227056408991c100be32ba089d19d10fa43fc443801302b242ec2ac87af00da1fac6e288b31a122b7c7554109906e00c40778107058e031408490671d0a019c25e85d907de26ec2df8023003e3d447d28eed1c2e01f400790c6821316f48ce888110da45a4389410781de00c45de40c581de20dc82680c515e203148218031208a06a408381230d1e3e6c31b8750820f0d4401890450b7a00ac8ec800f074a382c91588871196041c8ce40c5a08600c482285bd20920b1c2bf887d21fe044c0189045021234241a1834d069209d413880af1c16007c0628861026e109c02f84d91e8e072c7cd83bf0095044e82190490b7a06a45e480c509c233bc70540ef906e03bc08987b7006204e4009802b02b205948464139906e03bc08987b706a21b240b381590a8e00ac91291d9001e0e94204813923620e4c0b481ab003e38ac2ef819a8357019450b4169801e3a546da801f0376085c0e7413981de20dc08987b702b20d448ec83a50056003c150813900ca491c00f8d9e827303bc1a8883702261edc0ac91d9244a1024018823b027205a4727413982b248941a891d908121b2409c81d9063d066e0dd805882cf00c45ea416586a200ac11c88d30c120a840d5411381de0d44364816502ce0564015922523b2004c00783a50812044c00f81c123620e4c0cd8dbd097a25a40dd8dea8337151c0cd89db096e1d7c352866d0df107060898159244a0d448ec8409074a00ac007854700e60a84143882d21f646740e08169887605ca089c1590056004c2a380730226199c1f78ea082cf03bc578816501de05a40b341d9996e36a42ae83810ee245820b4c169001e00c42e34169806200ac08f8167004a22947b788a7076615ba0b3c0730cce08f20b2c0ef106e0764578816702ca0d4400391d9074a003c03985bd0226007c92d83791c3e12b470e416780e60d44018802b0b5a08e408f82971f620a840b38f5d100241fa0b3c821004a131443341138b7a0d4400391d9074a01cc8908613118a041e29e8a810e8903be08380ef0026059c0b481590a8e42ec0ef90971dfe008c03582d7157e0b8408d87a9110e0e9402c87df13ce01dc45985ab2382071c089862683bf03bc083816902ce199c009815921763bf475e85ca82d305a40b3c10702ce01cc2a381dd0cce32bc85441dd8a8e19a43338b4b03a238e400f922b11ae1ea4443885f115e1f7c8a18b13042211d41c486110189059e0778107106e01cc0098167210616f46358023004a3bd434290ba82cf01cc00980310a9219a40b3908506f207447ae8e21147203141a18fb10246024a0b3c5490afe184c4408023004a091485b871910ce42ec00580771d7503be07781671759075e2e0805882cf041c07781d703ba074403281671b3d077633380ef1d21075e0778169906e1eda077c10701de01cc0b481d102f505a6039815d0a8e3544751415d8a8e199c5a58d511d4103be083883701de199c83d40ef8cce41fc2a480730b7a15fc3098bc9018a220444384e10fe60744012863d1b6605a4077846d02ba3782083c031020e004c0eb806b00e6085c0ca8efa83af20dc08381d700620ac401881d10a9619a43338e2d1a120d0c84e8a3906f23da201ec1230079041e0188837020e077483a90891d3212f40e88abd1c5d07760188bd503b2074401886671c5a007c30e8e9683b320dc0ebc0310db107561a48273046d070600f80251bb506ae012880482fb048c00b86cf012607041a481ab02f9074e1b98340839f158c02c41c9837646c20e0c34d168906ee1178271168a02ba0dcc6d5227d06160c28412835f14f44fc417980ee004c1e182b717120a3c8ee8179082202ba0d5c373077e0d020a7c14f1e8d06a60ee9042834341fc6a1906c820319fc265810081030204260419f897a066e2a385390239064e26f84788317185425881bb099e0e1a0c2c7df21d906062de90a882f707642de8c6b1696007c6dc4179856608d418b829882ef1cc42c6805882df151408d416b922e30320b4ce4d1baa01949154167a456172a0b2c66720fd057e3348d60829f05647a541498046007c6e6414385b24402083c07300ca3a3a082c105020d017633c836300b904fe011801f1b9104762de90da8217199c71c410784ea123c20e410584ea05a2054c073015103ee033921a81d7) (ReplayFast.packedGroup 6 0xff459b80271dae047476c80311db6151c6a88e430e9e04da01ac02702863b5a013c0350092047476c8167004d00d676e80e1090220dc07685ee804f009c0708dc2804f3b840188edb0aaa009c76c867f0202049405140278dae03ac2408511004e00c476d849102d23aa4236803509f505a62a4856b249600743fe887d22660d6487f8b3704922b7c30b416780623b6c1bc8ea901c21c1c6e181670dae109c75b81691a8628e42ca8ee282d31b3c5948b3702fa0c4a0b3c0310a923b6a09bc0311db6151c0b387d7026d059e0188edb0a8e3b8c0b28049195e029c59b4137915a205c0188edb02b2002c2a3801301461cec0b384b70cfa1d5402485cb068e468429587e3232204dc2df83d482cf00c476d8547089a2b1459b416580623b6c2a28ae11c860594051813d166e2d2a0b2c0311db616f462484b70a562d2c3408b3682871dfc0a186c90cc6059433f8ed882cb00c476d867d1dc632bc6d38b36828700c42a38eda82830364912837306a904762c4877e809304740248634823b003c76f85a9023904c60338772823b18d435e8ef5006209bc782409d88160272040c08102e904563aa91aa821f021c0d684970f7d042e1e78087056e097c23041078b56176a023c009008e0122081d02f02b24072055c5450155011e093804681ef01f407b409f80123f2a01fc669007d02360078a64803f19a4007801f072a313200fc09f003e02341ee90970902284c75180670062040c851408d813e12040b38257006202340f8846f0ace1c3c5f6409f81c2042a046c16704ae0234878870e811b00c40708167214638cc7b7834704ae05c42ff804d1022205c3e087e10a422184098853d011a027c00a8e9c81f301ac4c640cfa05240fc0ed8e76818340a467d903e816f22b412984730bf102ae3aa90288153199481e408981121e84269898524ea180c060837b021e10f202acc971dc501060208eb700c23962020c0630f49008e006814101f2008c02087b905ae01ac3348667114242ac12b801f19be17fc170881d06860e941d9824717520152020c6cf04ae007c020806b05ae337c05585fe8083199c36781650082162477e404184ae007c4508073020e11443d787a31e1a329465082a3110e21cc3e08613108a04744a585f30b0e186423b84fd016e0102011c0f9001a0504011815f0f7201ac333866901c215dc0ac8cef09c216442b388a1215608ec0b28b630f361e1c848402381f200343338141015204540ac88a1001e033c0a1802300d60b5c2c48e2521261b1c10141439b961e1c77e40cf82b20de4450800f092201cc0a1802305ae21d417082a705460e948bb8343218a095406780731c72311c6218caf108a0ebc42985430a7e1394274864082873c346bf8eb0822b199c45081650b1205ec6db40a98282003407c86671142059405485890ede41b2054c667022a12440548023032104561068e38815302a472340f9801a199c0a080311e062fb436780f91c5a1624083908681f300c4333800d1e0601ac01181430282228484f86c71f7600f407c410785ae01cc12b801f0bfe445c055c2e1068620741d2922f048d02a605480e1007a122c77783ff1d7502a66e38dcf1b920054054400d836600340a08115020e007c3338669114202ac8488191215502ae0ac844904ae009c018800f047605a4039805b02e2151c41f908f01b202ac427416991b6112400f88a1006217fc3d783430b9636a43e48181211d041e224866700622fb4843837900e63da42ff81f70686041c84d41158282003400f8667022a05e42c5906d00e605a20bcc0310b1641ca08ac01f114204540b286671d22064475040f982ca3a5a006c667001a13dc5dc846d0ace11cc07c865109ee33bc3ac8e1c81f3199c0188cef1c5900363338141114200340bc815901f242f42a38e391c4a01cc657419180e6350a07cc667114203e40b2817b9d2234d475040f982f20564333815f1c4a03e46db41798cce05e40bd80e1007a41b44bc8faa82f705e4333858b1c3905e633381651d1646d412d400d8cce05040188115001a38b208ac66702ca06c207cc6cf00eb13440ae400d80ea2284018800f007a003402b8217218e045405d909f1ede2004150876701f102ee087800d00ea170c1d980ba82d3228433381a0816712040b0819108be0e6434584870165050600780a30366199c007803121723fe47f983791e62009441085bd1142050201fc00f007d059e007814082cb019411f8243048a0aa45ff415d905a205c15488b903d5045645090871ebe171484640bb8176072c0d282c30fea0a844378114829316f40eb410586a609cc11940e784ea2f442478105073a19e2072c0671aa103762de85d8813b0c5c17f400f9142003a02dc3791ec1003e02d86c90f76003a02dc00f006208ec3348667013a0aec3408165029603748958c1700b6427206ec00f0d0220dc8958576813b07440078687036e02745bc86670cd200c411d895502922a9478590a7215642742a4811a813b027408c40bf8c8618a40f2813880b7003c05f866701ba1d4403887af02f6016a06ec6671f7e059c0ae409d80fe0adc11d83c301ba33dc0ff80e7055e027428380e501e9039e1e1812300fe0adc330828f13de039c1c0416780b2019c72e4165857602620a5c3c31781046604382b70d0e037451982af0566)))) (q (q (ReplayFast.packedGroup 6 0x34c16980f7004d03b600d8b7a81cf041436483bf039200aa06fc80d0065035e06c84bd027a39ca067c1711f8e4622031c343147214f40c780631ce6033c1a891aa819f00743d187c10f521f7c890886d060e2f8c88282a1057212dc06c900f21b6065c923406380c60b22054c2a1031a033c5db80a9078a40d2067c4b7054203640388449201e033c2dc8e0101ae0344073854b01bd039e22480d900e212dc2dc8e0101ae0344019902f0cca40cc1bc88db1b523cf41a1844a81bf01c40fb83471e7a34341bc88c92066228481a902f0766082a06bcd0915e248841a191ab1472317a067d00f01b2009c817836109d6195c450903481532edc1d284b71f22036403880a9004e10c4064c08b1e7902a609e80d121ea16e48198e011b4e0de401981f71e79022e1bc8be4810b002406888131ce500360068658808b022c042804501b203a40548187201502a628f809f01c212046fd80a9006603b480a80c91e6e00748c4856b24a6350c87c88b106b248ea064c0e11bf61204237846d0f8e159c2708f8b16c60dfc80b83c7004d02a60708dfb0a920d1c51c8f37152e2fda022c16b008a00ca042c1d1010a37ec054900b0366009c030801b09fe05ac01940a98902005c5b040858d06067406c40458062403c2a480850ace450c43e90f9181a43fc2c18f37008a018c876918906860d1c6fd8bd11f9502162c88bb91bf6009c00d80610062403c86f84ff20150116896804507ba402a022c031201e06cc013802100c219fc0a34033a06e032470280a9022e404c019802708f60ecc0674033806240c401980d9008a39dc21b901f09ee2ee4236856723562c6a022c03301b203247028117202601147ea82f5010900ce0228fd50192381405480312062045c80985bf01ae39dc01987c7203d00ce090878b006604c206bc0a9006240c408b901300de162c80f91ab195e033e450903e81930324070901e819300c481880451faa045c8098159019203643c38e770552033c01386250cca3d04155903c819f032455680d8819300c4818897901533e540648f41019e035c08b901301be02a406c8073006240c43d490f9235619948ce903d127640fa054c5890151037e06780151f2a03247a080d700ee045c8098123032a009c035912101be10dc06c40d7803a00f470240cf81923d047ca80451faa045c8098e770552033c312802701ae00747028031042603645f0812306861d6c80f91ab0c0d035e08b9013008a3f5473b82a900ca165486040cf9cee02a408b9013008a3f5415480c91e823e543128027006240c408b90131cee0aa403281230d9e0654614801d1c0a0044677901f09ee033a064c379015101160228665127640f2060c027004209fa022c125008a009c81f81172026030406c80c9203e05640cf92211ced032606080d9008a009c00b8665207a05141bc81951c0a3d042bd8f9481830114042c1b3004d01160928117202601ac81f851f0182011406c84eb23562f22022c0c1203e40fc02281d11c0901160ac811720260b740358d391a6e006c07c87af1ea60f4444383a5075e0ecc7ca808500f616240c58e77207a3d0406b82a502a6492c27684e70089030681f81172026005c0738e05003603047a983b301923e52073c51f01cd045e08d81371f2a0ff404183c3006204ec7a08141004e230408b804a828304dc7ca83fd207e00c4818811b01b216f409180830282407c81f8031206203642de87cf019e47047024141806240c407087cf1c0904ee08d80d90276009c0368021006240c409b8f9507fa350c81f413b806240c409b8f9507fa40fc08d80d90b7a065409d8e7700ce31ac00e8e050022033c80f413b826e0f6c7ca4137826e407c08d80d900e200c481881590b7e04ec73b8079005a46ac657903e827712f40ab921916a104de018811b01b21f1c8184125806240c208ec5bd0935046e81b8b790151036608d80ab815604747e740ab843e02ac80c80e10a220492055c11d1f9e151c0559029068e04dc06c88551bfd03660559029023a3f3c1a3848b0b22159c387850104a60f5a055c11d1f9e04ec02c80ab01b204da09dc11d1f9e04dc06c803d1ce216442b381610d92151c0ac852321f60574560411d906e406408e815b2051047608d811d201a050c3dd411d83a2056408e88391e76050409d902a828320dc80c81d1153205640b1811d02821ebc2e5902882c72b04895415b806240940a0c837203205640a08c16824b049460b40ab806202ac812413b95321b8209bc8391e75036654d8031204a056406c8dff043e11242a3884f06460d0c2398861190a114a08dc031204902ae0ad86c9026e40ac1bc8f3b0a8e02ac013802102361d54816413782763cec2a3815b0d92492c44380ab026d056e814854502b2172c3f1813b1e76248c0138347217a43b473840ab82b242f473880a7201a057487d85910ace148c68280ab2059050e3678c16826f248c013411d84fa03a4035801302390496367866306f23cec54c8fcf0d9e096c00a8e7102b62b0208ed0bb004d040670090bd1ce503ae00791bf1c0100860108025004d0126131924502c6485201ad22504c60dbc1564027804e3b5c0a1811d1db200d477180271dae05940244035804e3b5c0188edb0a8e047476c80eb1d6e09242df85b7006a012445f8473182503ae08e8ed9031a) (q (ReplayFast.packedGroup 6 0x62201dc00722ed002e003800a805b001c19f400d801a00b40dc902f0d0e00ea029c155010e1a1c1e6829c807719948959032805b042c023400d801a147c0858008801b001c03c8087005a01440298955004e0f0c1d2868702c200cc2a284ef09e2162455285c100d2211c0b78c4913a6459423984b70ebe033406a846f02aa07ec006803b0d460a2c4a24053800e1114150806f003201e40438687005a108402886c90d9e00cc02980ab08b62064112822904a60d0c0368c2122f20e5c5529163108d02ae003807908421b240198087088a06b418a82a100de0064343845b103208a41a1806d06e20d9c15f80ae80a711140d68315054201bc00c895500a602ac114834306e20bfa055c00708421b240198079010e1a1c40c845a80a7001c21086c900661114150806f0032041c029407987ba03e2037c007010e09f410f884b008101862c48aa480a300c4001c051000620dc7ec400380a20184013800301c23822030c051206a01bc055901680a3408c81a854700c2036402880788167001c3c3406f8ae239ec3ac90df09e613e42b380b30066197444e405180a242bc1bc904080a300c481a854703861b3c02880b101b10146037803100a240d203ec031109d007e450801e809701f402540c1801e036205dc0070445025e00389ec80db001c19c40558f961c8a001c003202e02ac0364003818e01b400180551cf615cc0f0406d8036018406c806d006240d481180f707de39ec028c051084e3e62042c6c90065018681d86650b12410202ac007010a00c4001802701c23824055848123c602ec80b84b701b207842668e7a8007009c00280150022005c73d8e0900aa3f6400380610006439407f80ab0eb2405c27082a91026036c04b83a503ce072c0e681bf1f3102ee81a80bb00aa300441140bba06a15c473d85bf017621cc60085e4817707340559017055201cc3e587f90f62025c0d181bd01fa079c169855501e502ae018903503862a5c7a280e107ba036413e809d012a39ec033883701c5027641b8394812b001c26d408597de3e6203cc0e51cf501c60038bee80df001c7a2849f003a42f47044051944201cc1ed9016808301440208071003201bc003922100fe06742a38079096e2f6c305875f074a276c0168e7a80f325a472c81ef05be39ea038c2bb003101be4aa80d88083028c15d80a3004e01bc038804101b201b400d87af110e21cc602807903de021425e842f036a40ea042ca731cf501e606c8e59085e3e4a020c02700e2006c34380872366111404e8119236201040a3803280e301c406c80072366111404e83a50bea36c40188443023246c47048ddd2356177a038c1d11b6212f434085470296359c6ee406f800e028c03c91c280a303e4026c04d020a3ce2026c00701b2402c018901b009a01e48e08dfd003a28941ed8f8c809b001c06c8e6f00ce00c480d804d004200744358dfd0f6a113a026c0d91cde019c018901b00a23e341fe804c80a300c4512901a809b1ed4635400780a205640268007023e14443654051809a001c08f866714dd013608f80070236049c62f815900a1003605383d2800f046c0268007024e40bc0068ad4809b049c003800d17d9001e037811b010a048c03880ab00ae1f1c037804d023605640038127020619946d39020810b0b54003406f8a2201ba038c04d0d9244fc003406f82b215dc0378681000d01be406804d82b21444026800700c70c342bb404d8a22056408d8123024e46ac7c6800d2042492c87c80f9015601c44bc91891bf900361868007824e001c062804d02b20034093851102060c74288800d009a0564031893b2045018e091804d02b200342888f8d00c639bc0e6900b024e001c2e083b30402177c7e691ab06a22fac161406380c6038400681270206048c0268159001a3e34805811f1e72021406c85bf00de018c06080bb204619f4895831c810b049c0424063809a0564006811f0246049c288900b1f1a3ce403180d9010b49d405a84e1004e28f40814063824601340ac800d0a223e34805811f1e7237f400e8af510e601bc608882d23121fd42df80950a4e408c49d902080a3144479c404d801a049c08d8be5001a049c08d811f1e7a1fc408b8123009a008400e8e01225628bc0a2873d00a2406c068867d0cfe078c81a8cd301b239cc1d98552809b003408b811b0242094c09387f100de018c0688af50f5644844398817105a1fcc026808501bd018e0908253024e1fc4037811f1e7a001c0928e0100c608e468487a3054239cc3e08805113e07345469035096e033c239853d08be0452092c2750243049c3f8806f023e3cf409080d12256014457a87ab224221cc41687f3010901460378021003a380433e867f206a036402880bb1ce5021633e867f206a03641d980950109048609387f100de047c79e8007046e018c0e88e008237049c5698008822f00340938007201e03160e28008814b2284182400d8a22008c0078127094a228408f81270046053c0128123022e41347cd9045001a1704772806903d20b8c05280c50f4604ac09788170fca05341208226822f008c0938159177904161bc853681f30f242c4902081ef40d42a3902281c700cc2a4803301c6380c6fd8665061a381a071c0e3003103d60e5880e81a700c407a808f08da11c428d87fe8137138404d828501fa) (ReplayFast.packedGroup 6 0x6e017802d0042006c01580a3015603142a38fdd01ca398a015c031004211240178041001e00ac2ad805d018a009c01685472022303417d83791e6e07440ea80931bf6060c1a18a3902e2273c35480cb13fa22dc47a4041838a00be01680210a8e00bc007801300ba01040728e8101a200d44508665008d0106017800f002601741319215248a104402080b103660bf436082c50dce08ca020ca4d009d00be00d8042805b00c400d8fdf001e403c01a8031005a3d2c010844900363f7c007900f01a2097c82c82c70ab607441318049248a383c0c1834d0f9a05c411989d513fe0fcc200402d8062006c7ef800f00da403a010c021005e1994016900b01a2412a017c0310036008404f8837208d00b6018801b106e027a010c08d003700c400d821f0012044a00dc02d00360082016c031005a087c0048659001900b601880e1043e0024006866700423034708809d20be437c12b80bc804300c410f8009177a003200dc01b20a200c410f80090cce003200dc0310036087c0048870803700c410f8009001a345c0188547043e002400680e5004a109c333805700360b7c65f919d096e125443f887d102e1f0487f8e810a8e01dc06d8e110062087c004800d04ae05c4884852102660a8407e87d0803700c410f8009014a0036006802d0036007633f912b0f35006e006801d004202cc05a8437130a009c07c85ab00d61f24383801b00530de42fe401d801a0014089400d801a008406c802d000a0074736801500e2194c7c5401d805e008406c8041003a016c6009122803b00b4022801d003600a42b88e4b06f21e6a022c02d000a01445098045090637ea028c0e11b61011603980211426030c00a80c509061d5429e802700a22f2430984eb243d00be010804100660e9c06c400d81b20084002800d006600bc80580410a8a29fc1a386ad010a125405b402f801a00cc06c802100e6228402885bd068e15242bf86ad1062021443e8c1321fe122c09a802f1bf9003606c802d0042003403988a100a216f40428e6f203a011479c8379063901162de8825005201e43e18dfc801b008406c802d000a087c8058e6d0082228453f808508e6017c06d8c0d001a0c8a01bc031006e12d4084402d804200b40028044805b0084029804100ca0aa402980d9005a0082020c0d90b7a0102029c67f004222840b0808100a10086018802101b200f62c48be4804300c4010901b0b1600c401e8f3d0042406c029801d00a9014e0188e730062001480782a900e601fa01ec0310115008601880c9006200148078073089201d4739805300ee036c700803d006640bc010844b0686199403e903280a700c48178005201e087c450805100ea124402b8cd3076619943a6903300520de40798f3d003a00c401e80330d920084002900f00e601d47398491015201ba01ec031000a403c039821f00ea39cc248902f0cca40cc1bc8f3d03ee3804079803d00a6015a010c031000a403c039803100ea39cc06480311806008400e8e0080eb01d425e82a90d921a6401940858a8e0e12016c5db0f0600cc364802c804301e40108c02805b205c4168229005a0a1a040c0330552165c1a385db0a9246843a0850c80ff43040378347010901b61ba924480cf2bec5b88bb880c31d648ae90de80bb00c4002900f008a39b202dc491000a03a42b88b3680a700c401388b500072284001402d86860e94016404d80b6305a023d0691d06037483240298052009a020c8a100a1005e002800f0d0e005c051803107ba0204056401792aa001411d84a90d0e25f400b91b3088a0ef417f831b02fe014c306869e802f01040d68017066602c200bc041035a005c19680b0802f001411d84a90082043c21582b501be0a8400b80cf0cce001411d8089008e04a40b6848b04f20172023c005047602240238af908a2057a023c00504760182020c2b5000a003c11d828b05fe3084063806c802f001411d84a90112021c3438a3307860abc15a905501c500361b4873301a9002e3338005800a005c0064005800a002c00683cf04be0adc05782ef077a0f641168298802f0714005400d808e002e00680d90082005c005805704fa019c34b804c80cf010400680170016015c3e380d88017005c00c800d01b209f41fe80510016013403384bd0d020f6c895879080cf003406c82df0081002e1fe8083001600c404a806708b211b422e81390df62e7a033c00d01b201041fe80510b7a1a04053852b006501560708e00808300c4817830d15a900e61e180d31182012c27c8516802f09f410f8017106e010200bc031001a036413e902f027a39cc01c8017009a035c033802700fe01a4075801d1e7a015440d809115a9015600e8f3d235603ec22a85ab10b2217c3e287e300aa28ec07a8f9080cf036400d842f1c0221a486780ef0219005e018801700d2002c013802100363cf470080ef014100e6018813d1ce6003406c8067205e039c00b8069004e1ebc4398a83096e00e2073c031027a39cc00680d904fa17c40264007800e039a03ac00700e903ae00380ea806b001c01a40f3800e0402071c0071015037e003846881b7001c8e040d5800e103a068c0070439028600380a08127001c04940cf800e490a066c00723b100ae003802a818f001c8fb40c5800e42ea055c00723f101e600390bc80df001c6144069800e))) (q (ReplayFast.packedGroup 5 0x39bc032901b20461ed400b882d11920a243a282d30ebe0064440888721f21fcc4368b4d2312054424e80271e7243ac7c64019801e15fc8ce81af0065005e00080312046406c6fe80d91cde01943fb90fb059e30440a8894b004e3ce47c68567006d004600780f8800f031401340038016001c018800f0005001e00580110062003c003803d018100561a880cc8023002c2a3800701820044000801507d2007200ac00f00ce074400a85230ace15e40008027157e2d340148706802b00040e8800f004e221c55f8b4d0e0e062c6ee4011800e01ec0604007800e00040398cbe800f0004018800f00e6124439d80070ab646ac0088f91025a334c07d87fb1ce60b340548b3480230004018800f000e46ac019807300220d0c00a8e73006201dc00788b301d628e479e4015800200c425e80fb08aa210442c885b216e2244372874103321ad48174011800200c400780731a1239cc25e84551082215c42c87c10f8a42dc018800109c2003c73980110542026a008c031001e07447008e73047208cc129827108da1d8c239878d01da3cf435c8026800f00c40078af106a239cc06683a50ade3e44000803106a203341d2800f15e239cc25e807323720a1c15080068017001401880090031001601180018036002c002800100c5002e018801b000a228400b800b00220054327864708fa177404a889b15d6007c2b38021027244e40174021801e015c0bb814907fe04fc44140158036002c0108011000a003c03480150902005c11d86812256009402b83ff182d00960188017114200e437d80428043005c0304011802e004424180690505002e010801a8003006c0158005114200b4000803b001600c4334866717da32fc855400b800a199c0128379001600c47b4400b800a0de40128001114232fc0058f74807700140168025002e08ec333804c805b005c016803f008200ec1bc80bb0be21e64002404180760de4022403b808e010402280bb00920d0c01d80cf077a0da40888047017605dc50b404980b200142a381850f79011e02080450d9e001400783c30ac2025c0238da706ad011e1e1808307d60fb48c0896b0a0e33ba022cc0f0009010618680bb000a003c11d8a2500ae020c0208661008610a4219879f0702185a021c0310082198415783c30106038c05f870d01e2316a020c3c30106001411d828f012e1f741c0403f8062001433380bb210e00c400286670be23a5a017c083000a08ec30b85610fba19840a585fb055d00b6002830d02bd00ae00d8681002e0014010912b0056095c00286690cce228411d8c17215605842de86ad214d00ae01f800480430c340188bed0009) (q (ReplayFast.packedGroup 3 0xe00180310011000e10f8001800220dc00540018016000401a80d104be098c90a924501720dbc10c8173069a08ca000c0010062002c007800320360044009807b059a342406c834300e62bc401991ab000e3e344508077204615fc08e887d096e43fc34d400780620004007801115e246ac03d80d900260b3480d85b7110e02646fe8b4d000d00460e880310002003c00880d91cde019400b83a5002a220444390f910da228481187b5076612747c684e1000200c46fe8e6f00ca2d348c480271e722304025808f0a2d0056018800f074a0054019801101b2406c2bf88a12045005e00888a1006200040078dfd01b2) (ReplayFast.packedGroup 0 0x14001800d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38798 : (runProg 6 (evenMask 217) (s38798,get4 s38798 0) p38798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38798 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R Z7562 u119 119),(R u1 Z8 1)⟩,⟨Z765,Z5040,Z765,Z765⟩,⟨(R u32 Z1578 32),Z5855,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6811,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7766,(R u65 Z233 65)⟩,⟨Z1050,Z5152,Z1050,Z1050⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6094,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6978 u119 119),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z356,Z4754,Z356,Z356⟩,⟨(R Z1200 u119 119),Z5304,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2039 48),Z6350,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,Z7150,Z2999,Z2999⟩⟩,⟨⟨Z600,Z4888,Z600,Z600⟩,⟨Z1411,Z5618,Z1411,Z1411⟩,⟨(R u99 Z2233 99),Z6622,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3234,Z7403,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3514,Z7595,(R u1 Z99 1)⟩,⟨Z894,Z5067,Z894,Z894⟩,⟨(R u32 Z1633 32),(R Z5938 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z6847,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z277,Z3828,Z7830,Z277⟩,⟨Z1095,Z5190,Z1095,Z1095⟩,⟨Z1901,(R Z6153 u119 119),Z1901,Z1901⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7033 u119 119),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1244 96),Z5417,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6398,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3049 u115 115),(R Z7303 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z639 u9 9),Z4919,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1457 96),Z5686,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z6692 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3578,Z7632,(R Z164 u2 2)⟩,⟨(R u51 Z945 51),Z5095,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1655 96),Z6004,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6887,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨(R u118 Z1131 118),Z5233,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1948 u54 54),Z6246,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7079,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z520,Z4817,Z520,Z520⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5508,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u10 Z2140 10),Z6446,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3115,Z7329,Z3115,Z3115⟩⟩,⟨⟨Z666,Z4956,Z666,Z666⟩,⟨Z1506,Z5731,Z1506,Z1506⟩,⟨Z2314,Z6734,Z2314,Z2314⟩,⟨Z3352,(R Z7484 u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3654,(R Z7683 u119 119),(R u1 Z195 1)⟩,⟨Z1018,Z5124,Z1018,Z1018⟩,⟨(R Z1760 u97 97),Z6046,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z4733,Z329,Z329⟩,⟨Z1166,Z5266,Z1166,Z1166⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),Z7105,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z551,Z4858,Z551,Z551⟩,⟨(R Z1381 u25 25),Z5563,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2186 u74 74),Z6540,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3165,(R Z7373 u119 119),Z3165,Z3165⟩⟩,⟨⟨(R Z720 u74 74),Z5005,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6783,Z2344,Z2344⟩,⟨Z3418,(R Z7508 u119 119),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,Z7566,(R u65 Z28 65)⟩,⟨Z774,Z5050,Z774,Z774⟩,⟨(R u96 Z1599 96),Z5864,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6817,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z244,Z3708,Z7800,Z244⟩,⟨(R (R Z1068 u17 17) u53 53),Z5160,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u99 Z1853 99),Z6108,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u118 Z2762 118),Z6994,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z377,Z4760,Z377,Z377⟩,⟨(R u32 Z1212 32),Z5318,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z6364,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3016 51),(R Z7167 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z616,Z4900,Z616,Z616⟩,⟨(R u32 Z1426 32),Z5636,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6637 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3261 u119 119),Z7410,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z146,Z3521,Z7609,Z146⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5071,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5956,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z6861,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z284,Z3832,(R Z7850 u119 119),Z284⟩,⟨Z1101,Z5197,Z1101,Z1101⟩,⟨Z1911,Z6158,Z1911,Z1911⟩,⟨(R u51 Z2794 51),Z7055,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 Z471 10),Z4784,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1283 89),Z5459,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2110,Z6410,Z2110,Z2110⟩,⟨Z3075,Z7308,Z3075,Z3075⟩⟩,⟨⟨Z647,Z4923,Z647,Z647⟩,⟨Z1475,Z5700,Z1475,Z1475⟩,⟨(R u112 Z2287 112),Z6704,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,Z7446,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z181,Z3615,Z7649,Z181⟩,⟨Z967,Z5105,Z967,Z967⟩,⟨Z1712,(R Z6016 u119 119),Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z6899,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z302,Z3871,Z302,Z302⟩,⟨Z1138,Z5240,Z1138,Z1138⟩,⟨Z1955,Z6266,Z1955,Z1955⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7085,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z530,Z4822,Z530,Z530⟩,⟨(R u89 Z1335 89),Z5531,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u10 Z2146 10),Z6462,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3132,Z7335,Z3132,Z3132⟩⟩,⟨⟨Z670,Z4965,Z670,Z670⟩,⟨Z1512,Z5738,Z1512,Z1512⟩,⟨Z2328,Z6740,Z2328,Z2328⟩,⟨Z3378,Z7488,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3661,Z7687,(R u1 Z205 1)⟩,⟨Z1023,Z5133,Z1023,Z1023⟩,⟨(R u99 Z1796 99),Z6054,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6957,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z336,Z4737,Z336,Z336⟩,⟨Z1175,Z5272,Z1175,Z1175⟩,⟨Z1992,Z6318,Z1992,Z1992⟩,⟨Z2978,(R Z7114 u119 119),Z2978,Z2978⟩⟩,⟨⟨(R Z560 u67 67),Z4863,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u89 Z1390 89),Z5577,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2199,Z6558,Z2199,Z2199⟩,⟨Z3181,(R Z7379 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z735,Z5015,Z735,Z735⟩,⟨(R u96 Z1549 96),Z5815,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z6791,Z2348,Z2348⟩,⟨Z3430,Z7524,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7574 u119 119),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5058,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z5871,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6825 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z262,Z3760,(R Z7813 u119 119),Z262⟩,⟨Z1077,Z5175,Z1077,Z1077⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u118 Z2769 118),(R Z7012 u119 119),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z385,Z4768,Z385,Z385⟩,⟨(R u32 Z1219 32),Z5342,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6376,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3029,Z7171,Z3029,Z3029⟩⟩,⟨⟨Z621,Z4905,Z621,Z621⟩,⟨(R u96 Z1440 96),Z5646,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z6642,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7416,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z150,Z3527,Z7615,Z150⟩,⟨Z926,Z5077,Z926,Z926⟩,⟨(R u96 Z1647 96),Z5970,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6867,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1121 u54 54),Z5211,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1920 u97 97),Z6166,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u51 Z2804 51),(R Z7064 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4799,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u89 Z1292 89),Z5474,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2125,Z6422,Z2125,Z2125⟩,⟨(R u116 Z3086 116),(R Z7316 u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨Z1482,Z5707,Z1482,Z1482⟩,⟨Z2304,Z6718,Z2304,Z2304⟩,⟨Z3328,Z7452,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3619,(R Z7663 u119 119),Z186⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5110,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6024,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6925,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨Z1142,Z5253,Z1142,Z1142⟩,⟨Z1959,Z6286,Z1959,Z1959⟩,⟨(R u113 Z2936 113),Z7093,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4831,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1342 89),Z5538,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2167,(R Z6480 u119 119),Z2167,Z2167⟩,⟨Z3147,Z7342,Z3147,Z3147⟩⟩,⟨⟨Z679,Z4978,Z679,Z679⟩,⟨(R u32 Z1521 32),Z5744,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2334,Z6765,Z2334,Z2334⟩,⟨Z3392,Z7494,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3668,Z7747,(R u1 Z212 1)⟩,⟨(R u116 Z1028 116),Z5141,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6070,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2674 116),Z6963,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z346,Z4742,Z346,Z346⟩,⟨Z1186,Z5287,Z1186,Z1186⟩,⟨(R u99 Z2004 99),(R Z6334 u119 119),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2985,Z7130,Z2985,Z2985⟩⟩,⟨⟨(R u10 Z567 10),Z4868,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u89 Z1398 89),Z5582,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u99 Z2223 99),Z6566,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u118 Z3201 118),(R Z7392 u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z739,Z5022,Z739,Z739⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6796,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,Z7539,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3496,Z7589,(R Z87 u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5063,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z5883,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6840,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3764,Z7817,(R Z269 u2 2)⟩,⟨(R Z1089 u81 81),Z5184,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6130,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z7019,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨(R u96 Z1235 96),Z5363,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6392,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,Z7295,Z3041,Z3041⟩⟩,⟨⟨Z632,Z4911,Z632,Z632⟩,⟨(R u96 Z1450 96),Z5671,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6649,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7422,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3536,(R Z7628 u119 119),Z160⟩,⟨(R (R Z934 u81 81) u114 114),Z5091,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5990,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z6880 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1127,Z5227,Z1127,Z1127⟩,⟨Z1925,Z6238,Z1925,Z1925⟩,⟨(R Z2864 u54 54),Z7070,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z512,Z4806,Z512,Z512⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5501,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2134 u97 97),Z6439,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3101,Z7322,Z3101,Z3101⟩⟩,⟨⟨Z660,Z4941,Z660,Z660⟩,⟨(R u89 Z1498 89),Z5724,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2310,Z6728,Z2310,Z2310⟩,⟨Z3337,Z7466,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3635,Z7670,(R Z190 u67 67)⟩,⟨(R Z1014 u52 52),Z5116,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1751,Z6038,Z1751,Z1751⟩,⟨(R u112 Z2483 112),Z6933,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨Z1161,Z5262,Z1161,Z1161⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨Z2958,Z7099,Z2958,Z2958⟩⟩,⟨⟨Z542,Z4848,Z542,Z542⟩,⟨Z1360,Z5558,Z1360,Z1360⟩,⟨Z2179,Z6488,Z2179,Z2179⟩,⟨Z3155,Z7359,Z3155,Z3155⟩⟩,⟨⟨Z706,Z4989,Z706,Z706⟩,⟨(R u32 Z1531 32),Z5749,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6777,Z2340,Z2340⟩,⟨Z3397,Z7500,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3677,Z7753,(R u65 Z226 65)⟩,⟨(R u116 Z1035 116),Z5146,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z6086 u119 119),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6969,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z4750,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1196 u119 119),Z5291,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u99 Z2021 99),Z6342,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z2994 u114 114),Z7136,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z574,Z4878,Z574,Z574⟩,⟨(R u89 Z1402 89),Z5586,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2228,(R Z6614 u119 119),Z2228,Z2228⟩,⟨Z3222,Z7397,Z3222,Z3222⟩⟩,⟨⟨Z748,Z5036,Z748,Z748⟩,⟨(R u32 Z1574 32),Z5836,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z6805,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3449,(R Z7548 u119 119),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3456,(R Z7563 u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z771,Z5041,Z771,Z771⟩,⟨(R u32 Z1580 32),Z5856,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z6814 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7767,(R u65 Z237 65)⟩,⟨(R Z1063 u17 17),Z5154,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u99 Z1848 99),Z6098,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2724 113),Z6980,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z359,Z4755,Z359,Z359⟩,⟨(R u32 Z1203 32),Z5305,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z6354,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z3004 51),(R Z7154 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z612 u74 74),Z4893,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2235 99),Z6624,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3235,Z7404,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,Z7596,(R u1 Z100 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z5068,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5943,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6856,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z281,Z3829,Z7831,Z281⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨Z1905,(R Z6154 u119 119),Z1905,Z1905⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7035,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4781,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1245 96),Z5422,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6400,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),Z7305,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z640 u9 9),Z4920,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1458 96),Z5688,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z6694 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,Z7432,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3589,Z7644,(R Z165 u2 2)⟩,⟨(R u51 Z946 51),Z5097,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1656 96),(R Z6013 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z6888,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1133,Z5234,Z1133,Z1133⟩,⟨(R Z1950 u54 54),Z6248,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2921 113),Z7080,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z521,Z4818,Z521,Z521⟩,⟨Z1307,Z5511,Z1307,Z1307⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z3121,Z7330,Z3121,Z3121⟩⟩,⟨⟨Z667,Z4957,Z667,Z667⟩,⟨(R u89 Z1509 89),Z5733,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2315,Z6735,Z2315,Z2315⟩,⟨Z3372,(R Z7485 u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3656,(R Z7684 u119 119),(R u1 Z199 1)⟩,⟨(R u116 Z1019 116),Z5125,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6048,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6947,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z330,Z4734,Z330,Z330⟩,⟨Z1167,Z5267,Z1167,Z1167⟩,⟨Z1980,Z6304,Z1980,Z1980⟩,⟨(R (R Z2970 u50 50) u57 57),Z7106,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z554,Z4859,Z554,Z554⟩,⟨(R Z1382 u25 25),Z5564,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2187 u74 74),Z6542,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3168,Z7374,Z3168,Z3168⟩⟩,⟨⟨Z721,Z5007,Z721,Z721⟩,⟨(R u96 Z1546 96),Z5795,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,Z6785,Z2345,Z2345⟩,⟨Z3420,Z7510,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3465,Z7568,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z775,Z5053,Z775,Z775⟩,⟨(R u96 Z1600 96),Z5865,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6819,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z247,Z3756,Z7801,Z247⟩,⟨Z1070,Z5164,Z1070,Z1070⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6110,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u118 Z2763 118),(R Z6997 u119 119),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z378,Z4761,Z378,Z378⟩,⟨(R u32 Z1215 32),Z5322,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6370,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3017 51),(R Z7168 u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z617 u74 74),Z4902,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1430 32),Z5637,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6638 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3262 u119 119),Z7411,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z147,Z3522,Z7610,Z147⟩,⟨Z920,Z5072,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z6862,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z285,Z3847,(R Z7851 u119 119),Z285⟩,⟨Z1103,Z5198,Z1103,Z1103⟩,⟨Z1917,Z6160,Z1917,Z1917⟩,⟨Z2795,Z7056,Z2795,Z2795⟩⟩,⟨⟨(R u10 Z472 10),Z4785,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1284 89),Z5463,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2113,Z6412,Z2113,Z2113⟩,⟨(R Z3077 u52 52),Z7310,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z648,Z4926,Z648,Z648⟩,⟨Z1476,Z5701,Z1476,Z1476⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,⟨Z3325,(R Z7449 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z183,Z3616,Z7650,Z183⟩,⟨(R (R Z984 u81 81) u115 115),Z5106,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u112 Z2476 112),Z6919,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z303,Z3872,Z303,Z303⟩,⟨(R u118 Z1139 118),Z5242,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1956 118),(R Z6278 u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2930 113),Z7087,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z531,Z4823,Z531,Z531⟩,⟨(R u89 Z1337 89),Z5534,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u10 Z2156 10),Z6464,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3138,Z7336,Z3138,Z3138⟩⟩,⟨⟨Z671,Z4969,Z671,Z671⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨Z2330,(R Z6744 u119 119),Z2330,Z2330⟩,⟨Z3380,Z7489,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3663,Z7741,(R u1 Z206 1)⟩,⟨(R u116 Z1024 116),Z5137,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6056,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u116 Z2671 116),Z6958,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z340,Z4738,Z340,Z340⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨Z1993,Z6320,Z1993,Z1993⟩,⟨Z2979,Z7116,Z2979,Z2979⟩⟩,⟨⟨(R Z562 u67 67),Z4865,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1394,Z5579,Z1394,Z1394⟩,⟨Z2205,Z6560,Z2205,Z2205⟩,⟨(R Z3182 u54 54),Z7380,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z736,Z5016,Z736,Z736⟩,⟨(R u96 Z1556 96),Z5816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6792,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3433,(R Z7527 u119 119),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3491,Z7575,(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5059,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5872,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6826,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z263,Z3761,(R Z7814 u119 119),Z263⟩,⟨Z1082,Z5176,Z1082,Z1082⟩,⟨Z1873,Z6120,Z1873,Z1873⟩,⟨(R u118 Z2770 118),Z7014,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z392,Z4769,Z392,Z392⟩,⟨(R u32 Z1221 32),Z5345,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z6386 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,Z7172,Z3031,Z3031⟩⟩,⟨⟨Z622,Z4906,Z622,Z622⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6644,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7419 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z151,Z3528,Z7616,Z151⟩,⟨(R (R Z931 u81 81) u114 114),Z5078,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5974,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),Z6868,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,⟨Z1122,Z5213,Z1122,Z1122⟩,⟨(R Z1922 u97 97),Z6168,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u51 Z2805 51),Z7066,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4803,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u89 Z1293 89),Z5480,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2130 u97 97),(R Z6434 u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u116 Z3087 116),Z7318,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨Z1486,Z5712,Z1486,Z1486⟩,⟨Z2305,Z6721,Z2305,Z2305⟩,⟨Z3331,Z7461,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3620,Z7665,Z187⟩,⟨Z989,Z5111,Z989,Z989⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6026,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6928 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6288,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7094,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4833,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨Z2168,Z6482,Z2168,Z2168⟩,⟨Z3152,Z7354,Z3152,Z3152⟩⟩,⟨⟨Z680,Z4981,Z680,Z680⟩,⟨(R u32 Z1522 32),Z5745,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,Z6766,Z2336,Z2336⟩,⟨Z3393,(R Z7497 u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3670,(R Z7750 u119 119),(R u1 Z213 1)⟩,⟨(R u116 Z1030 116),Z5143,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z6072,Z1818,Z1818⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6964,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z4743,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1188,Z5288,Z1188,Z1188⟩,⟨(R u99 Z2010 99),(R Z6336 u119 119),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2988,(R Z7133 u119 119),Z2988,Z2988⟩⟩,⟨⟨(R u10 Z568 10),Z4869,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u89 Z1399 89),Z5583,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u99 Z2224 99),Z6568,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u118 Z3202 118),(R Z7393 u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z740,Z5024,Z740,Z740⟩,⟨(R u96 Z1560 96),Z5832,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6799,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3445,(R Z7542 u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3498,Z7590,(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5064,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5895,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6841,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3823,(R Z7827 u119 119),(R Z270 u2 2)⟩,⟨(R Z1091 u81 81),Z5185,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6132,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z7020,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z405,Z4775,Z405,Z405⟩,⟨(R u96 Z1236 96),Z5368,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6394,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7297,Z3044,Z3044⟩⟩,⟨⟨Z633,Z4912,Z633,Z633⟩,⟨(R u96 Z1451 96),Z5675,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6650,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7424,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3538,(R Z7629 u119 119),Z161⟩,⟨Z936,Z5092,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5992,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6881,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨(R u118 Z1128 118),Z5230,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1929,Z6240,Z1929,Z1929⟩,⟨(R Z2865 u52 52),Z7072,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z517,Z4808,Z517,Z517⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5502,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2135 u97 97),Z6440,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,Z7324,Z3105,Z3105⟩⟩,⟨⟨Z663,Z4942,Z663,Z663⟩,⟨Z1500,Z5727,Z1500,Z1500⟩,⟨Z2311,Z6729,Z2311,Z2311⟩,⟨Z3339,(R Z7470 u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3637,Z7671,(R Z191 u67 67)⟩,⟨(R Z1015 u52 52),Z5117,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1753,Z6040,Z1753,Z1753⟩,⟨(R u112 Z2484 112),Z6934,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z322,Z3880,Z322,Z322⟩,⟨Z1162,Z5263,Z1162,Z1162⟩,⟨(R u118 Z1969 118),Z6296,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2959,Z7100,Z2959,Z2959⟩⟩,⟨⟨Z544,Z4849,Z544,Z544⟩,⟨Z1370,Z5559,Z1370,Z1370⟩,⟨Z2183,Z6490,Z2183,Z2183⟩,⟨Z3156,Z7360,Z3156,Z3156⟩⟩,⟨⟨Z707,Z4992,Z707,Z707⟩,⟨(R u32 Z1532 32),Z5751,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z6778,Z2341,Z2341⟩,⟨Z3399,Z7502,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3684,(R Z7763 u119 119),(R u65 Z227 65)⟩,⟨Z1036,Z5147,Z1036,Z1036⟩,⟨(R Z1844 u52 52),(R Z6088 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6970,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z4751,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1197 u119 119),Z5293,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2027 u119 119),Z6344,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2996 u114 114),Z7145,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u10 Z579 10),Z4880,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨(R u99 Z2229 99),(R Z6616 u119 119),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3225,Z7398,Z3225,Z3225⟩⟩,⟨⟨Z749,Z5037,Z749,Z749⟩,⟨(R u32 Z1575 32),Z5837,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z6806,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,Z7550,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7564,(R u65 Z20 65)⟩,⟨Z772,Z5042,Z772,Z772⟩,⟨(R u32 Z1581 32),Z5859,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6815,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,Z7768,(R u65 Z238 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5157,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6100,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u113 Z2725 113),Z6981,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨(R u32 Z1209 32),Z5306,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z6356,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,Z7155,Z3006,Z3006⟩⟩,⟨⟨(R Z613 u74 74),Z4896,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1420 32),Z5633,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,Z6626,Z2238,Z2238⟩,⟨(R Z3258 u119 119),(R Z7407 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,Z7605,(R u1 Z102 1)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5069,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5951,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R Z6859 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z282,Z3830,Z7832,Z282⟩,⟨Z1098,Z5192,Z1098,Z1098⟩,⟨Z1906,(R Z6155 u119 119),Z1906,Z1906⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7036,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4782,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1247 96),Z5424,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6402,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z7306,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z643 u9 9),Z4921,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z6696 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,Z7433,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z178,Z3613,Z7645,Z178⟩,⟨(R u51 Z955 51),Z5100,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1657 96),(R Z6014 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6893,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z299,Z3869,Z299,Z299⟩,⟨(R u118 Z1134 118),Z5236,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1951,Z6254,Z1951,Z1951⟩,⟨(R u113 Z2924 113),Z7082,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z522,Z4819,Z522,Z522⟩,⟨(R u10 Z1324 10),Z5520,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2144,Z6454,Z2144,Z2144⟩,⟨(R (R Z3130 u53 53) u57 57),Z7331,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z668,Z4959,Z668,Z668⟩,⟨(R u89 Z1510 89),Z5735,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2326,Z6736,Z2326,Z2326⟩,⟨Z3375,Z7486,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3658,Z7685,(R u1 Z200 1)⟩,⟨Z1021,Z5127,Z1021,Z1021⟩,⟨(R (R Z1762 u97 97) u114 114),Z6050,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6952,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z334,Z4735,Z334,Z334⟩,⟨Z1170,Z5270,Z1170,Z1170⟩,⟨Z1981,Z6310,Z1981,Z1981⟩,⟨(R (R Z2971 u50 50) u57 57),Z7108,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z4861,Z557,Z557⟩,⟨(R u89 Z1388 89),Z5565,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2188 u74 74),(R Z6554 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3179 u54 54),Z7375,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z5012,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5810,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,Z6786,Z2346,Z2346⟩,⟨Z3424,Z7511,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3467,Z7570,(R u65 Z62 65)⟩,⟨Z777,Z5056,Z777,Z777⟩,⟨(R u96 Z1601 96),Z5868,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6821,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z249,Z3758,Z7802,Z249⟩,⟨Z1071,Z5167,Z1071,Z1071⟩,⟨Z1859,Z6112,Z1859,Z1859⟩,⟨(R u118 Z2764 118),Z6999,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z379,Z4763,Z379,Z379⟩,⟨(R u32 Z1216 32),Z5332,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6372,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3026,(R Z7169 u119 119),Z3026,Z3026⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨(R u32 Z1431 32),Z5638,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6639 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,Z7413,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3524,Z7611,Z148⟩,⟨Z921,Z5073,Z921,Z921⟩,⟨(R u96 Z1645 96),Z5966,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z6865 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z286,Z3848,Z7852,Z286⟩,⟨Z1116,Z5203,Z1116,Z1116⟩,⟨(R Z1918 u97 97),Z6162,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2796,Z7058,Z2796,Z2796⟩⟩,⟨⟨(R u10 Z475 10),Z4790,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 Z1287 89),Z5464,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2115,Z6418,Z2115,Z2115⟩,⟨(R Z3078 u52 52),Z7312,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z650,Z4927,Z650,Z650⟩,⟨Z1480,Z5704,Z1480,Z1480⟩,⟨Z2302,Z6710,Z2302,Z2302⟩,⟨Z3326,Z7450,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3617,Z7651,Z184⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5107,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6020,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6922,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨(R u118 Z1140 118),Z5247,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1957,(R Z6280 u119 119),Z1957,Z1957⟩,⟨(R u113 Z2933 113),Z7088,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4825,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u89 Z1338 89),Z5535,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2157,Z6466,Z2157,Z2157⟩,⟨Z3141,(R Z7339 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u10 Z676 10),Z4971,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1519,Z5742,Z1519,Z1519⟩,⟨Z2332,Z6746,Z2332,Z2332⟩,⟨Z3384,Z7491,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3665,(R Z7744 u119 119),(R u1 Z207 1)⟩,⟨(R u116 Z1025 116),Z5138,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6062,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2672 116),Z6959,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z341,Z4740,Z341,Z341⟩,⟨Z1180,Z5277,Z1180,Z1180⟩,⟨Z1997,Z6322,Z1997,Z1997⟩,⟨Z2982,Z7117,Z2982,Z2982⟩⟩,⟨⟨(R Z563 u67 67),Z4866,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1395,Z5580,Z1395,Z1395⟩,⟨Z2208,Z6562,Z2208,Z2208⟩,⟨(R Z3184 u54 54),Z7381,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z737,Z5019,Z737,Z737⟩,⟨(R u96 Z1557 96),Z5828,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z6793,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,Z7529,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3493,Z7576,(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5060,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z5875,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z6827,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z267,Z3762,Z7815,Z267⟩,⟨Z1083,Z5178,Z1083,Z1083⟩,⟨Z1880,Z6122,Z1880,Z1880⟩,⟨(R u118 Z2774 118),Z7015,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z401,Z4771,Z401,Z401⟩,⟨(R u96 Z1229 96),Z5353,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R Z6388 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z7293,Z3032,Z3032⟩⟩,⟨⟨Z627,Z4908,Z627,Z627⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z6646,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7420,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3531,Z7617,Z158⟩,⟨(R (R Z932 u81 81) u114 114),Z5083,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z6878 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,⟨(R u118 Z1125 118),Z5217,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1923 u97 97),Z6234,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u51 Z2806 51),Z7068,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4804,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u89 Z1296 89),Z5489,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2131 u97 97),(R Z6436 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u116 Z3092 116),Z7319,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z658,Z4932,Z658,Z658⟩,⟨(R Z1489 u25 25),Z5720,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2306,Z6723,Z2306,Z2306⟩,⟨Z3333,(R Z7464 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3632,Z7666,(R Z188 u67 67)⟩,⟨Z991,Z5112,Z991,Z991⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6028,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z6930,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨(R u118 Z1966 118),Z6290,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7095,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z539,Z4837,Z539,Z539⟩,⟨Z1351,Z5541,Z1351,Z1351⟩,⟨Z2170,Z6484,Z2170,Z2170⟩,⟨Z3153,Z7355,Z3153,Z3153⟩⟩,⟨⟨(R u10 Z689 10),Z4984,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1523 32),Z5746,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z6769,Z2338,Z2338⟩,⟨Z3394,Z7498,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,Z7751,(R u65 Z221 65)⟩,⟨(R u116 Z1031 116),Z5144,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1833,Z6074,Z1833,Z1833⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6967 u119 119),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z4744,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1191,Z5289,Z1191,Z1191⟩,⟨(R u99 Z2014 99),Z6338,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2991,Z7134,Z2991,Z2991⟩⟩,⟨⟨(R u10 Z569 10),Z4875,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u89 Z1400 89),Z5584,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u99 Z2226 99),Z6602,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3207,(R Z7394 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z745,Z5028,Z745,Z745⟩,⟨(R u96 Z1561 96),Z5833,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z6802 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3446,Z7544,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3505,(R Z7593 u119 119),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5065,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5907,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6844 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z272 u2 2),Z3826,(R Z7828 u119 119),(R Z272 u2 2)⟩,⟨(R Z1093 u81 81),Z5186,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6138,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7021,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u65 Z443 65),Z4777,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1238 96),Z5375,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6395,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u115 115),Z7299,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z634,Z4914,Z634,Z634⟩,⟨(R u96 Z1452 96),Z5678,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6651,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7427,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3572,Z7630,(R Z162 u2 2)⟩,⟨Z942,Z5093,Z942,Z942⟩,⟨(R u96 Z1653 96),Z5998,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6883,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨Z1129,Z5231,Z1129,Z1129⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨(R (R Z2866 u52 52) u54 54),Z7074,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z518,Z4812,Z518,Z518⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5505,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨Z3108,Z7325,Z3108,Z3108⟩⟩,⟨⟨Z664,Z4947,Z664,Z664⟩,⟨(R u89 Z1503 89),Z5728,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2312,Z6730,Z2312,Z2312⟩,⟨Z3341,Z7472,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3639,Z7672,(R Z192 u67 67)⟩,⟨Z1016,Z5120,Z1016,Z1016⟩,⟨Z1756,Z6042,Z1756,Z1756⟩,⟨(R u112 Z2485 112),(R Z6942 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨Z1164,Z5264,Z1164,Z1164⟩,⟨(R u118 Z1970 118),Z6298,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2962,(R Z7103 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z545,Z4854,Z545,Z545⟩,⟨Z1379,Z5561,Z1379,Z1379⟩,⟨(R Z2184 u74 74),Z6492,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3157,Z7361,Z3157,Z3157⟩⟩,⟨⟨Z717,Z5001,Z717,Z717⟩,⟨(R u32 Z1533 32),Z5752,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,Z6780,Z2342,Z2342⟩,⟨Z3412,Z7504,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3697,(R Z7764 u119 119),(R u65 Z231 65)⟩,⟨Z1042,Z5148,Z1042,Z1042⟩,⟨(R u99 Z1845 99),Z6090,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6972,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z353,Z4752,Z353,Z353⟩,⟨(R Z1198 u119 119),Z5298,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2032 48),Z6346,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),(R Z7148 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u10 Z580 10),Z4882,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1404,Z5603,Z1404,Z1404⟩,⟨(R u99 Z2230 99),Z6618,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3226,Z7399,Z3226,Z3226⟩⟩,⟨⟨Z761,Z5038,Z761,Z761⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),Z6808,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,Z7551,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7565,(R u65 Z21 65)⟩,⟨Z773,Z5049,Z773,Z773⟩,⟨(R u32 Z1582 32),Z5862,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6816,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R Z7799 u119 119),(R u65 Z239 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5158,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6106,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u113 Z2726 113),Z6993,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z374,Z4758,Z374,Z374⟩,⟨(R u32 Z1210 32),Z5309,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6362,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z7156,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u74 74),Z4897,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1425 32),Z5635,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6628,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3260,Z7409,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7608 u119 119),Z141⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5070,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5954,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z6860,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z283,Z3831,(R Z7849 u119 119),Z283⟩,⟨Z1100,Z5193,Z1100,Z1100⟩,⟨Z1907,(R Z6156 u119 119),Z1907,Z1907⟩,⟨(R u51 Z2792 51),Z7054,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4783,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1281 89),Z5453,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6404,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7307,Z3052,Z3052⟩⟩,⟨⟨(R Z644 u9 9),Z4922,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1474,Z5693,Z1474,Z1474⟩,⟨(R u112 Z2286 112),(R Z6700 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,Z7445,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z180,Z3614,(R Z7648 u119 119),Z180⟩,⟨(R Z957 u17 17),Z5101,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1658 96),(R Z6015 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R Z6897 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z300,Z3870,Z300,Z300⟩,⟨(R u118 Z1137 118),Z5237,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1954,Z6262,Z1954,Z1954⟩,⟨(R u113 Z2927 113),Z7083,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4821,Z529,Z529⟩,⟨(R u10 Z1327 10),Z5524,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u10 Z2145 10),Z6456,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7333,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z669,Z4961,Z669,Z669⟩,⟨(R u89 Z1511 89),Z5737,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2327,Z6738,Z2327,Z2327⟩,⟨Z3376,Z7487,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3660,Z7686,(R u1 Z201 1)⟩,⟨(R u116 Z1022 116),Z5128,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6052,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6955 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z335,Z4736,Z335,Z335⟩,⟨Z1173,Z5271,Z1173,Z1173⟩,⟨Z1987,Z6312,Z1987,Z1987⟩,⟨Z2976,Z7110,Z2976,Z2976⟩⟩,⟨⟨(R Z559 u67 67),Z4862,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u89 Z1389 89),Z5571,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2189,(R Z6556 u119 119),Z2189,Z2189⟩,⟨(R Z3180 u54 54),Z7376,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,Z5014,Z724,Z724⟩,⟨(R u96 Z1548 96),Z5813,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,(R Z6789 u119 119),Z2347,Z2347⟩,⟨Z3427,Z7523,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3488,Z7571,(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5057,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z5870,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6822,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z261,Z3759,(R Z7812 u119 119),Z261⟩,⟨Z1076,Z5173,Z1076,Z1076⟩,⟨(R u116 Z1860 116),Z6114,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 Z2768 118),Z7009,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z380,Z4767,Z380,Z380⟩,⟨(R u32 Z1218 32),Z5339,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3028,Z7170,Z3028,Z3028⟩⟩,⟨⟨Z620,Z4904,Z620,Z620⟩,⟨(R u32 Z1432 32),Z5644,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z6640 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7415,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z149,Z3525,(R Z7614 u119 119),Z149⟩,⟨Z923,Z5075,Z923,Z923⟩,⟨(R u96 Z1646 96),Z5968,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6866,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z287,Z3849,Z287,Z287⟩,⟨(R Z1119 u54 54),Z5208,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1919 u97 97),Z6164,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2797,Z7060,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z478 10),Z4794,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u89 Z1290 89),Z5473,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2121,Z6420,Z2121,Z2121⟩,⟨(R u116 Z3080 116),Z7313,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z651,Z4928,Z651,Z651⟩,⟨Z1481,Z5706,Z1481,Z1481⟩,⟨Z2303,Z6712,Z2303,Z2303⟩,⟨Z3327,Z7451,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3618,Z7660,Z185⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5108,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6022,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2478 112),Z6924,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨(R u118 Z1141 118),Z5248,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1958 118),Z6282,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7091 u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4828,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u89 Z1340 89),Z5537,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2164,(R Z6478 u119 119),Z2164,Z2164⟩,⟨Z3146,Z7341,Z3146,Z3146⟩⟩,⟨⟨(R u10 Z678 10),Z4972,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1520 32),Z5743,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6747,Z2333,Z2333⟩,⟨Z3385,Z7493,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3666,Z7746,(R u1 Z211 1)⟩,⟨Z1027,Z5139,Z1027,Z1027⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6064,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2673 116),Z6961,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z342,Z4741,Z342,Z342⟩,⟨Z1185,Z5280,Z1185,Z1185⟩,⟨(R Z1999 u35 35),Z6324,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨(R Z564 u67 67),Z4867,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1397 89),Z5581,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u99 Z2217 99),Z6564,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u118 Z3189 118),Z7382,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z738,Z5020,Z738,Z738⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6794,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,Z7530,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3495,Z7577,(R u65 Z71 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5062,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z5879,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6828,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z268 u2 2),Z3763,Z7816,(R Z268 u2 2)⟩,⟨Z1088,Z5183,Z1088,Z1088⟩,⟨(R Z1893 u33 33),Z6124,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 Z2775 118),(R Z7018 u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨(R u96 Z1232 96),Z5362,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6390,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z7294,Z3035,Z3035⟩⟩,⟨⟨Z628,Z4910,Z628,Z628⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z6648,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7421,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3533,(R Z7627 u119 119),Z159⟩,⟨(R (R Z933 u81 81) u114 114),Z5088,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5982,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z6879 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨Z1126,Z5221,Z1126,Z1126⟩,⟨Z1924,Z6236,Z1924,Z1924⟩,⟨Z2807,Z7069,Z2807,Z2807⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4805,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u89 Z1299 89),Z5499,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2133 u97 97),Z6437,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u116 Z3093 116),Z7320,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z659,Z4939,Z659,Z659⟩,⟨(R u89 Z1497 89),Z5723,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2309,(R Z6727 u119 119),Z2309,Z2309⟩,⟨Z3335,Z7465,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3633,(R Z7669 u119 119),(R Z189 u67 67)⟩,⟨Z992,Z5114,Z992,Z992⟩,⟨Z1749,Z6030,Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z6932,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z318,Z3878,Z318,Z318⟩,⟨Z1160,Z5261,Z1160,Z1160⟩,⟨(R u118 Z1967 118),Z6292,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2946,Z7097,Z2946,Z2946⟩⟩,⟨⟨Z541,Z4839,Z541,Z541⟩,⟨(R Z1359 u74 74),Z5550,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z6486,Z2176,Z2176⟩,⟨Z3154,(R Z7358 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z695,Z4988,Z695,Z695⟩,⟨(R u32 Z1530 32),Z5748,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,(R Z6775 u119 119),Z2339,Z2339⟩,⟨Z3395,Z7499,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3675,Z7752,(R u65 Z225 65)⟩,⟨(R u116 Z1034 116),Z5145,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6076,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6968,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z4746,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1195,Z5290,Z1195,Z1195⟩,⟨(R u99 Z2016 99),Z6340,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2993 u114 114),Z7135,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨(R u89 Z1401 89),Z5585,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,Z6604,Z2227,Z2227⟩,⟨Z3211,Z7395,Z3211,Z3211⟩⟩,⟨⟨Z747,Z5031,Z747,Z747⟩,⟨(R u32 Z1573 32),Z5834,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6804,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3447,Z7545,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3510,Z7594,(R u1 Z91 1)⟩,⟨Z883,Z5066,Z883,Z883⟩,⟨(R u32 Z1632 32),Z5923,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z6846,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z276,Z3827,(R Z7829 u119 119),Z276⟩,⟨(R Z1094 u81 81),Z5189,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1899,Z6142,Z1899,Z1899⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7032 u119 119),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4779,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1241 96),Z5414,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z6396,Z2083,Z2083⟩,⟨(R Z3047 u115 115),Z7300,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z638,Z4916,Z638,Z638⟩,⟨(R u96 Z1456 96),Z5679,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6652,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,(R Z7430 u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3575,Z7631,(R Z163 u2 2)⟩,⟨(R u51 Z943 51),Z5094,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1654 96),Z6002,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),Z6886,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R u118 Z1130 118),Z5232,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1946,Z6244,Z1946,Z1946⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7078 u119 119),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z519,Z4816,Z519,Z519⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5507,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2138,Z6444,Z2138,Z2138⟩,⟨Z3109,(R Z7328 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z665,Z4952,Z665,Z665⟩,⟨(R u89 Z1504 89),Z5730,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2313,Z6732,Z2313,Z2313⟩,⟨Z3351,(R Z7483 u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3641,(R Z7682 u119 119),Z194⟩,⟨Z1017,Z5122,Z1017,Z1017⟩,⟨(R (R Z1759 u97 97) u114 114),Z6044,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2487 112),Z6944,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z326,Z3886,Z326,Z326⟩,⟨Z1165,Z5265,Z1165,Z1165⟩,⟨Z1972,Z6300,Z1972,Z1972⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩,⟨⟨Z548,Z4857,Z548,Z548⟩,⟨Z1380,Z5562,Z1380,Z1380⟩,⟨(R Z2185 u74 74),Z6538,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3158,Z7370,Z3158,Z3158⟩⟩,⟨⟨(R Z718 u74 74),Z5002,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,Z6781,Z2343,Z2343⟩,⟨Z3417,Z7505,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3699,(R Z7765 u119 119),(R u65 Z232 65)⟩,⟨Z1044,Z5151,Z1044,Z1044⟩,⟨(R u99 Z1846 99),Z6092,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6975,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z354,Z4753,Z354,Z354⟩,⟨(R Z1199 u119 119),Z5303,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2038 48),Z6348,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),Z7149,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z590,Z4884,Z590,Z590⟩,⟨Z1406,Z5610,Z1406,Z1406⟩,⟨(R u99 Z2232 99),Z6620,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3228,Z7401,Z3228,Z3228⟩⟩,⟨⟨Z764,Z5039,Z764,Z764⟩,⟨(R u32 Z1577 32),Z5852,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z6810,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3454,(R Z7561 u119 119),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38798 ok38798)
