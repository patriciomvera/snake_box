import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s25363 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7600770206279531741200) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 891801246032773128) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 909820588183601172) (lf 131405532717255) (lf 131405532717255)) (lf 136354744402100)) (node (node (lf 774704907479523466) (lf 756688308737998872) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685058213) (lf 945844442769276954) (lf 12685058213) (lf 12685058213)) (node (lf 8120901717) (lf 7748380198661611896868) (lf 8120901717) (lf 8120901717)) (lf 3383707)) (node (node (lf 7896026205551489900678) (lf 711654511487467548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 7748371176069194350600) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1044946171204288580) (lf 6376054863) (lf 6376054863)) (lf 3227975)) (node (node (lf 7010483411371519295630) (lf 8043681222930297585694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486466157489704943750) (lf 1071934784021889038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016041) (lf 3383707))) (node (node (node (lf 565285) (lf 9297996761853464100880) (lf 565285) (lf 565285)) (node (lf 130303739125925) (lf 891801246301208588) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 945866977925742612) (lf 5436416017) (lf 5436416017)) (lf 2040025)) (node (node (lf 7600770206283894702214) (lf 7379508360984463310872) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499303) (lf 909818394999078950) (lf 1499303) (lf 1499303)) (node (lf 67626072694859) (lf 1062939679261229092) (lf 67626072694859) (lf 67626072694859)) (lf 3490073)) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 639588117464072204) (lf 4228341807) (lf 4228341807)) (lf 1056857) (lf 3227987)) (node (node (lf 3020234789) (lf 7822320299542938452008) (lf 3020234789) (lf 3020234789)) (node (lf 8560262142083443769480) (lf 7748398200965493506062) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68726792233005) (lf 981891931351760920))) (node (node (node (lf 22541666230281) (lf 7379400274593406222360) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904807) (lf 1125988427059118094) (lf 105015105904807) (lf 105015105904807)) (node (lf 963886882651390098) (lf 7453223278585886048278) (lf 963886882651390098) (lf 963886882651390098)) (lf 138555311210682)) (node (node (lf 114908697043081) (lf 7600959361861928157208) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622761) (lf 909835987185123398) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 9224317882944665042980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 120409073901723) (lf 6346436652957855711262) (lf 120409073901723) (lf 120409073901723)) (node (lf 499761) (lf 7305649320498383061004) (lf 499761) (lf 499761)) (lf 1876163) (lf 3539297)) (node (node (lf 100617059377319) (lf 981883683269722164) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 1044917583901540372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139104127590605) (lf 900827139401121836))) (node (node (node (lf 13624270987) (lf 9150296712871999160344) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 137449758998548) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 7748371185964799000602) (lf 52232641470487) (lf 52232641470487)) (lf 14093889002893577273406)) (node (node (lf 46732801187861) (lf 8043744270026546003992) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 765686706262409224) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 891806189405896746) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 103914386186381) (lf 6862999530218191224862) (lf 103914386186381) (lf 103914386186381)) (node (lf 5167980613) (lf 945832893065232396) (lf 5167980613) (lf 5167980613)) (lf 16040911047) (lf 3375481)) (node (node (lf 128104447402149) (lf 1135019264740130892) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815628) (lf 765702099425329172) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 130857723298000) (lf 1135026965952036954)))) (node (node (node (node (lf 1597579) (lf 6420241635954756255760) (lf 1597579) (lf 1597579)) (node (lf 1053937981860438154) (lf 1071945231127920648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122609439662223) (lf 1125993373518610452) (lf 122609439662223) (lf 122609439662223)) (lf 15503909047)) (node (node (lf 1171471) (lf 6715398552731947221016) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 1125988427864424474) (lf 12685058213) (lf 12685058213)) (node (lf 14564384981) (lf 765702101170208804) (lf 14564384981) (lf 14564384981)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 6862963500321660567580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 747672309497905160) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 1044950569250865220) (lf 14967070935) (lf 14967070935)) (lf 3375433)) (node (node (lf 8191210140627843072142) (lf 8043735266125826129950) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 675618013994729486) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 878285499884830736))) (node (node (node (lf 13355786375) (lf 8043699229632225706000) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 1125988426924900364) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 1126010965704917012) (lf 14027432137) (lf 14027432137)) (lf 8523849851)) (node (node (lf 7600842271574514024582) (lf 7379517368183718068248) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515577) (lf 93469293445162) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 7748524313849688014884) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277083)) (node (node (lf 1270064576834289691) (lf 9297996768450533867548) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 76970377510924) (lf 8523341879) (lf 8523341879)) (lf 1827033) (lf 3424597)) (node (node (lf 125906229469349) (lf 7527055302971760164908) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486237360290627659) (lf 1125977980356034574) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1639378441399271468) (lf 900827138327379996))) (node (node (node (lf 110512261177481) (lf 6198817661073102192664) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 90168610816020) (lf 131404458746027) (lf 131404458746027)) (node (lf 46734814781461) (lf 7748380190965030502422) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227553884)) (node (node (lf 1237139) (lf 9150485864056349065240) (lf 1237139) (lf 1237139)) (node (lf 16711622825) (lf 1062960573539254346) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 9224443983734231646244) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 8043618172539944263826) (lf 6862945487022662680606) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 8707601870102859120652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 128658297356482) (lf 3178861)) (node (node (lf 100617059360903) (lf 9298077849736501100602) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 738675003700232212) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 981891932828155950))) (node (node (node (lf 1155085) (lf 6420223625954293252120) (lf 1155085) (lf 1155085)) (node (lf 12550840467) (lf 88520752922646) (lf 12550840467) (lf 12550840467)) (node (lf 14564384967) (lf 7748380193164053757978) (lf 14564384967) (lf 14564384967)) (lf 1056893)) (node (node (lf 47832447000599) (lf 1116976278928293912) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610971) (lf 945830694041583624) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853149) (lf 1071950177185071146) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 990895282853224588) (lf 7379517371482252951582) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 1125976880844406796) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 3506553)) (node (node (lf 128104447385737) (lf 88520082333708) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232104534087) (lf 945846087204503572) (lf 52232104534087) (lf 52232104534087)) (lf 1007699) (lf 8043465042451602014224)))) (node (node (node (node (lf 172041) (lf 7379481334988652527632) (lf 172041) (lf 172041)) (node (lf 24741897609229) (lf 76974471151628) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 127550328700948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136354878636214)) (node (node (lf 43433863667727) (lf 7600842268271616311320) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 909817295487451172) (lf 12416639143) (lf 12416639143)) (node (lf 14564368585) (lf 8560054952304818077732) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 972865490711134344) (lf 774704906270769180) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058221) (lf 891787497708224520) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1062977062656868420) (lf 14967038111) (lf 14967038111)) (lf 3260747)) (node (node (lf 270361) (lf 981871588641816606) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 738668408778031118) (lf 128107668906183) (lf 128107668906183)) (lf 16846282987) (lf 954870333050617872))) (node (node (node (lf 11208417415) (lf 8043744265628499492880) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 738678859104550926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 1126015363751493652) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 44531361898505) (lf 7896026202248525037592) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 1062942981353209898) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 9224263839749136498724) (lf 121510733439131) (lf 121510733439131)) (lf 3391773)) (node (node (lf 120407194837147) (lf 8043699236229295472668) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1044912086343385100) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 3391835)) (node (node (lf 125356406538405) (lf 7379517380278345973806) (lf 125356406538405) (lf 125356406538405)) (node (lf 120410416455883) (lf 693636807732150292) (lf 120410416455883) (lf 120410416455883)) (lf 139104127639757) (lf 878304192522305566))) (node (node (node (lf 900812294652502150) (lf 6715326495137909162008) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 10805084180) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200349672429617172) (lf 909809593067536406) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 14020102025498287898684)) (node (node (lf 1728659) (lf 9298077831044803428376) (lf 1728659) (lf 1728659)) (node (lf 67623924883483) (lf 6051162634893771505672) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869901) (lf 945847186716393510) (lf 6241869901) (lf 6241869901)) (lf 3260715)) (node (node (lf 1286173) (lf 8043537107742221467678) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 7305658327697637818380) (lf 1548473) (lf 1548473)) (lf 1941733) (lf 3211631)) (node (node (lf 1035927981531652230) (lf 9150566947541339553850) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114897932) (lf 891797393312530452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943791) (lf 981891933633462330))) (node (node (node (lf 42334217707533) (lf 7379454317788934766616) (lf 42334217707533) (lf 42334217707533)) (node (lf 12483723410) (lf 1071945232067444758) (lf 12483723410) (lf 12483723410)) (node (lf 14430134423) (lf 909811792090791962) (lf 14430134423) (lf 14430134423)) (lf 3252619)) (node (node (lf 1252047979033067543) (lf 6862900449926877265948) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9224227824150619963546) (lf 6051207670890045292552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 8707755008982864412714) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 52228882915343) (lf 7600896314765679738910) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 747675606019375118) (lf 118211393167559) (lf 118211393167559)) (lf 197919140020264) (lf 3375485)) (node (node (lf 1044936279962468488) (lf 725157614459142152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556239) (lf 1125990074983677972) (lf 61028197556239) (lf 61028197556239)) (lf 16711983285) (lf 7526974222785304559632)))) (node (node (node (node (lf 303117) (lf 8043591143241168617488) (lf 303117) (lf 303117)) (node (lf 90673421238059478307651596) (lf 747686058225090572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 909835981346619412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693423836756377656)) (node (node (lf 113810124972175) (lf 9150368770466037219352) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 1125990077601628196) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 891802890871013412) (lf 14564270233) (lf 14564270233)) (lf 3326231)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1062924286098440200) (lf 16980091053) (lf 16980091053)) (node (lf 1056863) (lf 1126030756914511940) (lf 1056863) (lf 1056863)) (lf 3457357)) (node (node (lf 1319065) (lf 7600842277067709333544) (lf 1319065) (lf 1319065)) (node (lf 128107668906121) (lf 8560027918612425900046) (lf 128107668906121) (lf 128107668906121)) (lf 16846250155) (lf 878300893584719896))) (node (node (node (lf 1122313) (lf 5829873772398985314328) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 891801246435426318) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 1126030756914511892) (lf 5839167571) (lf 5839167571)) (lf 8255135803)) (node (node (lf 82209907429036952849072136) (lf 7527109335172172431384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 111061479538756) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 9224281854147646013476) (lf 138003407855819) (lf 138003407855819)) (lf 3408159)) (node (node (lf 120407060603019) (lf 8043744272225569259548) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 675616914483101708) (lf 12819226783) (lf 12819226783)) (lf 1712289) (lf 3440993)) (node (node (lf 1324087980348211239) (lf 7600977388355065577518) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416439435) (lf 82467935666196) (lf 120410416439435) (lf 120410416439435)) (lf 15906676909) (lf 878301994170105896))) (node (node (node (lf 11476770955) (lf 7600770210677578252312) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 115459526115348) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1071939182068793366) (lf 1761367) (lf 1761367)) (lf 16980484317)) (node (node (lf 3556974613) (lf 9150512885654113337368) (lf 3556974613) (lf 3556974613)) (node (lf 12685107371) (lf 6051171642093026263048) (lf 12685107371) (lf 12685107371)) (node (lf 8389369941) (lf 7748542329347709157414) (lf 8389369941) (lf 8389369941)) (lf 3440941)) (node (node (lf 85837127537679366701088780) (lf 7379481342685233922078) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 7305676342096147333132) (lf 1630403) (lf 1630403)) (lf 1908967) (lf 3342703)) (node (node (lf 57727112241161) (lf 8043744296414825070664) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1062934181702746132) (lf 130306155323533) (lf 130306155323533)) (lf 131407411798191) (lf 963880284506996808))) (node (node (node (lf 112710479093899) (lf 7895963151853741735960) (lf 112710479093899) (lf 112710479093899)) (node (lf 1387141674337476628) (lf 765700457674129434) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1777753) (lf 6272640672762163413028) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 7822131141761518780444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124061) (lf 6272631650169745866760) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 945864778902454340) (lf 6376087639) (lf 6376087639)) (lf 3227973)) (node (node (lf 87421577519247) (lf 9297996769550045495326) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393151111) (lf 909805195020632078) (lf 118211393151111) (lf 118211393151111)) (lf 15638241481) (lf 3473789)) (node (node (lf 1342104577880981547) (lf 738678858701897736) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405666967755) (lf 945847186716147732) (lf 131405666967755) (lf 131405666967755)) (lf 16980287669) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 1204359) (lf 8043492064049366286352) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 909815644542287880) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 945849385739436052) (lf 113813078204559) (lf 113813078204559)) (lf 138553767657652)) (node (node (lf 918820095555379338) (lf 7379472332187444281368) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1548469) (lf 1044923634571608090) (lf 1548469) (lf 1548469)) (node (lf 5973385241) (lf 8560036937906308562980) (lf 5973385241) (lf 5973385241)) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 6862945485923151052828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 8560027915313891016712) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1062960569982206020) (lf 8523604055) (lf 8523604055)) (lf 3260743)) (node (node (lf 8191075032088930599054) (lf 7600977379558972555294) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1125977980355641358) (lf 1646665) (lf 1646665)) (lf 15638012073) (lf 3441023))) (node (node (node (lf 9597689991) (lf 837748703984304144) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059277) (lf 909815644810723340) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448525) (lf 1044946171204288532) (lf 14027448525) (lf 14027448525)) (lf 2039993)) (node (node (lf 7600842263877932630150) (lf 7600869289869380583448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499287) (lf 945847192018108454) (lf 1499287) (lf 1499287)) (node (lf 50033349713947) (lf 1071946878650187812) (lf 50033349713947) (lf 50033349713947)) (lf 3522841)) (node (node (lf 1270046982769180699) (lf 7822257242551085383708) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341791) (lf 8781289767206029213708) (lf 4228341791) (lf 4228341791)) (lf 1056849) (lf 3277139)) (node (node (lf 1315079681447624741) (lf 7896107275837910876200) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874766045320) (lf 909805195021025294) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 200119438647372) (lf 878288799225069596))) (node (node (node (lf 40133852274697) (lf 7526974227183351070744) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218744414351) (lf 88520752545812) (lf 96218744414351) (lf 96218744414351)) (node (lf 981901281160872082) (lf 7748371183765775745046) (lf 981901281160872082) (lf 981901281160872082)) (lf 1135045110511911098)) (node (node (lf 936836693155233928) (lf 7822320290746845429784) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416622745) (lf 1044943976006484038) (lf 12416622745) (lf 12416622745)) (node (lf 8191345281055680184474) (lf 8781695104366632828964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943)) (node (node (lf 120409073868939) (lf 6420223629252828135454) (lf 120409073868939) (lf 120409073868939)) (node (lf 1056829) (lf 7453223273088327909388) (lf 1056829) (lf 1056829)) (lf 1925351) (lf 3178857)) (node (node (lf 96218610196615) (lf 8043618185729653817398) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 1062931982679457812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 130307497500845) (lf 918841537910636588))) (node (node (node (lf 11476885643) (lf 9297870665461944008728) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 725164212468531222) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 8560027925209495666714) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186097745982)) (node (node (lf 1237015) (lf 9150548914451132366872) (lf 1237015) (lf 1237015)) (node (lf 12819325099) (lf 74771354255368) (lf 12819325099) (lf 12819325099)) (node (lf 14832853205) (lf 909820588183814186) (lf 14832853205) (lf 14832853205)) (lf 3359035)) (node (node (lf 121506572230797) (lf 7600869293167915466782) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704851525) (lf 1044912086343778316) (lf 5704851525) (lf 5704851525)) (lf 16040911015) (lf 3408249)) (node (node (lf 101716168335497) (lf 9298140911126400680014) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 90164517175316) (lf 1695823) (lf 1695823)) (lf 15973843152) (lf 119859854688346)))) (node (node (node (node (lf 1597587) (lf 7527046280379342618640) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204810) (lf 1125988426656464904) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131405532684431) (lf 108856349327380) (lf 131405532684431) (lf 131405532684431)) (lf 16644882646)) (node (node (lf 25840603766799) (lf 6862972505321892069400) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 747687708901818404) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 7305676355290286866468) (lf 14564384969) (lf 14564384969)) (lf 3440913)) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 7305658325498614562824) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1062964968028782660) (lf 14967070927) (lf 14967070927)) (lf 3162443)) (node (node (lf 1318945) (lf 8043744273325080887326) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 693632412504244238) (lf 57729259970569) (lf 57729259970569)) (lf 16846266603) (lf 878294295977984016))) (node (node (node (lf 10134610055) (lf 9298077826646756917264) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 88520215658510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712333) (lf 1044950569250865172) (lf 1712333) (lf 1712333)) (lf 69827377979483)) (node (node (lf 1187857) (lf 7527091320773662916632) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 891806195512819754) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 8560181053094384680996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293467)) (node (node (lf 87421711769747) (lf 837755301054070812) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341871) (lf 891789696731086860) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 3539285)) (node (node (lf 125906229502117) (lf 8043618180232095678508) (lf 125906229502117) (lf 125906229502117)) (node (lf 181424653697099) (lf 8560235084195285319694) (lf 181424653697099) (lf 181424653697099)) (lf 16980484331) (lf 954870333855924252))) (node (node (node (lf 756688309946753158) (lf 6346391613663047041048) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403384971407) (lf 91270269943828) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 9224119716864478986262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14020102025499227553852)) (node (node (lf 14161207443) (lf 9298059816646293913624) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 1071967772794011722) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 765703200681836582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411)) (node (node (lf 8043618172539944263818) (lf 7379454321087469649950) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564861) (lf 8781388846397831544844) (lf 1564861) (lf 1564861)) (lf 15906709733) (lf 3195245)) (node (node (lf 1035927981531660455) (lf 918836587021303866) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710733) (lf 747682203089190932) (lf 59928551710733) (lf 59928551710733)) (lf 201219084509230) (lf 900827139937992756))) (node (node (node (lf 1946296333) (lf 6641584554839210524696) (lf 1946296333) (lf 1946296333)) (node (lf 12550856851) (lf 891801246972297238) (lf 12550856851) (lf 12550856851)) (node (lf 14967038163) (lf 9224119719063502241818) (lf 14967038163) (lf 14967038163)) (lf 1056889)) (node (node (lf 47832447049751) (lf 6346391615862070296604) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550758555) (lf 1044909887320129544) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 1125993373518823466) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 1302559) (lf 8043600158137004769310) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 8781541968785162420236) (lf 179225630408775) (lf 179225630408775)) (lf 1908841) (lf 3539321)) (node (node (lf 828755251310133384) (lf 88521021857818) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556295) (lf 1044925280483049492) (lf 61028197556295) (lf 61028197556295)) (lf 24831279186) (lf 5829873768000938803216)))) (node (node (node (node (lf 303113) (lf 7527055287578597376016) (lf 303113) (lf 303113)) (node (lf 59926403964965) (lf 725162012774154252) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781587041621250719886) (lf 129749620391956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136354878636214)) (node (node (lf 1215997190170869775) (lf 7822203197156533583896) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639127) (lf 909817293339967524) (lf 12416639127) (lf 12416639127)) (node (lf 16711885013) (lf 8707628904894762926116) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 972878685320454294) (lf 7527055294175667142684) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 909801896486141960) (lf 12685058205) (lf 12685058205)) (node (lf 14966972575) (lf 1071984262045827140) (lf 14966972575) (lf 14966972575)) (lf 3293515)) (node (node (lf 270353) (lf 1134993975972691998) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 7305649321597894688782) (lf 119310502125705) (lf 119310502125705)) (lf 16040943819) (lf 878288798956634136))) (node (node (node (lf 13355901063) (lf 9298140877041540218896) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 747686058359308302) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 1126027458379579412) (lf 1712273) (lf 1712273)) (lf 8523833435)) (node (node (lf 26939175837705) (lf 8043600154838469885976) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639541) (lf 1071950180607967274) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139083) (lf 7748542328248197529636) (lf 138003542139083) (lf 138003542139083)) (lf 3440925)) (node (node (lf 102814874558611) (lf 9298077833243826683932) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 1062926485121302540) (lf 12819325087) (lf 12819325087)) (lf 1810593) (lf 3318163)) (node (node (lf 125356406571173) (lf 8043618181331607306286) (lf 125356406571173) (lf 125356406571173)) (node (lf 129207314784459) (lf 738672804676943892) (lf 129207314784459) (lf 129207314784459)) (lf 139104127639725) (lf 900827138461597726))) (node (node (node (lf 900812294652559497) (lf 6862900447727854010392) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131404458745999) (lf 8657600532) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564368595) (lf 945838390623371286) (lf 14564368595) (lf 14564368595)) (lf 16980599021)) (node (node (lf 1946361877) (lf 7822347312344609701912) (lf 1946361877) (lf 1946361877)) (node (lf 11585104751533025091626) (lf 630578719186059272) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8389369947) (lf 1044926379994939430) (lf 8389369947) (lf 8389369947)) (lf 3309867)) (node (node (lf 15944730714125) (lf 6862963501421172195358) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 7748380185467472363532) (lf 1548449) (lf 1548449)) (lf 15906676901) (lf 3244399)) (node (node (lf 1384489) (lf 9298140900131284402234) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 909811792090447892) (lf 114912724082829) (lf 114912724082829)) (lf 16040911055) (lf 107214866989114))) (node (node (node (lf 5167620109) (lf 7527028270378879615000) (lf 5167620109) (lf 5167620109)) (node (lf 12483739794) (lf 1125988427595989014) (lf 12483739794) (lf 12483739794)) (node (lf 14967038151) (lf 945840589646626842) (lf 14967038151) (lf 14967038151)) (lf 3285391)) (node (node (lf 1252047979033116695) (lf 7379409283991684235292) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548349) (lf 675614715459846152) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 7748542331546732412970) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 34636696838159) (lf 7822257243650597011486) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007486189767) (lf 765690004797292558) (lf 127007486189767) (lf 127007486189767)) (lf 1621361843598065704) (lf 3391869)) (node (node (lf 1044936279962452104) (lf 88519813005320) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197523471) (lf 765703198936973332) (lf 61028197523471) (lf 61028197523471)) (lf 16711852213) (lf 7600761199080276983824)))) (node (node (node (node (lf 565261) (lf 7379517363785671557136) (lf 565261) (lf 565261)) (node (lf 90673421238059478307602444) (lf 765700456734605324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 945864778902454292) (lf 5436465169) (lf 5436465169)) (lf 13872528070709319761976)) (node (node (lf 113810124955783) (lf 9297942723055982067736) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819292311) (lf 765703206922960934) (lf 12819292311) (lf 12819292311)) (node (lf 16711884953) (lf 909817289648930852) (lf 16711884953) (lf 16711884953)) (lf 3375385)) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 1071931485487398920) (lf 16980091037) (lf 16980091037)) (node (lf 761945) (lf 7748542346939895201862) (lf 761945) (lf 761945)) (lf 3490125)) (node (node (lf 1319057) (lf 7379508369780556333096) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 9224110705267177717774) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 15772246187) (lf 900827138058944536))) (node (node (node (lf 1677860873) (lf 6198808653873847435288) (lf 1677860873) (lf 1677860873)) (node (lf 61026049810447) (lf 909815644944941070) (lf 61026049810447) (lf 61026049810447)) (node (lf 6107603027) (lf 6125057705276382412822) (lf 6107603027) (lf 6107603027)) (lf 139105067163835)) (node (node (lf 82209907429036952849055752) (lf 7600896311467144855576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 115459526115396) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 8560235096289913225252) (lf 120410684874907) (lf 120410684874907)) (lf 3178789)) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 6051225687487578062860) (lf 516153) (lf 516153)) (lf 999920078052524192) (lf 3473761)) (node (node (lf 161631296618535) (lf 8043708253324154880046) (lf 161631296618535) (lf 161631296618535)) (node (lf 8634058124478226456770) (lf 891795194289242132) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16980484301) (lf 900827139132686376))) (node (node (node (lf 13624254603) (lf 7822131139562495524888) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 127554154201108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 1125982378402545686) (lf 48934106587207) (lf 48934106587207)) (lf 16980484285)) (node (node (lf 5704458261) (lf 9298086838244058185752) (lf 5704458261) (lf 5704458261)) (node (lf 12685107355) (lf 639585918440816648) (lf 12685107355) (lf 12685107355)) (node (lf 6241820701) (lf 9224281855247157641254) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 85837127663781805736280084) (lf 7600842271570151194654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 7748398199865981878284) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3482023)) (node (node (lf 57727112224777) (lf 8043708269816829296716) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 1071941381091704852) (lf 130306960629901) (lf 130306960629901)) (lf 131407143362735) (lf 109964250038344))) (node (node (node (lf 112711552835723) (lf 8043537104443686584344) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363464596172608667668) (lf 88521021358106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973401685) (lf 747687702660694052) (lf 5973401685) (lf 5973401685)) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 8043492070646436053020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 738665110243147784) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 1071965570347876420) (lf 6376087631) (lf 6376087631)) (lf 3293509)) (node (node (lf 105014032031887) (lf 837756400565698590) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466157489772093634) (lf 945833992576466958) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 136904835899561) (lf 3506557)) (node (node (lf 163830319906859) (lf 747686057956655112) (lf 163830319906859) (lf 163830319906859)) (node (lf 131405666967751) (lf 1125991174495322132) (lf 131405666967751) (lf 131405666967751)) (lf 15369674933) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1597575) (lf 7379454313390888255504) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 945844441561317384) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405532717199) (lf 1044928579017981972) (lf 131405532717199) (lf 131405532717199)) (lf 16711999671)) (node (node (lf 918828891648401546) (lf 7600833261072361553944) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482917) (lf 1062938033081122842) (lf 1482917) (lf 1482917)) (node (lf 5973286937) (lf 8707610890496253411364) (lf 5973286937) (lf 5973286937)) (lf 3244303)) (node (node (lf 1253401) (lf 7379454319987958022172) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 8781388844198808289288) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 1071967769371164740) (lf 8523604047) (lf 8523604047)) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 8043699237328807100446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 6051207674188580175886) (lf 57729259987013) (lf 57729259987013)) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 10134560903) (lf 7600959357463881646096) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 945844441829752844) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 1062960569982205972) (lf 14027448521) (lf 14027448521)) (lf 16711884985)) (node (node (lf 7600842271574581174410) (lf 7896017195049270280216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292327) (lf 1044926383820439590) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 1125990074983940132) (lf 67626072694811) (lf 67626072694811)) (lf 3195163)) (node (node (lf 1270064574955225115) (lf 8043618171436002656284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341883) (lf 675616911396077580) (lf 8523341883) (lf 8523341883)) (lf 106390194915959185433296928) (lf 3293523)) (node (node (lf 99517413531813) (lf 8043681228427855724584) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 945833992576860174) (lf 1663051) (lf 1663051)) (lf 200118431744044) (lf 878294296783290396))) (node (node (node (lf 40134926016521) (lf 7600761203478323494936) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971431) (lf 88521021014036) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 8560027923010472411158) (lf 981902380672499858) (lf 981902380672499858)) (lf 138004414546106)) (node (node (lf 936836693155217544) (lf 7896107267041817853976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16711622837) (lf 1071965573770756166) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 9224416962136467374116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 6641584558137745408030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 466993) (lf 7748371178268217606156) (lf 466993) (lf 466993)) (lf 1892547) (lf 3211625)) (node (node (lf 127005338443943) (lf 8043744286519220420662) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1071939182068416532) (lf 1679437) (lf 1679437)) (lf 139104127393965) (lf 954870334929666092))) (node (node (node (lf 13624369291) (lf 711652312464211992) (lf 13624369291) (lf 13624369291)) (node (lf 12550856885) (lf 738678859641421846) (lf 12550856885) (lf 12550856885)) (node (lf 12617996333166656897094) (lf 9224110711864247484442) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 14093889002892771967038)) (node (node (lf 30238650343447) (lf 963853891597418520) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325083) (lf 891787497707831304) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 945849385739649066) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 990895282853224602) (lf 8043591150937750011934) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5704884293) (lf 1062926485121695756) (lf 5704884293) (lf 5704884293)) (lf 1892551) (lf 3424633)) (node (node (lf 128104447402121) (lf 981897976920883278) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139655) (lf 891802890870751252) (lf 44535523139655) (lf 44535523139655)) (lf 15973810384) (lf 6420151563962208682000)))) (node (node (node (node (lf 106662426919046) (lf 7600833256674315042832) (lf 106662426919046) (lf 106662426919046)) (node (lf 1053944579064422538) (lf 725157614727577612) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131406606491791) (lf 111055641018388) (lf 131406606491791) (lf 131406606491791)) (lf 16644882614)) (node (node (lf 43432789811215) (lf 7379481339386699038744) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772698647) (lf 765702107411333156) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 7453250307880231714852) (lf 16711885015) (lf 16711885015)) (lf 3457297)) (node (node (lf 119309428007049) (lf 8043555121041219354652) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107357) (lf 765686708007419912) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 1071972167417741380) (lf 14967070879) (lf 14967070879)) (lf 3195211)) (node (node (lf 270367) (lf 9150566932148176764958) (lf 270367) (lf 270367)) (node (lf 99135754527527676485861384) (lf 6125057700878335901710) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 900827137522073616))) (node (node (node (lf 11208351879) (lf 8043708236831480463376) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 725162012908371982) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 1062964968028782612) (lf 14027432081) (lf 14027432081)) (lf 69827377979451)) (node (node (lf 9346855575561) (lf 7600878297068635340824) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 909820594022334506) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 8707755005684329529380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326235)) (node (node (lf 87421711769739) (lf 7822320292945868685340) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341855) (lf 909804095509004300) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 3359063)) (node (node (lf 98967590600869) (lf 8043708252224643252268) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 8707809036785230168078) (lf 181425459003467) (lf 181425459003467)) (lf 15906726093) (lf 981891931620196380))) (node (node (node (lf 900803498022609030) (lf 6420178589958019465240) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015105872015) (lf 93469293232148) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544200349672429731860) (lf 765694404588814358) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14020102025499227422780)) (node (node (lf 1269907) (lf 900803496814116888) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 1062964971585765458) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 7305676356389798494246) (lf 1810525) (lf 1810525)) (lf 3195179)) (node (node (lf 8043618171440365453450) (lf 7527028273677414498334) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 9224110704167666089996) (lf 1564857) (lf 1564857)) (lf 1908965) (lf 3309933)) (node (node (lf 1035923583082487942) (lf 8043708259921224646714) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928551661581) (lf 765696601867108372) (lf 59928551661581) (lf 59928551661581)) (lf 201218077605934) (lf 918841538447507508))) (node (node (node (lf 24740957921293) (lf 6715371531134182948888) (lf 24740957921293) (lf 24740957921293)) (node (lf 12483739828) (lf 909815645481811990) (lf 12483739828) (lf 12483739828)) (node (lf 122609976631447) (lf 765696603612069914) (lf 122609976631447) (lf 122609976631447)) (lf 3187075)) (node (node (lf 1252030385236410391) (lf 6420178592157042720796) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16845856939) (lf 1062924286098046984) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 7453376411968333201450) (lf 16980353237) (lf 16980353237)) (lf 3473729)) (node (node (lf 17044242358287) (lf 7379535385880762466334) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167279687) (lf 8560235083095773691916) (lf 179226167279687) (lf 179226167279687)) (lf 197920146923592) (lf 3187075)) (node (node (lf 1044936279962468516) (lf 91270270689318) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 43435743043599) (lf 1062939679260966932) (lf 43435743043599) (lf 43435743043599)) (lf 16980582613) (lf 6420169578360718196752)))) (node (node (node (node (lf 565257) (lf 7600842263873569800208) (lf 565257) (lf 565257)) (node (lf 59926403964941) (lf 725164211797442572) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 130849266237460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15436791990)) (node (node (lf 1216014783430656015) (lf 7895990173451506008088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515703) (lf 945846092506480676) (lf 1515703) (lf 1515703)) (node (lf 14564368537) (lf 8781415881189735350308) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 7600842270470639566876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 945830694041976840) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 1071986461069115460) (lf 778333) (lf 778333)) (lf 3342667)) (node (node (lf 1319071) (lf 7527046293573482151976) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 7453223274187839537166) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 878294296514854936))) (node (node (node (lf 13356032135) (lf 981863892060422160) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 765700456868823054) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1071986461069115412) (lf 1728595) (lf 1728595)) (lf 8523833403)) (node (node (lf 44531361882121) (lf 9150404799263056248856) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 1125993376136511530) (lf 3825541145) (lf 3825541145)) (node (lf 122610245066955) (lf 8560199067492894195748) (lf 122610245066955) (lf 122610245066955)) (lf 3473693)) (node (node (lf 120407060603027) (lf 8043708243428550230044) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 1125976880844013580) (lf 12819292335) (lf 12819292335)) (lf 1777873) (lf 3375457)) (node (node (lf 1368103) (lf 837765196658720814) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 747680004065902612) (lf 120410282221707) (lf 120410282221707)) (lf 130307900154029) (lf 981891931754414110))) (node (node (node (lf 9597722763) (lf 7379409281792660979736) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 108862456250388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804051) (lf 1044917583901917206) (lf 14832804051) (lf 14832804051)) (lf 16980599005)) (node (node (lf 29139004497941) (lf 7896134288639582126104) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091610) (lf 7748263089678137262088) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 1071947978161815590) (lf 6241869853) (lf 6241869853)) (lf 3326251)) (node (node (lf 51129237069837) (lf 8043555122140730982430) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 9224119711366920847372) (lf 1515681) (lf 1515681)) (lf 1876133) (lf 3285391)) (node (node (lf 22542605918217) (lf 981886981804605498) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 945840589646282772) (lf 121509793849485) (lf 121509793849485)) (lf 16040911023) (lf 927851487487967304))) (node (node (node (lf 42334217805837) (lf 7600815246673852039192) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 738678859909857306) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 1062934181703090202) (lf 14430036119) (lf 14430036119)) (lf 3350935)) (node (node (lf 100615985488019) (lf 7526983236581629083676) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 693629113969360904) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 9224317886243199926314) (lf 16980353181) (lf 16980353181)) (lf 3178821)) (node (node (lf 52228882882575) (lf 8043618172535514284062) (lf 52228882882575) (lf 52228882882575)) (node (lf 113812943986823) (lf 78069889138702) (lf 113812943986823) (lf 113812943986823)) (lf 15638257865) (lf 3416479)) (node (node (lf 1400875) (lf 725162012505718792) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 91264028819476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980418773) (lf 8043483056850111528976)))) (node (node (node (node (lf 303125) (lf 7527109330774125920272) (lf 303125) (lf 303125)) (node (lf 103915460059301) (lf 88520081833996) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 1071965570347876372) (lf 5436448841) (lf 5436448841)) (lf 13872528070709319761976)) (node (node (lf 113811198828687) (lf 783709906502271000) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564855) (lf 91270270189606) (lf 1564855) (lf 1564855)) (node (lf 1794139) (lf 945846087204765732) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 50029859676187) (lf 6863008536317934354460) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1125974681821151240) (lf 1564735) (lf 1564735)) (node (lf 761937) (lf 8707809069770579001418) (lf 761937) (lf 761937)) (lf 3539279)) (node (node (lf 1351717) (lf 7379517376979811090472) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 747675608032788494) (lf 972891882211819656) (lf 972891882211819656)) (lf 9224444023324234301610) (lf 927848735823216664))) (node (node (node (lf 2751602697) (lf 6420169582758764707864) (lf 2751602697) (lf 2751602697)) (node (lf 34637770711055) (lf 945844441963970574) (lf 34637770711055) (lf 34637770711055)) (node (lf 1522266157846528083) (lf 738672806824542230) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 138555311341786)) (node (node (lf 79724190736521) (lf 7896044216647034552344) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 127554154201156) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 8707809048879858073636) (lf 138003407855771) (lf 138003407855771)) (lf 3195173)) (node (node (lf 120407194820755) (lf 9298140883638609985564) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 6272631652368769122316) (lf 516145) (lf 516145)) (lf 1892581) (lf 3490145)) (node (node (lf 161631833489447) (lf 9298140893534214635566) (lf 161631833489447) (lf 161631833489447)) (node (lf 8043708269824413548682) (lf 909809593067159572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980484269) (lf 918841537642201128))) (node (node (node (lf 10403045515) (lf 7895918115857467949080) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176664227982) (lf 129753177489428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 6125057707475405668378) (lf 48934106587159) (lf 48934106587159)) (lf 1139548160517701820)) (node (node (lf 46732801155093) (lf 927825094578389016) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 693629111150739464) (lf 16845873339) (lf 16845873339)) (node (lf 8389369933) (lf 8781596026274342125606) (lf 8389369933) (lf 8389369933)) (lf 3506477)) (node (node (lf 85837127663781805736280076) (lf 7895990176750040891422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 891789696731480076) (lf 1728707) (lf 1728707)) (lf 15638257831) (lf 3359091)) (node (node (lf 101716168335525) (lf 9298140910026889052236) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472298815690) (lf 1125984577425457172) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1076488969238724782) (lf 954875284275494988))) (node (node (node (lf 112711552868493) (lf 9150341748868272947224) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 891801247240732698) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 7305658340891777351716) (lf 8120901719) (lf 8120901719)) (lf 3514795)) (node (node (lf 7896026205551489900690) (lf 9150296715071022415900) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 7305649318299359805448) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 1126008766681628740) (lf 8523604059) (lf 8523604059)) (lf 3162439)) (node (node (lf 122606218076303) (lf 7527172388865490616350) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486430125394151096454) (lf 1044913185855012878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108474212521) (lf 3539325)) (node (node (lf 163831125213227) (lf 765700456466169864) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405666967695) (lf 93463052107796) (lf 131405666967695) (lf 131405666967695)) (lf 138555109966036) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 1204363) (lf 7527028265980833103888) (lf 1204363) (lf 1204363)) (node (lf 1053944579064430763) (lf 1044923633363648520) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131406606491847) (lf 1071950177184858132) (lf 131406606491847) (lf 131406606491847)) (lf 16711868599)) (node (node (lf 918828892453732493) (lf 6641611576436974796824) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622757) (lf 1071945232335880218) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 9224119724561060380708) (lf 8120901657) (lf 8120901657)) (lf 3293455)) (node (node (lf 84628054252200188107210760) (lf 8043537106642709839900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9224110701968642834440) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1126010965704917060) (lf 8523603999) (lf 8523603999)) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 8043708244528061857822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 6272568603073497448462) (lf 40136939708425) (lf 40136939708425)) (lf 9150634525732254580904) (lf 3539327))) (node (node (node (lf 11208302727) (lf 7600977371862391160848) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1071945231396356108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712335) (lf 1071967769371164692) (lf 1712335) (lf 1712335)) (lf 2056315)) (node (node (lf 7600842271574581174406) (lf 8043591147639215128600) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282290327) (lf 1071947981584711718) (lf 12282290327) (lf 12282290327)) (node (lf 67626072629275) (lf 7453376408669798318116) (lf 67626072629275) (lf 67626072629275)) (lf 3244315)) (node (node (lf 1270064576834273307) (lf 9150422815860589019164) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309039) (lf 738667307118788620) (lf 4228309039) (lf 4228309039)) (lf 1827037) (lf 3391829)) (node (node (lf 125905692598437) (lf 9150485872852442087464) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081294923) (lf 1071934784022282254) (lf 50033081294923) (lf 50033081294923)) (lf 1639378441399271468) (lf 878304192388087836))) (node (node (node (lf 40134926082057) (lf 8043483061248158040088) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105904783) (lf 90170758299668) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 9224110709665224228886) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 10403111059) (lf 8043681219631762702360) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 1044946175029739594) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029609626) (lf 9224434976534976888868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 6715371534432717832222) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1056825) (lf 8560027917512914272268) (lf 1056825) (lf 1056825)) (lf 1925315) (lf 3309929)) (node (node (lf 100616656707719) (lf 8043699252721969889338) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 1125982378402168852) (lf 59928551710789) (lf 59928551710789)) (lf 9298226494919463764140) (lf 927848737299611694))) (node (node (node (lf 13624500363) (lf 6346436649659320827928) (lf 13624500363) (lf 13624500363)) (node (lf 12282405011) (lf 765700457405693974) (lf 12282405011) (lf 12282405011)) (node (lf 14564384979) (lf 7453232287984164061210) (lf 14564384979) (lf 14564384979)) (lf 1056895)) (node (node (lf 47830836387863) (lf 981868290106933272) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 909801896485748744) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 1062942977796112426) (lf 16980353243) (lf 16980353243)) (lf 3375425)) (node (node (lf 8117414157133615939724) (lf 6863008537417445982238) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857270853) (lf 1071933684510654476) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1892519) (lf 3449251)) (node (node (lf 101716168319113) (lf 1135026961321525338) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806795) (lf 909817289648668692) (lf 61028331806795) (lf 61028331806795)) (lf 15839592656) (lf 7600743184681767469072)))) (node (node (node (node (lf 106505) (lf 774698309201002512) (lf 106505) (lf 106505)) (node (lf 1417261) (lf 88520081440780) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 115454224400404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16644751542)) (node (node (lf 43433863553039) (lf 7527055291976643887128) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307581975) (lf 90170758561828) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 7748398213060121411620) (lf 14564384921) (lf 14564384921)) (lf 3490065)) (node (node (lf 828750302635278472) (lf 9297933718055750565916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091067) (lf 7748398197666958622728) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 1126015363751493700) (lf 14967038159) (lf 14967038159)) (lf 3244363)) (node (node (lf 270365) (lf 9298140884738121613342) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 6272631653468280750094) (lf 114912455614601) (lf 114912455614601)) (lf 15906726059) (lf 918841536031588368))) (node (node (node (lf 13355835527) (lf 8043735258429244735504) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 725164211931660302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712329) (lf 1071972167417741332) (lf 1712329) (lf 1712329)) (lf 8389615707)) (node (node (lf 26939175854089) (lf 7822239225953552613400) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 945849391041364010) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 8781541981979301953572) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 102815008792731) (lf 8043681221830785957916) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 945832893064839180) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 3359067)) (node (node (lf 125355869667493) (lf 981879285223211052) (lf 125355869667493) (lf 125355869667493)) (node (lf 181425459019851) (lf 8781596013080202592270) (lf 181425459019851) (lf 181425459019851)) (lf 15906726061) (lf 878294296917508126))) (node (node (node (lf 900812294115631238) (lf 6641539518842936737816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131404458746023) (lf 4563673108) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544200348022960848916) (lf 891795194289618966) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 8043699234030272217112) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 630578715964833800) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869909) (lf 909818389160558630) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 7600815249972386922526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564833) (lf 747674508521160716) (lf 1564833) (lf 1564833)) (lf 15638241445) (lf 3342701)) (node (node (lf 1035927981128999046) (lf 8043735281518988918842) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344237589254090412032012) (lf 84666958954516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1648386740299874350) (lf 954870335466537012))) (node (node (node (lf 42333143965709) (lf 6862945483724127797272) (lf 42333143965709) (lf 42333143965709)) (node (lf 12215287954) (lf 1062938032812687382) (lf 12215287954) (lf 12215287954)) (node (lf 14430134471) (lf 891797393312874522) (lf 14430134471) (lf 14430134471)) (lf 3219847)) (node (node (lf 1252047977422454807) (lf 6641539521041959993372) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845856923) (lf 1125974681820758024) (lf 16845856923) (lf 16845856923)) (node (lf 14832803997) (lf 7748524317148222898218) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 52228882915351) (lf 7527109338470707314718) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 738668406630416398) (lf 179226167328839) (lf 179226167328839)) (lf 197920146923560) (lf 3219847)) (node (node (lf 1044928033423917192) (lf 725156514947497992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61029271330891) (lf 1071946878649925652) (lf 61029271330891) (lf 61029271330891)) (lf 16980582581) (lf 6862891436130552741904)))) (node (node (node (node (lf 172045) (lf 8043564121643404345360) (lf 172045) (lf 172045)) (node (lf 90671650296583557193433100) (lf 738678858970333196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125265038) (lf 137447141310484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039929)) (node (node (lf 1216014783430770703) (lf 8043564126041450856472) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 1044925284308811812) (lf 12416639143) (lf 12416639143)) (node (lf 16711885001) (lf 9224137738959569895460) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 972878685320454280) (lf 8043564128240474112028) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 1044909887320522760) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 1126029657402867780) (lf 778321) (lf 778321)) (lf 3391821)) (node (node (lf 1319069) (lf 7379481348182792060968) (lf 1319069) (lf 1319069)) (node (lf 128107132035209) (lf 7748371179367729233934) (lf 128107132035209) (lf 128107132035209)) (lf 16846250187) (lf 878297595049787416))) (node (node (node (lf 7305658333200028598407) (lf 1134986279391297552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 88520216051726) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 1126029657402867732) (lf 50033618231379) (lf 50033618231379)) (lf 69827243499579)) (node (node (lf 82209907429036952849072140) (lf 7379535382582227583000) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 108862456250436) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356811) (lf 8781559996377811468324) (lf 138003676356811) (lf 138003676356811)) (lf 3490077)) (node (node (lf 102814874558603) (lf 8043735265026314502172) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 6051207673089068548108) (lf 12819292319) (lf 12819292319)) (lf 1777825) (lf 3408225)) (node (node (lf 1324087980348211239) (lf 7600959373956556062766) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129207314800843) (lf 765694402843820052) (lf 129207314800843) (lf 129207314800843)) (lf 15906676941) (lf 878300894658461736))) (node (node (node (lf 10403029131) (lf 7526983234382605828120) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 111061479538708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960776315090) (lf 1062931982679834646) (lf 120960776315090) (lf 120960776315090)) (lf 16980598973)) (node (node (lf 46731190542357) (lf 8043708241229526974488) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 639585915219591176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 1125991174495567910) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 85835946946058649289785356) (lf 6862972508620426952734) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 104466222612640) (lf 765688907030675468) (lf 104466222612640) (lf 104466222612640)) (lf 16040927463) (lf 3309935)) (node (node (lf 57727112241189) (lf 1135009369135480890) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1044919782924828692) (lf 130305886871693) (lf 130305886871693)) (lf 16040714415) (lf 954873085252239432))) (node (node (node (lf 95118293049483) (lf 7822176175558769311768) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363464596172608667668) (lf 747686059164614682) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8191327264458147414166) (lf 1125984577425801242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 118209782210711) (lf 7600770212876601507868) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 6125057697579801018376) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 909835981346619460) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 86441664369572614550798350) (lf 9150422816960100646942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118210990497927) (lf 891790796242714638) (lf 118210990497927) (lf 118210990497927)) (lf 128108608430249) (lf 3441021)) (node (node (lf 1342104577880981547) (lf 725164211529007112) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858300615) (lf 909818389160312852) (lf 114912858300615) (lf 114912858300615)) (lf 16980418741) (lf 702640715162943504)))) (node (node (node (node (lf 565269) (lf 8043618164838932889616) (lf 565269) (lf 565269)) (node (lf 95119232770189) (lf 76974471544844) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 1126008766681628692) (lf 5436448785) (lf 5436448785)) (lf 2040041)) (node (node (lf 6420178585566483398790) (lf 6715425574329711493144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282290327) (lf 891803996489564198) (lf 12282290327) (lf 12282290327)) (node (lf 67626206978075) (lf 1044925280483311652) (lf 67626206978075) (lf 67626206978075)) (lf 3424537)) (node (node (lf 50031738724379) (lf 8043600157037493141532) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 6051171644292049518604) (lf 4228341815) (lf 4228341815)) (lf 1056861) (lf 3195219)) (node (node (lf 29140078370853) (lf 8043618178033072422952) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 765690006542303246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613) (lf 954870333587488792))) (node (node (node (lf 4899086345) (lf 6862891440528599253016) (lf 4899086345) (lf 4899086345)) (node (lf 61026049777679) (lf 1071945231530573838) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 7305649325995941199894) (lf 120410953392339) (lf 120410953392339)) (lf 138555311341754)) (node (node (lf 114908697059465) (lf 8043618169236979400728) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 130852689133636) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 8781596025174830497828) (lf 138003407790235) (lf 138003407790235)) (lf 3162407)) (node (node (lf 102815008776331) (lf 981870489130188828) (lf 102815008776331) (lf 102815008776331)) (node (lf 499769) (lf 738667309266403340) (lf 499769) (lf 499769)) (lf 1925349) (lf 3514795)) (node (node (lf 161631833538599) (lf 8043618184630142189620) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634004080183119200394) (lf 945838390622994452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301) (lf 954870334661230632))) (node (node (node (lf 11476787339) (lf 8043492068447412797464) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 130852689133588) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 738675005847797786) (lf 48934106488855) (lf 48934106488855)) (lf 14093889002893577404478)) (node (node (lf 3557007381) (lf 7896161310237346398232) (lf 3557007381) (lf 3557007381)) (node (lf 138001394393259) (lf 738665108095533064) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 9224317884044176670758) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 85837127663781805736230924) (lf 8043564129339985739806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 909804095509397516) (lf 46734412161093) (lf 46734412161093)) (lf 1958119) (lf 3252619)) (node (node (lf 92919941079177) (lf 981896877409255500) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989769868) (lf 747687700647411732) (lf 990906280989769868) (lf 990906280989769868)) (lf 16040960233) (lf 981901280086278228))) (node (node (node (lf 112711552966797) (lf 9297915701458217795608) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515701) (lf 909815645750247450) (lf 1515701) (lf 1515701)) (node (lf 5973385289) (lf 7453232293481722200100) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 9297870667660967264284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 7453223270889304653832) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 945866977925742660) (lf 6376087583) (lf 6376087583)) (lf 3211591)) (node (node (lf 122606218043535) (lf 7600959365160463040542) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466154191170060422) (lf 1062927584632930318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712016073) (lf 3359103)) (node (node (lf 163831125229611) (lf 88519813398536) (lf 163831125229611) (lf 163831125229611)) (node (lf 122609439695047) (lf 891806189405683732) (lf 122609439695047) (lf 122609439695047)) (lf 138555109966004) (lf 7526983229984559317008))))))
set_option maxRecDepth 524288 in
private def p25363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33e227dca931935117e22c84fb07c612740068ce708be128c1f6844504e609bc6708c81006a32a2670c30b04fa30c452c8ce099cf0f0c2cb8c1688bf117c549c27319ce09ba22fcc7f152600d422f8ca699cf0c2c13e8c2914ae33861738356995b065419981808e93025c1d5872d8d061dbc386471d8a8a159c2b2803700191bfe04b86c5851a1c0234ac59108c11a16691870c8ce315842a4466d875e362438682cd0cde09cc349828b01d90fd61838d92836f06dc1fa45a78b2a11862af854887eb004400a82d3801e2ca2147c6c3051b1d7c342423d86b6166c1e141b7807605b41fa8151007e02bc0588193015602240db8233047e08f4047828d051e0b4c0a88011002636241d782cd0e1a19bc34980ed05163652169c03b03260b4c1d7445d88c2117429242d38022003c38687110cde19cc34986a905a50a3e0088015093a128c253828f00b22ff2147c1b501c602ac00880130072020414784648af30dac37f866f0e1a0eaa28fc55f0c290a3e10f86750a3233041ae800d051e00da28cc5990a311196008801517f90a3e2378444851b08cc0a8811901c6004400a801319ce0a3c2cf8d8d0102020c10783c5051a0dac232851f043e32646518a8f193615941ac859308020f4c2a4820d05c6179c0c0857912fd147e6008ce107660ec42b28670851b004400786fd0dfe1c0c336866f0ce61d243528695025203b417c828d1b26169a232c0810a3e33841ac8465180119c62ee8ce885a704a407682f905a635d4254c7810dc50a3e24e81b502a2038c0088015002600e414784a51b1a02042548369006e19c410f8675001a0d6c64d467581a22fa2338c67106b6338a338cd8d001a034467244a9810212a428fc21f19320d6464d859b0a3d12a6670835919c6119667484650b260f0a147c4d5093a05440088015001e004c147836b0e0e19d434c80ef01da13e4231845f09520d0c39787811ae90a3e6c68081051e087c338859b19320d6428fc51f078519c665b8cb90b2a1466176820c851f3634670835919c60a3c28c45eb8b22152228fc40119451196671828f880233a20dbc03d02da19c401e803b02da06dc14583f502a202ac00a8013051e339c1f681bb0d8a19cc34a80ef08b2119402c850119c111960408465043e08942808cac88cb1194280c5650c291196645822919e10a3e01e85eb051e0c1c1a18d4b0026003c0088193015e0fd401e803b02da06dc6c78465074e16a2232c4d50026003c0088193015e00f401d81b71b1e05440dd83e3007602c40c980ab002a003c36286730d2a03bc22c850108ca361a28cc3c30b2e33aa232c0010012016402d8ced0aca0e02147cd4b09aa004c0078011032602bc1fa803d007605b40db8d8f051e0a340a88d931aea057c34086b10d6a1cb433b867b0dd21c646c1803d02da19c42908519007a00ec0b680b10156005400780131b2e147c33687490b4e339c232871d01dd11961f684a308c9365e1d383ce8ce3025c34286710d8606ea673cd8d0102020c673821f044a32826a5c03d02da365c17c8d4a86f70d641bd4d9787ea00f40b68d4b001e00440c980af007a00ec0db8d750d021b8c147828b02a202ac00982cd05a636562f48273000e03440408c03043e2fa26a5cd4b0251199633386649aeb1abc3738d749b2719a4270834902be1ba46c8c7750d61363e18182170dae1b6c33b867b0dd21ad46bacd751b05339e673822907ae32326c6c05900b6338a6c5c2290365362609486a90ce61c441d7445f88c6117c25485250e5e1e0439a4d879b0e020a280c50107da117c29287370cee1c5c1e785a89a97352c3524d87878a16a26c2c059043e02026c1c28d051e0d226c0c285164d35fe2aa85489afb1db43a44d7b9a8e0eb26bcc2cd04e50fd61fa803d143f08dc6a5875d8d9a07ea360c1fb0d9619b43a485a887eb00f401d816d046e06dc147828d02a202bc0c980ab002200540078013041e0c0c1fa815f0d621ad433b867b0dd21b6c1a4821b0cd2287c04383c50b4617ae3a4866d0a3f1afc0dd43f582da00ec01e8237036e0a341478d7901de0c0c0c980af0162145428f84d506921b9c340875d0efe06ec36086c30cde19c4352870d0d0a1d4c094809705a219841fa84630bd5172e0688b2e87eb13542e583f49af308dc01e871d8d2a19cc36281ba87eb145428f84df06920eb437883f50cfe1c726bbc6df0dc219dc33c86e90d660d246bac51f02bd06de0db80ed1ae71b146b8c7550d2935be1ae80d10019356e6ad836a8e0b1ccc3824d6d846e07fa6b5c023014135a638381ff0dab19d436a4d67875e351c0ff4d658cea1b226b1c6c906de358633a87069abf05b409480970d4a35763b786829ab71c1439986c68e1f1d7c3874d598d761b2a6abc02500191c9639987248e471d543914d55847207ea6a9c4590c15354611f81be9a9f0e141b546bb8eda1aea6a6c0bd004601540514d4b9a4606ea6a1c0551a85352638983ae9a8f1b4c389c7330e2535161e383ac9a8700bc00641b98cde1b040dc4d359a6a09ca6a0c3eb1a7f0ebc69ec36f1a7734ac38646f58eda1bd269cc0d104e534de10781fa9a6b0a2c0df4d33819200ac0064d318a8e34be02a8023001934b602a800c9a571dbc37f46cf8ebe1b3a694cd1f1a4f06fc692c6cd1a471dbc3604d2187d60dba68fc23903fd) (q (ReplayFast.packedGroup 6 0x2516446808f1181250e2bb85850c25250617a82ab0d4d211644e808f11b91b86444808f11591b66443808f11451ace41e808f10891a9e13d83490dbe1dd437442998cd6114439382778cee1d8c30c411582da0464071803b007a02bc0c980890022003c00981150c4e0a64154834d06a2351c353884905820aec427885105fe363c3d782f103ea09dc3708d770cf20c9c36c884d042e080442546a786a20d3415482c3058e0af46c98949128e251417882ff03ea09dc3708d770cf20c9c36c8943042e08044a0429980220054007829916510fd63af86a6853300e401d80e319da05b401f8013001e00540088193007a04546cb8855109202bc6d1831d1b1a0a140f581f3149215ac2c2829910c2214415786b307ea216c2fc88629b1b00e4009800f0022064c057803b007a212401f8855063a213c17f8da503e6161443082b31b19369601d884f05fe0c740a880af032602ac0088015001e004c6c28bfd05a2214c197885105563632359c48109b6114439387290cee19e43b186b30c3a0cfc0af4da3807200ec67681510156004400a80131b4a368c5f14da7951e0d5a6d1c1511b0a0a046d14da5807600fc42a80ab00220054009803917c636146d282271b4536960438081036610a402d854f1af214bc1d14da38c4e046467082f105a2214a6d0c2e7053209b26cfc5690a9104560078015002204545944d9d8b16171a6cdc5670a91043e071810e9b3315540d94a178622069450b83569b2f038c6ba4d8f85fe363a6cac7670dc1352e2cc854899db0464044819503020464676811f1a95364e17c82a905860b1c15e8945128e363e18f8d8d9aee09da6c3c54b0a91360e18883569af3154c1ee4d758332043a6a5c34f0112060c19c85290a1a144c5498897011e235a6a3c195030133c62c5854899db0d3c044818306660ce429485131526292e45d808f11151ebe4a482c710a51d7635b83490cfa1bba3a4ca4b06ad19ce54d835689f704a422f81fc874f164433841b792b2339c426411582a202ac08a80590102087c3394115836e054405583a7022a000c003800b0102020c27d8673802200540098be289f70f140b6803b09f60eb438687110cde19cc34986a901da04a4368c28b059a19b227dc20f02da004400a80130f5e2ff427d82cd0cda0a2c07686930cde1d72336c28504d913ee09481f708bf1aa43aa86d0822b0e9c0db815102da00ec08a84fb0cda00ec055801319da0a2c07686930cde1a94366870d02520b3413887490572083c18881fb18f22a3422f4ced815609cc16681290d5219cc36887110e920b340088013041e07dc5f044fb822a0e9c0db815102da00ec04484fb0cdb023c3364bf38e1a0eba27dc0e3007602ac00884fb051603b4349866f0d4a1b343868129059a09c415c82810e92083c0fd8bf30532338227dc119007a02ac008827304de0b34656827d02521aa433986d10e2213ec3a4c087078a0eb227dc309059a083c0d281f712860cc46704115802a004c08a84fb00b6326a27dc115074e06dc0a8816d0232038c01d803d0156022400a80130102020c1078c8919362a3c63d835b001a13ec0fd808f0e920a640e3818112a20ec44a744fb8d9a1b4433786730d261aa4076812908cb0a2c6bc4115874e06dc0a8816d0112119408c80e3007e00ec01e80ab0022005401c8081044e045414580ed0d2619bc3528129059a09c415c8bf514a2117a1d3c1b702a202ac00880150026047c1d3808f09f6000c003800b01a20204041820f078a1ebc251897d18051ebe5f18233181a2ff460b8bf50476165c60a85630a92069c0e644fb802200540098be302da054408f83a7011e13ec01d80ab002200543d7828b01da1a4c33786cd0e1a2ff40fe83ab041e0f140434ce1949a0d5a3d7c089023205b40a881b7093a047c1d3808f09f6128c67080090002038c01d803d0156004400a80390f5e021c1e28bfd046608ec1d5870d0cde1a4c0778459088a2fe4617856303a133860558011002a0204041820f078a2ff44bec3ab1a8e07f23d7c27304de32b40d287af19c113ee008801509f6016c60644fb823e05440b6803b0156005400980810106083c27d8749051603b4349866f0d9a07f4644474984e60c2c64d83d704591a0e2b181ca89f705440558081041e047c0b6811901c600fc01d803d0112004400a8039022a0a2c07686930cde1b340fe8bfc88bf0a641ab411584e609bc65681a504fa252c4248a5102290e9e08f81510156004400a83a7000e002c0688081041e117c2518c0e88bf12740b68011002a2ff46068c1703ee165c36683c30cde0f8c3418096874f047c0b6803b002200541d3828b01da1a4c33786cd03fe2ff21d3c4fb0946117c0048001023e12740db815102da0464071803b015602240088015002609cc1378cad074e021c1e2894d17fa07fc3a486cd07c60fc41f6866f0d2603bc22c8445190232fc654856307012536142826e874f00fc01d803d0022005401c820f00f625341d380970d0619bc36681f717f925364a6885712fa0b04673c199022b126408a4ce184fa33840d28443088a21242448a938332045227dc45f08cb016c00880151819117e26a811f036e05440b6803b0162064c0558011002a004c040820f08ca07dc366866f0d061a4c04b80ef01da0a2c22f835906b60d7427d84a307da) (ReplayFast.packedGroup 6 0x3ac4564157863a064c35986d905fe055c35886770dd20d2415582b30dc2363c2c282a503e1085e18181570d5e1ad4340867b0efe1b6c10b81f504b6172433288cc855f08dc0dd41ef90a2022c444415981c600e46ba4131866a183a096c12d011e02344ac412d92fe022c4db412b822a038c01f803b007a02bc05881930112004400a800f002600e40ca84cd02620aa41a68d47031213dc28685110a260564097812b025a07bc440887b10de199c1928637055e0ae443582f506ef198416ac6e706910abe440866710da0c7c43582c50c1d07be295834d0326022416082bb05921b7c39e82af05aa07bc00642d58a5614a41ac839c83df070c12e82550b2a082c2c185e7044207ba157c1930db21b8418f8a4a82b3038c0448195069a0624288850d09ee064c157883b110221ec43c866709aa10dc0ac88770d5e1ac434086770e5e1cdc292845d08fa12ac394887c855f038c0448195069a0624288813f85760b243074131899a0654071803f007600f40448039027e0cdc19c82d5026221c43ca8869011e21d42898425030604ac0968da9001a105c341803682630b5409f833706660c74266819501c600fc01d80b1032602240088015001e00e41bb8513030604ac0968131073e233445b88a9118e199c31b84fd0dc6109c29d84790926232415786610efe1a043b086188927124c24688c3086e2312371c16316510e7e2128da9073d0dde09f8339066e133401f803b007225141bb85290a5614443ae43778076133409f8339002600440c980af0666292c19b86e1108a199c18f86d9007e251401c82d5032a038c0448183025604b40988d9901120ddc309c71d0c190dde2c281f10be6159c0e88615000a0ddc221847685ab04fc19c833706660c742668195022a00fc01d803d015e064c008800f0c2621c441d888110de21b4434866705f2023c0ab88750d5e1ac428984250d0219dc37186e906920abc43e82d5092e18dc316853b10f6139c43f4613827e0ce419b8333063a13340ca811501c600fc01d80af03260224008800f0072250c6d58da70a26184c0c14da786720cdc199831d1b4d36ae42088cd116e22a433382f902ae1abc35886810cee1b8c3748349055e232416a862d0bde232a309c6131b33122c6d54613884a02ac0088015001e00e429d86131b32000c6d285770b0a1832309c425000201946d284110aee16141b886129b4f064c3708945108a292c359866705f2055c35886770dd20d241578d8f0b0a0a140f94d8f91b2023c44c4943827e0ce419b8333099a0654071803f007602bc0c980ab0112004400a800f0026363c36f8513084a250c0c1848b06e211dc29d80cf1b4d1b7e36f88cc9287038c0ca8183128636ae24b860e9b2f0ec46cb4da986b20dd40064943884a02ac0088015001e00e429d8da70006250c6d2c4251b4a0e826d3c6931b3136961b981d103e136660a684e51b2f020c5944d8f83261b8452586b30db225061558d8e827f065407180891a8e04fc095812f04e20c4c1ab48e98e3a182a3bcc58507451d763ae860e8ecb015c040475d8b0a14041d0413f81c602246a380cd027d1cf6333866b11d11b5e33f8740827f003c00a8011015602240718d47032a062409f850d0dad1ca631585ed10fd1b7e33386dd9152228418f88b68daf0534349c057165104fe0ca813f0cde19e618583568cdf020459444cd832a038c0448039099a0d340c485290221168633c876489f3056429286b10eea1cda266c195021d10de2678436879f1d740ab41818eea1b5a08ac0e3007e00ec01e80af0162064c0448011002a004c08c816d022a06041a6835106aa351c1e7883910920b0415d82c9109e2144430866b063e048c352866f0d2603bc0b2844f899a13a4277885f10b610de27c8436863f0c7c4a0444b8402070c12a43cf86aa038c01c82c70687252c13dc499022109de335827b04ee1b7a0c0c11502da046401f803b007a02bc0588011002a003c00980391b2e060441c884910aa065c2d0834b0686059427784f309ea216c42b886317c60694425830509ae10bc2c185e70b3e1b721cfc583073d059e0cb84f300fe059a1a1c5a1069605b401d8039001e00540088193016202bc08c81151b2e060441c8197109e059426684e909de13cc27a885f10b6215c43183430cd21cf4318864d0eee1de433c867b0e521c6422784a3079d10de23d84370a4a112c6c4c7370e4f1dd4393473d863a214c091832f0d4a2144432866f0556199c349834901de1bbc23d85030cfb19f439e85248e2f0cc46cc88528687135c2d0831d030200e40078015032602c401d803f02da04546cb80e306860bd4429812306621a9443281b70cde023c34980ef08f6140c29287350e6e1a0433b877f0e2e19841e784a71b11366618e833510a221946bbc667128116860b6803b0072004c0078015016202bc01e8119022a365c0c08839032e21246bb831302ca13cc27a8d9910ae218c42583050b41368e1ba80369b330c4c0d28da69aef00e40098015002200ec0b681151b2e060441c8d771b270c5c6c6cd9917c51c6e23c84970922218442d82b309b20a622d0c4dd0b421b7610d83d10dba1cfc38d4d77832e0d5a373c6e719db1e043bf4a498d4a251e3b78692830300e401d8119022a365c0718089032a06040c183390696149c28981650d65))) (q (ReplayFast.packedGroup 6 0xc4c0cb84ef02ca05a402b844f819a053a0e2c5f3038a17bc36f88db11ba22ec469866909550c9e04580e3032602240ab879702b2225407581ef09f20c9c44943758a4a36242284327884a0bcc44b84370cd219ac44d85ef11310c760c980890f260c9c3408d990f261a0418e88590dbe0dd218ec7930d020c4c0cb8357063a0cc443288530a0a113c27b88610a02216c240842f0c26217c27486e08c27199c2678637077314941dc86608a030c4c0cb84ef02ca05a402b80cd0c2513de33385f30bde216c43184ab85f618b426c84aa889f1e4c34081c50c1d0ee66768734838b16140f881c50c290c9e3c981930112055c22785290a5e122c24b849110ba218442d866b086e217c09a860f038f071c09c83b9064d04d61898197026a0592227c4250f26056442e844f09ee218433584f910b610dc179885e89f30c4c0cb84ef02ca05a402b8267038f36a400681c7006d13de21285f305e617bc42d885f10c619a421b444f82b20dd627b860e85e7065c35341b78072004c00a8011016202bc01d803f0256052c0878115032602240db8173011a13e41ba84790916125c2488501073e0bcc34083cf0723002c13842f3832e0e4445888e3055619ac18f8277117a0bcc23e4391832e03ac45a88af0cd60acc227843706ae0a6445984d7072222aa1cfc79d11aa1a041cf45018f321c5a1bac0e30e360dd428086df0c1e1a04004800b11d11b7e28783710dbe0d7423b46a789d219ba227c2b30cd60bcc3534375832e1e7434088ad0e3a0dd446c866b063e113c45d471d866223746bb88ba8e371e6445186df0e2f2294075889f0d030cd434046df884a143c1b883a1082e15642be86de8a0310942c2837502b20e8419a850089f3022c07181930112055c443842509f211e4297848b092e124444a8899112619ac15984370532225c26c84d71136223c1d883df07ba01e403f85c10cee06cc349c13518bd13e6212808b02ea05cc0c984f7113219ac0ac889501d607bc349819709f214ea349c4e909de225c21b889289f3142c44b889d06ee0f3c4454377856619ac1bb41b78072004c00a8011016202bc01d803f0256052c087819301121e4c42781b70e2e1a0442884f906ea218227cc14b032e04ac01d80af03260044009866b09f11a060e0825504ba07c42ab85950d2513e618f8853089f0c341ab4375832e16141ab81f30aaa0c5c0d941b7909e065c07181930112055c0db837508f214bc245849709221c6c42e886110b6218c33582b3086e0c6c14c885f02ca135c09a81390cee215a1bac84f084a065c0ac885d06ea13dc430866b089d13de212877889571984326877f0f021dc21bac1590c1e10942c283a106ea36920b3c16710ad113e255844f0a7512ae159866b09ee142c42f886506560f3c429837785ea18dc1bb43cf832e0c34197835682b310940ac410f832e043a193c4410985052e0958115007e00ec01e80af03260044007814b05520c9c1e788711296241416182cb02e6266c25589a6879f0aa416082c70592228442a884109f22322193c14b069a0aa4095811501c600ec01e80af03260224008800f00720c9c34088491076022c0b988690d060f3c17c82ff060621bc435886705720b14100825504b6158c0e780010006184a341c66711011a061aa827b81c609ea193c14b055204ac08a803b015e004400a800f00260b0415d82c705920c9c59480ab01121a046c28be28d030d3412a81dd17c50c9e0c981ef0d02022c1938839109e12ac4304681909a20f4443889909f305cc255c2ff0cd60f3a10bc08f011a21320a5c12b022a038c01f803b007a02c40c98011001e00e40a5821710e2252c4828a9302ea11e424a849b1342269c26d866b09f1085e0a5812b022a038c01d803d015e064c055808900220054007803919ce2124045808d10d2085c594447d86620d5a10bc015002200e40718ce7109221d45e784250f2a015c041821710d611f41a78331066a0524436850b09ca03ac29d848b10f111f63b283110022004c3408d850356096c2ed86de842f20ec008800f0026085c198833510de250443642178eca015c04188750d06052428583b10bae10520acc3710739052e0958115007e00ec057819301560224008800f00260564255814b10aa2104045817302ea223438e8a11164e283c23e82170e520d5c441821d061609540e086dc8e3b1e6c066871c8e53085c50b88828e3b015c3b2800d028a112e198844a829712ac0958011002a003c0a58b2900ae0b94374c0cd028919be285853a82af19bc266414b82ae12ac0558011002a003c009814a8dcf08dc0dd8d251ad9052e3738765165105260a5800702911b9e0d283110d011b86284853a8dbf17642a446d9885e179a35aca1d06ad1ace29683568aef15dc349c57d0a910e462858425069e13941d8853b082a10441c8824f03e1055e0ab80cd09551a0e00880150d0519be047808d036d055e0ac84ab0256045401d80af0022005400780390cde055c19886930289055e34980ab0112051c0ab84251b52142c6cb841082af055c33388448cdf12ac09580ab002200540078693028a19bc341c30b14a20d5a340ca4706ad19de2148da90a160ec4208466586620cd436f44cd90b2022c44844ab822a004400a8bce89271ba41a4447d86620cd46d586de88bb0cc419a8272873f) (q (ReplayFast.packedGroup 6 0xd74220437f86b20dfa1bec35906f9110e1ae8442888b0d7422243bb86b60eea1e1c35b0785045e0cc81168227066408943c186b60f020c1c1950305061e0ca81868d930164364423d80ce08f2378c6470c851b5e1a485250dae1bc2379c3490de61bc2394c40b0bb91c760bc80a08e371584205802f00ed1c5e02a80bd01091bee0638179025519de02e8676883308fc11d8ccc8827106429584128dd7166c1a146e382da256a370c35b06851b7e02f8243005a02a21cfc05f073d1b7603182eb04191b262c7822504151ade69d83ae8d63090c01681d0863f0d6c18f46a780be02a2351c38506cd1a862a685488d3f0a2c22c86288d0f1ccc343469389760f0a348c36f0d1f34ac366468d86de1734345c6810e011a0e6ad81be8d031d7c3a9467f83ae269233dc4a7075d19de0158179015119963b787508c53358c0df461d88b20dba309c62913a517d66bd81fc8b83204c41380910ffd140628088030122205a280c08d011e257a27cc12d104913de0c780d7056a042226cc5f50a9112ae2e683ab092f1c4c3ab41f99a4a07e2247c42909ca14ea0b4c19702d11206068844488f30c1c327444b8b12177220ec35f083a0f4221bc02b013d0ef602d83bc821f043c0de439f848608321c0c05900190de602d808282af035c26d815686ef1cfc347413b80ae04ea1a1c54d0565057e270815f068619421b9c4e1060e19440ad83438ef60c9e39f86b6863f166c2a44305860a24fc495812112010c16182897b023a275218ec58b0c7d0c1608f811b13210c0616881fc85fb0bf43fb8075101d0bf60378071122109e606a8278856715642a4429980460a62154c06700190a6602f800c82af06440ab427b80ae003213bc7670d3d0806375834883df153c2a441c58d3e1d9c34541c38aa20f720dbc73f0d41057e183815e835b149434f87670e7105d633d868c82af04240ab815e82e70a8413741678aaa17fa0b2c67f0d2105662aa81b082af1ac43ba869c8297272c31889de827f03246ab413b819a003209cc30709c218743288763026f1dd43b941358e661bea099c67f0d4504c617781b6825701740a7411585de0512088c56100ed043e3648d6106d902c6067807f80ba003203cc07905f60bdc487407992120c14494407786b20e0201ec03f007600f405780b1032602240088015002600e408a812b0296043c154811100ee2124438808b02e605d4046886910ea1a0c212813110ee04e423c852f0916125c43c887d01d610dc436887b05720a6426b887307620f7c03f8079035a1a4c33b4131884a1e540cb80e309de124429d82f30a1e21ec440887901d621b415f82b910fa21ac1bb886f056604cc09b407782220aa4071819301120b0415d82c9026204ec04680770f3622a446088a1119203ac33588c50dba070c09981371186120413b8301119613d409a413789de04d2099c1370266003209ac351038d01de071813500ee04fc24586de80ef0b2415d82c106a20d34154879d114622b446c88d30cd6120418f827711760bf403b8884826b0b2415d80e3092204d436f860e826b0b2415d82c106a21e7445188ad11b219ac18f8135117504ee04482c905760b041a8834d0552064c3c9884f10a22184335831f0f5e04ec42d848104ee0bf442580778896080412a81dd045601dc006813318bd04ee3c9808905820d4409ac4ef032e059409b8133001a112c6c641318576044410b81ef099a04c404580eb111a225424581588263044410b84cd057607bc16482c106a20aa40c98855109e2184335831f0f5e04c442d848104ee0bf442581350916217421b829910be135c09d8166826b10940ac82f310ba10dc42f4131842e133415d82c9092205643074111832e038c16382bd026204d44ce80eb1346123c0884135832e09ea098c2c7032e038c1a1410f829604ac01f803b007a02c40c980890022005400980390262043c4248871011602344348875026a0c4c0cb8683038a04e42458156856707246d141c5862610940cb84ef092214ec287815790f203ac436833506ad04d64358871084a1e54341813510ee04e423c85290a5e122c24b887910fa10dc159887b0532136426b887f10e60ec4208841507ba0dcc2ec85c10a9104e643b842505e6056443d843710f104d6438849110e210940cb84ef0a76143c43c80eb10da0cd46c983568263052c0cb812b022a038c01f803b015e02c40c980890022005400780130072043c098879b10aa022c0b98175011a2234460815706260d5c0e28331066a11e429788cd116e22a407588c50912230c30988c7026a0c7409c800d03870de40e18036863b14bc18981c7832e05920e2c313032e0d5c19a88a901d623142878197179e1b8c213853a836f03341394157832e19941ab8665061a0c5c18d88cb0cd21b740e0827104aa097400385d9041504c601c8015002202c401d803f0256052c087819701c606dc189831d038a14a4297848b092e12440ab813106ad055e04580e3032602240ab8797112a226444980eb0cd607bc21b8897026a071a0e2c08d02ea05cc0c98089064e0c4c0cb80e306ae0cc419a81c5073e1b7c46e88bb11b2140446984810c26235c2748509085e14ea1cfc313032e0d5c0718331066a071439e839f084a0bcc25584f711c6239445e88df11c2120430944f781d622bc21b88b28957) (ReplayFast.packedGroup 6 0x14c4f74dbb8c3e161a6dcc2a1039d36de1c583851401316616e863e89d30b0415c81ce814f150c29e81e706ae087462c820a814b029400080a682d301740bc86fb018e051427481689b6b0e54014837c9b672dbc0b68bc89b63152c4314d4f87e6353a0e2c2b7090e041c0e280b8995b0d642978531073518661ac852b0a520e6a236c2bb038207c20c3c2b70c31040e012810281ef034407b8273195a0ccc0c3846d1b6103de068833701ee061c6d8c50d088936be2a181d1039e09bc139833105820a0c1ab4dad844e0d5a6b0c06108060efa42acd6110aa17926d5c6d910aa179a6d4c569006a269c03b848b07451cf601685630e79369e2c98405077d36960e783350572360a45dc8bb0ead368e273865c9b3309041ab4953843e254a6cbc5591a95361e332874a92a7082c4a98d869b27087c11083e09b23166c19a832f1159363e1be8077091f14242474d87843e22946c781b288fb082c10481b31b0e0c2423e4d8f86120d5a6c6c5950411362627781689b0f06cc16081ae9af7079c0d848a5843e229416081b29aef14440c346ad8d5a1c524d3c035134d358621785e49a7b077c69e4d59805a158c12881d09a7b06bc18881b09a5311d407f4d2783c206ba673c03500ed333603383be98b30c240d9430d861a0202436c56910d91d1e3a3857295ef143c2224af189721112247c48b091d2a061f883ae949715a401a8a4a85bf0b7c1054a4b839a0834104832f14930aec33c4a25841a19e410440f7866e03dc2888188942f0fc4396c3af0e5a025a508c5130bb9275611983f1012d22c62cd88b0936f066c0cc8027136d272e0ca8199119126de0ef804a936b066c0ca8243013d1d1e3828746934f15a41be45e1885e17820c1c51103051a66079836f0d321c1a4d1c4891343143c29d499d8abe182a4cdc4b9078125fe199850d0282061218bc055017a1c5c0418317038d25ee2c885570d41086606584710881060627081371b220604327815d05a208624acc0a70146144407b833700ba06124aac28304d9174624d81128aeb16bc2e885e28203179c2f1865d0aea164435040fd81fa000c080495380b20824198820a928b139427584428187030c04149439aba251c04b873f01e525062c58d86925708e44da4929878a0f8c1df4911919a263a480c11d125123a62b887530b4923960ef81ce91c7141c19683b891bf24c44c2811b138d23764758955023e254a46dc08d01161dca46cc0bd0099235e16881fe91ab129c35b48d387060daa466c9d3023624f2227c063089d232e25382d11acd232614f80f8918f00d40e748c582da04a452480f291830a8c30640b1804602c245ec2390d1922ee3438096916f009c00648b582da1dd60ff8775012d22ce315897a9163019c10548af80b60032456c067041922ae116808091530fb42bc48a5843e06ba451c32d0cc11d0e3a186ee914333b4330489f836607b244ec1d70375226e1ac8884913308941ef47738ee60eaa44bc58f0a91224e1eb822a911f05b404b488d83ae06f2445c23f037522262c78884910f162c442c5510a9103d607a818480ff033403f488380520032440c1370ddd21fe6a486d290fb008440b468f8d1e07ea43bc1df10ed21ee2c58d7e90f3163402d83d7077d21de01381cc90e7154c2a448718ef61942437c061001921b601a81d090d712f4067844290d309c413782cd051634a2433c3eb0755219622c84470881218e2ab85488ea7083c3a9473b8e7607f2058c35d016121862b0837c90bb28941ab485b95020d5a215c42b0bcd21662998539032e066c1ee808290a3157442848578d9a07f242ac42706f921460f081cc85ab0b5432f484f81923162425c38308b20dfa3b9c7730e29212630b85fc908b005457b483d8daa1d6241dc385104f007c5f54817902e0054412c01117c5205e57d801f15bd203e06882708fff020c18b822c8fef191c31e47af893a1164222479d858e07b23ccc01d17e91e5e668823717491e4e382836e8f0305840a2477f884e178a3bcc147032e058c29d47758d0e1b4a3b9c6d503f51dbe11d81fa8edb34940fd4767846e06fa3b1cd2703f51d7e6ac81fa8ebb00840098b088eb70b341364755846e07ea3a9c1d3035d1d461f68d3d07551d1632385a889eb05e421b42e985ba09c2170c2e105d10a1e14381dd02b10ba61748356863713d418d81688e8704dc326474195e2005461e473f88b20f8c03b44cd859a133239ec25103991cee10781b28e7319f43c2473385de1b9606682708d27032413944cd84ea09c20c7c3ed06dd057e0c7815e827319a409c41578906055a1b9c18f06e5085e10b84cc8cc7019434944f7890613da20ec4d7083911e633484788c3719ac30d415d831e05720adc18f02b5198633386608cbf199c331464b8cce197a30cc66b0c31064e334864a8177064c05d40b7832602da084c1910211041e0c881068c9b19a432646518cd21942324c6690c91193e334864e8d5b1b9435646998dca1a62355c7330d551a5e39986968e331d6c38c46db8eb61b6a398c7750e611aa63aa86a88e6f1dbc3a247358eda1d0a292c7410a491cbe39d85248ddf1cdc29243498dde0d22376c6ed069105de0c681768173064c05c448186ba12021dec35b077903160cd80c48187066c06143bf86b60efa0c4c195031106160ca81848883)))) (q (q (ReplayFast.packedGroup 6 0x6541f181b68a2f04040ca819702920d4c29982d50cba2a2428b898f12f218dc4c94517832a0b54080819702922a2428b8521916625d228bc1950a0b18c43168990890b035c52242d58a7219342f141b7814a023c5174101836e06540cb88cd036e0404090811f090a0b540ca81970f4614e42f185e70a4223fc17d84d30cd2184c0c58742890b06540cc81971072121424388f30f0a23f216ac101032a06dc090811f032e1e8c29c85e30bce148447f82fb0cd217240cd87eb033220e4309818b0a2e106c21088f711e6175c3c2830511da23f4192825f056e0b52080c1b70c26066c0ca818b032e0d4c29c8533107e14143d888f10ff6192c3c18927056e1da428b841b084225c44b685e30bae04042e4830512ae2404195825f060e0b523b4c1950a0a06dc41f819711e21e0c49384870c9613540c5830509fa061e33e8769030d1e9e09981651c151e1e2cb83428f07192c0ca8505036e065c3c387a70f06233627e83048f4f065428281b7107e12144b687858a721e123c3c19503361fec29c842112da1e162bf85e68f0706dc0ca81970a0a23c426a818b0cfa14943bd8133036e06540cb850511e2135441f8613032a066c3fd819711e237044bc85ed0bde25cc4b082b11c2519362c886448a0b06540cb83050a0a066c0db811d0fde1e9c27f883f0c2614e40cc85e30bce17242b585210cbe19043c185a10c9a249c6ff857f1c0e240a326c2b7090e186a282c197032a25420dbc195032e14144ba8951032e1414492819512ea1f4429c85e30bce1484466830709c217240cc88bf036e274424382b70c96066c40f861303160c14283865f0f0a1e1c33e86f30836097c4e685d7136514861a9853312f619720dbc64b0a0a066445f81b7056a1482325c195032e0bfe3338304836f14144c082ff0c96066445f8197124a066c40f819512ea184c0c58349092606dc09b8dff133e010427b864d139d26060ca8975032e2546196830485ff065c2828925032a25d417f8307137e17bc466464d8bda2334270864c8c97066c40f82630a4337fc4cf45058c26066c0ca818b1c02192c08d82f910061414290851b0906121424389891302263439c893b14821bcc1318e0d12a129060ca82b10be6259249dc1950efa17b47074739832a065c39c4505832a192c08d8613032e14144a883051c020ad40cd81950236200c131804105f2062c29c8667064a24ec379834902a61e1c1bb80bb0a2e197c2e485e28a0b0654325811b1c02141415b8dc28a0b06540cb85050e730c9418246438b32190a282c64b023638240cd81951006184c0c5819706a614e42998a4104c2097c46e895f0aea178c70685c90bae26044c383050c8a1084282865d0cbe380c39c4a418c96046c0ca8a4112ca38040cd88030316382417c820104ee1bcc3be8e110bf2384c4c44a418316192c08d8e0905f2080413b8e0101aa29040844e1381ae00ec0844e118c960be408d8613032a380c707c64d131d383629c85830bcd382e0848153017538260ca866b1b8737fc4c64a418c96065408d8e01033600ec401493d8b2e152249dc04104c6370c084464b832e14e4325893d0bce065c29983530cba1eb429c897b0bc5192e0ca819711f60c8c7008a4112760adc243864a8ec3121c0c3464b832e184c0ca85391c1215ac30d876119da178c2e4864b0609382629c85e69483191c70085390c8229042f34a738be624da520c613032e066c3fa819511f629045058043008224bc2c289069483066c0cc8a4114e616140254a73833606640264a4180460094520816d14e5381e02980411415249e0ca819712ee04744934901832a065c480483f832a065c0cc883f023a214a702c93b02362632701c11b09c2263a700c195032e066442f811b108d37fe29c85810bcd184e0ca8197060a14cc1a986270cba37f46fd86129bfb06540cb86370c5a24426fdc195032e18ac480c90112f137e6296853900be019c20a457b8336065c1a9822d0462016404143cb94fe28541e58a84858b0a842b185910a3e183462c848d058a368413780030016034406481cf0a920b242bd86b308ee15446d542c58542164462c85630c1a04c428f82c51bf637e431e82e70a1217c42a4835b06ba130c29983569bf7158c15085ef0c1937e6150860d04da17bc31f4c5985ba316418a826c91570d4c0cb819b115537de6d98bb29beb033416d82709be70b6413880070415045e1618495022d0f4600c802107a133362cd8ccc9be31654125820c9bdf044424788608e5b0fc411f872c9bdb0dfc21280769bd70f0421183c29bd3162c32986428ba7174c21385e49493091c1ab49a3819a09c415c827282b30cbc0d98a4902b123561f588d51a4125162118945088a268c2214de78b260f0a6f2c29504fe09b26f1c02f0141045606681149bc3095c04f4ddf8336065c0414ddd8aa211826edc28502b137660cd8195069e0294050802d04ad375e29c85330a92152c1f04d6b833606546b54dd58336065401784030141374e1a18dc7805214dc0cd853903320e6c6e380529ba3074c6e7c1bb14ed37361c1804c9b97066c0ca81970006020c1d880a09b93187c2ff4603850a180a6e3c35503e6009c0f64dc5832a065c006814714c600944fb4dc384ee08026e0c3070c9936fe2f48a609b7715642a68dba9b7b066c0cc81d30082) (q (ReplayFast.packedGroup 6 0x159453b8a83073607b453e83850cfd16c644b803c8b5706540cb8149150e0d3c1cf851715120d541a983a50b621da228bc195032e052401e814b14f21b2450a8a89033608f453f851707e20fac5178a7d00be378a28bc03d0336065c41689e5139a24d4316806d00de278c4d685c513b50e7e1a78195032e05245438207046600f40a58a790b1e2a241aa819b06a6066428b8a2f00be0e7c1058a77044229d42d58a7f0942216c2d880a11ad6000c015802f13ee07ac2228a6314fa075422c83eb10ea253c07286288b6314b429c840f08de12022d5c195032e05240a58a79007a163c02f820b15120f042e2862f0c7218cc4eb4517832a065c0a48a890bae0d3c103803d029629e42c7808904ba159c4424207832a065c0a4803d029629e43648a150b1e081c110801914e912160cd8195130e20b404589ba86e716246ee432788de111217ec5891b610b562028de6859f066c0ca86128297052c2af85390ab217920bbc34f04aa158c12d415d8a720d3c2ea85e50aba095a0a5c2d5007a15440a58195032e05240ae87d10a9216b42d781771355057616a803d0aa2052c0fa8195032e05245448199059e057431682fd0b12152400587a10f5a1f8413885f9148a035c3ef42fd83ea0b3c0ca819702920574316803d0aa214e41a78a870bca187c30682a114ee095c11c87c9137a16ac2a4415d807a15440ca8197029227ac2cf83530332239c3f1893f0a920bf44f384e106e6194406a877b13820c9c142815d00d201b411589ae85fb00f40ca81970292066c2d885b313be021c17e8a1485ab00f42a88195032e052454482d5090a18cc28b45d786aa0d4c1a7835b06ba175a309c009000a028228bc7d30a2e16a62c484608a2f29dc0fa834f150e095c4954485832a065c0a4863915110b560ca819702922a2401e8551032a065c0a4835506a60d3c16a858d14fe128442d83cd854234e216ac195032e05241aa8353069e0b5442d84a114fe0d6c6cd42d586ba366a0dbc05b07ae0f020bbc20f0336065c0438a1500e201b4490414b86a606540cb81491512066c0db817706aa0d3c0a58768836f06540cb81491512066c0cc87f50fd2207c41a862d106606dc2fc8485105d06de0cc819b0fd2065c3fa81950292206406a8a448297034440785f9088504060688442807b0d4c01e8101032a065c0a4819b0a660b5432e8a89029605de0bb86310c56208a0bbc8210c6e20da0adc5390a660d6c1ee414b820206540cb8149151214cc1a9865d007a066c40f88330c5a20d201ec101032a065c0a4814b150a00f43098a7f02b6016c50a83cd14f5056e1e283530a660f042cb865d1512377c53c8a850336065c1a98a15045e01bc10a82fd121a18ac487403d832a065c0a48101150a052c53c8517033614e4299819902b6083c109821514ea285404380810002001c02a805b145e29fc6bc808b011a06bc1d581d30e1a348c0bb89f71ba200f44648a6282ef26dc6e7415b820206540cb814902962a140ad8a7f14f216943a6874f0e261b541d581b703f5056e0ca81970292040453d815b002a27da0adc195032e05240808a8502960d4c0bb822f02b601ec1168a79136e29dc2568a2f0eaa15ee3658d7d0b4912b60cd85370a7206646ea802311b2012c0f4839a82ef06540cb814902020f2c50a84ad02ee01ac48444ad879628540cb806b12190f2e0cd819700b602020bbc51709fe0c8c1d28195032e05240808a85029629e41e58a2f02ee1ae439884ad0d8201840cd81950466029404f8405005a2a1c11c8a76895b134c31884ac879704040ca81970292052c53c8517150a022c0fd86cb1afa16a431883cb0b2e2a221e5c195032e05243788a8882b704040ca81970292052c28b835302b6285411782d780d6242a0adca791bbe015402d8a2f11b629fa0a5c14b0f0606540cb81490202192c1e5819b06a614cc1078087142a0b5c03689311242056c31386310cba24ca16bc195032e052408087830336192c1e5881d1052056c0cd83530a66189c318865d1055056e0ca81970292040454485990c89052e3c18195032e05240808a850c9629fc1e581f50a2e066c2bd8a751b0a28540ad814b1512190c32385a90e961d346918713075a0eac16b87f1103a005c26a832311590b5e1f18195011a06dc51786df1b9d052e0ca8197029204043c1864b07960d4c29986270cba0b5c0a589dd0c6e2782254c55508c10b5e0a589c882b704040ca81970292066c6c28a15002e04040ca81970292192c53f819b0f060f2c0fa851706a614cc3d187850fe2207441484d505f2056c19186af09520b5c31386370c62197441b47a38f0606540cb81490202192c1e581f50a2e066445c88cf10860c8c26a87a3115b0be40ad82d709521aba3d1c3530a66066431386310cba23423c2c1d30336066402089f7009600040018005004600a46e28a2f14fa039c3a8414b829618ac31689c68af706540cb8149020215ea3c1c64b0a7214cc1ee47698bd2216a325c195032e0524080823d00ce166c1e0864b150a2a1c1e288b1041e166c456823307c617346c385a48e8714e42f1464b8b3622b411e835b032a065c0a481010bb615242aa8a750af7008453d43cb8336065c1e283cb010e36142bd4613950a0f1c53d452187e208ec3b945058a0a14822ebc85b094229fa0dbc2330336) (ReplayFast.packedGroup 6 0x52405b811d032a047c4bb84d5007a167c0cb8539016a0c1448084fd1bf60c1c328877119da04cc19e865f0b0217242f24133816e0524057811f023a06544bb80b512020c1c26a803d0b3e19443b88ced032e0c146fd84fd02660cec3304133816e0524057811f023a06544bb80b512020c1c26a803d0b3e19443be8197060a199c083818b0de604cc194814a8267199c2a881950f62062c1a786f30656255c0e086050b52222412b4107815e052405b811d032a047c4bb819910a6066c3fd84d5007a167c4a482b5008202d448083070ca21ddc13b8d9509ee25cc2f9827912c102de0578149026606540cb8927024223f2057c03d0336065c05b87ad0fea0554130890d0b7202bc2d58206815f00f405b8155032e066c3fa80af04c224342dc85af068a065447d8199108e1eb42438137020e0394073891f127218242a44137816e0554226839f032e066c3fa8261121a00f42df893109ba0d042cf869d026e05d432740b382da05c40d68106815f065c0cd87f504c6241c12f891704c224340cc884706aa14e401c8043016602bc497858303e607c42f2822904a228320aac195032e02dc47d8199108e066c3fa89250f5a052401e835502aa05740b6815f067e0bdc17a890d123616cc2f78207090e05bc08380390082010c48385d5125d05be0cb80b702ba065447d892502920c140b781710646228434d415f82be05be0cb80b7032a05240b7892482bb065c05b8925029206540ae816f8c6a0c120aec197016e0664423819b0fea00ec0ae415f8332065c05b884702aa057c10382b70cd624940ca88fb0646062c10085a10332065c05b884702be1d84103415f8332065c05b8847007a37a42f785ed123616c449b415d832e066c05b87f502ba02e43448ced06ee24940ca88fb06460664423814902be081c0e2816f0cc20c120afc155032e02dc492819511f60c8c0c5818103260d2417a815e8327065c0a4819505fd06060cc8197016e211c158815f8bde246a0aac197016e065447d8149060a05540ba8515124a0e7c17d8323007a167c0c94155832e02dc492839f032a05240aa815e82eb06540cb8149073e02dc0aa892482bf065c05b892505f619a40ae819511f60c8c0cc8847029200f42cf818b0c9e1dec3be86f3056e0ac4103891b060a141c33e848314e505760cb80b7124a065447d83230332211c0cd87f50f5a052401e859f0316148c28e841f0836237c49a85bf0b5a16ec1cf807902ba193c3be86f3056a0adc48382070b02174c442415d829206540cb81558c5a0c1205bc149016e05740af873902a9057e0cd8195029202dc08d8803007a065c334898f0b7616f44c2808700de27a20aec19b032a052405b811b100600f40cb826111ba16fc4c2806f0b7a0e7c2dc85af04be257c3da86410a0a28a4364815d0a9105560ca8149016e046c17c8e010316065c0aa851b0906121c4c4820714820c14379893b0bda37f20aac195029202dc08d8e01007a167c0cb8155055a0adc158896b040e259418285ef073e380c6fe84790ee233b433085030c0e262a0aac195029202dc17c803d0316065c37686f309261b6c38c877d02aa057c36b8e0309be16ec46f415f829202dc08d819505f200f42cf851502be066c0ca8149016e046c40182f9007a167c0cb85bd0b7623744c2806d07a2086a0afc39f0a0a193a0aac19b032a052405b811b10060be401e859f032e107c46f85bb0b7e0e7c46e806d030102de0a4803d033606540c581970a7206643e88975117e207c181815f0bae081c2438551060a0cb4309856b0bca162405b89cd0ba6152205bc18b029206544ba819b103e066445f85d7040e19ac243815f0606065c01e8305065a141c2cf841b011a02dc13089ab0b7a0e7c270867d10e102de37686d702ea055405b46138cd6167c09c861b13a61dac2de86f304c226aa2ebc03d0aa21f442d5415f8606066c40f8199117e06540a4803d0b3e065c1a382b70562081c4df85ef0be60e7c4e780d702be01b403789ab0b7e237a181c03d06060c1c4d585bd13a517560d2857703e51716328841f110111360cb819b0fea00f413085bd121906de2dd8dfa816b06540cb8149007a37a42e28133023a0c1427e866703361fec26a883f031617b42f7897312c2120c06b82b1016904ce0a485c5107e00f46f4859f033606540c581970fde23c427f83050cce17542f685ef1246246426784830562037405aca61094e129452b844d0b1a06dc3958727141e04cc37780b5021117560ca819711e20cb427f89011bf6134c2ea86488b8b00f46f481490b3e06540cb811f02420c1431b84fd064a171447f82fb0327064c2eac8a10ee117160ca8199032e20e42f685ef11f223bc2d8c0dd14c116ae29c861f0b52179228bc5891109081e0a4820713a10e7e0a48195032e2442103c195032e38120a5c149032a065c4e18967023a24720a4c03d1bd200f40ca81970292052c53c858f15120e7c2af82070bae2212103c195032e05240a58a79073e00f42af858f113606540cb8149029629e41cf855f0a2e29fc103824b145e00f43648a150a5a066c29c8a7d08220fb4416806b1269145e01e858f06b6019c45883c10b8616c21cfc03d032a065c0a4814b14f2163c29b83550a722a1c1cf85171bf2082c1108a750b5629fc1ad83c10b8629ec2d885670ab2))) (q (ReplayFast.packedGroup 6 0x2740668021011201a42318827070a124c3808703099e0fd46b88449179237dc00a80ef01e60ab421d812502520be40ab45d783ae15c22eac385160517460e9804a8b8b0594125897f015107360e681d1057607ca294c01d1841027606480cd093e132c04e85290b73108c40b452989a2149c2958529062e04cc1cd854b07b904ce05e8003026516ce009802116290f56176820a813b15441ea84cb019a032429f854d013a108e009801d00422b8a1eac4cb019a032429f854d0aa2205c04ec003000e02f404e83d5013e144c0c2834b045a071a1eac0bd000616e421183dd0a5e16cc1cd825111b21e74027409d800e0f54289818506660274106413391b204cc02745b9817a001c3ff871687ab000c00380bd013e092c2d983d5062d16ce2938531081d16c600e8c1a88a31144025450d80421492269c003000e1432265c4d3099616be01080d10a4b007460744d38996134c29285ad803a302a286c0bd09a2143405045ab85421ac2292c0210995134e26584d30a49168600e8bb88a4b17a4003853f00420f0c06680c90a3a12dc26885238026007457144d18006001c268451d803a305a270c01d1821134e2f48551019a032400383e3004200745dc8c13182e146c37e80131afa2b8c26984e08a37118c1b745158c461832282c1c70a070b744aa44ff8aa215342f344cb81a2132c27ec675003e3272265c4cb09ef2f9400f8c9889a70ec42598316899715442a680cd0192000c003853f0bd2134c64f8c3d19422f8c65284cb08c61bf43818d7d1ae21c8c270849d087a13dc40b80db017a03bc0b580a08213042417685191bca292227bc4b3019a0ec418b881689c314fc1e083c50fee168a269c54d0192134c26ec01f1765135611982a103a1134e06680c90006001c29f846309a61bf438084cf0e6a1a042248beb17e20e1426a83c3096e005456f84d1817a13446a644d58006001c29e83e3080a2fbc2e685710466074c28c81cd17c208e45ef44d388c6000c003849306de0e1c1c283e3160633141e18d4d017a12dc268c3390141133e003853f0dfa1c0c37a8723087a12741e083c510760d9a265cc3d08c6000c003849306de0e241f18afb0786353405e80a10a1a0ce619c818489931464150853f05da0904136820b1bca360a24fc48704cf008400e8b748437001c29e821b0be2099c306449388c60db2243cb6f003e2e42148c29103a111e612281d088a335d40898499009d113e2448456889b14fc1118df284370bb428c826d04360cd412e441f8a4e14bc23b41c78102021427981c687ff0d5c359853708ed0f6e1ed853a84c3016c130853b07ee0efa1fcc54111050f5621183dc87a314fc1718273066a083216cc2d90622082a1dcc3ff04c10ea6001839500a10e7e188822c868b065c0cd808086830a840e5433f8a7a183219ec2a302610cee19a8d8284c30f4c130432d865e0cc4436432b878637ac4d0432986620742192c02703c6073a191c059021105ce0688172860f128c1d6430588020f0c6f783be816f0a7c05b43038542033413742ff8472227217dc0d104dd0bde1688d1e85eb138c27583c085bf0f1c1d442c7870a0db215bc05b07f20f4c1df42b585da203a0c9c4b9032625141e142798c2e267213bc029072a0dfa131c2eb0dc90426111810884c30f5429d425f891e0f0a10dc53f00b60834458826d0492088c14a8356840f08e443441398aaa04e205cc483017108060c688e283bb015c3bc41598aaa05620e2ca4b10d906de0038dca835b155430141938b2e266a0c3c54f1a4d060602f89b482eb03244e5417185d6113a0b7c35d0cc502be06480ae82cb017c6f8415f80c237520aec55b1b6905562a98d8a8297034422041498596174209cc2850cda0b3439d4137839e07440ee8d9882670b1c0894121863213b432e411f86b2367a084c59905bd041e1f9823f0c51036616c8a48816f032413740b58996149c26440af854609ba03cc53706aa14e40f88ce7074100f60ca819702920c1405a8149015e01e408f81950332065c0908839056e121c0cd87eb0cd600f42cf818b0c6e13f419280b711fe134c17d864f0ef61df433e86f3083e098447a85bf11b902de03c80af0292047c0ca8197024200f406c84d1016d036601e8149015e01e408f812101b20c9427e8637016a06540cc81971072121c335818b077103660cb819b032a1fac20f80b78b7623d203cc0b50cd602bc0a4803d0b3e066c0ca818b032e20fc24382b700f2047426a87fb060a13f406c8421016e19f41a082610ef6194446e85bd120103660578195032e052403c811d060a13f40cd87fb09aa02d441f84870cd6062c06c841f030d0366057814900f204740ca896d007a15443d880b5107e0adc243859f0a6e14e44b785ad0b76240409c856b073619c42f240b981ae02ce08484510e4e1a7203cc149015e20fc0cd81970fde00ec0ca8197029200f418280af11e213fc0cd87ef016a20fc15b84870cd6167c0c580b900f20d0413089090b7e16f449085c5120101e60cb818b107e066c3f7819511e213fc19680b3083e01e40db89208173065c0a4803d1bd202bc41f84d3099e127c48089230bf2246406c8a60816702cc2928165017101e60cd81970fde167c0c5851d083e24842df85bb00f22404379877d0c9d02de02184210f4e149205ac107015e) (q (ReplayFast.packedGroup 6 0x2b840f38ce08a2b295c142866d0a2a06ca40ec249103a1cac3868d230d9606f240ecc01050a08e40d981bf0edb083c3b64819843e06ca28ac2e70a2a19e23ffc2490266007c3ff8803801617a449e8bf08fff1ffc00f813304922fbc00585e90a9216445f847ff803e0ab400f8783003e2f9c00f81330492002c2f487ff1a962fc23ffc1330e561c5436a870d1a46006c071801f00062f8440b8b27072608e468f87ad03760b345b781d31bca02f4089804a841b166410647fb8bd233221d4c5e9197104ce2b2801f01a204cc12480c90cea30ac1d48587802a2ba21d4c1e9072a161c1d447f78c3e06cc090c601024217fa365c1d31bb5161e0a485868d5b34f443b81df039e06c419a84e906ad191e30f860a835f21440f081b11b4a06ba2d2c4e91b05133e4a9821f068912ae323884884c3165c13043db800e087c45281b304d20a045248204860b164c182437f8492002c2a441338aca04cc124800b0a92165c18f80d1003e19d43258c3118060b441428ddb0366074c10781fd0d9a1b2c39b8d7d0ae20d842d24133803e1d3c06886750aca09240058549026630bc2c885950d620f1c325801501c6000c5748c031862133c25382d100362fe435684ab02da2dea099c37f08d211cc358864b002a0464071800315d2133c5fc86b316f604cc1ed437f878e0924001837f00ee0e0c1f183ab0e1a1c2c39b87f59afa23a23f8c2391a3e1fbe41e85cc8fd315946a547e3819203345d847d385421f4a124c0210492007c2aa82ac8fc3153464147df80362d12359c16d07e20ee22e5c5a51afa1afa255c64b0232000c2e58ae908121e8c2688c2f07c608e4255424981a20084124801f0d650f6e00d801f0b950f661ec83da8fa70bb413647c9842607ea099c7c902651026239840900ed1f4628880a08d5b0eb435681288f930dc426847b188e6101c03b42498aaa092400f80210aa22fb23d3c2a110da073c12681e30a060d5a124c01f049117de2fb863e8ef30d9c425843c8a0b14fc29e8003000e1de21dcc23f0f3909262aa80e302ae14fc1dc83c700422f940668bc9060e1c2c38a8d7d0daa005456f824917c21eb45b7850517be006c2f48b2717e21e8c3d38bee8a0b033400385a50bd2083c10a8bf1164e0a8405e85048f5b0f1c0668bc9060e1c5436a87110d521c346ae84a302da04a400d82d1164e2fc40498bdf05420b1443689d517dd09260668bc9060e1c44354870d0946291c003824916de006c2f48b2702122fc2124cd5d019a2f24523853f0a7a000c003816d02520b34106820b0466025c4a183f105162fbc136824904fe360a3d3cd1f0b460b34323863e8f471c6c205847309a1024e003816d0eaa08dc04981248f4318fc32a84c28f0b03345e844b7817a020a1dcc53f0a7a000c003878500422f9c523801b10fa2c9c2f48bf1072609861dc84b7096609823cec8bb0b991e160ab802117c91e0e0668bc88e8b083c3a241cd84a2073438d840b04a2356439e895900920df21dcc3c307720f021c9c46907260dfa3bec33504a91de66b0840302be1de23bdc23b03fd17160018007080a1712353c97f0d4d1de66c783c28c63034431847778192315a297c0c917710c5e297853507ba0c5a3b8c0d1181d1dae0ec81ba8e9f0344610472b894635120abc55502ad1b0606886c08d63034435841578e5603240ab8bb3003e19aa0abc0d10e56055c35c872b0c26055e39581570e9e0da425184630e7202743b0c7610ed3007c36b4761964e006c5f1474f819a1cac3a6cbc9003e1b6a0abc72b02ae1d2e5f3801f1935061619981848e571cac010873b81921682395c0210c560084395836908c61cec2518739013a1a0600c86808e77033426946b78d6e146a39cc3ed1a7d1cc60668bd28e57055c393c0210e2f007460646f388b2063a378c55118e91bbe0758096861b0c340e346ed870a124a372c54d19211b7e010801b16851b6e2aa8c5e8daf1a2459f46c98aa2328233fc01b0cfd1b060648c428d73155464e46b38aaa2fa2358c0c9177d1abe2a88b648d3b144c0c2461d87c6187234dc0c90cd7155461e41578aaa19ac0ab86898032005c5f141578aaa19ac0ab8b3f0d030074594467f803e2c9a335c01b0cd519f60648b248cd7155400f815700422c9a334c0c91781198e59e801b19111986330801b002e2ee2330cb39003e2c9232fc65f0036005c609465f96ca007c59946518ca2006c00b8c168ca32da400f8b348c9f15542a88b488c9703345ea462b81a218aa269cc5f003a2f3a0a8c6ff06d502ae00384d30785024e04980ab02a2083c040464987c61a62321c0210c6f007c5ef46318192314a317c55501a218b631580210c27007c33a41578aaa03440ab86130c57149464e46138aaa03440ab80210435132e1f9823b1169132625f83c28437007c5f441578436055c1b485550192027430984cb003a30f465184c9191118a611d83f30d19132e5fe8c151772132611d83f308c61a3210dc5e902ae0da400385550c2618ac26586290a32132412e834f043513260038555003a2a3c264462b8aaa17a40ab8369000e132c5288c170992086a314c01d1949186e202824b0bb9184e29f82b709fd17162e283c28c0f153460841578aaa055a301c0bd0095133e15088e4887702f404042ad81922eca0abc0c9004213742a680c906d2) (ReplayFast.packedGroup 6 0x2c00381f90d2a366c159837f0f4e19a41c2801b0cfa124c4158239055a12ac1f183bf078a13241b3843906da1bf439a87f489931bdc37c8d230d9e1d4a255c5cd0d160daa249c1330492077c00381390891111e00f84470266092441d801b107e19f2224c01f0559111e00f8133055b00841564365803619f20fcc0c9177504e62cc84ce8267007c0fc81390e6221243c2846300421e0c0ef824900161a544108d210e021c1c367870f1aca219c1e388510f461d4c0998d9b0b16212a09cc1df0b2e007c42481f90f0a00843c1824900161a541598d9b104220a409986ed0e021c1c3678d6502721d4c3d14139803e21240fc878503be165c1d2802103ea033409c85c486c70b8c42342218b2e13220fcc1df049207e42cb801b0042007c00a822108c6111c37a836306ca124c69d8306888f1d145f34221802a007c010801b03be07e42c585910b2e16642a188490492000c1108be5183a3064425872b0e1a1c5469186d5088e11243568ae488932a7c58581e716a1111e11c8d1f0da206fa110c849003e2ffa0fcc24d023208841b1836509261c04387830702730d8c24986fd1afa1cd41b2802100361124124800b056604e45f38c2311d22cb441f8c248273002c12481df05660d8c24987010d9e1bf46be873506ca0054010801b0a92112422385150ada07e414281390c0a18020fcc00b04920acc010801b0a922c9c25581f9109515b635b8bea8a2b0084124865f0a2a06b4329884a895712ac2b645d382da08fc0a842218492002c6cd824d08c61bd401085d304411bd6251843d0e3e1c84695870f06da0d8418345d3801609240ef82b3002a007c00d8463000e174c35b83850dda1bf438186f50e460d9c21e83c5093a0f043a2ca5715ce079c59646b79662296c0f38aea8ba7002c12481df05661a5400f8463000e2f9c5ef8beb17de0e1437682390dfa1bd4346892906cd0886124800b03be1a5400f801b004209342318119000e1714251885b0d6e0fb421e8c0717de1db439082210e1e1caa2e2c00b0492077c159801f0036118c003865f0ba60e1437686fd0e061bd43918367087a0f1424e83c10b8a295c4a98b2c8ba7001c2e98c048cbf002c1248695003e006c0038a4717c22fbc5938519021208cc5b78db30baf0fcc3ce45d394b62fac4a98b308b8b007c600424d83be2124124801b0042007c00a8be514aa2cac0f38ae483f3174c43c4191836206cc0e9820f03f206ea0c6c2a5049a0742076c18d032203b22b8c6170c190c7e2cd85c4835f15740d741df863e17a43ff885308c615c400f83851812124c38086cf004200544118aef1bb604e40ef81d30516043c5fd45718bd2007c6198021002a208c32f8aee88fb164c230431f8bd21d142f4824900161ffc429801f0b4e30e442d8c29063e11f42b38c3317f60e1424986fd0e6a15c42eb81d31bb6208a42dc4a307d61ada429c5e91092007c60f47ff803e1ffa32fc1e91bb511f62ac831e8443001c32f847d04420d14507465f94ba0f6c32f4851819a2f64522847c909315944248249001615242c585e90042007c328883f1045212642885e901262122428c09310970924010801f002a197c5f68a5d03ce2bb2424c01f186d079e1428ddb0366079c6d682e7108f0a74336484389460eba41fc229103d05561428154907b10c41d1483b81922f0a41cc237175d07362ef81cc906f05b44a1412982da04a223ec58f08f91ec62b287b088fb001c110847c906b002c67845a38946336a255c4ab0b4520ce11c87c8905f002c2f5482d8c3e1de42ff84ed08ad20ae0648bb6905303345eb40938042024a401c28b01f9097e1be825f00ed1eb62a186468127159404947a781922ed21bfc0c9178904ce0668bca8127007c049837f026609244014093803e04cc1bf80930f4e092400585e90a92165c5fd47a78492002c00186ad0a92165c00f85e9002a2bba3a2c01f10390dfe099809306fe0924001801f0f4e1d1435680cd0f5a005456e4745878e0924066874517951eb61e382490e891e9e00f824900062fdc356801515cd1ab64db86ac86ff0dfc00f82ac86ff0dfc00f80930266208c5f380150f4e2dbc3d68be08f4f000c5238bdf0f4e2b7a1bfc01f02660dfc2cc88238bd22fc23ffc5e901922f1a3b6ca3f12a62c8a049c0930ffe04cc124801f0ed920860668bda8ef3187c300425f82be100c12f8d608edb002c2f48549063e164c2cb8c090eda08e461c476d9bb60a140e981b30eda06ea049c0930ef21f8e00f87e2903f0a140d9477981261ffc099801f0492172c1e3874589461cac38587110dea35f43918745088e14523a2c0030ef1172e0648bbc81271ffc09980930e8a007c1e38249001617a42a4881d1a9616443d180cd17b608e46ed828503a606cc0dd820f0b9520760668bdc8f4703345e64745803e1cc2049c7ff012604ca28ac285035a1d140d94093803e207c2f485150232038c614881d1872128c00a872b18122bbc328870d0e221c543d18d5d0d521b540498b82903f092400585490a2a16446a5801f184e301c3958ddb0e1a1c540e98d230daa06f414581388a2b17242cf8249001617a42a485150b3a207612482851032194228ac01f0492002c2a48599103a0a2c28a80150e561c5436a881e8ea708e40fd87530375207e6ed82850cda04e40d9830b05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc30a860b0902000401484c70f4e051429f82650362161403c41f7869e14b42e48539011210542808257041e0d4c29984c1007a12140ee82cd05e203343fa828b0ffa07dc5568aaf09422ad23fec6cd1a4635440ad8a9c8feb253403d47e390f608ba3d3c07b06a621cc361474586b20d4c4a086c390b208ba2dac5010b6a06fc36186cf03ee2ab455784a314f116d65508aa3094629da2bcc52d0a66130c17784c087470a2c280807b041e066c0cc81a500960e8c0fd86cd0da6348c38982651aa200f4550849d150114061aa8353069e14021d1c52d0a7217240448415069e095c1aa8353155a27f433983f1047e0e8a280c23b047e19ca1d1c19b0332224440a8041133101ee2bc807b06a608ac116853706aa066c0cb8539033216d404180010012015c02a81e50b1615243d383a3009a012c1cd856903d90e8e0bb85370a5a14e41d185010f06104409687451461140629c85610bc912160cd81950a0212123d3c353045601ec0cd819701060024116805703ca162c2da82b28e570fac1f88a388aef066402685770095170e43f81fa8b6b0d4c2a8822c8af301ec1a9822b045a377c000800900ae07942c58551151e14dc1aa819b0a72066400989ff009a012c2bb872b03d907962968533098e077203dc4f906a608b4115807b0b8616d41e2820f0a6e066c29c81990f4e27fc2bc8027009a012c0f2872b823e0e6a2bccab9155215e400280231b8e00a451b8ab705fa1caa2bcc35503360664026804b070607b41ca8ab7115215e451b83e31ad51e9e27c8013151d1a761a9889304590a9e0ca819900160a9c34e44f98a7214cc27c8d930042007c52347a38a7214cc44c83dc8f0b076c0ec8a8a8e4700844fc470b8a5a14e42ad8557082d04b60cd8195025913e6065815a89530d6c38541e9880a095a0adc01f0036283a065c34f00f61c8c114885902b61db427c8785095a095425483b10f46216425d834f06a612e417884ad0a6e066c29c81990fc60034026804b019607a41cd80930f4e2ac23f1c34f06a60bc41aa80250fea1e9e00f8355032a0d4c1a78a2b0e9229845218a45046e0b440b689568f47216425685370a5a1e8c0068025005211dc3d387fd0fc6007c1108dbe8ffb0d541a9834f0feb007c67047e386aa06541a9834f003e28ac3a48a43148a295411b846302da25723d1c537033614e40cc8003026601340258acd03d2024c1cd44a98452216425687a3095204cc3d3c01f14b112a61e1852d0a72003401484a9082d1e8e24080d11afe0a14304826e8f0b1c8c27c807b045221643b6815b06aa15546ed82b303e1077601e85370a5a06541a98539069e077227cc72300f608a442c876d0aaa13e23c1cdb7140e0e1c561477f802a007c4f9476d8a6e14b40ca83530a720d3c1d98597007a077617880cd03b913e6391822902b6366a096c12d09f2204404887fc89f3066c0ca84f88e471db41a9822d07ae1c8a3b6c5390a660e942df83dc8ea714b40cd81950a7200b404f80a104a2103a3a2c01313e11cde39b8ac514721484555473786aa06541a9834f03321cc45598673146a299c1f8823f0ea22244073895a8e631cac51f8a3304720fac3b9472b87da14843b98237154d1c8e0108a908e3700cc694470b804621ba300c2850aaa18021a0c56706811c0e03080a88deb0a140b941f383a2009c0f944959b461bd432e4113892a044a37cc5e506e6179a37bc05700b6131a26fc02501f1136e26f84db0fb91b262aa86c8843f001c138420580b2087c1024159850a056237ac45508851b4611c81ba86770ae41ea833b0a310c76329831c889b14fc02c82d908991ade005826f04e20aec1e7457b8af607ea356c2a11b5d129635686b70946129468346b79a1e129c67f46ad98ee31cc2508c708d3b00c407c45a388d61112195c32b19be31a42538cd886570cac25284a118cd0cae2d18c6a85eb0bd4195410381a2040a10cc4750aca045e15186148207086423882a3015e040c08b80fc8d170a842b386148aeb027c34e80a28abb10cc2f241cb80060a14137815982b209c20c3c1e10aba061c2ba81ca8657122419546898b2218f233ecce9047e332a333c55b0d41197e02d80651675171604d814e8213017c08441cd8ac2073205cc4db0171080633382008273016409c45ab86b624f22b6c0270d59064e2cb8192895b016c256418180be060228ac54d1b9106362b3818c899f159c2d54409805e10221c9c565072511e62b184788993006c34443d58b320f52249c02311b108860328220856f164c15b42778ab609da0bac03102e9112605e8023009d0aa61ad82a8888f0d646a14439805202f402a871b081602846a6851106710c6602d83048523162c2a8811e849b0c6411742438012352a0c0c567005a090c0c082910499044620081108807165c350436780b2254a1b2c35911050ab63bf815c84bf017c105424d8486063451241f9802a2c1a0d7c061080600bc12f4133835e04cc3f141df8ca636720d7c01f03be0d942c882ad049a07e4223859f0266092400180070b960dfc1e3872b07d61c3438a8d230daa006c22485790cfa1d4c1c288590f4e06bc3344365803e09340fc84470266092400585cb078e1cac159870d0e1619a439b8d7d08920e1447442ad803e04cc415849306c907e600f81df0b2e111c09988490492) (q (ReplayFast.packedGroup 6 0x15c2d4822e837301ec29c85530bcd02ee02e80550fc6121203cc03b00f6153c0048079041e02ec2ab805380a615220c5c783157a0e244ff40e7807601e410780bb800202ec00381950332039c07d818b08b22a8454d8aa7153e063c280868e81cf066c0ca852d0a72103c1a78257014a000405d8235042e06e4073823704762a9a073c001033606540cc81fb112220544ad86cd1a560dac1b783830086039c02689f483730d3c12b819703322b1420c81b914a908d611a8ac10e562b1211ac3ed07e62b2a10bc34f04ae14b429c840f032e06645568ab3155629341f68501037324540698890831706540cc80f901f60a2c22c80eb1566041c55540eb8eaa03a669287668177066c0ca852d0a72103c1a78257014a28cc51f83a31469014e004852d06a614cc2c28591045e1bdc0ee403b832a0664029803b00560324039c2a301f100ee01d834f06a60d543a4801f153900ee029807301d2000c01180eb00761d140ca8197028a0b3424e807b041e066c0fe86cd0da6348c38983af07c6029411986cb037500ee0748005007612142c880ba81d7014c0118005000600ec03d8355032a065c0a384850b221e9c2ab81f11bb503a603c8053007601ec1aa819b032a0d4c1a7809f014208cc2ed85d901d203ac01e82cd0f4e15041ae83ff03160644132851e8317293400f8aa881d714b4299818b01d6130a0c5c195032e05142bc80eb86ba1e9a074c0530336065404f803b014217642ed800b0f4d01ce029819b032a01cc119809f0046182a039c05315422ab469b86cd1a4606ec0e98a57033606640088a030046012a035c195033234ac691836f037e1164401405380d628ec0398aa1046e083c0fd806b147601cc550823700f22b041a7825500760d4c3668d2b1a461d9c0dd81d300a6280c0ec8ac70bbe1b0a029c19b032a0664029804b070600941b68a6d01d203ac426406b80e601e4296853908220d3c12a807b00d6062c1e28ddf141a005c515418b80f601e401d834f04aa14b429c841100e601ac1078533037212742fa82cd042e121426185910315085e0ca81970dd106e61078195032e00f416681fd0da606e4066814683731c4c2428a2f0b220c1c51e818b86ba02ee2af87a680d7066c0cb819900d60fb454f823703161fb405d87e4831708dc1f68195032e066410b808d11da02ee0698a5480d7083c0dc85210b6a25f43b983ab11b60be41908237046a1c3454f8d2b00d606540cc821706d627b40cd8195031606641c18043084227ec05d805306ee06941a482b112c516d62908199032a085c10783c51bbe01bc50c8a210eaa08dc3668d2b1a4616d2290c195032e245404588f68373066c0cb8199102a1f9c3f9823706aa0d4c1a780d30e9101ce03c852d0a7210441a7825506aa066c0ca819706a606645568673155628d41f681b910021f9c0398083078a22a43a883ab07061164073870d14ce348c07e828b037a074c023805313f901ce55583ed032e066c3f9819506a608bc50d85bf00e617020dcc1b907da06540cb83530332085c04588f70a4208bc50d806f0b7e260a290c3ed0336065c0cc8083078a22a43a883ab0706010c38689fd1a460134029802503a6299c07481bc83730fb40cd8195032e0664448881512b606e404183c511521d441c1804301ce27f453384c7804a01320dcc19b102a065c48a8353045e286c03785bf137100ee03c807b041e14b41aa819b032e0d4c29c834f0332103c12b8dd90a4208a401d8aad156619cc5558a3514361cac11f8915102a02b403789fd03723734454403b80f61484114852d0a7201e42078dd9069e095c107819b032e00ec26385d1158a2a9c51f8a2707da08dc39845d1898e0d3c12b819b032e1cac2e88a33141a08e4398c91500de20522e8c34f04ae066c0cb81990a0207ec48a8891102a1b340378d2b1a46286451085b58376234c6de403b8a5a14e42078ac115422b2c51d83f3047e1f1c01d452186a61b0a263c7311472148456241b9869e095c2968539081e0d540cd835303322ab45598673155628d43958737047e22a40128891102a010c4fe403b833606540cc8ac1154228ec1f9823f112220544ad876300760394501813f14d901e60cd819506a60d3c2e8822f00f200bc02a84c71bc101e61a985d1045e21642da848500f201ec10780070fea074c0d381a5074e09bc5598aa7147e0a2c3aa823703721b321d3c359074d1fd66ed807a8ba301ec2da848506b207da242c52d06a614cc1a784848b6b01e42da807b06b215942c285d08e8b293400889fc8c17280c0088a568ba30d4c117805710b116d652f801f157d16162c48872898f066c0ca840b1bc501e61ac807b0a5a0d4c299834f0b0a01e402a805d045e1594439858b090b0bc4263803c83ef162c2b2887280f3083c03c81f709091616107807903ee0d3c2e482570336065404f8485946a28cc1d1ca2b047207ec3668d230336066400886d10ba227c20fbc029005e27c40088a2a80f30d3c2e4825706b2083c29683530a72022420a856503ee01e41d1803d090a0b3417785b5051616143d3858b0d85161603d800712990e8e2968195032e14cc2bc84c3019a1ccc098814500020e8a03cc56500f611bc1bd8077000200a43a280791bb507de2b2852d0a721724044841506b201ec0ca81970a6607dc068846f06f6) (ReplayFast.packedGroup 6 0x50c2c8858b0e85030e07d80530176299c1d2803b0336065c08e83450eca01545318a2d01860eac38a86d50abe014c516852d032a065c29c8a71082a08ec4ad8915023607fa08ec03b023a05da0a1c5390a66070c2a4412d80120d1208ec055068903ee07d83a5017600ec0cd8053023a202c509819705ad047629c853307bd03ee0298a130176299c1d2803b01f503f605d80fd00a6077433040fd81760e9424280530a5a06540cb8533093a13041d680cf0e2a1b5407e81450dee024207ec053090a00ec53382cd028607f41a28a1301f708445328555103d039e1ac85950ce1030e02983ed07e229ac2b08a708177014c05d8a65004229a205dc0530336065c6c280918122284a056c54b112d024600b8a4280f306540cb807880f7089403d408f89f20d12046c19b032e361405d4079897601940a3407581aa230a039c19b0aed01c61ac866680db0bb4139406b85da34e2029c0c900a606540cc82a301fa137c13982ed00d601d42f48a0a80d70654081805306aa066c0cb8353069e01ac007801310ba361454a406b8546014c064827305da066c0cb85e9001e004c5148d85153101a61f8884280a7014c064800100e5014e0ba806900f200ec0648053007a0b340cc82a300e61c6c0158345141a288450c8a2300d6286a034c0c900d200ac039406980d2023403c803b00a600f4166819b0a7214cc1a783df02ea0954047809100da0f8c06180ad155a2a845018071152102b61e480ac8187066c5548a9d13fe2a3c038c23700e102b61aa81eb0336030c54589f9151a08dc056881281870d540cd8353069e030c33989fd03aa02b440340c3842225f2048c35503d614cc29c806907be00ec4f88a31146628d451d8a37042207541e48994811f02340478a31004228da047c199032a01e4064802501f60d3c0ba82550a6614e403483df007614b4036841106e20242046c285015d022e2ab85ea80d70fb411b8d6d00d61b3203cc053007a14b41aa8195032e0d4c29c834f06b602340ba80c9018600040198025028e0bc42cb83c10786105c07381f11bb614dc06180330a7200941ad808d0002014c01e834f06a606540cb80c9028e0bc42cb83c1078614b420b80e707420d540ba81f104aa01e4096808b011e1e14552408b832a065c4a58905134a022c08e8a2e825b1c8c4ff408b833606544cb894b01162012073c70b01ce0bf44558dd681cf1c2c0f740c3819201ca047c1d503b22a5a046c19b032a0d3c0158061086e0284202817504ad014e0cd8195069e05d407380530056018421b81e90141014e0ca819900a6116415180fc80e302b4108880880a70d3c0ba825501ce03240ca8199011e0a2c07e80f909be11d4057800100e2014c50c800f13f5014e0ba80e703320654064808f0516137c07e847501f202bc1a78255000201c40968273059a014c4fe8a01030e0dbc1f180c30119061e38086cf1ad9014e0ba80e7033214dc0ca80c9011e0a2c26f80fd08ea03e4057834f04aa0004038812d033614e40c38aab144208dc0568053073a2042029c34f04aa014a0c3c17501ce06640ca80c9011e0a2c26f80fd08ea03e4057834f04aa0004038812d030e0db4029c38300a5061e064828b0332065413982cd01ce0d3c0ba8255015e03f423a84df01f20004038800f0e021b3c6b68a1a811f0d3c0ba825501ce03240ca8199054602bc039871b09be0004038808f025b283400789f081870d6c29c85930abe15241df8dd70b6e179a047c5370a720e741a78255011e014e000807106b6014c03c83b70685023e0cd8195103626c4045896880a70d4c096807900a6156404783bf00da1634117408f86b60ecc6eb407186b614dc0cb853901860d1405d839d0d3a0ec41d981ab146e04b42a4855900f101b60cd8195032e01c42e0808f135201b4489408f8116023c4c140e78a5a14cc07384c3067a1302074c28b059a34e2073c1950205032e0748d6c8177066c0cb83450196020a048c19b0332131a046c9f107e6282203ac471140901ce0ca819900e501c60cd8195017601c404680750ff20244404408d833606540cb87ed01221faa038c195032e01c4046806f11d502ee05d806f0a4102ee0cd8197101a01d43f9405386aa0d4c1a789ef14420e1c35a403b80f600ec2b380e70176061c39e8753034e014a0c3c0bb01ce00ec03d852d0a7210440c381b90316069400186f5039106e60c381b8834b061c073852d0a72104405d803b00f6062c24280cd090a069405d803b0ace01ec029800c8393121405d803b0ace01ec2968195032e14cc2608053028d06962968195032e14cc004800b06ba13040a3418b8a6e26dc29c83a106aa066c0ca819706a614cc1a786270d2a0d7415385e708ae01e41ff85bf0faa1e343d487b30fae1f6c3ec84db083611ec10041878076159c03d81e11b72062c03d854f0076159c29c80050392061c2a4418b80f6069401d40bb81ce00ec03d852d0a720d3c20780bb04b6062c0d2c1e10681062e29c85e4817700ec2b3807b033606541a9802d01420b3c05d40e7807600d42b3807b136e083c0cd819706a60d3c150886d039e08cc0d381a5060609bc1368485000e20d416682c5045e096c6ec808307c60f140738aad0af62b22073c97d0e8901e60c58783156d014e0048052807701e407381b9007600241a98695090a))) (q (ReplayFast.packedGroup 6 0x106002804f0a8206cc3e587c10f761e3403a80410f350c3e2ae83c90a4e0e4418783cb0cba1be42a28623070e0cbc19886150a1e112a1e5c6530bcd0f2604686590bcd0f0664e83b18bd232921c5c4f107150afe1db85ef0df200142a0854505920ec41c385e5049e0afc0e843b78b7a179a0cfc3b3076e067c3e7835f0f990ede3e2835f0f850ece3df835f0f790e4637c85ef07210afe15f85ef0df215042f383870b7a0a941d8406f800a01443d587d70f3e1f743e787bf0f22011c037438b8b760f721c3c5e70cb6021a070c0dd03be0e2c1c38caa81bb2bec64f81d918f501d60cf8adf00ea24b406e884080eb038403a43b18592227a1d5c4d708fe1cbc38c841c874731ec641838518f90e865a685e916890e7621985e70aae178a1cac0cd00750de6295853508ed0a7e14f869486ef0d741b943458cb617f2019c03306890dc669c836783a213a40f742f585ea09ba1abc2a1026102ce24180b283cb15940f24355884a10c4050435382ae00320e5c40703950ba618982e8869f16443be85dc869309c413782cd0516032a1a2c47502210636016818d010d0cee016818c86530fcc2554321826600ea063c321018d0c66068803a818f031c09983188643034418cc03b10f9053e02b814e85a70b4c00f801b002a2b3a169c31905a62b8a18cc01700222b4a182c011181d031e00f8586811f01540bc80c7010e023c3c04303866203120afc05b02bd0bf630f877909da17fa17cc05b02b50bd619781b303620aec06242e18ab2191a16bc2ed059f09c4167827285ab110c22084af08ce0232167c2b91162364404842cb8ad2231a0c4c06702b5051e0a3818902990ace1e388a8856312e422142658a7e09942fb429f853e09ba153c2a3015e0a7e2f8833e852312040cb8100820703240a080f70205098614f886c846b033413889a3012108be0318131032a098a06ac2bb010d01be03780d5159d08a600280090e3900ee01d894c842f0b2404342118596126c549418986660622100c4eb0852023203dc42d00f507de0e884e904e607be1848331010d07ae19480c483d30fac11c8d6683cf005400d8ad083cb11cc03b41e383ae2c241c28b0a83bf2bf42ea8afa83bb2ba42f48aee83970fec04641278da61aac09341c9859217fa0a0c10308e2020c0a08480838b055c2a441c3837e35cc07941b985d609ca0dbc1e3010d06ae1ca8029009d069e2cb81ae834b358c0dd415984e609bc1968309010d00ee01d8158833700ec0e54199807616920cbc03b05e9065601d833a832700ec356418b8076079a0c3c03b07b105de01d836682eb00ec1ed415f807609820adc03b0325051601d8318826f00ec182410980760422096c03b1bdd047601d813681b300ec06c411b807636b2053c03b014d03ee01d8a4881cb00ec24740d780762892062c03b0cf102ee01d81c4812300ec6c1408f80760b82046c03b0a75021e01d835681070a8c139407d80c20b5203dc07d018901ce01d856509c6115c2378ded0cde01da029c3eb0cf500f62378110807700f4041803b09f214e4299805307960f82029c03d01060f5c0ad803a8097152c2c6835b056500f601e877f007500f6299853901060f7c01d808f00b2015c29b819b0332000402684f9025a0f740f2858b00e60e6c02581f706aa0a440f6403b810614e4299803d07be00ec1a2809100aa021c51b403d8336065c01e811b017500f605d8aa900a6127401e82cd010601ec0ca819700b60f5c0ee876d11560f0c1f1811514f6294400889ff136e12b454e8a37046e22d203cc4590901014e0468a1d00a62aec041819b032e039451b80d714f601e401d876481cb023450e808300aa0d1401d8a51002200744ff84ad151d035e0468a1d00f605b4043ca510112066c0ca8197069e0664008801d13fe2a3c6c289b71552095454e823711da034c4264053811a020c50e805301ae021c01d809180f6066c0cb8765068a29ec02a809080771e8c01d40d78a66014c50e84350a5a06540cb84c30982015c08a4087886a035a029ca1d06b6016c0298a3701ca0034043859b01f5039650e811d086a039406bc197032a23ec0cc885f0a6e14cc528845701ae2622072c053146e01ec0b680cd14f5014e08e803d06b610d403d80530a6e14b40cd81950a7206640af8ab708ee118c41888e1131603944e2826b1a5e27fc1ce804313b104761ad811d146e06dc6978174823b016c1a2820f01060ecc1eb80fb023a2aa4455814502eb27fc0088a50828b066c0cc89b700962a740a1c1d3143d04760cd819702373614547801d14a103ee1ad819b032e021c6c28a8f0026374c4ff40878112016c1a2820f01060f5c21a807b00a614dc2968195069e066455488ab14a200444ff89b700522a7412a8ab708ee08dc23180eb12ba039444a40838336065c043808301f60de450e40fb810e0232041c087010602ea043c01b023603ec041c19b032e021c04180590075046e00d819b032e0de407d40fd8aa2077a07dc01f141d030e0308da68177023450e409182da28da046c01714a101ee029809114da02341e2819b032e29a41e483c7142629bc043822900f502460298091011a0f140cd819706f101e60678078811b014c0488053017629b402d8a69011a0084532408f811e377a05dc19b032e0e9405d803b01fa03ec043812d0186) (q (ReplayFast.packedGroup 6 0xdd412483e307e20394638419980ee0dd408c833f060e092429f8007035203240cc80e507c619ac0b6879d04660ad20ccc1a9067e01dc1ba82490a7a000c0cc84d507dd0ad605d82b487df0fc403483c3892e173219fc33f0aaa087a19fc3c300ee0dd419f823f0092032418385c9049214f4001856b003a1b24335859f02da1e741f185e106f90cfe02480cd0492007436d40778aaa01dc0d4881683cb155465140778352092406886b900ee14f400185e90aaa3294150833b039e0c6c0db82dd04d901de0d480770492155463d407783ca067403b82490c5507960f28077835201dc12480cd0db501de03b808984921a6a03bc3c3009215ac0718119011209240ab853d002e155464c8b3f0bd232941ee810900ee32241f1840b1086328c3868239013b19942e6407780060df403b840909a2122c41e4089813a01240448555003a0cfa04ec24902ae0834024819d011202741db43e780262bca1bac2490aaa06a45c8435580322c8219fc249083d0c1e1248157035208362aa8c9883f709242aa8003000e106a0f2c0d104921ae20d4c01d009106662aa8c9a808f084c023404f8492055c027418d8192313a07dc0c91899013e0688cf8809309240ab8003000e302c29780cd179e012460680e5026e14141f18c1516ea05b41dc8bf5054221b411980970d0e1d5c43682330b9a3052024c2490ee20f6c124853d0006001c0248bfd07aa0bb428c804f17ea0a84120819904d9013e124800302ae302c06680d1074a01245fe82ed083230545e7852f0aaa37945f186b300322dd407d8b288093092406683a501a2055c605853f0006013c145804917ea063460a8419067e3164173838a831b181c2a8855518262f8c0c2c2ff1a4a20ca024c04f051609240668bcf0ee2128c297815718160b14165886d182a08cc02485c31ace083c166826d031a2dd40b68a168093092406680c902ae302c29e8003000e0f8c1f8837d00ee07945ba857d08d20122027c249019a03240ab8c0b0a7a000c00381a907c60df403b81e508d2061416282a1059630542be83f116ea0126027804910790616001824902ae302c29e81a907c601dc22c81f5019a2f3c3b884a3074a03442978a4f14a62fd40c28419182a10941d983ef07ce1b1c10687130e4a0c1c21e84d709060dd20c2c0030492055c605853d00ee11640f2837d019a2f3c064852f000e0b340c288c516ea0d5427f41a983ea09240668bcf0ee2128c1d280d10a5e055c605853f0a7a000c421870d0e221c5469186a90daa10b40d48bf5084a10641668d67025208cc3948b74835309240668bcf0a5e055c605853d000621b4165823303fe07ec41b820f16ea1d6c0c6c2490a7a000c00384e903522f8c00c818d0a462ca4189843a885b092406880cd02ae302c00182a104d62fd420c8425876606fa20cc53f08310c36003830c883f2e442828c9a878715341e1441d8006001c05e81f306670ccc04f441b994604dc64d43c38492304400e83c288331ec43d0864c8787155464f411d852e047215ac5550492317c6448419081e001c001824902ae326409b850501ca0f8c6518b9104760f0c1688ca5056a0e4c40b44198492001c0018157193204dc6518505172208ec07283e30832329416883c3081d106600382490006055c64c81370a0a03941f1824919462e4411d853f08320f0c166864488330924207c0c918790f0e1248b910eea05b40668c5e81cb14f4001837d0a7e14f4001800700ee0f0c07283be8813000c00380770fa2013a1c8c40907222e72204c67d046e08ec66a4407895e02321ffc56106b2145a07ac33701e90c8e2bf86f8841b03c46b981be81f70154106832301f50bd617a827086db0e14351886506d90fee2a6882c84131654104418b8aaa062a1a2c5510689073601681cc86a715041a943f78a0e228a17ec54d05f90506064814083cf00840f341b9819a06e20e2c00b03890f861ad847c87bf15343bc421188160842100c4910401020e064808287bb1594204439380520e4a18ac61f0a9a17f418a877886f31854306841f06f21444246808c87b717a460b43d98bd22ea21e5c5e917050f262f48c32876f00743b4439187222e9a1d9cc1504722ff21c8c239173d0dc6050840d06e10e2e3118086870f0cdc30a437187fa02321afc3310c7d0ce606e8b1703ae2c2215ac50b09660fdc04642a5854611c4152417382e60a842b38370854b0bec0a585f30c1d01ae03581950569082e03182eb046a082a14bc2a5052e021a18dc27f0506021a180c4bd10d61ccc17785f90c8100be030802f026d049e18082d1024d044e1618112861f17a462542bf84fe0aae14a826e843f190c3cc8c7a8413092c02f820900f6028a108c02f10c107ce0118055017a15d20f1c3350382095a0cfc2ed043e1462070c88b1a4a1dba05ccd251aa901d6366866500df18cc2e7404f81420ce4051404784761fbc3b7404583e607b2021c2a11ab1010631086f906b60e2c2a085ef076e06cc002835900120e6c15f85ed061e013c0428075033e0c6c0378041008e00142a281cf008a1edc3c587b90f2a1e9415580430171011e1c88623065e0e1a022c35901c201140f18b16808b0114023878880eb001402785ed00ea067e057821080eb00240428005009e15040d98359063601bc02083b3033e0d7c0ef80450f1d) (ReplayFast.packedGroup 6 0x6242d8859706b6152405c80470852016c16b83f900262c3a214c04705ae00645ad40b9834e0d6c2148bab0172084c4438bac88530064214805b07f216ca214cb6d0563075c00c81fd03c9062625c85ab008e0c9c0c44207804200645ab41898b56011c0c482f90562081c00c8b58840f011c2fd8206883f009406d441b883e000420d84258042343220fc5b10b56011c17c841f00322daa20fc4b90b56011c158859706b61364344441b897216ac02383268817017c1258d8c88130c6c136440780b222da200c0591aad052e0a5840102010fe602383f88803116424e8d40823f138c32040bb8176047a082c105000a366a091c0350422048c39e43ff9a421ebc1d743f5854201b21e8c1c504850eee02f8195832a01b21dacd231a5616440de81bb051608cc28f861d0bb9063e16a818e813b0fac04e8bf2871f00745ea438980b20d921bec2cd1a690dee02c844d07a2021a1b3c36709a50dd6132827086cf00841004345893a1a2204ec23907d6027205cc0b905fd0ce611b8d66864731cc0108c608487090c03641ff84721b4469287c8815b0d74056407584720fac03a86350c72173c24b83ae80eb0fac11c81e900ea07fa182c059027d0b5624e80788487090c0058d4a8487090c0cac2ed032a09c2167c31b04e10ad61f9823f034909ae11f8328839700a404681cb071e218211ec3850565085622c86170e8e0b1a100cbc9003e317a0f0c567020b0a84082417d887e113a050c17d0141073e24c808c8393358c0de419788a608020c9c443032e11120b9c3891ab61daa092cc03003a323a05bc2a106ae00c41628af515e62c6c05b8003006a00b41398b1115b60b3417684cb161902de1628b1b00622bcc150856703a2073c09281730466074c58a80b704e609b4005883504ea352c58c8b0d03260a3c58b81e115f502de150856703920d9c13740318542159c01880b706ce1a4a0c9c56b01c608545888569006a08f41f189a71b5210c415080bb10da047c2f48233163a0d5c2d5819315ea2c4c20483ef15b508f610a8b110ad217a458e8357054202ec57a886d0b5608cc589822b8b9a125c421421588c6085428d868d0dfa08cc39a83410ace0a840e985710add08561f583f316262b6c1ad802d0bd22c742cb8567054204942a441c9826607242f48b1c839309ac1348da105ba159c023800b0006073c2a480870c760722100c2d5096a110a04dc33104ad026606882ce809b026404d804c83fb084c50f41db85a2235c22f812883ab118c39c41459aca1b540d440dd8b260d0a01ec5e919d500be06e8338800315842c9835b00020514014802f0079037606e81d503b6334a01ec5231afe205a017c1450052031a000c0010ac20ad4017859306b635fc2f48b6900323292017c2b500020dd42f4801b004200ec5a6400186b615842c985490aaa00bc01e84010002379c02d813682a7006c00f8b2e800300042b0859306b635fa091c5831b550446139830904dd000615a812300ca00f400081110a12131427384e30a6210042b0837d076a019c02d859306b6054c2a885c704560c8c1a24153825a00f409182b500ca00040888509098a14c42f3413780421f7a096c5930dc1048e2c98561005e00f409b802906b635fc183402f807a00ba019c4b5080d00be017803318a500be017835b06e500be017803d8802164c09183bf000200f2091c37508021584237811106f600042148de7096a080416a402f856a10040178d0b025a08f46f3805b00ca31cc5d28d0f19ca2d840b682d1042a07f436986ab0246054c607412d88020eec0968029060a2c521ddcd0b056a10042c9802f199a0efc1dd805b00ca12746398ba51a1e33945b0816d05a2085427d42b588020ad4200856106b60df44bd83ff0db10dd60038003026d0cfe19f8019001e2bea19fcb3f00262b4a183c021002a2c020eac1d501b90ad62c9835b00020efc4bd83ff08550a3e109875f034507b632b85fe814f0aec236833503c607b412e805f014d05fe171808681530184061807d080a139433b80a902fe131212fc0c905ad09260b68237038509160688b610bd22da2048c247012207bc12f41a38426068a106c43f0d1507ee033829083cb079435741f7804e0a8409241e58042193a0d4cd6d08ca1d9a06bc2a101ae169c002847881af0914023853f05420d0423c826f04e60b0400082e301ad06661f986910ef50566147888e82af068c26681fc824b011c29e810583ee09ba054c02b015103be16081ee814b122c23b407b80ce01f4061840502ca092c4bf8d8d00f6029206dc35b115d02ee29e82a1006a011c0ac84e904dd022634a80778be21832024c1050925011e0688077060e012400e804703f501de024824902ae00741068049003a033412486db009200741d2807706ea03343178047049214f400184a3011217a40b681e50176049420c82cd04d6185409484590d4a10f44a380db01dd04962aa8ca48177128c001871f0e42251c1fa870f01761cfc42140e5802e2d8205dc16d01de034c092404f8bd2316a023c07706ea092429f8007008e013c31880cd01a231cc0b6833f017603943ce404f808e013a072c3e307e2039467f40bb846608ec05d8ce4808f0cfc0cc830700ee0dd4124853f000e03340d486db0de2011c63685e90176090463b831b0fa506a60cc830700ee)))) (q (q (ReplayFast.packedGroup 6 0xfac4214129818200745bc40fd808e002c34a837e8183011c00580c90116008400e80c10ee20074251806903aa2f12060cc270e9e172c1f9812880e3099c035802f00e20084023800b011600743158069182901c638b800b0266346c049855b12823472035c267084601c4060806b00b203f2060c1ab00e200bc00e8021181a2ff406081a9093a1c14379844483570fe4038807380520c9c237839300e6110209fc3eb027e069a0d0c713034d01c6038826682e700845ba40898c3e0b8434f860c80e31434017808900e103061f68237018104a611f888f0d8a146a044c019004202240ca82ed00b22d7c25181d501062ce2060c5c3075e06843868d23055d022600e80210e4e0fb42518bfd00f735240d4407180f6157c03882ed00da0dd4121407180f601c404484a30abe007401081b507f20d641d3829f069e09941f18271059a0ce45fe40898026008408c802f1a0233dc5898ce303ae0e9c10c8029072608dc0dd8c5108321ec436382cd03961aac32a8345025101c62c8807107f101ee044802f00f601a400e80b98042305203dc019004205cc03d80211a02341467181851a0501ee010807a81130064010808900d2030468a80b919d2065402c8b668173128c0098021046e084c2e183e319f6057458d40898032008401780b91a0602246718173832a01645af4089804233dc0098019004234145af8b1303fe074c044413f8e26210a03dc07b19ed030603f8cfa80d301a411f83f1078502e603f8cf680830a2c0df82330bba109c02084110a161a22044c15d04ee06ac28780c1082901fe1ac817280f70d6401fc565110d00be01f802f0972165c02d829080c3019432f801b18bd00be0178760807f00fc017807b01120184630403f805e01ec01f818918c100be07e805b005e165c25c8290805f00bc03d8189071d01ee0c4813f040204fc01084d2805701ec01580b880c3033425f822100c20d6c17785c500fd070e1f987930351062625f859705de19120b9c55b128104fe21a80888173101410480c2812b0e345c84089805e022464e8089031200fc01785970232025405c813f01922f8c61e846300222bec05583e3080a22f4651413f807e02541ad8d2f005e205a05cc0610b2e02e40648c8917c630f428c831f08c608cc651801115f609e434640b985ae322204ac3d7011300fc017835b0112025400a8b010c2634ba04ac137011300fc017835b026602246978816811304cc01f84a903cd00fe01f802f090d00fe05c8189076600bc04a8c9d005e0d6c0448c89007e032461e84630c5210aa01fc089005e32241ad842b046e00bc31383f3007e0df40d381730e0a0dac61e8369083e077a044c05b005e0d6c12f8519187a08cc231816d03860ee41458088812b02e40c483b3005e09241588c8f0c2608dc017824919760e1402d835b012a32fc183813f188605b40a883e306950ac60c480b9005e0ecc1248cbb070a016c214851904660ca42af8cbe849300bc1ad813305ae112c00a844d0492107c1588b04849300bc09982d708960054226823706b6116c2318249051609cc13782cd080635a4376445b805e1372226c09506fa311420f8b028897007c5f04433802a2b620c4c3b3005e10cc6548c9d060e007c33a8188886700bc2258c99086600bc0c48816889704cc00f844b0312031a225c02f17c910ce02384328887159421444338b56159464c43b987e60ee2215c08905160a8c61e8463049110866fb81508113328c34a8089008e09ba201c08919850fde231816d0c910e3600d8b1e812b353c38281a6807f08dc1f981a70e0a1a1c1b7836b012a025c22d803f08420e343848ced07ee173c0a2875887670ecc1ebc02f0dad0ed65a0801717c90ece017867e83531b1c0d4402f876600bc20d43b381fa00bc01082f90a490df611b81a707e61a1c447427987c602aa12ec2790ae506966978ae2805f03f40d2810901fa069402d802f04ba008400e8b7502da10a428c82330abe175c60a425d8042007412e4355803a2ff21a5c2b710f2179a158c2a70d29069600e81a481570d6c0558d2e834b02e415880fd00b600bc1ad802117fa30440eb834b08c6004c571802306a61a541d98c15034a07fc1f1887918250d2e6998bb8856303f401780b905620074231859700b600845ba8bfd182208dc0eb81a507c621e421583be8563007407e805b06b600845dc813f0a4506a636981a884bb148c297841f177106be0098ad4834f1b4c363823906fa347a044c55f0111057e010835481fb008434040e18abe0ed205cc35b0f0d00be01780e10a4500be017834b0171038607083f90726057a070c3f90b2e06bc0da83f900020974017c3f9036a165c0d3815f0042004c158839301fa03846b083d7005e2c340ff8b1881fb000458d40e187f2069c0af802100260ac41c9844b036a00bc56d81ff01c22c6410783d701f906be2b281ae8563156c20141a787f2110c0d3820700420064201843316420ac42d5444b80262c32221c56507f110fe010843380322d8a218c42b0185100e1ad8402885b165c30d44298b56011c16b435f804200645ae434b82660b5a12ec0670b2e0f5428c825d06960d7c329823087f300842d640b9817215941fc441b804218aa1fcc5b1017212e42cb84810202182417d85f90c79062601480da81730d6c2cb86a10836) (q (ReplayFast.packedGroup 6 0x121c1358ca3192a08a4163426b83862e3c644838504d509ee2dc80cf04f30d7469781be84ef32a46598cbb197e033413b8b9707e608fc64e83851a9e1a0c383828b028a06e46474277993a0c1c64e835b019a008c13d87de806f00dc3a54267803e2f9a124cd2f0dbd00de27b8081043e00dc068824381b606fa114c705035100de0688229048600dc5818c6319862e6401283f3047e311404c837d192100de0fa8037004a092412fc0d118be30f45c8837d07e608fc04c8c88849300dc01281c9003e0e141f9823f0841091e1f985d28133026407d82cd093a357a121c039006f040c01b422b852a09fc17d4229804616e20e6c63718f5048e0e68122836f0a5c0db82ca84430e1c6a34219994a006c5a6420b8976019414842098b1a2212103c01515fd08065e3801d188d01ce03980d1007616e20ffc16d094e1cb20f3c2d1182d06960d281e680e7034403941fb802e2d3a0f6c1ed004213720facca3003e2fba0f6c5a11879079e1aa8c8883cb0f9c3a041df994a004c58e41c98042007c5b741c187c6232a0dfc4c9076e04a459441a58042112a0afc75d034902560af80948023004456c801d15ad0046009801116dd06964228c7a834708cc0cec4a703b506360f881b0830b1a146a8417d9aca01be1f887150eb201bc54041798476285a0bac59501c102ce29380b282d3081c3314159808e0dea0abc59907a104162b38104814f0704053412b808e05d2091c569024502b62ac80ac8253008433f411989c605f208ac5550e9904262cf81e481fb079c19f40fb8b3607ea079c3131b1100fe0ce803e81e3157c1a740ed8a9e1fda070c1b904160cd436e40b381a212c408084ef028d023e580800f1689020610d8c9c80d300fc034802f196604cc64d4069807e01a403fc6c10266103a034c04700fe01a41d38169007e020404781190266038c01f81bb0ec2322411c86b317220f7426883e30455023e01f881680ff00fc0348133081e01a403f8169007e128c023800b0d2a118c6a080818266328a03fc03f09ed01a601f84fc80bb348c17f4049808e002c34a403f809200fc20d404980d201240108019003a004c1ae81a516510126286803f80fe05a4024803f00ba01fc00e846309463504059404980fe020403f8049003a023c059c133008e002c34a8c14811f04cc0238c0b0aca20d45fe81851825012603f8049003a04cc608403f807e01fc040c0470016001c0408068807f017403f8049007e023c0b4801d105605e407e403f80fe01240478133001603ec0c6808b109e061401f87768117011c045408f803a19a202ec05d00fd02066a58519048e0f541768109063a0c6c118826d0c0a07b203fc15900d204540eb808f0042006400e801300fe118c040873302620bbc13a828b111a072408786c70d7e0fa41f286970e261c9435d80f101e603b40b5812b025212740d183ad087a135c1d58347016502060ac808f00fe118c08a801d003200840348367094635040df8b290a4601540eb80bd0102305410780e10d7a1b340ab417985fe1a140d54159803a05640108bb882b30cf4010852306ce01fc0478019022a01a4010801d03ae056409f8b2900aa02f460a80810106038410782cd10ad0456024802109c1023e017872680ff01a40108019003a0452024c04908360124023800b1b2e05e4024800b12f604cc03f808f08c6077c00e8c1504720fac34641df826633a4066885b06cd05e6024800b12f604cc2d6855b1282007400982ad15c505a60668366811f04cc39d407f809200bc03f801d0e9d01fe024805d826600bc38b404980fe0c04034807f003a00640108523181e2ca408a8131011e01741458bb903a606f423186c7021e1a5c1c1804901e10176011805c822b07fc605408f82621ccc15c829b011e05a202ec27b017a04c439982b905de008c02e844908a20e641cb81790df608a4179811482d30bbc399805d02f205a4189811480ff00842918021003a0064034807f0a1a0d746978b288343068443341cb87d6069c382871307fd020604082e9038d01fe0e5801d003200840fa8435005e0d9c0348c0d00fe148c5948055062e02f40ef83fa83ff111c594407f80fe302c09f85df1829077e141839f038d072e03481bf8042056600e83bb17f90276010808980322d82034c01d00422dd4034836701120564098828b046e027400e8021182505660348367025308bc060c01d00422ff204ec2130ec50226034836705de0c72038c559011101ae11c81be80d301ac068807100d600bc393809d008e002c00e806916f62df425180c108c6350434a8b80818303f400381ab0e1a348c44e82ff046614640604069803a011c00580690d6230ac0eb81290d2a30ba034c01d094601a40ea80fc813b027400e802100d601c40238b7d03ae2ddc0ac83a7170105665bb80470aca06ec41a8b9f03fe2dfa04ec01d005e01ac0388727008e027461586b103ae04a461783a7183504a61f8823f02b2222a04ec01d005e01ac3938047001601a404e81d702521a542b281bb106a301c0fe8c348377011c00587e88253011c005869518390276017872700d2008404e40c181922e1a04ec06b008e002c34a80711a25022e2b0882e80e301ac068806b005e01c4060812900422e9400e84a3008e002c04e808b17010276023800b0ab2352c04e8b728357) (ReplayFast.packedGroup 6 0x1d82080c0790b92033c07985b906b201a4697876080f3172406780f301ee16e40808079043e159401482a103c20d5c0e8813306ce08cc1f78b908203087c150833b0a0606da03cc02918fe01e464d409787e208e40d4807b0d0e1274251809706ce05ac177814e81ef03cc017821f0b92033c0798597017503ce04080e98bd20402071c26108ba096a067c06d09ed02ce150833b0ace0c6c13682dd07161832013c02701b501e609981e080ef01b40798ca880eb00d42b4885480c3018c039806080db07d4028c03701a20144036819500b206fa036c06d019e00dc028807900ee02cc1b38075043e127c0ff81ec80eb0fac5cd8c87194a01d462340b380f2052c0dc828b01c2150c131821f093e041c2f98d5280f3052c068835d00f202cc1b388d508b2083424040b381a20d7403180e280f3086420380b280db00dc028836900da032c03c874a80db03441ae806d1936019c071c8b70b71033e028803706ba034414c85b880f300dc1ae86eb00a101de152803680eb08fc1238079111d01b6063802707020aa436f40618b36033c25d816f1bd62bdc20b403780a200dc0308cbf0266006c5a58059032a1fea030c03700c201b4028807519660fac01b80771982038c1b388d500a611643868d2b06d60e141708cba81c701dc66080e103720a2c1508c81002a2c0409b8d31172e08fc0be8d5080ef065402c813680db01d401b805100ee0654117806d00b20d9c23180950dbd01de03b8075006e038c1b385e9188e216c65c40e380a203840dc858f0516038c2f48c471972331c231851b0d321c040b5870f02e2127416f40e387d60ea203bc03700a2038c036821a80eb01442cd83a506b60da403581050542159c03b826e806f328c02880e9000e32742078463019a317c04a8c9b006e2e441f9851b0e020a3444785e904661464652403780a201d401b40e980a232740748c9b01ee2e4408985e9032632941178c5e822701b41d840f787760ec2074cc9d00a20b5c1d8403780a2166c1d2835b06d20d0c01b40758b360602036c2d7045e0d9c036828b07760fd41518c41170a30ec0c281aa80d70d0c065405180a20344028807500a201ac03080470016327420780cd08c6317c04a8c9b005e165c6cd8c7a812b128c6a0406b80a203440354075994604cc65f406b80a20f04030c1330c25014602881f480b7051403d8707031d01460d2806b06d2016c1d283eb00c2104c08a807506020d9c07b81cb093e08ec02882590dc630ea028c06b00b6018408a8075093e08ec1f583a506020d9c0e5809501ee052c1b4841303da132c0b680c7059a05444ad80271a72203c1c181e30226014204acc3d18f62e4409884ca80f335741b0813e80eb018402d806b00f201d410f80e905aa070a03cc0650282209457d40658282031a030c05b00d609e41ae81cb02be00b469680fc80b701e4133811500f201ac00d818900b60be4578815b00c2025459b845902da0fcc11d86ff06dd016e0c480c7003e0d7424f823b00ca07b402d813508b2120424e81db179104d60cc82d10269016e10c8c6500b60df445b8c8680cb0d7403284bb116e120422c81c3043d062625485b8826b070c0a08c5c82630b341e6407980d6326c08a85b909522e440a08c7b04be070c25d8078822b0a94035c1f5010204542dc806b01f7112c644406b826a06241f5814103da17a428d8707003e216c6b2836701f604c4145806b17bd062609a819708c60da40a080cb003e2f9c2f4856b095215640c4802f0fc216aa0c4c189190d065e6208141187600bc0cb4135987a118c09a8c9b0bd235046908ca509461c1c62f8d6502620a2c035814118f504d661e8463028231ec0e18134827f1c3443341158b7204546478c9d0062320409f8cb307d6069c0d0870506c20daa09fc41f026d04560d28115006207a41b3813f043d07a608a803103d20cf410dc5e901f507a663d8c9d067a020c65282cd094207a2103c207193507e622c82e0839300b40f041978bd2311a08ac3690062045406541938946075203acb8d00ea2e6a074c3eb075e1c3469181e901d201aa0c4c1c31735050601381e0822b156430f88c0819707e40658ca718fa00bc65881150bd232a208ac0d100660ed2065c1f90e9604540658141026631ea0a0c11501960d6c2f48c8707c20dcc0c482d7054e0a7c2188c5d18760a2c07883f7171904560a080ca8067164c02d82b70326065c01940cb8196209c64f40cb843e086c2dc808101a2032c08a813586b62e4469786d6822b034425481c8819703442c98249034a06a41a48705026a032c1c2836d06d60f141f183bf00b6007c00d8d80819703441a4802f022a329416880cb0abe0f84145807684930f841158159037d045608a83e084530c1c64e421b8b26082c64e85930416086a0fcc0370e95051e00b8b42806f087c01b81418bd200bc080cca501f7007c5f840f38bd232c2059c1f9194902c62f48c96806f087c01b82770162329c65a8cb701662e5464d80cf06ba00541248afe8167033c1f9823f19360e146a786830e0e051414581b9191902c601b821f04ee08a465780b3193200540588afc8167033c25d80fb191608e403285a3028204042408489172602cc0a38145069202343ac80f307a617341f183bc845312ec240845901f6033c13d822919862e640e18c908453))) (q (q (ReplayFast.packedGroup 6 0xc6403c8133012901e602d83190079016e2aa8285011605540d981211bb602cc045815500b6155414281b30242376c11383e1042e01e401d813301920e540da829d0cda0b3404d8191083a0e42059c2c9036a03b40f8408b8ca217a403cc05b01ae05541428555036604846ed82c9036a044c18c8ddb0aaa0a140d98227042e066c06d80c9072a0f8414e866d059a0cc40c8841d0115016e03c832100f2016c18c8095803e300a03cc31900b600f601e8ce480b70c6402d8079012a0c84610409580b6007c03cc31919fe17a4683405b80f202541908095063230c406b815500b60f1c616405b850a155401d81b300b6083c05940958632038a03cc01f050a155418c81b501a604640aa803b1bb60e540d981210016032425282c9012a17a42b280ed0a9206342ce843900f22ea204ac03b01920a142aa81b302aa04846ed8227042e0b241078395063206d42f48cfd18ee316c04a81931a322ea412980ed016e063208cc03b002e0912069c3191a1e0a142aa80d702aa00ec1ca81b3019202d463984a5041e0484093814901a5035e18c80d681bf09f46bd40d381a6037c453411381da0632087c29d04e504162c9886281e333f467b8c4f033a31ba073c0551a650396172827281af054c0728c0e81770d7423040b78abe008c05e811b00aa027c19b837881670b4425385f4813b118c15a4079836201e40d9409584720fac2e1408f870a157c047828b0a3e0854306408f837a043c35f84590e6a0972045c239107101ee119820480f3083c0a1407580ea023a03bc43f016501ae02a84b680d303d410c40658046180a02dc0d10c95010e64080358086009a017c487006a020401381cd005e13dc02d801103e9016e02d80e7008e16e41c4876080b700043a580e906b215842c885490116009c07d8237053e0994078827107c60b3402d8d668083060c110402f806a0204013821f005e03a4036804100b71274251864d05de0d9a020c55f0b220fb41d28369075e1ce438684591a46267428f82e100810116250807a805f01b41b48027008a00bc02d8c8d046e032c2ab861f00e218341f180f080b701b41b480cb0a9a155c0ab404580da0da401380cb0a9a0f841d4403580b60114036855f006a32242ca81c506ba169c15f8be302b20eda022c06d008a164c1ae83a500e6009c035404580ca00d4022835d00da16542af81c50b4e0afc0ac8760808b324c646823d078e0114648406586ba0dcc036403580e600d4067405b80e613da01ac07309ee009c02d807301960d7401a80dd193500d62af803504cd016e1bb8073006231ec64282b3078e0e8c022c1f90ea100d62c9807880630fb4068805a804f01a40138031172e2e440688094806300c40348027008a019401a8c9d00e63262032cc4300e630fa01ac04500d2009c01a805300e601da01ac04500d2009c06b8035191e01cc6454035808a01a4013809d00ca0b141508ca9198231840008035034621b2022c02700d2011464e80d1028216e2022c069004e02740368613008901960688064813b03340324069804e01a204ac141086501a604a806901ed0256162806907610116150811104e6035c162856705e218341a6824f06821604022406982660192013c02701a205042114035806a02ec0f0858901263472013c021004e16bc0a085b2804f009c034809d174602540898ba6812b00c45c484630bd202545d483571715027604e82c502290276018802700d2007404e8727016e14bc0a081e4816f064c2f4881d0282077a04ec013003a0d5c05b836702823054297885b0e4d009e08285af0b66009c04e41058026041408ac01d07b504162b38115016d01a600e8c0b00d2007416280e387b6303a034c105006a15a400e80e301760a840f0849f034a2ee460a886d0596096c066823b03a60cb4269826d02da09d41478c130b1601a425281790e4d04560fb85aa82270b141ec41079a96011c0ca4105854221b405d824104061022071c0c901c5040630f85fd062a125207ec015191102ce64f801b168d025e0088bee80f30d743504077802232ba03ac019035d010e0598042806f00dc6454043899e01d40214053802232fa021c04300ee049403b8079012e0724066836701fa16c401685670542074411988d70da61c4c29480530849025e0e48077012e01e4066802d003a004c19d856705420064574831b03a209b41928b2f017a0c0c18640fd803a30c203bc07700eb15a4150860d0246187c03a40f78022328a03bc0430bd201dc07b801d183d03de2f480430202072407b80fd019a03241b3801d0402216c61c4101808601da07eccb9003a30a207bc1c9012e01dc2f481330a3903d600c801d1669025e01682510ac6356403e84050b261c0c09e8a1101e901e601b8ca880d30d6c104405182320b82008c01100e6172402884f6802302042e480cf012e03a4117836700f204141ac8011005201a425180f7172204cc1c0838c80d317240678029012e03a4080807906b22f9c0348381028d00462e480cf012e03a4117810106ce01e40828207094603f400880590e5a06540b680c90e8104160dd83ba8203172404b80e90886033a07bc72d02da1d8418281ec81e717a410c40978102069407980f700f21d2c0808105012e127a082c10100f203cc07b874b172201a408240978266025c0944105812e) (ReplayFast.packedGroup 6 0x21c185808a810302f40028009061201f40f78333010d01f616182c100c9015e002800900ad01a61ae8077043d015e19a8337013d00f61ae8077007a087a018c35d006100f602b8067007a015c034403d8002151c070835d007901ae0108cce80af001402b8009017a027c0bd800b00d609c44d1808702c20c44045406b800a015c00480bd013e05ec6a6851309ea151c070835d06b2151416d812f010e01ac045822d030e043424982950c4a029430840578a8e03841ae807700fa02041a88255010a08b402b85bf00d5015e03e835d00ee151c070825504ae015c4d1800902c60222042c07d06ba01dc2a380e104aa095c02b80bd13460024042876509e6022609780bf021a019407786b6810301f42a380e106ba01dc12a808705b6058411a808a80fb0cd403640778a8215142b6803480070a1c2b382a104de09b4001804703d606ca038c071173901d628a82fd1bea1ccc32e4071803e2dc2036c0cd01c901a6010802e80cf016c01f802e80bf0d3401280c90526042c07f8d7701f10176023800b08c100ae01a8c788047092c0b2805d0056101403e80a900461a9a02ec0670056030c202824b081610b401180a30b7e0e7200dc40b02ca088c0bf400f801e006c014c5e90042034a00dc00f003601342d8859500ba00a405d405d86be01362af8595038a028415f815901761432024c435007e00c6010803c8037000402d81a4801f000402d81b5005e003c21a80490196006c0ba85950816092c02f81650616146402680310751013602d804c803732341ad801a8093003c02d802f0002012402e805500d2092c28c80e880d3016c07d405d80b600bc019840b02ca0c2c026c5df046101261d2800f00b600bc000804900ba16e40b282e30816088c0438225049605d402a80bd03e6353421b831702160ff41cd804c80bb0004007804900b63244645805d15f207640478c8880bb000402d8c91005e01542af802306a602c42f58c89011e074c2248065195a10bc30c81ce8093016c01780330496017c28c805b01e500ce02d8168801f0004007403181521014055802a803715ac64686e50209003e007801b0072016c114835d0062016c07e400f803600e402d8075001e016c1ae802f167a102c0b285a706160424118401b8036016c040802f06ba03446978af90063169c014c22b02b1006e02d80290062006c64e403180b600bc1ae80d100362bec14c8c88805300bc59e8b4515a2017c0118d6e800300cc010803301ae00c40198001007e01cc1ac80690052012409d805d1a1e34346398d0905a205741f187f080bb00a41ac80490276000401f80731a1e343463982f700ba1b32034c03100d200ca000c0690092000401f807306b2016c0da802902760d9c03680711a1e33fc684879703820572038c04900da016c014835902760d9c01f807303ae343c5d282d10dcd01b601483590276039c21c406980e616ca024c073011100ce0188033009201a4099805b005e111c034805b025101a602d80f6809300cc018806d0266016c017844700b61584017807306b2145c034804880db00c4019805b0bd232942b083590a2e00bc034c21112f61b62019c05b006201cc029803100b600bc2b0807306b2327428b8cbd0126111c02d8136806300cc018802100b613da019c031004200ca022c01b074100ce0188033008901260348136808b011402d806d005e01242dc809b0251011602d801f10462fa2019c03100b600bc1ae80d1025234bc0634031816e00c402d85ad005d00c605b803101be00cc022805b01b600ba025c1150a1901162c6805b005e082c02584e1007e016c0eb801d09a6079c373403386b6016c017803f0066011406e80711a2e17a46854071807e016c03b81150c5500ce11b805b005e0344019812d00ee34541f9807080ef004c0d48687042603ac00e823700b6090c5718c15004a0fcc0e186ef03d900ce06881a90d0e08dc02d802f006601dc6888d130206084c1f981c318aa1bbc075407783ae00740fe8c128067034402d85930416038c0eb803300ed038e01f81fd0dce345c1688c74808b011401f801d186e17a46164045807e07f40eb801d079230aa018c05b016e00bc01f803101a2033406484a50a1a0f6411b80f1007e17a468381d518b500c6018805b0e2e00ba018c05b005e037c2d68031007e00742868045182d037e02d849e818b0f2c5bd404587da011205bc0b701b6031405b805b019e016c64e80490761031605b80c501b7143406bc03f0229034e01f851c80d317a403440c5816e028402d8c9d016617a4652809b813602f402a82bf059e0b7417780c5038d02fe011808d017e0dc205bc0a106ba02cc0688d2e8167016c2dc40a180b606fa02bc057017a008c20680a08117015421d405b80b6022c142865302ce0c7417382dd042e376a045c05b0116166417680b3050a19b40cf833501aa376a059c281043a37ca045c08b063201e6142854f0a2a0f7c17e855900f2136422787ac81370b9c087408b8136016c18c808a8137016c1428555063206d404acddb031a0a54164860102ce1954227860e81170a1404585550316037c0d9824d018a06b40b38621023e115a045c2e7053a09b203cc00b05e9016e02d8079050a155406f81b3043a0d8c0434079850a016c2aa881905a5018e17580cd00c6053202dc03b00b6)) (q (ReplayFast.packedGroup 5 0x18404c8bce8017004402d8423012d0026008805b012e004c01f80090016016401181dc8013004402d8097002600fc0ee801100b6025c01f803d018a004402d8097001200940eb803f003230e46188c1f013a2f1a00cc01100b6025c01085e9181d002e02d8097003200fc00540098032004401f80090017002c597400980b2002201ec01100b600340df40118022066c01e4011808200f400880068083155401ec007099e009a003c007009d00ee00380408013001c0044035800e0afa018c007077500a600384468047001c1b2400d800e003200fc3f909ed00160038004802f001c01d4011802206cc1448567023900462b3821d0239002e2f480f4800f002c2d7801f00b6004401a80c9002e001c187401f802201fa00bc011006a03240688c4900b61b02008c01101a2002c00b801f00b601240298023005d007e005803501a22fe40218011002e166c005803501a2011c0bb801e802f002c01a801101a200a402d80170256007e01e8b52802f00d4005802900b6034400f8cdd002200c400b80cd008e01c40b6805716a604e440c832b04d201ec50b405780b600f2024c00b0b5d00a6068800b0c59005e00580d1019a00d4634805b0645002e0058029006a087a005c5e90022011c01a8007050a2064014801717f5001e6ed8011003e03440058007020e1464176866d00f2029a00fc01f002100a6099805b0022002c02385a7005203da00fc59500b9004601a8010802f005c5aa4011803e04cc0088bf500ae07ea00fc01101a200d45fc801f19a1010e00e8042806b0344001c035050a000a008c0d100b6000409280490002016c0688047001600446478c950d2a02c202bc057043e17a466b84350aaa062c142809480af10d403c821e809f00ec10f402d805a009a020c0ad020100f600b8bf8800b0014200403180d600c466c831918fd00c66678021064231fa007c29d00d900360028d2e80130034002c005001600ea002c00506b2002401e806900be01f40188041017a015c2ba804f001e02f402b835d00ee095a027c00b0a8e024406c8270808300bc0108067005e0d9c1ae8041009e314a020c35d00ce0d6c25280b50a8a00a45d2816d00821ed2018c07d00d200040408065005e019c0184065801601941394081801609cc088817e80fb09fc00582aa80bf00f4005808100be0a4c03e826e8103020c034800106b6151401e836706ba0d640428087191e33bc679803f19ea129c05781170102116439c8ba0810f0214034800106ba0d640438037801e00da043c0690093000402440858012151c05782e305b2021a032c00b010209bc04282bd05760192042c32f079e) (ReplayFast.packedGroup 4 0x2000c003400180020014007800d00160044004805b009600ba007c00f0072002c0598010801f00140058011007a00240068b1d0bd22c52006c0050016004402d80150012003c010802f001a0112007c0110012016c00785e900422c1a007c0050022016c183400b800a002c0608017006e00aa005c017000a0304015802f005200ca004c03100cd000e0018005863200240138005001500260048055037d0026002800900170694000821e801300b46b740058016002400e8011086a0134002400b8022016c039801e8013004402d8073019e0024008805b005e00d400d4005801617a4008800500b6143404b400b8022016c04b803f00150016008805b012e00fc002800b8042305a002c01100b6025c05c801100b6025c0108013001601cc002801100b6025c01f8c1118162b8c3038c0d00760b842ac80ad0c3e114c22a805108b211ac46a808d06ce0e5c6dd80750c1a018c007831301a9004e008805b012e00842cd835d000a0d0c608400b8022016c0098096800b004402d8097007e008460b800b001200f4008805b012e00840eb849f182a222c11f8d6500de0012004c0a100210016008805b012e0024005803d02e608fc0398021000a007c0f6872707e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25363 : (runProg 6 (evenMask 217) (s25363,get4 s25363 0) p25363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h74 h88 h89 h98 h120 h122 h123 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u56 := (R u120 Z2840 120)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25363 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z5994,Z1070,Z1070⟩,⟨Z2015,(R Z7230 u74 74),Z2015,Z2015⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨(R Z294 u66 66),(R Z4951 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1338 89),Z6322,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2254 48),Z7494,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3341⟩,⟨⟨Z563,(R Z5072 u127 127),Z563,Z563⟩,⟨(R u32 Z1532 32),Z6799,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),(R Z7742 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3645⟩,⟨⟨Z771,Z5272,Z771,Z771⟩,⟨Z1817,(R Z7049 u74 74),Z1817,Z1817⟩,(R u120 Z2672 120),Z3881⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4857,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1128,Z6066,Z1128,Z1128⟩,⟨(R u48 Z2048 48),(R Z7265 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z348,Z4981,Z348,Z348⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6418,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2312,(R Z7526 u98 98),Z2312,Z2312⟩,Z3437⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u32 Z1574 32),(R Z6891 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2466 48),Z3701⟩,⟨⟨(R u2 Z895 2),Z5375,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1869,Z7111,Z1869,Z1869⟩,Z2754,Z4104⟩⟩,⟨⟨⟨Z158,Z4911,Z158,Z158⟩,⟨Z1185,Z6166,Z1185,Z1185⟩,⟨(R Z2133 u121 121),Z7312,(R Z2133 u121 121),(R Z2133 u121 121)⟩,(R (R Z3154 u121 121) u127 127)⟩,⟨⟨Z392,Z5013,Z392,Z392⟩,⟨(R u96 Z1450 96),Z6570,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,Z7551,Z2342,Z2342⟩,Z3500⟩,⟨⟨Z660,Z5193,Z660,Z660⟩,⟨(R u32 Z1633 32),Z6950,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2509 113),Z3764⟩,⟨⟨Z967,(R Z5646 u127 127),Z967,Z967⟩,⟨Z1922,(R Z7182 u74 74),Z1922,Z1922⟩,Z2777,Z4332⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4934,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),(R Z6230 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2202,Z7404,Z2202,Z2202⟩,(R Z3234 u59 59)⟩,⟨⟨Z478,Z5042,Z478,Z478⟩,⟨Z1502,(R Z6752 u74 74),Z1502,Z1502⟩,⟨(R u48 Z2364 48),(R Z7643 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3566⟩,⟨⟨Z705,Z5236,Z705,Z705⟩,⟨(R u2 Z1725 2),(R Z6994 u98 98),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R u113 Z2613 113),Z3858⟩,⟨⟨Z1019,(R Z5816 u127 127),Z1019,Z1019⟩,⟨(R Z1976 u98 98),(R Z7203 u74 74),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R u120 Z2887 120) u128 128),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u81 81),Z6014,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2021,(R Z7237 u74 74),Z2021,Z2021⟩,(R u123 Z3045 123)⟩,⟨⟨Z300,Z4967,Z300,Z300⟩,⟨(R u122 Z1351 122),Z6346,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2269 112),(R Z7502 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3392⟩,⟨⟨Z591,Z5091,Z591,Z591⟩,⟨(R u96 Z1546 96),(R Z6808 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R Z7748 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3652⟩,⟨⟨Z775,Z5293,Z775,Z775⟩,⟨Z1828,(R Z7058 u98 98),Z1828,Z1828⟩,(R u113 Z2708 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4871,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z6098,Z1140,Z1140⟩,⟨(R u112 Z2067 112),(R Z7271 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3106 57)⟩,⟨⟨Z352,Z4992,Z352,Z352⟩,⟨Z1413,(R Z6454 u98 98),Z1413,Z1413⟩,⟨Z2316,Z7532,Z2316,Z2316⟩,Z3446⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5146,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6907 u74 74) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2473 112),Z3710⟩,⟨⟨Z924,Z5422,Z924,Z924⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7136 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R (R Z2759 u50 50) u53 53),Z4152⟩⟩,⟨⟨⟨Z186,Z4921,Z186,Z186⟩,⟨Z1189,(R Z6179 u74 74),Z1189,Z1189⟩,⟨Z2145,Z7325,Z2145,Z2145⟩,(R Z3179 u58 58)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5018,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1457 96),Z6610,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2346,Z7563,Z2346,Z2346⟩,Z3506⟩,⟨⟨Z667,Z5197,Z667,Z667⟩,⟨(R u32 Z1642 32),Z6954,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3810⟩,⟨⟨Z979,Z5723,Z979,Z979⟩,⟨Z1931,(R Z7188 u74 74),Z1931,Z1931⟩,Z2787,Z4404⟩⟩,⟨⟨⟨Z247,Z4938,Z247,Z247⟩,⟨(R u89 Z1286 89),(R Z6254 u98 98),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u123 Z2223 123),Z7416,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z522,(R Z5055 u127 127),Z522,Z522⟩,⟨Z1508,(R Z6757 u74 74),Z1508,Z1508⟩,⟨(R u112 Z2378 112),(R Z7648 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨(R Z723 u74 74),Z5248,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1765,(R Z7000 u98 98),Z1765,Z1765⟩,(R u113 Z2617 113),Z3863⟩,⟨⟨Z1031,Z5879,Z1031,Z1031⟩,⟨Z1988,(R Z7208 u74 74),Z1988,Z1988⟩,(R u57 (R u49 Z2910 49) 57),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4816,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1101,(R Z6035 u74 74),Z1101,Z1101⟩,⟨Z2025,(R (R Z7251 u74 74) u98 98),Z2025,Z2025⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z320,Z4971,Z320,Z320⟩,⟨(R u89 Z1388 89),Z6370,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2279 112),Z7506,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨(R Z613 u74 74),(R Z5101 u127 127),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1556 96),(R Z6839 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R Z7754 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5306 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,(R Z7085 u98 98),Z1852,Z1852⟩,(R u113 Z2718 113),Z4024⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4889,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z6114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u112 Z2074 112),(R Z7277 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨Z360,Z4996,Z360,Z360⟩,⟨(R u32 Z1425 32),Z6474,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2328,Z7538,Z2328,Z2328⟩,Z3452⟩,⟨⟨Z648,Z5160,Z648,Z648⟩,⟨(R u96 Z1600 96),(R Z6911 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z3735⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5522,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1899,(R Z7173 u74 74),Z1899,Z1899⟩,Z2768,Z4212⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4925,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1193,(R (R Z6194 u74 74) u98 98),Z1193,Z1193⟩,⟨(R Z2162 u58 58),(R Z7354 u98 98),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3184 u58 58)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5027,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1486,Z6717,Z1486,Z1486⟩,⟨(R u48 Z2350 48),(R Z7590 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3522⟩,⟨⟨Z671,Z5203,Z671,Z671⟩,⟨(R u96 Z1648 96),Z6962,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u122 (R u113 Z2553 113) 122),Z3820⟩,⟨⟨(R Z988 u81 81),Z5744,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1950,(R Z7193 u74 74),Z1950,Z1950⟩,(R u120 Z2817 120),Z4536⟩⟩,⟨⟨⟨Z263,Z4942,Z263,Z263⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z6278,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u123 Z2231 123),(R Z7445 u98 98),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3322⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5062,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1516,Z6765,Z1516,Z1516⟩,⟨(R u112 Z2388 112),Z7655,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3619⟩,⟨⟨Z739,Z5260,Z739,Z739⟩,⟨Z1796,(R Z7040 u74 74),Z1796,Z1796⟩,(R (R (R Z2651 u50 50) u51 51) u56 56),Z3873⟩,⟨⟨(R Z1040 u88 88),Z5958,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1993,(R Z7214 u74 74),Z1993,Z1993⟩,(R u122 Z2987 122),Z4759⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4833,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1119,Z6050,Z1119,Z1119⟩,⟨Z2029,(R Z7257 u74 74),Z2029,Z2029⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z335,Z4976,Z335,Z335⟩,⟨(R u89 Z1397 89),Z6398,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2286 112),(R Z7522 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3430⟩,⟨⟨Z618,Z5116,Z618,Z618⟩,⟨(R u96 Z1560 96),(R Z6843 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2459 48),(R Z7765 u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3675⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5332,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1864,Z7089,Z1864,Z1864⟩,(R u113 Z2725 113),Z4072⟩⟩,⟨⟨⟨Z141,Z4904,Z141,Z141⟩,⟨Z1161,Z6134,Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z7289 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3124 57)⟩,⟨⟨Z378,Z5003,Z378,Z378⟩,⟨(R u96 Z1440 96),(R Z6538 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,Z7545,Z2338,Z2338⟩,Z3462⟩,⟨⟨Z653,Z5178,Z653,Z653⟩,⟨(R u96 Z1606 96),(R Z6922 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2485 112),Z3760⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5551,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1912,(R (R Z7178 u74 74) u98 98),Z1912,Z1912⟩,(R u120 Z2773 120),Z4268⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4929,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R Z6206 u74 74),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R Z7358 u98 98),Z2189,Z2189⟩,(R u122 Z3201 122)⟩,⟨⟨(R u2 Z473 2),Z5033,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u89 Z1497 89),Z6734,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2360 48),Z7605,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3530⟩,⟨⟨Z693,Z5225,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6973,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u123 (R u113 Z2603 113) 123),Z3825⟩,⟨⟨Z999,Z5774,Z999,Z999⟩,⟨Z1966,(R Z7197 u74 74),Z1966,Z1966⟩,Z2829,Z4568⟩⟩,⟨⟨⟨Z282,Z4946,Z282,Z282⟩,⟨(R (R Z1330 u25 25) u58 58),Z6302,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2242,Z7489,Z2242,Z2242⟩,Z3333⟩,⟨⟨Z559,Z5066,Z559,Z559⟩,⟨(R u32 Z1522 32),Z6794,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),(R Z7734 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3635⟩,⟨⟨Z761,Z5266,Z761,Z761⟩,⟨Z1809,(R Z7045 u74 74),Z1809,Z1809⟩,(R u120 Z2666 120),Z3877⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5974,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2006,(R Z7220 u74 74),Z2006,Z2006⟩,(R u122 Z2991 122),Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4779,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,Z5998,Z1083,Z1083⟩,⟨Z2016,(R Z7231 u74 74),Z2016,Z2016⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨(R Z295 u66 66),Z4956,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z6326,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u48 Z2255 48),Z7495,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3384⟩,⟨⟨Z564,Z5077,Z564,Z564⟩,⟨(R u32 Z1533 32),Z6800,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R Z7743 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3647⟩,⟨⟨Z772,Z5277,Z772,Z772⟩,⟨Z1818,(R Z7052 u74 74),Z1818,Z1818⟩,(R u120 Z2673 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4858 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,⟨(R u112 Z2058 112),(R Z7266 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z349,Z4983,Z349,Z349⟩,⟨(R u123 (R u89 Z1402 89) 123),Z6422,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2313,(R Z7527 u98 98),Z2313,Z2313⟩,Z3439⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5141,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z6897,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2468 48),Z3703⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5376,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1870 u98 98),(R Z7129 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R (R Z2755 u50 50) u53 53) u56 56),Z4124⟩⟩,⟨⟨⟨Z159,Z4912,Z159,Z159⟩,⟨Z1186,(R Z6170 u74 74),Z1186,Z1186⟩,⟨(R Z2134 u121 121),Z7313,(R Z2134 u121 121),(R Z2134 u121 121)⟩,(R Z3156 u121 121)⟩,⟨⟨(R Z404 u88 88),Z5014,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u96 Z1451 96),Z6578,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2343,Z7553,Z2343,Z2343⟩,Z3501⟩,⟨⟨Z664,Z5194,Z664,Z664⟩,⟨(R u32 Z1635 32),Z6951,(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u113 Z2511 113),Z3793⟩,⟨⟨Z968,Z5658,Z968,Z968⟩,⟨Z1923,(R Z7183 u74 74),Z1923,Z1923⟩,Z2779,Z4336⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4935,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1218 32),Z6234,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,Z7405,Z2204,Z2204⟩,Z3235⟩,⟨⟨Z512,Z5044,Z512,Z512⟩,⟨(R u89 Z1503 89),(R (R Z6754 u74 74) u98 98),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2375 112),(R Z7644 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3589⟩,⟨⟨Z706,Z5239,Z706,Z706⟩,⟨(R u2 Z1727 2),(R Z6995 u98 98),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R u113 Z2614 113),Z3859⟩,⟨⟨Z1023,Z5830,Z1023,Z1023⟩,⟨Z1977,(R (R Z7205 u74 74) u98 98),Z1977,Z1977⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1093 u81 81),Z6026,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2022,(R (R Z7248 u74 74) u98 98),Z2022,Z2022⟩,(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩,⟨⟨Z308,Z4968,Z308,Z308⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,⟨(R u112 Z2273 112),Z7503,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394⟩,⟨⟨Z599,Z5093,Z599,Z599⟩,⟨(R u96 Z1547 96),Z6809,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7749 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3661⟩,⟨⟨Z777,Z5298,Z777,Z777⟩,⟨Z1834,(R Z7072 u98 98),Z1834,Z1834⟩,(R u113 Z2712 113),Z3988⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z6102 u74 74),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z7272 u74 74),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3108⟩,⟨⟨Z353,Z4993,Z353,Z353⟩,⟨(R u32 Z1414 32),Z6458,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2318,Z7533,Z2318,Z2318⟩,Z3447⟩,⟨⟨Z645,(R Z5147 u127 127),Z645,Z645⟩,⟨(R u32 Z1581 32),(R Z6908 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z3715⟩,⟨⟨Z927,Z5459,Z927,Z927⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7152,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u120 Z2762 120),Z4164⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4922,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1190,(R Z6182 u74 74),Z1190,Z1190⟩,⟨Z2158,Z7331,Z2158,Z2158⟩,(R Z3180 u58 58)⟩,⟨⟨(R u65 Z447 65),Z5019,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1458 96),Z6614,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2347,(R Z7568 u98 98),Z2347,Z2347⟩,Z3517⟩,⟨⟨Z668,Z5198,Z668,Z668⟩,⟨(R u96 Z1643 96),Z6955,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2549 113),Z3811⟩,⟨⟨(R Z984 u81 81),(R Z5724 u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1934,(R Z7189 u74 74),Z1934,Z1934⟩,(R (R (R Z2809 u51 51) u53 53) u56 56),Z4432⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4939,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u89 Z1292 89),Z6258,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u123 Z2227 123),Z7422,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z531,Z5058,Z531,Z531⟩,⟨(R u89 Z1509 89),(R Z6758 u74 74),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2385 112),(R Z7651 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7005,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2628,Z3864⟩,⟨⟨(R Z1036 u88 88),Z5895,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1989,(R Z7209 u74 74),Z1989,Z1989⟩,(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4817,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1102,Z6038,Z1102,Z1102⟩,⟨Z2026,(R (R Z7252 u74 74) u98 98),Z2026,Z2026⟩,(R (R u123 Z3050 123) u127 127)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4972,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1389 89),Z6371,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2280 112),Z7507,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3424⟩,⟨⟨(R Z614 u74 74),Z5106,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),(R Z6840 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2436 112),(R Z7755 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5312 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z7086,Z1853,Z1853⟩,(R u113 Z2719 113),Z4056⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4896,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z6118,Z1148,Z1148⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z7282 u74 74),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R u57 Z3117 57)⟩,⟨⟨Z365,Z4997,Z365,Z365⟩,⟨(R u32 Z1426 32),Z6478,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2329,Z7539,Z2329,Z2329⟩,Z3454⟩,⟨⟨Z650,Z5163,Z650,Z650⟩,⟨(R u96 Z1601 96),(R Z6912 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2480 112),Z3756⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5537,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1905,(R Z7174 u74 74),Z1905,Z1905⟩,Z2769,Z4216⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4926,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1194,(R (R Z6195 u74 74) u98 98),Z1194,Z1194⟩,⟨(R u122 Z2165 122),(R Z7355 u98 98),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u122 Z3189 122)⟩,⟨⟨(R u2 Z470 2),Z5029,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R Z1488 u25 25),(R Z6721 u98 98),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2351 48),(R Z7591 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3524⟩,⟨⟨Z676,Z5211,Z676,Z676⟩,⟨(R u96 Z1650 96),Z6964,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2555 113),Z3821⟩,⟨⟨Z989,Z5745,Z989,Z989⟩,⟨Z1954,(R Z7194 u74 74),Z1954,Z1954⟩,(R u120 Z2819 120),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4943,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z6290,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u123 Z2232 123),(R Z7446 u98 98),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3324⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5063,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,(R Z6769 u98 98),Z1519,Z1519⟩,⟨(R u112 Z2389 112),Z7660,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3620⟩,⟨⟨Z741,Z5261,Z741,Z741⟩,⟨Z1797,(R Z7041 u74 74),Z1797,Z1797⟩,(R (R Z2652 u50 50) u51 51),Z3874⟩,⟨⟨(R Z1041 u88 88),(R Z5962 u74 74),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1996,(R Z7215 u74 74),Z1996,Z1996⟩,(R u122 Z2988 122),Z4760⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4839,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1121,Z6054,Z1121,Z1121⟩,⟨(R u48 Z2039 48),(R Z7258 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3077 u59 59)⟩,⟨⟨Z344,Z4977,Z344,Z344⟩,⟨(R u89 Z1398 89),Z6402,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2287 112),(R Z7523 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3432⟩,⟨⟨Z621,Z5122,Z621,Z621⟩,⟨(R u96 Z1561 96),(R Z6844 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2461 48),Z7769,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5342,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u98 98),Z7094,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u113 Z2726 113),Z4084⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4905,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1164,Z6138,Z1164,Z1164⟩,⟨(R u57 Z2089 57),Z7307,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3140⟩,⟨⟨Z379,Z5004,Z379,Z379⟩,⟨(R u96 Z1444 96),(R Z6542 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,Z7546,Z2339,Z2339⟩,Z3488⟩,⟨⟨Z654,Z5184,Z654,Z654⟩,⟨(R u32 Z1628 32),Z6932,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R u112 Z2487 112) u128 128),Z3761⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5561,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1918,(R Z7179 u74 74),Z1918,Z1918⟩,(R u120 Z2774 120),Z4276⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4930,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z6210 u74 74),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2191,(R Z7361 u98 98),Z2191,Z2191⟩,(R u122 Z3202 122)⟩,⟨⟨(R u2 Z474 2),Z5034,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u89 Z1498 89),(R Z6738 u98 98),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2361 48),Z7611,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3531⟩,⟨⟨Z694,Z5227,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6975,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2604 113),Z3830⟩,⟨⟨Z1005,Z5791,Z1005,Z1005⟩,⟨Z1970,(R Z7198 u74 74),Z1970,Z1970⟩,Z2832,(R Z4588 u127 127)⟩⟩,⟨⟨⟨Z283,Z4947,Z283,Z283⟩,⟨(R Z1333 u58 58),(R Z6310 u98 98),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2243 48),(R Z7491 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3335⟩,⟨⟨Z560,Z5068,Z560,Z560⟩,⟨(R u32 Z1523 32),(R Z6796 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R Z7737 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3639⟩,⟨⟨Z764,(R Z5267 u127 127),Z764,Z764⟩,⟨Z1812,(R Z7046 u74 74),Z1812,Z1812⟩,Z2669,Z3878⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5978,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2009,(R Z7226 u74 74),Z2009,Z2009⟩,(R u122 Z2992 122),Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1089 u81 81),Z6002,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2019,(R Z7232 u74 74),Z2019,Z2019⟩,(R u123 Z3034 123)⟩,⟨⟨(R Z296 u66 66),Z4958,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z6330,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2260 48),Z7496,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3385⟩,⟨⟨Z565,Z5078,Z565,Z565⟩,⟨(R u32 Z1534 32),Z6802,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),(R Z7744 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3649⟩,⟨⟨Z773,Z5280,Z773,Z773⟩,⟨Z1821,Z7054,Z1821,Z1821⟩,Z2674,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z6074,Z1131,Z1131⟩,⟨(R u112 Z2061 112),(R Z7267 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 Z3088 123)⟩,⟨⟨Z350,Z4985,Z350,Z350⟩,⟨(R u123 Z1404 123),Z6426,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2314,(R Z7530 u98 98),Z2314,Z2314⟩,Z3443⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5143,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R Z6901 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2471 48),Z3704⟩,⟨⟨Z920,Z5377,Z920,Z920⟩,⟨Z1871,(R Z7130 u98 98),Z1871,Z1871⟩,(R (R (R Z2757 u50 50) u53 53) u56 56),Z4128⟩⟩,⟨⟨⟨Z160,Z4913,Z160,Z160⟩,⟨Z1187,(R Z6174 u74 74),Z1187,Z1187⟩,⟨(R Z2135 u121 121),Z7314,(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R (R Z3157 u121 121) u127 127)⟩,⟨⟨(R Z405 u88 88),Z5015,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 Z1452 96),Z6586,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2344,Z7556,Z2344,Z2344⟩,Z3503⟩,⟨⟨Z665,Z5195,Z665,Z665⟩,⟨(R u32 Z1636 32),Z6952,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2513 113),Z3794⟩,⟨⟨Z969,Z5693,Z969,Z969⟩,⟨Z1924,(R Z7184 u74 74),Z1924,Z1924⟩,Z2780,Z4344⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4936 u127 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1281 89),Z6238,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2210 u59 59),Z7410,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R Z3236 u59 59)⟩,⟨⟨Z518,(R Z5046 u127 127),Z518,Z518⟩,⟨(R u89 Z1504 89),(R Z6755 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2376 112),(R Z7645 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613⟩,⟨⟨(R Z720 u74 74),Z5242,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u2 Z1730 2),(R Z6996 u98 98),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u123 (R u113 Z2615 113) 123),Z3860⟩,⟨⟨Z1025,(R Z5831 u127 127),Z1025,Z1025⟩,⟨Z1978,(R Z7206 u74 74),Z1978,Z1978⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128),Z4737⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4805,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1094 u81 81),Z6030,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2023,(R (R Z7249 u74 74) u98 98),Z2023,Z2023⟩,(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩,⟨⟨Z309,Z4969,Z309,Z309⟩,⟨Z1368,Z6354,Z1368,Z1368⟩,⟨(R u112 Z2274 112),Z7504,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3395⟩,⟨⟨Z611,Z5097,Z611,Z611⟩,⟨(R u96 Z1548 96),(R Z6819 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7750 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5304,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1844,Z7082,Z1844,Z1844⟩,(R u113 Z2713 113),Z4012⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z6106,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u112 Z2071 112),(R Z7273 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3109⟩,⟨⟨Z354,Z4994,Z354,Z354⟩,⟨(R u32 Z1419 32),Z6462,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2319,Z7534,Z2319,Z2319⟩,Z3449⟩,⟨⟨Z646,Z5150,Z646,Z646⟩,⟨(R u32 Z1582 32),(R Z6909 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z3716⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5483,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7153,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u120 Z2763 120),Z4172⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4923,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1191,(R Z6186 u74 74),Z1191,Z1191⟩,⟨(R Z2159 u58 58),(R Z7333 u98 98),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3181 u58 58)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z5020 u127 127),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1466,Z6634,Z1466,Z1466⟩,⟨Z2348,Z7569,Z2348,Z2348⟩,Z3519⟩,⟨⟨Z669,Z5199,Z669,Z669⟩,⟨(R u96 Z1644 96),Z6958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u122 (R u113 Z2550 113) 122),Z3816⟩,⟨⟨(R Z985 u81 81),Z5727,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1943,(R Z7190 u74 74),Z1943,Z1943⟩,(R (R (R Z2810 u51 51) u53 53) u56 56),Z4436⟩⟩,⟨⟨⟨Z261,Z4940,Z261,Z261⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6262,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2228,(R Z7424 u98 98),Z2228,Z2228⟩,Z3318⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5059,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1510 89),(R Z6759 u74 74),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2386 112),Z7652,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7016,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R (R Z2649 u50 50) u51 51) u56 56),Z3866⟩,⟨⟨(R Z1037 u88 88),Z5903,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1990,(R Z7210 u74 74),Z1990,Z1990⟩,(R u122 Z2984 122),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4818,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1105,Z6042,Z1105,Z1105⟩,⟨Z2027,(R (R Z7253 u74 74) u98 98),Z2027,Z2027⟩,(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4973,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z6374,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u112 Z2281 112),Z7508,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3427⟩,⟨⟨Z616,Z5107,Z616,Z616⟩,⟨(R u96 Z1558 96),(R Z6841 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2456 48),(R Z7759 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5318,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,Z7087,Z1854,Z1854⟩,(R u113 Z2720 113),Z4060⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4897 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z6122,Z1151,Z1151⟩,⟨Z2083,(R Z7283 u74 74),Z2083,Z2083⟩,(R u57 Z3118 57)⟩,⟨⟨Z366,Z4999,Z366,Z366⟩,⟨(R u32 Z1430 32),Z6490,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2332,Z7540,Z2332,Z2332⟩,Z3455⟩,⟨⟨Z651,Z5167,Z651,Z651⟩,⟨(R u96 Z1603 96),(R Z6916 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2481 112),Z3758⟩,⟨⟨Z936,(R Z5541 u127 127),Z936,Z936⟩,⟨Z1906,(R Z7175 u74 74),Z1906,Z1906⟩,Z2770,Z4236⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4927,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z6198 u74 74),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u122 Z2168 122),(R Z7356 u98 98),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u122 Z3190 122)⟩,⟨⟨Z471,Z5030,Z471,Z471⟩,⟨(R Z1489 u25 25),Z6724,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2352 48),(R Z7593 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3525⟩,⟨⟨Z680,Z5217,Z680,Z680⟩,⟨(R u96 Z1653 96),Z6970,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u122 (R u113 Z2557 113) 122),Z3823⟩,⟨⟨Z992,(R Z5746 u127 127),Z992,Z992⟩,⟨Z1959,(R Z7195 u74 74),Z1959,Z1959⟩,(R u120 Z2820 120),Z4560⟩⟩,⟨⟨⟨Z267,Z4944,Z267,Z267⟩,⟨Z1307,Z6294,Z1307,Z1307⟩,⟨(R u123 Z2235 123),(R Z7448 u98 98),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3328⟩,⟨⟨Z550,Z5064,Z550,Z550⟩,⟨(R u32 Z1520 32),(R Z6783 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),Z7672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3632⟩,⟨⟨Z742,Z5263,Z742,Z742⟩,⟨Z1798,(R (R Z7043 u74 74) u98 98),Z1798,Z1798⟩,(R u120 Z2660 120),Z3875⟩,⟨⟨Z1042,Z5966,Z1042,Z1042⟩,⟨Z1998,(R (R Z7217 u74 74) u98 98),Z1998,Z1998⟩,(R u122 Z2989 122),Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4850,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1126,(R Z6062 u98 98),Z1126,Z1126⟩,⟨(R u48 Z2041 48),(R Z7261 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3078 u58 58)⟩,⟨⟨Z346,(R Z4978 u127 127),Z346,Z346⟩,⟨(R u123 (R u89 Z1399 89) 123),(R Z6410 u98 98),(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2295,(R Z7524 u98 98),Z2295,Z2295⟩,Z3433⟩,⟨⟨Z622,Z5127,Z622,Z622⟩,⟨Z1572,(R Z6847 u98 98),Z1572,Z1572⟩,⟨(R u48 Z2462 48),Z7798,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3688⟩,⟨⟨Z883,Z5353,Z883,Z883⟩,⟨(R Z1866 u98 98),(R Z7097 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2731,Z4092⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4907,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1165,Z6142,Z1165,Z1165⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7310 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3152 u121 121) u127 127)⟩,⟨⟨Z380,Z5006,Z380,Z380⟩,⟨(R u96 Z1445 96),(R Z6546 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,Z7547,Z2340,Z2340⟩,Z3489⟩,⟨⟨Z657,Z5185,Z657,Z657⟩,⟨(R u32 Z1629 32),Z6947,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5579,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R Z7180 u74 74),Z1919,Z1919⟩,(R u120 Z2775 120),Z4280⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4931,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1199 u88 88),(R Z6214 u74 74),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2193,Z7398,Z2193,Z2193⟩,(R Z3208 u128 128)⟩,⟨⟨Z475,(R Z5035 u127 127),Z475,Z475⟩,⟨(R u89 Z1499 89),(R Z6749 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2362 48),Z7614,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3533⟩,⟨⟨Z695,Z5229,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6992 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2605 113),Z3833⟩,⟨⟨Z1017,Z5809,Z1017,Z1017⟩,⟨(R Z1971 u98 98),(R Z7201 u74 74),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2839 u127 127),Z4596⟩⟩,⟨⟨⟨Z289,Z4949,Z289,Z289⟩,⟨(R u89 Z1335 89),Z6314,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2248 48),Z7492,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3337⟩,⟨⟨Z561,Z5070,Z561,Z561⟩,⟨(R u32 Z1530 32),Z6797,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),(R Z7740 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3642⟩,⟨⟨Z765,Z5268,Z765,Z765⟩,⟨Z1814,(R Z7047 u74 74),Z1814,Z1814⟩,Z2670,Z3879⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5982,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2013,(R (R Z7228 u74 74) u98 98),Z2013,Z2013⟩,(R u122 (R Z2993 u121 121) 122),Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4790,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1090 u81 81),Z6006,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2020,(R Z7234 u74 74),Z2020,Z2020⟩,(R u123 Z3035 123)⟩,⟨⟨(R Z299 u66 66),Z4966,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u122 Z1348 122),Z6334,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2261 48),Z7500,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3388⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨(R u32 Z1535 32),Z6805,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7747 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3651⟩,⟨⟨Z774,Z5287,Z774,Z774⟩,⟨Z1822,Z7056,Z1822,Z1822⟩,Z2678,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z6086,Z1138,Z1138⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7268 u74 74),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3105⟩,⟨⟨Z351,Z4986,Z351,Z351⟩,⟨(R u123 Z1406 123),Z6434,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2315,Z7531,Z2315,Z2315⟩,Z3445⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5145,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6903 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2472 112),Z3708⟩,⟨⟨Z922,Z5379,Z922,Z922⟩,⟨Z1873,(R Z7133 u98 98),Z1873,Z1873⟩,(R (R Z2758 u53 53) u56 56),Z4148⟩⟩,⟨⟨⟨Z161,Z4916,Z161,Z161⟩,⟨Z1188,(R Z6178 u74 74),Z1188,Z1188⟩,⟨Z2136,Z7319,Z2136,Z2136⟩,Z3158⟩,⟨⟨(R u65 Z443 65),Z5016,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),Z6606,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2345,Z7560,Z2345,Z2345⟩,Z3505⟩,⟨⟨Z666,Z5196,Z666,Z666⟩,⟨(R u32 Z1638 32),Z6953,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2516 113),Z3799⟩,⟨⟨Z970,Z5720,Z970,Z970⟩,⟨Z1930,(R Z7187 u74 74),Z1930,Z1930⟩,Z2785,Z4392⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4937,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1283 89),Z6246,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u123 Z2218 123),Z7415,(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z519,(R Z5050 u127 127),Z519,Z519⟩,⟨(R u89 Z1505 89),(R Z6756 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2377 112),(R Z7647 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614⟩,⟨⟨Z721,Z5247,Z721,Z721⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6997 u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u123 (R u113 Z2616 113) 123),Z3861⟩,⟨⟨Z1029,(R Z5868 u127 127),Z1029,Z1029⟩,⟨Z1980,(R Z7207 u74 74),Z1980,Z1980⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4812 u127 127),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1095,(R Z6034 u74 74),Z1095,Z1095⟩,⟨Z2024,(R (R Z7250 u74 74) u98 98),Z2024,Z2024⟩,(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩,⟨⟨Z310,Z4970,Z310,Z310⟩,⟨Z1377,(R Z6362 u98 98),Z1377,Z1377⟩,⟨(R u112 Z2275 112),Z7505,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397⟩,⟨⟨(R Z612 u74 74),Z5100,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1549 96),Z6822,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z7753 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5305,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z7083,Z1851,Z1851⟩,(R u113 Z2714 113),Z4016⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z6110,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z7274 u74 74),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R u57 Z3111 57)⟩,⟨⟨Z359,Z4995,Z359,Z359⟩,⟨(R u32 Z1420 32),Z6466,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,Z7535,Z2326,Z2326⟩,Z3451⟩,⟨⟨Z647,Z5152,Z647,Z647⟩,⟨(R u96 Z1599 96),(R Z6910 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z3733⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5502 u127 127),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7154,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u120 Z2764 120),Z4192⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4924,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1192,(R (R Z6193 u74 74) u98 98),Z1192,Z1192⟩,⟨(R Z2161 u58 58),(R Z7353 u98 98),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3182⟩,⟨⟨(R u65 Z450 65),Z5024,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1475,(R Z6714 u74 74),Z1475,Z1475⟩,⟨(R u48 Z2349 48),(R Z7589 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3521⟩,⟨⟨Z670,Z5200,Z670,Z670⟩,⟨(R u96 Z1646 96),(R Z6961 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2552 113),Z3817⟩,⟨⟨(R Z986 u81 81),Z5733,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1946,(R (R Z7192 u74 74) u98 98),Z1946,Z1946⟩,(R (R Z2813 u51 51) u53 53),Z4444⟩⟩,⟨⟨⟨Z262,Z4941,Z262,Z262⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z6274,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u123 Z2229 123),(R Z7444 u98 98),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3320⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5060,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1511 89),(R Z6763 u74 74),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2387 112),Z7653,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618⟩,⟨⟨Z737,Z5259,Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7039 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R (R Z2650 u50 50) u51 51) u56 56),Z3868⟩,⟨⟨(R Z1038 u88 88),Z5954,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1991,(R Z7211 u74 74),Z1991,Z1991⟩,(R u122 Z2985 122),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4821,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1116,Z6046,Z1116,Z1116⟩,⟨Z2028,(R (R Z7256 u74 74) u98 98),Z2028,Z2028⟩,Z3052⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4974,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u123 Z1395 123),Z6378,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2285 112),Z7511,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3428⟩,⟨⟨(R Z617 u74 74),Z5110,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),(R Z6842 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),(R Z7762 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5330,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1863,Z7088,Z1863,Z1863⟩,(R u113 Z2724 113),Z4068⟩⟩,⟨⟨⟨Z139,(R Z4903 u127 127),Z139,Z139⟩,⟨Z1160,(R Z6130 u98 98),Z1160,Z1160⟩,⟨Z2084,(R Z7286 u74 74),Z2084,Z2084⟩,Z3121⟩,⟨⟨Z377,Z5002,Z377,Z377⟩,⟨(R u32 Z1432 32),(R Z6534 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2335,Z7542,Z2335,Z2335⟩,Z3456⟩,⟨⟨Z652,Z5173,Z652,Z652⟩,⟨(R u96 Z1604 96),Z6918,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2483 112),Z3759⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5543,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1911,(R Z7176 u74 74),Z1911,Z1911⟩,(R u120 Z2772 120),Z4264⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4928,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1196 u88 88),(R Z6202 u74 74),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7357 u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R u122 Z3191 122)⟩,⟨⟨Z472,Z5031,Z472,Z472⟩,⟨Z1490,(R Z6731 u74 74),Z1490,Z1490⟩,⟨(R u48 Z2359 48),(R Z7596 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3528⟩,⟨⟨Z692,Z5224,Z692,Z692⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z6972 u98 98),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,(R u113 Z2602 113),Z3824⟩,⟨⟨Z993,(R Z5752 u127 127),Z993,Z993⟩,⟨Z1960,(R Z7196 u74 74),Z1960,Z1960⟩,(R u120 Z2823 120),Z4564⟩⟩,⟨⟨⟨Z281,Z4945,Z281,Z281⟩,⟨(R Z1328 u25 25),Z6298,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2237,(R Z7452 u98 98),Z2237,Z2237⟩,Z3331⟩,⟨⟨Z557,Z5065,Z557,Z557⟩,⟨(R u32 Z1521 32),Z6793,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,(R Z7733 u98 98),Z2401,Z2401⟩,Z3633⟩,⟨⟨Z748,Z5265,Z748,Z748⟩,⟨Z1800,(R Z7044 u74 74),Z1800,Z1800⟩,Z2664,Z3876⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5970,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2004,(R Z7219 u74 74),Z2004,Z2004⟩,(R u122 Z2990 122),(R Z4767 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4854,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1127,(R Z6063 u98 98),Z1127,Z1127⟩,⟨(R u48 Z2045 48),(R Z7264 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z347,Z4979,Z347,Z347⟩,⟨(R u89 Z1400 89),Z6414,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2305,(R Z7525 u98 98),Z2305,Z2305⟩,Z3434⟩,⟨⟨Z628,Z5133,Z628,Z628⟩,⟨(R u32 Z1573 32),Z6887,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2463 48),Z3699⟩,⟨⟨Z894,Z5368,Z894,Z894⟩,⟨(R Z1867 u98 98),(R Z7108 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2734,Z4096⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4910,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1167,Z6154,Z1167,Z1167⟩,⟨Z2110,Z7311,Z2110,Z2110⟩,(R (R Z3153 u121 121) u127 127)⟩,⟨⟨Z386,Z5007,Z386,Z386⟩,⟨(R u96 Z1446 96),(R Z6554 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,Z7548,Z2341,Z2341⟩,Z3498⟩,⟨⟨Z658,(R Z5186 u127 127),Z658,Z658⟩,⟨(R u32 Z1632 32),(R Z6949 u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5603,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1920,(R Z7181 u74 74),Z1920,Z1920⟩,(R u120 Z2776 120),Z4288⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4932,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1209 32),(R Z6218 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2198,(R Z7401 u98 98),Z2198,Z2198⟩,(R Z3233 u59 59)⟩,⟨⟨(R u2 Z476 2),Z5036,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1501,(R Z6750 u74 74),Z1501,Z1501⟩,⟨(R u48 Z2363 48),Z7617,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3564⟩,⟨⟨Z697,Z5230,Z697,Z697⟩,⟨Z1723,(R Z6993 u98 98),Z1723,Z1723⟩,(R u123 (R u113 Z2612 113) 123),Z3854⟩,⟨⟨Z1018,(R Z5810 u127 127),Z1018,Z1018⟩,⟨(R Z1972 u98 98),(R Z7202 u74 74),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u120 Z2867 120),Z4656⟩⟩,⟨⟨⟨Z293,Z4950,Z293,Z293⟩,⟨(R u122 (R u89 Z1337 89) 122),Z6318,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2253 48),Z7493,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3339⟩,⟨⟨Z562,Z5071,Z562,Z562⟩,⟨(R u32 Z1531 32),Z6798,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R Z7741 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3644⟩,⟨⟨Z768,Z5269,Z768,Z768⟩,⟨Z1815,(R Z7048 u74 74),Z1815,Z1815⟩,(R u120 Z2671 120),Z3880⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z5990 u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2014,(R Z7229 u74 74),Z2014,Z2014⟩,(R u122 (R Z2994 u121 121) 122),Z4775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25363 ok25363)
