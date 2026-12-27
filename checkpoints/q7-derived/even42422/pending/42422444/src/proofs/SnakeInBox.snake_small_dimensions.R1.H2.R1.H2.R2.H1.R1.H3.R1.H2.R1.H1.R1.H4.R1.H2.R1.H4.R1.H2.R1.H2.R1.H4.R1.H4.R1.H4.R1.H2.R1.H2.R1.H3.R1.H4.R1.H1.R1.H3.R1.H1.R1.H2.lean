import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s22829 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6715398548333900709904) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 9150548940839411433544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953392339) (lf 8560027925209495666714) (lf 120410953392339) (lf 120410953392339)) (lf 65428660084791)) (node (node (lf 43432789811215) (lf 9297996768450533867548) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 1157503178955145228) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 9076743930354720194596) (lf 138003676356819) (lf 138003676356819)) (lf 69827243729007)) (node (node (lf 1253401) (lf 9298059825442386935848) (lf 1253401) (lf 1253401)) (node (lf 15369609417) (lf 13288874054) (lf 15369609417) (lf 15369609417)) (lf 9445732885817342951584) (lf 3490079)) (node (node (lf 1351717) (lf 9150485876150976970798) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 90169080578056) (lf 1679437) (lf 1679437)) (lf 1648379043718479918) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 5829873772398985314328) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 9298276018015710412876) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 130852219371546) (lf 16443482325) (lf 16443482325)) (lf 66528440393833)) (node (node (lf 7600842271574514024582) (lf 9150341752166807830558) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094009373) (lf 725164211931660302) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 7453376409769309945894) (lf 6241869853) (lf 6241869853)) (lf 1056881)) (node (node (lf 6107160603) (lf 9298275998224501112872) (lf 6107160603) (lf 6107160603)) (node (lf 127008023060679) (lf 17248977012) (lf 127008023060679) (lf 127008023060679)) (lf 16577847527) (lf 3359031)) (node (node (lf 100617059377319) (lf 9298239972726016966702) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 8781695088973470040072) (lf 43435743043599) (lf 43435743043599)) (lf 1974385) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 8043618169236979400728) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 9372081013107238862932) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571270) (lf 9224416956638909235226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732068443)) (node (node (lf 114908697043081) (lf 9371783745845017919518) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 17248239642) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 134153975529546) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 981886983952621706) (lf 7600977387255553949740) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15638012103) (lf 1157560357721391178) (lf 15638012103) (lf 15638012103)) (lf 128108608430249) (lf 3490121)) (node (node (lf 101716168335525) (lf 7896134305132256542774) (lf 101716168335525) (lf 101716168335525)) (node (lf 131406606491847) (lf 84671925010446) (lf 131406606491847) (lf 131406606491847)) (lf 68727597867123) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 9371657643955939688476) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499303) (lf 141303753916449) (lf 1499303) (lf 1499303)) (node (lf 14564270233) (lf 111061680865316) (lf 14564270233) (lf 14564270233)) (lf 1144052860663447738)) (node (node (lf 14228553884) (lf 8855211866882985787432) (lf 14228553884) (lf 14228553884)) (node (lf 1564861) (lf 1157552658589745188) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 137455329034356) (lf 778329) (lf 778329)) (lf 3490065)) (node (node (lf 10551960982613844549658) (lf 9298276000423524368428) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1486237360290627659) (lf 1157562559697469558) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 137454927306954) (lf 3408225)) (node (node (lf 103365905588388) (lf 8855419042361449857082) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448525) (lf 9002902898769591320590) (lf 14027448525) (lf 14027448525)) (lf 139104664461493) (lf 6198817656675055681552)))) (node (node (node (node (lf 11208302727) (lf 7527091316375616405520) (lf 11208302727) (lf 11208302727)) (node (lf 3288702993) (lf 9298276015816687157320) (lf 3288702993) (lf 3288702993)) (node (lf 14631485651) (lf 9224110711864247484442) (lf 14631485651) (lf 14631485651)) (lf 13798705064518622036022)) (node (node (lf 1216014782356914191) (lf 9298077833243826683932) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67624059232283) (lf 1157515273583230988) (lf 67624059232283) (lf 67624059232283)) (node (lf 120410684874907) (lf 9224416962136467374116) (lf 120410684874907) (lf 120410684874907)) (lf 115457138711701987074490430)) (node (node (lf 1253513) (lf 7896134297435675148328) (lf 1253513) (lf 1253513)) (node (lf 14228750536) (lf 17248632906) (lf 14228750536) (lf 14228750536)) (lf 1925351) (lf 3309861)) (node (node (lf 160532187676709) (lf 8043708253324154880046) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432139) (lf 91268592222216) (lf 14027432139) (lf 14027432139)) (lf 140203907735727) (lf 3285391))) (node (node (node (lf 1188989886728962057) (lf 6641539518842936737816) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1491124) (lf 8855401038958056620110) (lf 1491124) (lf 1491124)) (node (lf 65426781003847) (lf 8560181047596826542106) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445145505848)) (node (node (lf 44531361898509) (lf 6715398556030482104350) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 9529729038) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 9076897053841562697766) (lf 6241755165) (lf 6241755165)) (lf 2105585)) (node (node (lf 87421711769739) (lf 7527055302971760164908) (lf 87421711769739) (lf 87421711769739)) (node (lf 1035941177416278150) (lf 16778215457) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577781927) (lf 3375425)) (node (node (lf 819750800968704134) (lf 9371765743541136310324) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858300615) (lf 6125012663782550487052) (lf 114912858300615) (lf 114912858300615)) (lf 132507191877809) (lf 3539321))) (node (node (node (lf 10403045515) (lf 9150566928849641881624) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 9372081014206750490710) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 9224470999834437779482) (lf 5973385241) (lf 5973385241)) (lf 69827243696187)) (node (node (lf 7674638256168252850316) (lf 9298077834343338311710) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 945840592800858138) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 130855977467986) (lf 8523604055) (lf 8523604055)) (lf 3195149)) (node (node (lf 10478164998020239958042) (lf 9371864818334892130348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 128107668906183) (lf 1157560358258262098) (lf 128107668906183) (lf 128107668906183)) (lf 136905372803241) (lf 3244363)) (node (node (lf 128105521160359) (lf 9372026953419035902006) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781587041621250719886) (lf 8560027918612425900046) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 68727597867061) (lf 6715299469142098378768))) (node (node (node (lf 112710479093899) (lf 9371720694350722990108) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 1157502079175065608) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195803) (lf 134151425392676) (lf 67626341195803) (lf 67626341195803)) (lf 8389615733)) (node (node (lf 12282175623) (lf 7895990182247599030312) (lf 12282175623) (lf 12282175623)) (node (lf 2105535) (lf 1157562554194542628) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 9076897073632771997770) (lf 1827025) (lf 1827025)) (lf 3473689)) (node (node (lf 14966579355) (lf 8043591159733843034158) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 7305550239107557474312) (lf 120410416455883) (lf 120410416455883)) (lf 8389238829) (lf 3514795)) (node (node (lf 846773498580074636) (lf 9150666026733141884986) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 9224317870850037137422) (lf 14027432137) (lf 14027432137)) (lf 1117027413064843444) (lf 7895918111459421437968)))) (node (node (node (node (lf 13355835527) (lf 9150485859658302554128) (lf 13355835527) (lf 13355835527)) (node (lf 11879702701) (lf 9298086866831360507980) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 8560036932408750424090) (lf 14564368595) (lf 14564368595)) (lf 136905775308983)) (node (node (lf 113809185431691) (lf 8855419025868775440412) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819325083) (lf 17248124940) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 108862791794726) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881521099734106334)) (node (node (lf 1269787) (lf 8855392010868080934952) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 17248698450) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3227943)) (node (node (lf 125355869667493) (lf 9371873826633658515502) (lf 125355869667493) (lf 125355869667493)) (node (lf 121509793849485) (lf 115457848393736) (lf 121509793849485) (lf 121509793849485)) (lf 140203773452495) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 7895918115857467949080) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864357) (lf 9371927887421373104206) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 9224263834251578359834) (lf 135804250415303) (lf 135804250415303)) (lf 9445854497302812360888)) (node (node (lf 82208726765350394861289480) (lf 7379517371482252951582) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 127556637229126) (lf 16980353243) (lf 16980353243)) (lf 3318163)) (node (node (lf 120409073885339) (lf 9297942734051098345516) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729796874311) (lf 1157555959406379078) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642313) (lf 3522881)) (node (node (lf 1035927981531652230) (lf 8855364995867386429492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858267791) (lf 111060070252556) (lf 114912858267791) (lf 114912858267791)) (lf 1153054011328954544) (lf 3277179))) (node (node (node (lf 1155085) (lf 6346391615862070296604) (lf 1155085) (lf 1155085)) (node (lf 1396180759832092710) (lf 9372081016405773746266) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14564384981) (lf 7453232293481722200100) (lf 14564384981) (lf 14564384981)) (lf 13946306040905085960250)) (node (node (lf 18388500506) (lf 8043735266125826129950) (lf 18388500506) (lf 18388500506)) (node (lf 12819226783) (lf 1157559254988521498) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 130857453863016) (lf 14967070935) (lf 14967070935)) (lf 3162383)) (node (node (lf 12684861595) (lf 9371873825534146887724) (lf 12684861595) (lf 12684861595)) (node (lf 15638143177) (lf 1157559260223012968) (lf 15638143177) (lf 15638143177)) (lf 9150666052579048063144) (lf 3227987)) (node (node (lf 8560118009301034123428) (lf 8855337977568157040698) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965263) (lf 9076545759876487626766) (lf 7583965263) (lf 7583965263)) (lf 13724936103172250681396) (lf 5829873768000938803216))) (node (node (node (lf 112711552966797) (lf 7600842270470639566876) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 17248092168) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 7748524313849688014884) (lf 67626072629275) (lf 67626072629275)) (lf 8389566525)) (node (node (lf 14429708423) (lf 9371765736944066543656) (lf 14429708423) (lf 14429708423)) (node (lf 1515697) (lf 945847192018108454) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 9003056058540317540434) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 270367) (lf 7896026214343152943150) (lf 270367) (lf 270367)) (node (lf 120410282221707) (lf 7305604282303086018568) (lf 120410282221707) (lf 120410282221707)) (lf 200119438377004) (lf 3228003)) (node (node (lf 61026049777679) (lf 9372080998813587701818) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 9076897040647423164430) (lf 14027399313) (lf 14027399313)) (lf 69827109511283) (lf 6715371526736136437776)))) (node (node (node (node (lf 1122313) (lf 7896134284241535614992) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 9298140910026889052236) (lf 11879686313) (lf 11879686313)) (node (lf 1745107) (lf 108861986488346) (lf 1745107) (lf 1745107)) (lf 1144050661371592886)) (node (node (lf 113811198697607) (lf 9298239962830412316700) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094124061) (lf 1157552656979132428) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 130853024677926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105473)) (node (node (lf 3959660571) (lf 9150566937645734903848) (lf 3959660571) (lf 3959660571)) (node (lf 179226167328839) (lf 15972810785) (lf 179226167328839) (lf 179226167328839)) (lf 16040927463) (lf 3457321)) (node (node (lf 30239724216359) (lf 9371909855430677545006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 135249057988616) (lf 1695823) (lf 1695823)) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 756688309946753158) (lf 8855193843688383250456) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1515701) (lf 9298276019115222040654) (lf 1515701) (lf 1515701)) (node (lf 14430134471) (lf 9224317877447106904090) (lf 14430134471) (lf 14430134471)) (lf 2056315)) (node (node (lf 79724190736521) (lf 8043618172535514284062) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 1157559254183215118) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 137452242026566) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 120409073868939) (lf 8043618180232095678508) (lf 120409073868939) (lf 120409073868939)) (node (lf 99135754527527676485877768) (lf 1157540566511796298) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1621361844068098120) (lf 3227975)) (node (node (lf 57727112241161) (lf 9372080995515052818484) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 134149814779916) (lf 113813078204559) (lf 113813078204559)) (lf 8255365235) (lf 3441021))) (node (node (node (lf 42334217805837) (lf 7600770212876601507868) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639143) (lf 9372081032898448162936) (lf 12416639143) (lf 12416639143)) (node (lf 14564368585) (lf 9002758795676143108132) (lf 14564368585) (lf 14564368585)) (lf 140204578791611)) (node (node (lf 14295670941) (lf 9371927861033094037534) (lf 14295670941) (lf 14295670941)) (node (lf 516145) (lf 11006148641) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 134156391448686) (lf 14967038159) (lf 14967038159)) (lf 3375377)) (node (node (lf 1302559) (lf 9371927868729675431980) (lf 1302559) (lf 1302559)) (node (lf 128107668906121) (lf 1157560360137310318) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052578913616040) (lf 3424597)) (node (node (lf 8560118009301034107016) (lf 8043708259921224646714) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448785) (lf 127552879132686) (lf 5436448785) (lf 5436448785)) (lf 139104933028021) (lf 6862891436130552741904))) (node (node (node (lf 918828892453707914) (lf 7600896313666168111132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639145) (lf 1157555955245629448) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 8560199067492894195748) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345000124)) (node (node (lf 117658348617862) (lf 9150422822457658785832) (lf 117658348617862) (lf 117658348617862)) (node (lf 2105521) (lf 1107976778603741222) (lf 2105521) (lf 2105521)) (lf 2105561) (lf 3490077)) (node (node (lf 1319071) (lf 8855274920576303972398) (lf 1319071) (lf 1319071)) (node (lf 981897982156300426) (lf 9002704737087451774984) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856700463) (lf 3178857)) (node (node (lf 1071961176731410598) (lf 9371864833728054919240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107619411) (lf 90170288537626) (lf 6107619411) (lf 6107619411)) (lf 69827109511223) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 1130630) (lf 7527055287578597376016) (lf 1130630) (lf 1130630)) (node (lf 3288719405) (lf 9150666034429723279432) (lf 3288719405) (lf 3288719405)) (node (lf 119861130461395) (lf 8781388854094412939290) (lf 119861130461395) (lf 119861130461395)) (lf 69826975031351)) (node (node (lf 43433863553039) (lf 9371783744745506291740) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 725164211797442572) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 9224317882944665042980) (lf 138003676356811) (lf 138003676356811)) (lf 115457138711704186634747998)) (node (node (lf 1261056277933719577) (lf 9371846801737359360040) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 15369674953) (lf 17248600134) (lf 15369674953) (lf 15369674953)) (lf 2900082) (lf 3178789)) (node (node (lf 29140078370853) (lf 7600977388355065577518) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448843) (lf 7453223270889304653832) (lf 5436448843) (lf 5436448843)) (lf 1648386740299874350) (lf 3244397))) (node (node (node (lf 1188972293469110281) (lf 6862891440528599253016) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12550856885) (lf 9372062994310682837068) (lf 12550856885) (lf 12550856885)) (node (lf 1810645) (lf 134150754304026) (lf 1810645) (lf 1810645)) (lf 66528306077785)) (node (node (lf 1187857) (lf 6715389548831227346974) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1157515273717448718) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 8781541983078813581350) (lf 8389369941) (lf 8389369941)) (lf 2105599)) (node (node (lf 50031738740763) (lf 9372062974519473537064) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007083520135) (lf 16509747233) (lf 127007083520135) (lf 127007083520135)) (lf 16040911047) (lf 3424567)) (node (node (lf 96218610196615) (lf 9372026949020989390894) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556239) (lf 9003083039456151584776) (lf 61028197556239) (lf 61028197556239)) (lf 7584211049) (lf 3449251))) (node (node (node (lf 9597722763) (lf 9371864807339775852568) (lf 9597722763) (lf 9597722763)) (node (lf 1482917) (lf 9150666042126304673878) (lf 1482917) (lf 1482917)) (node (lf 5973401685) (lf 9003083049351756234778) (lf 5973401685) (lf 5973401685)) (lf 68727732068411)) (node (node (lf 114910844559497) (lf 9150485867354883948574) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819325111) (lf 891801247240732698) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 135253487173706) (lf 6376087639) (lf 6376087639)) (lf 3211529)) (node (node (lf 1286173) (lf 8043699245025388494892) (lf 1286173) (lf 1286173)) (node (lf 13490512009) (lf 1157562556744679498) (lf 13490512009) (lf 13490512009)) (lf 136904835899593) (lf 3539273)) (node (node (lf 92919941079177) (lf 9371873831031705026614) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 7305604285601620901902) (lf 131405532684431) (lf 131405532684431)) (lf 66528306159669) (lf 3539327))) (node (node (node (lf 95117487743115) (lf 6420223628153316507676) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388711) (lf 141304022384673) (lf 16577388711) (lf 16577388711)) (node (lf 16711884953) (lf 115459727441956) (lf 16711884953) (lf 16711884953)) (lf 1144052860663316666)) (node (node (lf 10671562887) (lf 6715398561528040243240) (lf 10671562887) (lf 10671562887)) (node (lf 1564857) (lf 1157555957124677668) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 137455463252086) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3358995)) (node (node (lf 86441664369572614550798350) (lf 9372062976718496792620) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 181424653697099) (lf 76974940848136) (lf 181424653697099) (lf 181424653697099)) (lf 8389533773) (lf 3440993)) (node (node (lf 96768634421388) (lf 9150566947541339553850) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448521) (lf 9076689875064563744782) (lf 14027448521) (lf 14027448521)) (lf 1135043461982748884) (lf 6346391609265000529936)))) (node (node (node (node (lf 13355786375) (lf 9150404794865009737744) (lf 13355786375) (lf 13355786375)) (node (lf 3288670225) (lf 9372062992111659581512) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 91269800181786) (lf 1744981) (lf 1744981)) (lf 140204444672215)) (node (node (lf 1216014783430656015) (lf 9371864809538799108124) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624193450011) (lf 747686058225090572) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 9076897052742051069988) (lf 138003407855771) (lf 138003407855771)) (lf 140204578889967)) (node (node (lf 1515673) (lf 8855364989270316662824) (lf 1515673) (lf 1515673)) (node (lf 15302492360) (lf 14093533217) (lf 15302492360) (lf 15302492360)) (lf 15705358564) (lf 3326245)) (node (node (lf 1315079681447624741) (lf 8855364992568851546158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912724082829) (lf 8781397851398063046664) (lf 114912724082829) (lf 114912724082829)) (lf 132507191861423) (lf 3309935))) (node (node (node (lf 9740205152083657228297) (lf 6715326495137909162008) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1523892) (lf 9150548944137946316878) (lf 1523892) (lf 1523892)) (node (lf 119311441748167) (lf 8781541976481743814682) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955257345633878072)) (node (node (lf 26939175854089) (lf 7600842271570151194654) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 10805690382) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 9224480013630762303526) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 102815008792731) (lf 7600842279266732589100) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035945575462789254) (lf 17249026170) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15503777959) (lf 3408193)) (node (node (lf 1035927981531660455) (lf 8043618184630142189620) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405666967755) (lf 84671790792716) (lf 131405666967755) (lf 131405666967755)) (lf 1153054011731804368) (lf 3187075))) (node (node (node (lf 13624270987) (lf 9372026936926361485336) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 9298239996915272777818) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 9224480007033692536858) (lf 8120901705) (lf 8120901705)) (lf 69827243499579)) (node (node (lf 7674638256168252850312) (lf 9371864810638310735902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 1157540563290570778) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 134154512400466) (lf 6376054815) (lf 6376054815)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 8855364991469339918380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147913) (lf 1157562557281550418) (lf 128106595147913) (lf 128106595147913)) (lf 132506789159081) (lf 3293515)) (node (node (lf 97318121808009) (lf 9372062982216054931510) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297806) (lf 9076536752677232869390) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528305913909) (lf 7600743184681767469072))) (node (node (node (lf 112711552835723) (lf 6715398554930970476572) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 1157503178686709768) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 135250937036836) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084797)) (node (node (lf 14429659271) (lf 8855220874082240544808) (lf 14429659271) (lf 14429659271)) (node (lf 1548465) (lf 11140382753) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9224471026222716846154) (lf 2105567) (lf 2105567)) (lf 3490073)) (node (node (lf 14966579343) (lf 7379517380278345973806) (lf 14966579343) (lf 14966579343)) (node (lf 129206509478091) (lf 6051225685288554807304) (lf 129206509478091) (lf 129206509478091)) (lf 200119438671948) (lf 3539297)) (node (node (lf 1433647) (lf 9298239979323086733370) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 9003056021156922195982) (lf 16174948557) (lf 16174948557)) (lf 1135041811574325428) (lf 8043492064049366286352)))) (node (node (node (node (lf 1368199) (lf 7600977371862391160848) (lf 1368199) (lf 1368199)) (node (lf 11879702697) (lf 8855392030659290234956) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 8781397861293667696666) (lf 14564368595) (lf 14564368595)) (lf 140204310192311)) (node (node (lf 113809185431687) (lf 9150566931048665137180) (lf 113809185431687) (lf 113809185431687)) (node (lf 16845889723) (lf 1157533965281181708) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 111061815083046) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099733975230)) (node (node (lf 2080612379) (lf 8043744278822639026216) (lf 2080612379) (lf 2080612379)) (node (lf 1468220762757857351) (lf 15570108449) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2007269) (lf 3309863)) (node (node (lf 125356406538405) (lf 8855401021365870575662) (lf 125356406538405) (lf 125356406538405)) (node (lf 14027432077) (lf 127552476479496) (lf 14027432077) (lf 14027432077)) (lf 140203773255855) (lf 3178869))) (node (node (node (lf 110512261111943) (lf 8043492068447412797464) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325524299813) (lf 9150666037728258162766) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384967) (lf 8560235090792355086362) (lf 14564384967) (lf 14564384967)) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072140) (lf 9150404802561591132190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 130855172161606) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 102815008776331) (lf 9371729710346070769708) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729259986953) (lf 1157559257941311558) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3547567)) (node (node (lf 1384489) (lf 9298086853637220974644) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 115458116829196) (lf 131405666967695) (lf 131405666967695)) (lf 7986913395) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 6641539521041959993372) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639143) (lf 9298276037806919712880) (lf 12416639143) (lf 12416639143)) (node (lf 14564384969) (lf 7748380198661611896868) (lf 14564384969) (lf 14564384969)) (lf 140204713140459)) (node (node (lf 12147990681) (lf 8855419026968287068190) (lf 12147990681) (lf 12147990681)) (node (lf 17114325167) (lf 1107970178647597082) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 134155988795496) (lf 14967070927) (lf 14967070927)) (lf 3211535)) (node (node (lf 14832345243) (lf 8855419034664868462636) (lf 14832345243) (lf 14832345243)) (node (lf 14564270217) (lf 1157560359734657128) (lf 14564270217) (lf 14564270217)) (lf 8855486620552901755048) (lf 3277139)) (node (node (lf 8560081976655523119240) (lf 9150485882748046737466) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465169) (lf 108861181181966) (lf 5436465169) (lf 5436465169)) (lf 13724918087124272185396) (lf 6198808649475800924176))) (node (node (node (lf 774704907479523466) (lf 7895990175650529263644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639529) (lf 1157533965012746248) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 9002902910864219226148) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 14429905055) (lf 7379535391378320605224) (lf 14429905055) (lf 14429905055)) (node (lf 1515681) (lf 1157552658723962918) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9224416987425234813010) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 270365) (lf 9150404811357684154414) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 7748326140072920563720) (lf 129207314800843) (lf 129207314800843)) (lf 1957999) (lf 3260771)) (node (node (lf 97318524477583) (lf 8855355999663247949896) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 9224470993237368012814) (lf 16174948497) (lf 16174948497)) (lf 66528440377431) (lf 8043537100045640073232)))) (node (node (node (node (lf 22541666230281) (lf 8855364976076177129488) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 9150666036628746534988) (lf 11879686289) (lf 11879686289)) (node (lf 16443416787) (lf 111061009776666) (lf 16443416787) (lf 16443416787)) (lf 1117028512710705334)) (node (node (lf 113811198828687) (lf 9372026939125384740892) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 1071945231396356108) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 134151559610406) (lf 6241869909) (lf 6241869909)) (lf 1056895)) (node (node (lf 6107144219) (lf 9150666016837537234984) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 15973228654) (lf 118211393167559) (lf 118211393167559)) (lf 16577798375) (lf 3522857)) (node (node (lf 161631296618535) (lf 9150566940944269787182) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535523139655) (lf 137448081276936) (lf 44535523139655) (lf 44535523139655)) (lf 9372026984762365821102) (lf 3277175))) (node (node (node (lf 900803498022609030) (lf 6715398552731947221016) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443187381) (lf 9372062995410194464846) (lf 16443187381) (lf 16443187381)) (node (lf 16577650899) (lf 8781695098869074690074) (lf 16577650899) (lf 16577650899)) (lf 69827377979507)) (node (node (lf 97316511015049) (lf 8855274911780210950174) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309023) (lf 1157560353694859278) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 115462277578826) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 837756402579759242) (lf 7527172396562072010796) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12101532535098593320968) (lf 1157552661139882058) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1621361844068098088) (lf 3293511)) (node (node (lf 57727112224777) (lf 8043618185729653817398) (lf 57727112224777) (lf 57727112224777)) (node (lf 131406606491851) (lf 135249326424076) (lf 131406606491851) (lf 131406606491851)) (lf 7986896979) (lf 3506557))) (node (node (node (lf 1206988891270283277) (lf 8043492070646436053020) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16577405111) (lf 2105377) (lf 16577405111) (lf 16577405111)) (node (lf 16711885013) (lf 9076545771971115532324) (lf 16711885013) (lf 16711885013)) (lf 140204578660539)) (node (node (lf 12080873624) (lf 9298239963929923944478) (lf 12080873624) (lf 12080873624)) (node (lf 1056831) (lf 11007172644) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 135255903092846) (lf 17114587351) (lf 17114587351)) (lf 3408145)) (node (node (lf 34636696870927) (lf 9150666019036560490540) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443769480) (lf 1157562559160598638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987) (lf 3473749)) (node (node (lf 1417261) (lf 8855364999165921312826) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 130851414065166) (lf 7583965257) (lf 7583965257)) (lf 136905641205941) (lf 7600761199080276983824))) (node (node (node (lf 918828892453732493) (lf 8043618171436002656284) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 1157559253780561928) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 9002920925262728740900) (lf 121510733373595) (lf 121510733373595)) (lf 1153060609606779068)) (node (node (lf 117659959279768) (lf 7527172394363048755240) (lf 117659959279768) (lf 117659959279768)) (node (lf 2105505) (lf 1157560355305472038) (lf 2105505) (lf 2105505)) (lf 1777825) (lf 3359007)) (node (node (lf 1319069) (lf 9371783754641110941742) (lf 1319069) (lf 1319069)) (node (lf 1053955576194228362) (lf 9076491713382424199176) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 69826438094895) (lf 3211625)) (node (node (lf 1071953480082833550) (lf 8855365006862502707272) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7718232147) (lf 7305649328194964455450) (lf 7718232147) (lf 7718232147)) (lf 66528440148023) (lf 6715389541134645952528))))) (node (node (node (node (node (lf 9597689991) (lf 7895990169053459496976) (lf 9597689991) (lf 9597689991)) (node (lf 3288719401) (lf 9298239987019668127816) (lf 3288719401) (lf 3288719401)) (node (lf 14363033811) (lf 9002749782979330211866) (lf 14363033811) (lf 14363033811)) (lf 13798732086666477846614)) (node (node (lf 43433863667727) (lf 9150485866255372320796) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 1157509776025010188) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 9003056033251550101540) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711704186634616894)) (node (node (lf 10330573028833030774792) (lf 8855355982071061905448) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 15369674957) (lf 13556596769) (lf 15369674957) (lf 15369674957)) (lf 1892581) (lf 3195173)) (node (node (lf 160531650773029) (lf 8855355985369596788782) (lf 160531650773029) (lf 160531650773029)) (node (lf 6241755211) (lf 9002749773083725561864) (lf 6241755211) (lf 6241755211)) (lf 140203907735783) (lf 3211631))) (node (node (node (lf 1188989885655154697) (lf 7895909108658213191704) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12483739828) (lf 9372081008709192351820) (lf 12483739828) (lf 12483739828)) (node (lf 2007253) (lf 135250265948186) (lf 2007253) (lf 2007253)) (lf 66528306077753)) (node (node (lf 9346855575561) (lf 7527046288075924013086) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 747686058359308302) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 8781559997477323096102) (lf 6241820701) (lf 6241820701)) (lf 2105597)) (node (node (lf 6107389979) (lf 9372080988917983051816) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865450695) (lf 16510099574) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040911015) (lf 3506487)) (node (node (lf 127005875314855) (lf 9372062977818008420398) (lf 127005875314855) (lf 127005875314855)) (node (lf 61029271330887) (lf 9076870015751124008968) (lf 61029271330887) (lf 61029271330887)) (lf 7584161873) (lf 3473785))) (node (node (node (lf 10403029131) (lf 7896161310237346398232) (lf 10403029131) (lf 10403029131)) (node (lf 16443154597) (lf 9298239994716249522262) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 9076870025646728658970) (lf 8120901719) (lf 8120901719)) (lf 68727731871803)) (node (node (lf 6493974569610265067656) (lf 7600977379558972555294) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325103) (lf 1157536165243994138) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 137452510462026) (lf 8523604059) (lf 8523604059)) (lf 3293449)) (node (node (lf 33537051025421) (lf 8855355984270085161004) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107132035271) (lf 1157552661676752978) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3162443)) (node (node (lf 128104447402149) (lf 9371900852629469298742) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 9224065669270903930894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727329415221) (lf 5756068777307456864272))) (node (node (node (lf 112709673787531) (lf 9150341751067296202780) (lf 112709673787531) (lf 112709673787531)) (node (lf 2023607) (lf 137449759055994) (lf 2023607) (lf 2023607)) (node (lf 1794139) (lf 127554355527716) (lf 1794139) (lf 1794139)) (lf 1135045110511911098)) (node (node (lf 12282224793) (lf 7379481348182792060968) (lf 12282224793) (lf 12282224793)) (node (lf 1564849) (lf 1157559255659610148) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 8560235114981610897478) (lf 1827037) (lf 1827037)) (lf 3408153)) (node (node (lf 10551960982613844549646) (lf 9372080991117006307372) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 181425459003467) (lf 6051171642093026263048) (lf 181425459003467) (lf 181425459003467)) (lf 8389533741) (lf 3473761)) (node (node (lf 103365905588364) (lf 9298140900131284402234) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948559) (lf 9076707889463073259534) (lf 16174948559) (lf 16174948559)) (lf 1135043461982748852) (lf 6862900443329807499280)))) (node (node (node (node (lf 1171591) (lf 9371765723749927010320) (lf 1171591) (lf 1171591)) (node (lf 7583703081) (lf 9372081006510169096264) (lf 7583703081) (lf 7583703081)) (node (lf 1531274456747122770) (lf 7305658335394219212826) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 140204444672183)) (node (node (lf 1216014783430770703) (lf 8043708243428550230044) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107355) (lf 9395511308) (lf 12685107355) (lf 12685107355)) (node (lf 138003407790235) (lf 9224471005331995918372) (lf 138003407790235) (lf 138003407790235)) (lf 140204578889951)) (node (node (lf 1777817) (lf 9150512894450206359592) (lf 1777817) (lf 1777817)) (node (lf 15302557896) (lf 14094180434) (lf 15302557896) (lf 15302557896)) (lf 16443580645) (lf 3162407)) (node (node (lf 99517413531813) (lf 9150512897748741242926) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738507) (lf 108860778528776) (lf 14832738507) (lf 14832738507)) (lf 140203773485263) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 6862900447727854010392) (lf 84122371432583) (lf 84122371432583)) (node (lf 1523894) (lf 9371909873022863589454) (lf 1523894) (lf 1523894)) (node (lf 135804250415315) (lf 9002902905366661087258) (lf 135804250415315) (lf 135804250415315)) (lf 136905775554793)) (node (node (lf 44531361898505) (lf 8043564129339985739806) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 17248141326) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 111063962566726) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 102814874558603) (lf 7895990184446622285868) (lf 102814874558603) (lf 102814874558603)) (node (lf 1035945575865442438) (lf 1157536168196784198) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 1035923583082487942) (lf 7527172400960118521908) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 91268860657676) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731804336) (lf 3219847))) (node (node (node (lf 13624369291) (lf 9372080980121890029592) (lf 13624369291) (lf 13624369291)) (node (lf 1396149973103861798) (lf 9372026973210245202010) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 5973286937) (lf 91270471270436) (lf 5973286937) (lf 5973286937)) (lf 13946306041455445950522)) (node (node (lf 7674638256168252833928) (lf 8043708244528061857822) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 1157552657918656538) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 135254024044626) (lf 6375989279) (lf 6375989279)) (lf 3293453)) (node (node (lf 10478164998020239958028) (lf 9150512896649229615148) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15638077641) (lf 1071984265468428392) (lf 15638077641) (lf 15638077641)) (lf 136904835670185) (lf 3342667)) (node (node (lf 128104984289417) (lf 9372080996614564446262) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125265038) (lf 9224110705267177717774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329169461) (lf 7895891089861657165840))) (node (node (node (lf 95118293082253) (lf 6862972507520915324956) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639449) (lf 9127075848) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 137449960325156) (lf 50033349713947) (lf 50033349713947)) (lf 8389615709)) (node (node (lf 14429905049) (lf 9150368779262130241576) (lf 14429905049) (lf 14429905049)) (node (lf 1548449) (lf 11141390374) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9224480033421971603530) (lf 1826977) (lf 1826977)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 7527091332868290822190) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813212455051) (lf 6125012661583527231496) (lf 113813212455051) (lf 113813212455051)) (lf 200119438671916) (lf 3162467)) (node (node (lf 61026184060943) (lf 9372026955618059157562) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432081) (lf 9076842997451894620174) (lf 14027432081) (lf 14027432081)) (lf 9298276040562678857908) (lf 6346436645261274316816)))) (node (node (node (node (lf 1630343) (lf 7896125277042280857616) (lf 1630343) (lf 1630343)) (node (lf 11879702673) (lf 9371900864724097204300) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 9002758790178584969242) (lf 14832804051) (lf 14832804051)) (lf 1144050661371723990)) (node (node (lf 96217938911371) (lf 9298140883638609985564) (lf 96217938911371) (lf 96217938911371)) (node (lf 16845856923) (lf 945844441829752844) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 115459861659686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099197104318)) (node (node (lf 32437673631771) (lf 8855401018067335692328) (lf 32437673631771) (lf 32437673631771)) (node (lf 179225630408775) (lf 15570575464) (lf 179225630408775) (lf 179225630408775)) (lf 16443547813) (lf 3326247)) (node (node (lf 125356406571173) (lf 9150548926545760272430) (lf 125356406571173) (lf 125356406571173)) (node (lf 14832738445) (lf 130851011411976) (lf 14832738445) (lf 14832738445)) (lf 9372026984762366017742) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 9150296712871999160344) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136868) (lf 9298239990318203011150) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967038163) (lf 9002956948562189631514) (lf 14967038163) (lf 14967038163)) (lf 9445854497302006923448)) (node (node (lf 82209907429036952849072136) (lf 9371765731446508404766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 1157552657113350158) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 134153707094086) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 120407194820747) (lf 9371765739143089799212) (lf 120407194820747) (lf 120407194820747)) (node (lf 57729796874249) (lf 1157560357452955718) (lf 57729796874249) (lf 57729796874249)) (lf 62129453998121) (lf 3162439)) (node (node (lf 22542605918217) (lf 9150666023434607001652) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 127552744914956) (lf 122609439695047) (lf 122609439695047)) (lf 8255348851) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 6715326497336932417564) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515703) (lf 9372063014101892137072) (lf 1515703) (lf 1515703)) (node (lf 16711885015) (lf 8560036937906308562980) (lf 16711885015) (lf 16711885015)) (lf 139105067163867)) (node (node (lf 14295474329) (lf 9150566932148176764958) (lf 14295474329) (lf 14295474329)) (node (lf 516157) (lf 1107974029354909722) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 135255500439656) (lf 17114587355) (lf 17114587355)) (lf 3244303)) (node (node (lf 12684861581) (lf 9150566939844758159404) (lf 12684861581) (lf 12684861581)) (node (lf 15638012041) (lf 1157562558757945448) (lf 15638012041) (lf 15638012041)) (lf 9150634525732254580904) (lf 3293523)) (node (node (lf 8560118005452542083208) (lf 8855355991966666555450) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436448841) (lf 111060204470286) (lf 5436448841) (lf 5436448841)) (lf 13724936101522781667380) (lf 6420169578360718196752))) (node (node (node (lf 918820095555379338) (lf 8043600157037493141532) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639513) (lf 1157536164036034568) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 9076689887159191650340) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975708)) (node (node (lf 14429905031) (lf 8043618178033072422952) (lf 14429905031) (lf 14429905031)) (node (lf 2105529) (lf 1157555957258895398) (lf 2105529) (lf 2105529)) (lf 1810593) (lf 3440925)) (node (node (lf 270361) (lf 7600896323561772761134) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 8559982879317617229832) (lf 120410416439435) (lf 120410416439435)) (lf 69826572574799) (lf 3309923)) (node (node (lf 131403384938639) (lf 9150503904843137646664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9224480000436622770190) (lf 1728595) (lf 1728595)) (lf 66528440377399) (lf 8855193839290336739344)))) (node (node (node (node (lf 40133852274697) (lf 9372026932528314974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 9298239989218691383372) (lf 11879653521) (lf 11879653521)) (node (lf 16443449557) (lf 115459056353306) (lf 16443449557) (lf 16443449557)) (lf 1144050110474928310)) (node (node (lf 6420178585566483398790) (lf 9372080982320913285148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094074909) (lf 1157559254048997388) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 135251071254566) (lf 6241869901) (lf 6241869901)) (lf 1056893)) (node (node (lf 50031738724379) (lf 9298239969427482083368) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486189767) (lf 17248927854) (lf 127007486189767) (lf 127007486189767)) (lf 15638257863) (lf 3391797)) (node (node (lf 161631833489447) (lf 9298140893534214635566) (lf 161631833489447) (lf 161631833489447)) (node (lf 52232104534087) (lf 8560181037701221892104) (lf 52232104534087) (lf 52232104534087)) (lf 9372026984762097385646) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 7600842268271616311320) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12685058213) (lf 9372081009808703979598) (lf 12685058213) (lf 12685058213)) (node (lf 14967038151) (lf 9003056027753991962650) (lf 14967038151) (lf 14967038151)) (lf 69827377979483)) (node (node (lf 114908697059465) (lf 9150422816960100646942) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 10335035418) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 127556905664586) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 8855337969871575646252) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14027399367) (lf 1157555959674814538) (lf 14027399367) (lf 14027399367)) (lf 1621357445551554600) (lf 3342663)) (node (node (lf 89464347826477860678565896) (lf 9371846809433940754486) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 122609439694991) (lf 137448349712396) (lf 122609439694991) (lf 122609439694991)) (lf 8255332435) (lf 3359103))) (node (node (node (lf 1207006483456327693) (lf 9150296715071022415900) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12819292327) (lf 141302814277665) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 9224119724561060380708) (lf 14564368537) (lf 14564368537)) (lf 138004481663163)) (node (node (lf 14228357272) (lf 9372026940224896368670) (lf 14228357272) (lf 14228357272)) (node (lf 466993) (lf 17248321572) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 137454926381166) (lf 14967038111) (lf 14967038111)) (lf 3440913)) (node (node (lf 52228882915343) (lf 9298239971626505338924) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663051) (lf 1157560360539963508) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3318163)) (node (node (lf 3020201997) (lf 9371873833230728282170) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 135249460641806) (lf 5436416017) (lf 5436416017)) (lf 136905641074869) (lf 7895909104260166680592))) (node (node (node (lf 1171471) (lf 8855274910680699322396) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 1157560353292206088) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 9076707901557701165092) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609204125884)) (node (node (lf 117659959230598) (lf 7600959370658021179432) (lf 117659959230598) (lf 117659959230598)) (node (lf 9445588753034933305504) (lf 1157562554328760358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105553) (lf 3408159)) (node (node (lf 1319065) (lf 7600959373956556062766) (lf 1319065) (lf 1319065)) (node (lf 1053962173263995018) (lf 9224065665972369047560) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1648386740367253582) (lf 3309929)) (node (node (lf 1071961176731410574) (lf 9150512912042392404040) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7718264915) (lf 7453223280784909303834) (lf 7718264915) (lf 7718264915)) (lf 69826975260759) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 1122439) (lf 7379517363785671557136) (lf 1122439) (lf 1122439)) (node (lf 3288719377) (lf 9372026963314640552008) (lf 3288719377) (lf 3288719377)) (node (lf 14631469267) (lf 9076536759274302636058) (lf 14631469267) (lf 14631469267)) (lf 13798732086666477846582)) (node (node (lf 1215997190170869775) (lf 8855355975473992138780) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1531963) (lf 738678858970333196) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 9076843009546522525732) (lf 138003407855819) (lf 138003407855819)) (lf 115457138711704186097745982)) (node (node (lf 10330573028833030774792) (lf 9371864816135868874792) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358554317000) (lf 13557309514) (lf 125358554317000) (lf 125358554317000)) (lf 1925349) (lf 3227941)) (node (node (lf 160532187643941) (lf 7896134300734210031662) (lf 160532187643941) (lf 160532187643941)) (node (lf 5167996941) (lf 9224110701968642834440) (lf 5167996941) (lf 5167996941)) (lf 140203907735759) (lf 3244399))) (node (node (node (lf 1188989886728896521) (lf 8043483061248158040088) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12483739828) (lf 8855392031758801862734) (lf 12483739828) (lf 12483739828)) (node (lf 1761367) (lf 7748524308352129875994) (lf 1761367) (lf 1761367)) (lf 113643749955258445950812216)) (node (node (lf 26939175854093) (lf 9371720695450234617886) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107381) (lf 1157516373229092878) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 8781695105466144456742) (lf 8389369933) (lf 8389369933)) (lf 2105593)) (node (node (lf 10404369013426501156891) (lf 6715398563727063498796) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 963883583378350214) (lf 17248993398) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577781959) (lf 3350935)) (node (node (lf 127004935774343) (lf 9372080992216517935150) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028197523471) (lf 78074720927756) (lf 61028197523471) (lf 61028197523471)) (lf 111225898279995991730552880) (lf 3506553))) (node (node (node (lf 13624254603) (lf 9150548914451132366872) (lf 13624254603) (lf 13624254603)) (node (lf 2007221) (lf 9372026971011221946454) (lf 2007221) (lf 2007221)) (node (lf 8120901717) (lf 9076897047244492931098) (lf 8120901717) (lf 8120901717)) (lf 69827243696219)) (node (node (lf 7674566190327676371080) (lf 8855355976573503766558) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325087) (lf 945840589646340122) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 127557442535506) (lf 6376087583) (lf 6376087583)) (lf 3326217)) (node (node (lf 10478020867438799962124) (lf 9298077842039919706156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912455614601) (lf 1157555960211685458) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803273) (lf 3195211)) (node (node (lf 101716168335497) (lf 9150666024534118629430) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 90169483231246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867093) (lf 5829855753602429288464))) (node (node (node (lf 95118293049483) (lf 7527046286976412385308) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577388711) (lf 725156514947497992) (lf 16577388711) (lf 16577388711)) (node (lf 67626206978075) (lf 130852890460196) (lf 67626206978075) (lf 67626206978075)) (lf 1144052309766652090)) (node (node (lf 14429708441) (lf 7600842277067709333544) (lf 14429708441) (lf 14429708441)) (node (lf 1564833) (lf 1157560355171254308) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 9224480031222948347974) (lf 1827033) (lf 1827033)) (lf 3424537)) (node (node (lf 10671579279) (lf 7600869301964008489006) (lf 10671579279) (lf 10671579279)) (node (lf 181425459019851) (lf 78074452492296) (lf 181425459019851) (lf 181425459019851)) (lf 7583932461) (lf 3490145)) (node (node (lf 103365704188044) (lf 9371927876426256826426) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448465) (lf 9002956941965119864846) (lf 14027448465) (lf 14027448465)) (lf 1135043461982617780) (lf 7526983229984559317008)))) (node (node (node (node (lf 11208351879) (lf 8043618164838932889616) (lf 11208351879) (lf 11208351879)) (node (lf 7583703057) (lf 8855365009061525962828) (lf 7583703057) (lf 7583703057)) (node (lf 1531287651155116117) (lf 7748380193164053757978) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 136905775440055)) (node (node (lf 87420906365067) (lf 8043744272225569259548) (lf 87420906365067) (lf 87420906365067)) (node (lf 16845873339) (lf 10805673996) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675210) (lf 9224480012531250675748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140204578824415)) (node (node (lf 12416393353) (lf 9298086847040151207976) (lf 12416393353) (lf 12416393353)) (node (lf 15302557900) (lf 14093918290) (lf 15302557900) (lf 15302557900)) (lf 1908965) (lf 3211559)) (node (node (lf 125906229469349) (lf 9298086850338686091310) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980237) (lf 111059801817096) (lf 13758980237) (lf 13758980237)) (lf 131407411798191) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 7822131139562495524888) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 8855419053356566134862) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 9076689881661633511450) (lf 14564384979) (lf 14564384979)) (lf 9445854497302812360920)) (node (node (lf 44533509398537) (lf 8043591150937750011934) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058221) (lf 1157533965415399438) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 115462009143366) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 120407060603019) (lf 8855220876281263800364) (lf 120407060603019) (lf 120407060603019)) (node (lf 1646665) (lf 1157552660871446598) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3506497)) (node (node (lf 1035927981128999046) (lf 9371864822732938641460) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405666967751) (lf 108861046964236) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731607728) (lf 3244411))) (node (node (node (lf 909811796654784651) (lf 6198817663272125448220) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1396180759832100919) (lf 9298276025712291807322) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 8120901657) (lf 7305658340891777351716) (lf 8120901657) (lf 8120901657)) (lf 13946297033705831219258)) (node (node (lf 679963) (lf 8855364983772758523934) (lf 679963) (lf 679963)) (node (lf 17114325175) (lf 1157555956453589018) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 137453047332946) (lf 8523603999) (lf 8523603999)) (lf 3326221)) (node (node (lf 10537361549) (lf 9298086849239174463532) (lf 10537361549) (lf 10537361549)) (node (lf 14027399305) (lf 1157555961688080488) (lf 14027399305) (lf 14027399305)) (lf 9150666052579048063176) (lf 3195219)) (node (node (lf 6789194545579406164104) (lf 8043681238323460374586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092016033906830) (lf 91268994875406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724936103172250681428) (lf 9150269686876188377104))) (node (node (node (lf 112711552868493) (lf 7527055294175667142684) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 10805641224) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 7453376408669798318116) (lf 67626072694811) (lf 67626072694811)) (lf 8389566557)) (node (node (lf 12282224775) (lf 9371729708147047514152) (lf 12282224775) (lf 12282224775)) (node (lf 2105533) (lf 17248337958) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 8781695129655400267858) (lf 1810649) (lf 1810649)) (lf 3293467)) (node (node (lf 1318945) (lf 7600878309163263246382) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 84671522357256) (lf 129207314784459) (lf 129207314784459)) (lf 200118633070636) (lf 3195235)) (node (node (lf 34637770711055) (lf 9298276008120105762874) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 9076870019049658892302) (lf 16174948553) (lf 16174948553)) (lf 2023543) (lf 6420223621556246741008)))) (node (node (node (node (lf 13356032135) (lf 9371864802941729341456) (lf 13356032135) (lf 13356032135)) (node (lf 16174686383) (lf 8855419052257054507084) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 9076545766473557393434) (lf 16443416787) (lf 16443416787)) (lf 1144050661371723958)) (node (node (lf 113810124955787) (lf 9371927859933582409756) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126004373065261210) (lf 1157540562351046668) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 127554489745446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445881518900173848766)) (node (node (lf 50029859676187) (lf 9150548923247225389096) (lf 50029859676187) (lf 50029859676187)) (node (lf 179226167279687) (lf 17248878696) (lf 179226167279687) (lf 179226167279687)) (lf 1876133) (lf 3424553)) (node (node (lf 1368103) (lf 9298122879135705120814) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 134149546344456) (lf 990906280989769868) (lf 990906280989769868)) (lf 9372026984762366017710) (lf 3211639))) (node (node (node (lf 110512261243017) (lf 9297870665461944008728) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622757) (lf 9372026966613175435342) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 9076743924857162055706) (lf 135804116164807) (lf 135804116164807)) (lf 9445854496202495295672)) (node (node (lf 82209907429036952849055752) (lf 7600896314765679738910) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341791) (lf 1157555955648282638) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 135253218738246) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 120409073901723) (lf 7527109346167288709164) (lf 120409073901723) (lf 120409073901723)) (node (lf 12101532535098593321030) (lf 1157562556476244038) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 66527500509225) (lf 3211591)) (node (node (lf 57727112241189) (lf 9372026952319524274228) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 130851279847436) (lf 131405532717255) (lf 131405532717255)) (lf 7852679251) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 6862900449926877265948) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577405111) (lf 9372081028500401651824) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 8781397866791225835556) (lf 14564384921) (lf 14564384921)) (lf 139105067032763)) (node (node (lf 14295670937) (lf 9298140884738121613342) (lf 14295670937) (lf 14295670937)) (node (lf 516153) (lf 1107970179386490906) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 137454523727976) (lf 14967070879) (lf 14967070879)) (lf 3293455)) (node (node (lf 8117414157133615939724) (lf 9298140892434703007788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035209) (lf 1157559260625666158) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052579047833768) (lf 3391829)) (node (node (lf 8560118009301034123400) (lf 9298077849736501100602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965261) (lf 115458251046926) (lf 7583965261) (lf 7583965261)) (lf 139104933028053) (lf 6715317483540607893520))) (node (node (node (lf 918828891648401546) (lf 9371765730346996776988) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639157) (lf 1157552656710696968) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 7748542328248197529636) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606975676)) (node (node (lf 100066162573446) (lf 8855274917277769089064) (lf 100066162573446) (lf 100066162573446)) (node (lf 1450145) (lf 1157559255793827878) (lf 1450145) (lf 1450145)) (lf 1777873) (lf 3473693)) (node (node (lf 270353) (lf 8043618181331607306286) (lf 270353) (lf 270353)) (node (lf 1053962173398221003) (lf 8781343808202534502408) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69826572574767) (lf 3342691)) (node (node (lf 855780697969049742) (lf 9298077857433082495048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 6125057707475405668378) (lf 50033618231379) (lf 50033618231379)) (lf 69827109511255) (lf 9150341744470226436112)))) (node (node (node (node (lf 40134926016521) (lf 9372080975723843518480) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 9372026965513663807564) (lf 16174686377) (lf 16174686377)) (node (lf 1777877) (lf 127553684439066) (lf 1777877) (lf 1777877)) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 6715371534432717832222) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8389107765) (lf 1157562552583929868) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 137450094542886) (lf 8389369947) (lf 8389369947)) (lf 1056889)) (node (node (lf 3959676955) (lf 9372026945722454507560) (lf 3959676955) (lf 3959676955)) (node (lf 113812943986823) (lf 16375513121) (lf 113812943986823) (lf 113812943986823)) (lf 15638257831) (lf 3424565)) (node (node (lf 161631833538599) (lf 9150666020136072118318) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197556295) (lf 8781541966586139164680) (lf 61028197556295) (lf 61028197556295)) (lf 9372022478413690945710) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 9371765728147973521432) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1548469) (lf 9372026969911710318676) (lf 1548469) (lf 1548469)) (node (lf 16577650887) (lf 9076843004048964386842) (lf 16577650887) (lf 16577650887)) (lf 69827377979451)) (node (node (lf 97316510998665) (lf 9297996769550045495326) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341871) (lf 10805788698) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 130855440597066) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 981886983952629915) (lf 9150485875051465343020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14564270279) (lf 1157559258209747018) (lf 14564270279) (lf 14564270279)) (lf 1621361843598065704) (lf 3457353)) (node (node (lf 97318121824421) (lf 9371864823832450269238) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532717199) (lf 6051225688587089690638) (lf 131405532717199) (lf 131405532717199)) (lf 2007157) (lf 3383707))) (node (node (node (lf 1207006484530069517) (lf 9297870667660967264284) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1564855) (lf 141303216980001) (lf 1564855) (lf 1564855)) (node (lf 16711885001) (lf 108862657576996) (lf 16711885001) (lf 16711885001)) (lf 1144052860663447770)) (node (node (lf 14228553880) (lf 9372080983420424912926) (lf 14228553880) (lf 14228553880)) (node (lf 96718788214909369626001440) (lf 1157536165915082788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 135256305746036) (lf 17114587343) (lf 17114587343)) (lf 3457297)) (node (node (lf 52231030431771) (lf 9372026947921477763116) (lf 52231030431771) (lf 52231030431771)) (node (lf 1486237360290627659) (lf 1157562559563251828) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846250187) (lf 3375457)) (node (node (lf 846773498580074636) (lf 8043735281518988918842) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 137448483930126) (lf 7583965201) (lf 7583965201)) (lf 139104664461525) (lf 8043483056850111528976))) (node (node (node (lf 25840603766799) (lf 9150422815860589019164) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 1157562552315494408) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 9224281854147646013476) (lf 122610245066955) (lf 122610245066955)) (lf 2089087)) (node (node (lf 117659959279750) (lf 7896107275837910876200) (lf 117659959279750) (lf 117659959279750)) (node (lf 14295867593) (lf 13288128545) (lf 14295867593) (lf 14295867593)) (lf 1712289) (lf 3440927)) (node (node (lf 1319057) (lf 8855337970971087274030) (lf 1319057) (lf 1319057)) (node (lf 1053962173398212746) (lf 6125057697579801018376) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1648386740367253550) (lf 3342697)) (node (node (lf 8781505959783715618958) (lf 8855401035659521736776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12470512453668972429395) (lf 7748371185964799000602) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69826975260727) (lf 7895981161854204739600))))))
set_option maxRecDepth 524288 in
private def p22829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c35389cb0d52272429889bd0a6623c401b8d7d01bd1bb635e86ec9bab01246874dd3895605322cec7ab0ed9166e2ce85090b35374614a822c9b9f16e42814d238a2a348a6e6c2650c2d372e29085949b930a5409d4dc78a460cb26e2c6a70d46148430a4dc3808a000a6e0c0271b7f1c34360c7ab0d8136f635286a30cbe122c04d4d4b8e2a352c18b4dbb85f20ba400b801103ed36e617c82e9002600340fb4db788720cb26dac015065936ce02480029b631a8c26f85009b5f12cc09781569b5b0b1c099816c898712842618da89b5708640c681ce9b53126c0a64d8d89d61a8c6c64da785d213ac0b64da5825a000a6d1c50f061d1ef627186850f7a1d7a6d0c71d0469366e1628d869b230f8c2698d9b1b2214041b48459061d16c635483ef0b61367e0d181ce9b3b1aa42d84d9b895a12bc1874d9986d20f1a6cbc72b05bd36562d185809b230f8c6c885009b2706340ec4d91867e0f1a6c7c31f000536361e383cd0aba165a6c5c04500e51dae35e876a9b131adc3d0449b89c61bcc3db87608887126c26184429b0f068c0fb444388860fdc271840d0ec21edc3ab47678d761d9c27144e789ce0f1a3dec7bf0f79320e641846d18fd36160eb801706b5360e287830c9b030a4c12e822c8a9b153431b4d7f906e172441a4a8795122a1c17e4d7d84320abc6bdc18d03bd35e60a682350dea1e8c38f4d7795da2bbc17e4d6d8ab635b26bac24301b534c62818d31033535ce0468d718daa1ce26b7ccfb0e8d35b6291850a9abb0a946ae4d6b8a42142a6b4c08d1acf1c4436ac7990da9359634585210c39358e2ad850a8d131a6c3444d5d8d3a12ac16f814d0e56354e3db86f29aa3106420348f98f321eba192c34106491e063d587808d571aac3c0856a91ef1aa435286a3147a15dc51a48f383e22ab2357c2f905d215740fc46ad8d521a9c47c88f30a6223da04dc1970d521a9435182f905d21abc2ad865f08ca35442ca8597073207ac0fb809b01320f0c1df86ac9a83350418a473b8eba1cea356cb0916060d9c3a386ad0e1e1cdc18c819f084e092407f4d5195821abc2ad86a50d460ba40cb82f90d5235442cd81f70cbe141428c8d5309e613ac24885231a2235726b0c19b030e357e694870c9abb13f427c84f305f60bbc0ab8d5d08320d6c1864d5d8832356e08480dc9aa31abc2ad86a50d46197c2328d511aa613cc275849107322c241b387470d5a1cdc18c8d59884e355e20c84049aab010c0014d53819e354a521c6a90d4e290a6a9c6af0ab61a94351865f090e2c426a8c6af0a462c0a6a7cd1306291ace35987149a9b1c5418c8d4b8d661cf2369c7ad0da5352627e84eb090e0f1c6a3c439002a03fa6a2c3a112d1350e35486a70a9e154419781b3062a066c6a0c73b0eba1c4a69fc5190a9d346e197830a948714d429b8a4292d3346c28147498f321d22357c6a50d4625a4357865e8e171acc38546af8d5e34ee69d8b109a7b0e3c1874d3b819e2b0269cc007000534de3ae87549a6b140c3b987538f121d4a699c5031a631c3c3d6876e9a5f07c40cf46af92d2121c3574d2d96b20e7c59a4d2b870e349a694c7ab0e05349e35883649a3b266c3a44d018062032a357cb1d1a3a119435749c78c062692357c9c70ee21abc3a48b0906ca0d9c1c383a3073e2a445568d211605271e28289c71a461aa435386a509fa13ac68085270a360f145848b0316422c5c1cf85a30a0628cc692c5c11469340628289c71a462c9c6808b209a471a9c35282450bc9271e2828b091a1a2c844e3851b0a3a2c9c5818d01073e346e3ba874b06cd271e67b8d1a92631aa435289c71261347e3b88d009a3b142c58e850f1a391d2e3ae874a9a3b347428b8cf68d631d2c28186b10ee9347628b8d1b85ea0be40cb81d105de078417481f90d521a8c27e84eb15ba2c5c2d1891f11c223ac0ee81f10af62a44556890b0086347c1e249698d4a1a8c2af89690cc62c2427984eb092214242838d1b0ee21abc3a48d1c9a43010c68fc011000534762328b1d06ca0d9c1c0839907460e7c5568b0300220c3c200832c9a372c2427984eb0922119428485070d4e1a8c58e8d0d164234045938615086e109c5818d19873e345e1b38d158632344e68187469a1b1a9c35284170bc510de35386a3086e18524e3c6a90d4a159c2b489a0926324c42b1892e92d3157c32e8b0912d22b0468685090d461a9c30b819705d20be40fc850716422c9c58e8d010ede1dc435686af0e1e1d244e38d1315220e1c1b2836319fa0e7c67f8b02938f1aa435381b30aa22c5c2d18621138e06644cf4d13963a066c0f88aad1a23010c687c00d000534362838d0b8d4e1a9412385e49a13010c683c005000534062d9850292d3141c35286a7044617944b48b2104ca34042048cff084e2c9c58e8b030b6633e428183191a0b1dbc681c7ad0e6d34065608b0919fb11b45884cf999fa2c0a599c6af145f1dc428149678d4e1a944b3898d0b92263a4b4c5070d4a1a9c2f2819705d20be40fc84fd09d633e41e28a2f12d226245998b3f073e2d5a517c4eb09fa0f1458e86a90d462c0c584839f146215dc5174cf9958233e467fc439081126762b38569149525a635386a512d1266e3cc877092d3266c4ce85c912d133f61cf8b0899f71eb43874cf9819e2c4267bcb17036e2b7267ac5290c2d) (q (ReplayFast.packedGroup 6 0x1a9c52a80d5142a28fc2e386a30d4e1aa452a80e901d6057430c8a470bf62d724a4c6a50d461aa452b806900ce2524036449b8936052a6f9c7a70dd71da4375474380961d0a4fcc53513f137be35486a30a4a07d42cb4deb84ce185a68ec2a50299287e35486a3143e14c468e4a1f8d521a8c50f8a069b270be417a8d92911714cc4454de989e60bec1778df301b9379e37387a30ec537963df86fa9bc3039c06e475f89c61d7c35f86fb02c1377e084884c9bb7041c38d814c8f2f1eb43cb4dd385f606c407b80951ba5376617d832d01f2025c6e9c1291b4d35ee35386a31af536ae1238da184c208a26c2c06d1a4615644d44d7d808a369a6bdc43f0c29272608480fc93531aa435286a31352272452b4d79808e000a68ec537123d288e28a8192943f14cc4814a158d4e1a9406a80d30bcd27e600f8a7693971a9c35286a314b217ec52449c98ace25924d4c6a90d4626a24d7c6a90d4e155c3518a551096247c5038537004229da4d4c563129315a44af4719884a1c6249ac2670c31241e2f9850291e30d5418548cb836a2bca445c01b14ed01b603685591351210e17a81d903a2205e0048002853f3414281406d84861a9c3518a230d52287c03689070a661a9451289af0326172428a851116a101b60c086a30d4e288c3528a250d52287c34c806d13f2112c2988565129206344d785c9053e09bc315879f0d6a3682036c6a30d4a28943548a1f126a1a8c0368037108600d440b86a714461a9451285c9139101b640686a30d4e288c3528a2500da17242e389af142a063406c84fd05f60be403d80790086032a036c80d00a2060435386a314461a9451284fd05f60be446588170196010c036888b00f212ac152818d135e09bc45ac1731af101b640686a30d4a28943548a1f00da22d2465c6a30d4a28943548a1f11e21aa43518a1f07be083c0bb880d00a206043538a230d4a289434c89af053e09bc4e48843046a1c7438f86b50d6e1b6c39586f501660b7c4658dd31115232e03e86a70d4a1a8c17d814f01aa369c2f388cb02b62b424e4c6a70d46288c227826f0d4a289414f8177030208d438e86b51bb527162278106937f13f427c82f905ea00cc6c249bd802e075a4d4c6a30d52287c35288b5144924d64d788f1831a22d62b2894890ef13f417d82f9006a033241fc5110d521a9c28f81c50aa1203617782f90d461aa450f86a5144a15940f289488f6f140c68e83628e87003c001471b8de61edc37246bd8d721e322acc2f905de07822abc5590a0a155a2f6c78f0e7d0cee17c82f51a0e075a0aec6a30d52272435289cd126a1a8c35489c90d4a27346f086a30d4e272c0ae883f04ea05d42f689bd08961aa44e48877067601bc406820f1bd6377a19dc8770d461a9c4e586a5139a22d42e489a902ba20fc13a86a9139217b44de853108960f6c17c82ef03d206040c6833b11e21d0c10681bd0d7a1c6a45ac6a30d4e272c0ae883f04ea1aa44e485ed137a14c422583db0d4a273434c862b0ac61e944df86b90e7e0cec43bc6a302ba20fc2f689bd003200746ec880c82bb22d435186a913921a9c4e585ed137a14c422586a5139a1a6417c82ef1af6271406b80d5135221dc14f826f0c5605743cf81e90d6a06046d049c5916a1a8c35389cb0d4a27144e64d7b8d461aa44e486a5126a27324e2c5c901ae26a249ac5651269057602886a30d52272435389cb0bda26f4298844b0d4a27340ae8563101a01bc4df48b58d461aa44e486a7139617b44de85310d4a27344e285c7061a360c2898b508bdb1a8c35489c90d4a27342f68de08e33144c18745ed85fe1a8c35489c90d4e272c2f688f10a6609cc35289cd0d3227142e3844709461c623d0c0150005057635286a3139a0a9425586a913920f7c10781770d4e272c34c82fb0c561e7c3d086b50d6e1bcc36e8763029602cc271811102ba01f46d388b48bdb1a8c35289cd1b561a9c4e5869905fe27142e38447094617b429787198c561e7c35a8757081d17b635286a3139a1aa44e485ed0032159449a84fd09f20be417a82ef06b6075c00b8de903c917b635186a713961aa44e486a5139a0be417a87190a5e14cc4788d7b03b215942b18517126a26fc0c682ff135217b42e48a7a9af71a8c6bd89bf0d461aa44e486a50ac627326bdc6a30d52272435389cb0e3214cc4788035101a00dc41f80331bce379427e84f305f60bbc6f7839705fe0c046bd8d7d126a014c43b8df382ae37c602680029af71a9435189cd0d4e272c4e285c70d52272417c82ef153a15942f68d7b126937be35186a913920f7c35389cb089e05d40288ded816e37ae36e86b71bc71b9c08247199b56378c38c4dab8d461aa44e486a5139a158c4df8565126a1a9c4e582f905ea0bbc139826f1bce23c44d4818d1b5607a40098de980d6000a38cc6a30d4e272c4e286a5139a171c38c8a7714f614342f147198d461a9c4e589c5088e1a944e685c70d3218ac3d286b90e321e8435b86dd0d5227242b189bf0aca24d417c82ef1bca377c0f4830106aa06045a881bd0bda06344784ddf80a201bc40681771bbd379e139827511e200dc41f4de5841a083c47880351019378e35186a913921a944e682ff1bc3158c4df4ddf87be02da6eec4711671376e37281028f6b1edc3da4dd989fa0bec17c806f0199375e6af819c9afb) (ReplayFast.packedGroup 6 0x20426680b30db21b7c3df878f0df61bdc0b182d5028d138604088de894f029c35286a309fa13e417c82f503b20d6c49289f91419128e21c80f8881f029c35286a30aca014c44e42dd86860c2a15bc17504ea113c0818df30c5509be1a1803e815f02bc44b888302462182057c0af1182045c4f3424d848e08aa11ac4f305de0bec0ab80a70d4a1a8c11a889d0aca21a211ac2fb1b4e13f417c80c9014e1a9435182350aca207c4d38a3d00a6020c5404235814e1a8c4a88933114e25642bc8117159d05361a1803c815f047408a88d88157144c28540a78156001c17780af09e60bec35186a9014e226c066c157029a000a055c235015e03340558a9c819b1a9435380cd084a179a066c6a30d52029c44d80af09e6285412684fd01b2033400a8de9072d033635486a3014e226c06c8a3f09461a9c52a8a15109609d422782350d3213f427c8513081e0c343ab835b0d6a14bc3cf862a81571a8c35484fd05f20bec05780cd103a08d4055424d815e0bec35186a91b0a08d454e84fd05f2033440e80ab94f602940558ab8846b1a8c35480a711361a9452b86a714aa171c2e486f8815713cc05782ef05f61a8c35480a7113637540ab40a9958a0e1c54240a7814e1ad437980a90d461aa405782ef05f202ac0f4895f03ba2b720b2c2f905de01b40f489a8829b13f427982f905de01340a1c1e5072e02c64d4806c8157060405386b50e3a1a9435186a914ae0a943538a550156090c4db40ad8096000a055c5c904de08d2054c6a30d521a9452b82a5095605cc0a640a78d461aa40b986a714aa1b94053884b089e09d408140a7815e1a8c35484fd05f60be4053881d02120332053c6a30d4e1aa452a80b1148e11143b086fd0d4a295c2558173015e1a6405382d704d60574072810911ba132c2718165015a02a453440a78f3e1a8c35480a7136e1a9c52a80b1148e1114055872b0d4a295c15281730d320b7c12686270bf6057407288dd056e088c4f640ab8d521a8c16e820b0412247c4af86a30d4e1aa452a8699049a0424055862a81631a8c35480a7136e1e7c39586a514ae0a940b980af0d4e295434c84fd05f60be407380ed11ba057413582bb05be093408480d7019a28fc40e844704160824315891f12be02ae2978d92814f1cac37e86e50d4a1a8c3548a57054a05cc05786a714aa1a6427e82fb05f209bc058884b028613842228a4701ce03b446e815d05760b7c0b2807d0192207405380aa85b303ac00140a78d521a8c16c80a702ca039c46e40ab8d461aa43538a550286112c5038445148e138437280b1109609bc39586fd0d4a295c1528173015e1a6407380ed11ba057415d82df02ca082c055891f006e29a20a1c6a30d4e1aa452a826f0d4a295c2e486990f3e18ac37280b110961d8438d852f0d461a9c3548a5504de1a9452b85c9045e0a942558173028602bc34c84fd09e613ac17d82f905ea0424066881d00aa203445a8a07143e0f740ec84e30302038411a871f08321adc37a87b9029219cc0888469094d22d617f80e08e3714bc35186a70d52295413786a514ae172415284ab015e0be417a88b50212060453481d90376247a058c26f02e6113c08140af8d4a1a8c3548a570d4e295402880af109605d422782750e3602c44a4800293471a9c35185291bd51eee0ba8dda89471a9435186a914ae12ac251889b01b228fa3b2c7a30dcd1cb62a080028e37226c2558d1d0e36040a35cc72d05bd150617d80431af9129e31c849314990f66287854e816302c400684fd05f60be400380ca8163001c05843a58d521a8c27e8d8d0b3502c605886a30d522074057884b09fa0be417a801507b2281c00e83dd001a129c28881d70346069c6c683a48a231aa435386a305f20bd428c854f0a0e14446cf8596894f29ac53986a90d4613f427583cd14f20e9c51b43d9801a1aa4058801509fa26fc2a082f905d20f641d28d871b190e9605886a30d5220743538a55015e212c227817500a21a9452b8699146e1ecc4d1859b0106081c55b8aaf01660e941cf86df15621ae41c7876500da129c27147b385f20ba46c340b18d461aa440e8001015e212c0ba8051123e006c1058007135e1ecc35b86dd016e02c41e9807d146e363c1ec47b380361a8c35386a914aa09d422781751bc51d660ba8dec8df328fc06c89b68d7f144c68646bb8a22153a1ecc6a30d5213f417c82fb0196207427583d307b228dc036814b871e0f1a057c0510d4a1a8c3548a570d4e295434c84fd05f60be40a580e3000e03a4075800d1bea23740ae8619148e032c44d817104d60aec22284cb0bf6207425582a51aba36a40578a7c8297014435486a30d4a295c3538a5505f6000c0218045008e25246d3889b11ba05cc2558d1d0dea1adc3ac824d02962b440ae80ed148e1094222840f147d093635286a30d52295c3538a550b8e172451f80d7136d052e35286a30d52295c15284ab02e61a6427984eb057609340a586f10df21afc35d86fb0f76058433984c70c721254526424d85761a8c35386a914aa09ac3528a57054a12ac34c84f309d6045c52684950c72026c339824d0f661c863df872095a31a9435186a914ae0a9425582fb1b4e23743538a550d3213cc2758ad11572045c0ad8a4d092a18e404d867315ee1ecc13086bf02ba1c84135824c9beb1a9435186a914ae))) (q (ReplayFast.packedGroup 6 0xbd42958261035e076435b8133828e00640994147806e1a9435186a714b2029c17d84fd05f20bd406581d90dbd04ce01a834314ed033601a83110d4a1a8c3538a59014e28341ed8531089604cc19c873f0f1e1ba40668a5d028e213413a8106828f1a8c35280a70d4e29645068531026603340848a76819b1a9c35480cd006904ce35286a3141a00dc01a86a70d520bec27e82f905ea0064065881f003e24940ec80cd8a3a0f6201bc03500621a9435186a714b2029c17d84fd09e613ac17c81470196207c0b280030266283401b8531156a029454c80cd1b86011c36c8b44826700d41a08133038a00c435286a30006059427e82f905f6051c065881f0d4e296405382f503ae145c4928193032214cc06b8ab5061e02940358a988267071401886a50d46000c0b280a709fa0be417d81470196207c1ef8177006a1ad43538a590d3213ac174883f07a20c6c524844507ae05b4094813301ca04d444e89f10c32294414c831f014a130a1ebc517107e071401886a50d46000c0b284fd05f20bec0a380cb103e1ad43538a59014e237c07f8267063e029403f89a7034224940c981910a66035c54c806b061d0f4641f80350a56071435186a509fa0be417d81470196207c01886b50d4e296451e832d01ce10fc46f8081063f2ae455a86211575071601886a50d46000c0b284fd05f20bec0a380cb103e00d4426801d00362834492831f0a5607141eb831b0dca06846e983d087af37641e8c0dd01b60bfc6c980b0863f1a8c35284fd05f20bec0a380cb103e059400d8925003a283401a82f50682075a0b2c147006a05941a0803684d734cc0ce420d8eee140a0b2c6b514f61a9435186a714b2029c17c82f514ee14cc310892514fa075c21f8934828f051c0a5c3430069051e00c8035062200c435286a30d4e2964053869905f20ba450683db0a62112c19c87410ed21e4401b8ab5028e207c01e820f0386169c579857303e20c7a0a3c03105f613f417c80c90a2e051a066c035006213f427580cd00060c9c19580470a460f2a0a3c30b00ca000a066c439006900de35486a70a3a1aea01ac6a30d4a13f417c82fb006a032c40f86a90d4e0334253850f028e147c0a580370a9d052e17c82e90d461a9427e82fb006a032c40f84eb079a07f437240378d521a8c35284fd05f20bec01a80cb103e0334253850f0d4e051c28f85510a5e00dc05383df041e05dc52c869909f213ac2b983a50b4e06843c689cd0f1e09ac0b287a50dd21d6c17f8a41088e18a431585ef1396172c22089b907ea040c206884d094a034c44e41478d461a9427e82f905f600d4065881f094e143c35486a705ea14440e785190aa1033635186a509fa0be417d80350196207c27c82e9019a0d6c41f85110a3207dc1d240cd806e1a8c35284fd05f20bec01a80cb103e1a9c52c80a7141a14c40668ab514ee029454c40cd8a2e1a8c35284fd05f20bec01a80cb103e1aa4353883f1a7e144201bc0310d4a1a8c01b872d11bd00de0188d790d4a1a8c01b889d00a2029c27e82f905f600d4065881f07be083c35484f309d60f1c51e8081028e2ac40888117022a29444f88495155e0e7c04d865d156e2a9c292859480cf0e3c0238074806f00c400186a30d4a029c033806912ca159c51240358d4a1a8c3538a59014e00640a585310a662834492820d006e00d4426881f02ea09d422783df1bda1a8c35280a70d4e29640a58531141a14cc4928035103e00dc01883d100a21a9435180cd113a103c02a8965144a063417f80de819b0bec27982ef01990f4602880a70d461a943538a59029614c45068533124a00d440f83df006e2134227827502ea13f4106801900620bec27984eb05de041c37387a30dba02d41e8800301ba37a40ab83c70252138451e43d180a21a9435182f905de0bfc1e8414b8de60d540a543d183d2289402b896482971bcc10680a70d4a1a8c34c82fb09fa13ac17c8ab5165e1bdc37c85a707be0f441eb881f147a28940a580c88df3006435286a30f1a1e3c6ef86e914ba1a9435186a714b209d44e2420d814e1a94351820d041e249401a881e8de71a9435186f31bbd1bde35286a309fa13ac2b983a7079a28f2288c4fd09d60be417485108de700c4080803b000613f417c82fb01921a94351806500c626a45124031800e00c2288c3cd03fe1b92018c01500610c7e0ff89a68063029c35286a30d4e29640188a0d0a6213f4275831f156a2cbc2888b3b078e0e8451e431f8d461a9427e82f905f6032c40f80310d521a9c27582e90aae0c7c1e686e5034607fa372c6a50d4628f405389a70af21bda288c6a30d4a13f417c82fb0196207c05386a714b200c45068531156a29dc25380a50a2e0c2c1c78a98863f1aa435385110aad00c635484fd09f21b9418f8031000e0d6c28c8d8d0d521a9c27e84f905f20ba41ad850f1b0e1542372c6a30d4a1bcc40f8a3d0dca36e437bc6a50d4628f435489a70b361bd60418ab68dc31da437046f385f613f417c8d008dcb1a9435180a705f20ba42b98579134e004c0ff403189fa13ac18f83cc805f1aa435382fb09fa0be40658031005e155a059c20f07be02ca082c17502091b7e40f888b12491b6659d8491159a11b452846b7806e213235ac5131a150b56286851b0a15058e35486a709fa13ac1e583c70a320c7c2a7414782ee) (q (ReplayFast.packedGroup 6 0x7fc28e879106421ee63ad8b168f231bcc03e852b05d20be429181ff0a4e147428486a50d4626643c88af3169e2d4c34087b916a91d560eb873f8016000a0d2c7550a52237437987550a4a13ac03e84f90a52110417c82e903fa06940d3873e834b08d427584fd0de601f429283cd034a147c47284f90df2103e40b835a834b14a4292851f0d521a9c3518a29145a28ac2078b59169e17e429989c1034a2422472cb2f074e2d3a3f4c083010a1fa23adc6a70eb51cb635486a70e59237646e8b26909b123432f46ad8d4e21343564803966e200c5b047558eaa148428d881b9156206c465cb030de622d61d38b1c90371bcc46c807d05d20be40ff84eb09fa0f3435486a7131626344738533162d1f9e46588b516611d563aa8b268f73206c330475b8f721f9c476853111c91d5627c84eb08821bcc03e82f905d207dc3ad88d911ba1d5235dc6a90d4a1aea3aac15d049213ac27e86f300fa0f3411a85090a0a1aa435386a50d46261c4c98999132e26542ba85f115ea2cc45a3819f07421c4c59e875d06fe1d5423283ff0816171c46fc5e316ad236657781f116391d6e27c84eb088214643ad88ab11b2237658884291605236637c8b16915708d417c82f51a72075a37cc6a70df222aa467c6690061232e1d183a71659230e121822a900710a45a546f98d4e200c52186f89183230c4c0807f102122d61d08b3c9157200c500853311fd1c0e0c4859d8a06167438148a7914e377456548a788de11ac562489d91161ce244dc5c712211dc62da86690a06193c47c877090d31eac43448979a82067a425c84b0e71222e3cc87868f5f16e434086518ca22ccc3d7488381ae03ea3dcc6a90d4e1ee20c5c1b7031521a638181b70309213629989d290971e643c38582903f28ec4c685771465103e35486a3081e261a40ec6a30a121a9433082f905ea0bbc174881b1aed200e354880290370a5404d48138e561aa435386e70c7e1ab44f4853713a11b9e35486a70d4a1b9a406c73b0631200e48a8a4313fd1cae35386a3014e287c395853514151e4635486a70f211f9e299853513011ee64cf88eb0a6e25fa3cfc48908111e464ca88e90a66264a3c7c265045900ce0eb803300051e362bc86a90d46276c2bb89dc8f17029c01887858ac601b23b9c7730a051d6e29185190eaf08d427e84f91a720d6a379c6f315591d062d18b168e7f08d4001472d9216243429888fc8e571a9c3518a1f12451c7e340858282bb1a9c351815c8e3b1aa4353898d131614c44be440f945a15dc514415d881e05742fc85f712e1057635186a7081e05742fd8998814300340b380a08e371eb43c246fd87320d9a37dcd4d033d1be629889168def2d7435f8b488de708d468746e98ede140a373ca53123a14dc50246498c96191401846438c92190c01846e59b9e2d4a0a3c14706151b7e35f8b208db3141418546bb931615944c746b7925e15d449546b593aa15944eb462b86ba02a4238857a8c0f13f4275857f0795070e0e181908bbf24dc32589428b9724e431f89568af70e1c54f45798af615e405345119006204c04287e689872b0458486a309e613ac595849508e21a04518423589862a4435486a509fa13cc27582f905ea0bbc17481e5046a14946bb851116120e5c2bf838700922b0404d8b2b092a11c42d3ca19142e15944a1451185f20ba417a82ef046a14946bb85231606148459385090a0a012c02684a701360e641b68b2b061616e419784e18a06341418a423585f2130c17781e50a121a9435182fb09e60bd41748b1d0a22012c0268aad03fa2b040ab85cb0b4e0dc432f823516561a0459385290a4e35dc58183a709c1169e55682f905de079435480b10bbe2c0c1d38541126215dc2d388f68bbf141435482f905ea0bbc174851d0a560b7458b8d7714e2075c2d188f3037223aa2e5c04b0a0a13f4275836d079a0c741854511963a0be417781e51522141427e84f309d62c241cb8387061614442a0831d0789150603686a90d4a15045074511963a14441cf8b17006e2c0a2a0c5751282159450844c389fa13ac17c82f505de0ba4023804316122ab42bf8b1d079607f41d180630b462c5c28f851b0985018e2a086a90d4a262c4678a3500fe206c0328063141e169e2b4894a8aff142427e84eb094e148c1e344c39aee130c59345118d5201b417c82e9163a168c1cf857b1606261429581f889c30bec6d382ef05d223cc04d88ab10e20a5c08a897489872c7435184fd09d6011c021804516120f2c55688f301360e8c4c886811655129e35486a305f20ba42cd85950a4a07da083c17304e2041a104c01d0412014c3ac44478bbe142a222c58106c61d2c3c5443789aa1a5a207c973138e2652206c57f0a66181a1edc25f045a0b1c07b43d987c236621ebc3e9095e14021e8c6a10b4d0ce628788f0863f139427483968533114c26c83e30a010716006809c82cb106c203414384ea113c2718de7020500c601881650086012c27e84f305f20bbc0a141659a1e00c20a5cd4b0339051e001800506b504ce1cb8308819b090c6d040378d521a9c28e834107b100d62938436806300d40668341019a1a9435186a714b2029c0188533124a00dc17c82f502960762018c0cd006e1a9435182f905ea2b84099884d021229dc0ec803111962492018c037006a00c435286a305f2) (ReplayFast.packedGroup 6 0x22d60fa81ac915707ac2d08598909b09840d8483d84c2374240ec6210dd21e5c304481b8552079240bc7670f81204e1248dd08fef0a5411547bf86261ee61b187ad865e1eae1c0830a8f470d0c005803a8f330e1c1b1479581ca04fa3c9c0151b851e2611781888f0f0e8418c43dd829e0382104c3dd0411050e0ba81428f0700cc6c6477b8066350a3b4c04d102d041e22481068ebb05cc68e47278432366a2a6c6a70a9918a634f8628829305cc0a446858d361a12343c69b0d0d1a0e34d86828c4f1a7c31340b782ee02da081c175020519ce34e86728e031da438046cf8e4e1b3a363c7270d8d1bbe3ae86ee8d9b1d7436646c58eba1b12391c7a30e4503463df80d08ef31e243ca47758f321e0a365c7990d951d8e3d6877a8d871eb436147618f561e4a397c7ab0ef1140e3ba850289c71d8c27146e38ec2138a16fc72f05bd034637180d08eef1aa401986a30b2905860b88160816b05dc05a43d989a60f6221bc6a3086d02ce0bb80b28edf00546db43a580660e923b6c0331af51dae0bd8dae8eaf05e46d647558af223da063c17f018d03160bf80c4819705fc06540c982fe03220abc17b02ad16be35485ae8b5b1aa42d645ab8d5216aa33ec6a50cf918de35386368d2f1a8c34b46358d4e18d2319c6a70c6518c635386308c5f1a9c317416d82f205b234ac6a30d291a4e35186928d231a8c348467b8d4a19ea33cc6a50cf119de35286768ceb1a9433a4737800e272238bc7a30e2d1cc616f84e30ed61cc2394c72905bd1cce16f87330e611c7629183c300220cb2387c043017201da379c1b70339028602480a08dcb10a42358d168daf168c2be83cf8a06266c3c343c983e23242100c3cf09d20f220fdc1fb05ca0802356c74706cd181e18a85c59a061c122bfc76d0a05130e32f846512d1129e6898366881f17042e289b4833f140c3b787ad0e6e1c3c18c8579033d0c8e01986a70d46373218ec0330a150ade35286a3109908d601986a70d46185c30a8249084e1bea0d3cd69033d06963ae86d682bb16e4106403382ba08d401981a7000500ce0ae823505f20bd4019851d0ea900ce18e88cb0de60c7446c84eb09fa01f41e682e905f207fc0d2815d046a142417a8323102e103c15b852f00661c72207c5090d4a1a8c14a866086471bcc18e88d909d613f403e83cd05d20be40ff83230d7624aa191c2ef05d2207414b822b02ba06342ac431d82ba146429288aa85f71cb458b415d82ba147c58b815d081e14ac27584fd0de601f429283cd09861cb20aec2fb05f20ba4379807d03ee0694284831d0a46147429388d915e62d4c6de815d0dca2d5218ec2fb034a1bcc03e82350a121a9435184fd09d60c741e68323102e0adc245865e856f13ac27e86f300fa0f3435182f905d207dc46c87e713221a944c784a70a360adc59344a791de2bca15bc4eb09fa1bcc03e83cd0d4e263434c87f70eee23b42538987044603b44b382b710790c8e379831d11b213ac27e807d079a0be417481f70d4a1a8c17783230f72206c14b851b045a09244658991131e25d4253863f16c1130e45a8b02894f1a943518991131e25d4476863f15fa1bec59b4323834a14241918dbd15dd0c8e379831d0fce13ac27e807d079a206c28d8b1d09862c9a18ec2fb0a322c5a17dc2f905d21bcc03e81f7046a0bec29188d906450bee0d282f905d21bcc03e81f7046a142427e84eb05f60c741e688d911ca239a18ec31d0a422c9a17dc52f10361bcc03e857f0f720bea18ec5ef0a5e0be417486f300fa07dc11a8509063a129c46c83230a590c7617c82e90de601f40fb86070d5a148c18e88d90eb51ab63dc82fb034a0c862448d5085f714bc17c82e90de601f40fb823505f613f41778da7052e1d5c59583211a72032a190c75b0d4e204c35685310a6a0c82356c8130e561a9c35286ad11811c562d18b30881f14ac28f823509fa13e420746ad8d5a14cc31f89008dcb09240cf87150e4e1b92478c6210c111cb6354872d11e214dc29989fa91e31aa43538a330a6a27f2477c6f30fce06942848dbd0d4e1a8c2968b2f169e2d5459d863d06ce1d1c3d687370e1e0c64697842704921862474c1b9033905760d2843902b923963f3881789120dfa3fbc96f0eef1a9c35189910bf22632372c7770dc91ee60d285090f631a9435184870cbd1e6e3c4879a8f231e243d84321914201fc3fb41a586420694295851d11550c8637981a50a56148c46c832100fa0ba417c81ff0a4e147411a8509102e1ee447288ef16a6239c1d18b4106fe1e4447448ef834a147429585270de601f417482f90a4607fc19088d9102e1ee447888e58d4e1a8c5798afb11ce23bc47248e9902e1bcc0d2852b0a46236403e82e905f207fc293851d046a23a4478832316a5239e35486a711ce2634299898a91e31ee440b86f3034a14ac29188d90642109c03e82e905f207fc35386a302ba092469787150e4e1ddc47688ef120e2692477c6a90d4e17dc2ba899e91db1a9c35189910bee2632474c6a70d462bcc57d8afd0d02239605389a50a6623ba3dcc6f3034a14ac29188d900fa0ba417c81ff0a3a0c743dc48178de60694295852311b201f417482f903fe147411a8b4f06471d6c19180028643069429582f90a3a08d417a875506411e46246809a86431bcc0d2852b0a46236403e82e905f2)))) (q (q (ReplayFast.packedGroup 6 0xf0c2ad81f70b2d1116198832f0066005c19484fd09d61eb42c78b090f5a0cc41978033002e0ca41e181eb073214c458e830b070211123d6ca2b06611a162fc86848b1f0f2c2c7850a8f572b740ee8a908ebf13cc17780430092055a35fcab71a1229e22f8c6a90d4a28d42e087b686630c8c095832f06622d841868621084a2d7a198c6a5093a1194351865f160614c4053855b066217dc31084fd09d60f1435484f916122c74590839f0d7e1104514433189fa13ac1e28531014e1274262844b02561aa4352869914c22d0459a8b591a5a0cc468d8a350702127c2228767057e1f04342449d8a62029c24e85f106462c9a393c52f00661bc41948dbb0eb51bc601982f905ea1bc224ec32f0f56349c24e46f186521aae00589bc893b0cbc1868ad1081600cc35386a30c422d0430a842708322ce469a83fe82570cbc4aa80a7025618f431d86690f5a0c34212849c8c930044194449d9a4e2cfa24dc7270de104ae4aa80a70c721aa435386a50d3213cc2758a5308961aac2478a4b0c82192426288a70afe27ac08887810ad615b41ea849d09362264095875f11b5126e0b982a100b2126a3afc17105821d7a393cde502c11aae4aa852f065e1b9c393832f06161bdc1c086ab0afd258e0028db28e4f1a943548639065e00cc35386a30c2a142c2b0872713d619245258aa706191c9e35380330d46185c01a82f905ea0bbc17482971346088c0e881d7032a07946e18d090e4e0e924aac9ef0a62159433489630c7a2c8431c86a709e613ac17c82ef1a4607844aa86bf091d258e35386a305f20bbc4b181e1158b348c5904a73802a0ca2302c6810c09293e0198ac5103d191e0198399158a191a4f7ca730a6218e4197852f0d4e1a9427984eb0a6a2bdc0ed830d13de123c527846b162127be20586bf13de1bdc2bf87610b9e2c824f7c63900661a9c35286a305f20bd430a8617154e293c32489ef0446268c0ca81d095ef1a9c352863900661a8c3d585710eea0c3451786410dee293c553861495df1d842bf4acf831a0782539c32f159e29cc298832f0ee61de4186840b0b9e2b462128b3e94e716f42da8a72959f19a459f8acd884a0c32565caf701362d7a526c5b5149924860db819a8a6b0cbc35386a50dce14d42988920958b07fc1944abb8b6616dc5a9803516892ac62d98502954f13cc2758401091d2a7e0db81851abe066a54bc6b30efd2a166f7816d04c23522540c24914f708bc1144a778cc2197c14a849094e72ce435f8b3e94bb363c001877703fd1bde2da86f6945b28b458e46f78b7216f437b4a5980661aa435182f905d207e40fb83bf0b2926664cc861494af18843024a5580661aa435183b70b29294639d8314949b00cc35386a30b7237ac5ae41ff85f20ba4008801703fd29263b68b2691e316cc4784a4783e2066a521c00b065529065218b61006a2d2c2db8a40948716cc520cd2316bd28fe024816701391b8e3da86e2947b153c58b49c7938e14fa40fc6470d521a9c351881e947715d44d04a378f361dca4bcc4fd09e604ca4bac97912e925ee21f832c92f31aa4351897912f528c6019899491e70be417a82ef05d223cc6bb4a2d96561a0459349798aea25e2515c03304c22802512c0a50fdd287e6eb818494331ba43b1853e8ef71f9c3bd4a179a9e0d8a50acb2b164216d427049a587460e7c557499f85f20bd417782e916062ab46bb877b91b21dea363c6c70e791b760078d548d6f1aa435186b6816b02d413a844f0dba1d9408249518272000a499c9a316a5191e2bc86a90d4e1a8c4cf857513491906320864700611ade4a886b7126525462bc86a90d46252c2bb89508eb71d6c2bc872c8677003c19d484385f2210a508c27b0c69283600080c9018e087401f4a0b82ae0ac406f4a0789720aac0ab48c9895a1252444c8c9022a2222500c017036127fe0fd81fd002e084c0d749fd8b4626442b749f98c4214ea2a9c32f0aa527c6214831893db09840d449e9885224c23a6c39f06c51b3e367874c93cf196c11649dd84320792108c2af04220bf24edc523065126be3338661096226ba4ebca97152a0bf24eac6210a7d174631085d093a70fac6ce49d1945e140c3a4873b0f71273608480de9397076c0c849c988520c5a1f2c3e50651271e1978427065527161b185670b0127062828328937311946a8495f875e257a4dbc6650cc20b3c21b49b58cce197c156867c935f0acc33e49a984f618ca1a2c3af068a0ca23dcc3a10f71269e1a1832907320d8c1c083088f731ee418a499b8832360a4ccc427062d265e28783410615265621c832a930b0c6421389849327156c28c850a93231e042bf498d88ea1204280498b882a101a4c3c4170809261623284088393147c0e442598a060e8440641c9839209640d74981873e1eda4bfc73b062d25f62ad80aa92e7168c29e49718a1a142a4b3c3551b0525961a1830c92bf0cf419449498a3a0d041944941836a061249ac29f1261248e28e892292630e7c18c492f873e0c4a492c32f0816360a491c3410655245e205830e922b156c488c519121b143c2854909821200fa483c1b51a61089e143822691ff0ccc18b45d38c42174a47ec3a11a2a0d8a47cc28f045523de1cc87b691df145c0ca48ed88c6037a02fc0a500bd239e11787f691cb091c3fb48cb83760612460c1b30309) (q (ReplayFast.packedGroup 6 0x18e42b983230709131601886a90d4a28ec4c7439d814e158c01842b7873a0adc595439d831e34ea1cdcd331a5d0ade28382b6870b2c74516833b014e14343a0433b965628b44678b20857f1e344ba418f857e063c198c04b1a1d0c4e023838f06f50afe15f85070d5213f400a800d002629643c142bf86620c4c06b82bf00050cc628387b105de0ba41158df1052d0afe1ba8406831f141c3d884eb05de0ba43b4818f02da0a5c115822d057e03b4189c2ef0832000c20380dd008e1daa15fc40501ae03e20c7c5070f620ba41778769052e08b400080f506f60c14202406f8c1215cc1ae806f09fa13ac1e285a30d521a9c35282f905de28d451985c70b8217245138a2f13620c0c445872d1b2a063c0f581e10d6e0c142b48a0e828f13f41c084eb07961aa435283630e8a1e0415f85a3014e28d42f8856f0f6e2c8431d8513028d0afe15f82d98a1e2c5a15fc38100661aa43538b17006e153c581832f0661051e27e84eb07960be417481fd01660b640a3806b00661a9c35286bb11b2005c0d681b3057e0e0417f83630e8e1d8c4b988de857f0be417481fd09fa13ac1e586bb03b62c742a085690ea9070e27e84f305f20bbc0f2839715220e1c2a08b1c828f02cc35486a509fa13ac17c82e9028e0f2c0fe81c30b6616dc15f85a30746349440f42bf96b200d45a341c3838607b61d18b1c83871edc1c283830d521a9434c8a2f0e92222c1b38a5b163a168c40f86d71b2a28d43128623098a0afc0f686710e61051e2228b2a816701ac29780330d521a8c584858f00de02cc58181c30b2a156c1898381028e2cac2da8aad07421382189c313155a0cc61d08a1686271a8c01986a90b2a156c2cd81eb0a5e07d417c82f505de0ba45958d770b6a19a45178d310eea06cc67b89cb0ae1070e58180b3161201ac29784fd09d60e641e38147031b0e0450b4147808613f427c8146816701bc2c78b0900d613f4279839701660e64581814d142d02ce01986a90d46166c2ca81eb0ab602cc0a6c387152102ce29784fd09f205341ad80b30cd22caa059c2f905de079435486a70d4a0bd41748a21128e287429987ab1656070c2da8d311aed01be2c78b0900d613f427984eb078a01bc1cb807196060be417781e5163a0e7c102854080df13f427583c50b1e2c24035852f0d521a9c35284f900a206341ad830b07022c0c1988a5f06260e6c1d0839d09920cec50485650cde24fc038806f110a204405986db1aa61d7219dc52f09fa13e41ad8a5f06160e04189839b073a13241d08ab700861a94310853316b2170c480833b1aa9170e01986a70d4617043748d031331132635486a70d4a1a640538a05140619a433786210c46205c341418d8bfa2c0c00c82050c8e1a9c35282f905de13242b38563129e28e40f08533121e06344d983150b860a7a264c0330d521a9c35286a3146628d431085c116b228bc37487491a06185421387be840b0e141c186a90d4e1a9434c82f905de168c1cf80a7146628d431286230ad2172433885c1129626c451786e903c206344458d03121636544978205057e132452d87308bfb17f438a8b310be20e8c6848aae8be31aa435385f08bfb00642fe83130c8f0e8435f431380661a9c35187b706c616cc3a38b591a06185421383128bfb1aa435385a3073e17c62f88a328b1f342c59043318b460e7c4fd414d8d521a9c35282f905de27cc4fb89f506621724299893b029a26b2198c6a90d4a27cc2b289f6829b2b3c47d412b9b7a14d2035c06b09fa0cc4275812b0066142c2ad83c5029a13cc17c82e9165a2cf4199881f14ea17f468d406b866213f4275812b0066142c2ad83c5029a0cbc35486a700d628cc3238b310666163a323c6a70d5228cc304c39f160501ae27e833109d604ac019850b0ab60f140a6832f0e2a0ccc2c785a300d517f60fe8d09072d01ae35286a7147213f42798a790aca0c2c69c894d00d60e5a2c7c4fd09e61f9c1cf8ab714f200146aa8397061514d635286a309e613ac53b412b82562caa198c12b06622caa19ac01706550cc62228b1d065e053419883348a63268c593433596220cd4524449f85f20bd417782e91aed0cd62dd849c866311140a6832f06620cd458e849d806613f427582f905ea0bbc17485a30c8e293c1e58a2f0dd2004444587630f2e0cac6ca853b084e07ac0d98609035a06646bb44458066358a19ac035164d0cc601a814d065e00cc27e84eb0662142c2ad8b59149e0f2c008899486630cbc29782f905ea0cc4355832f14610cc639585fd08721be216cc52f0de21cb20a6c14d088a0cc429880a7093a1314095832f0a5e1a6417c82f50b1e298c5208afd066a075c53f8535093e0b6219acb430066002c19a88f70651163e23286a50d46198c3b6829501362bec691862115950cd61c082dc85b30834359844b0a6e0cd43b38d31033a1f0415f8684854707c4698414d888a14bc17c82f503a20cc429b8531065e00cc35486a309fa053419487270e5a00440058dbb0196166c47586f50fe905360958531088a14bc17c82f503a214dc35482ef03c22384595853505461eac19880a7065e00cc27e84eb05d2163c1e581f90022010c475832b057e080c16c80b902990b6652d849d0a6a127c29880a7098a14dc22586a90d3229c419a873105b209d441c458f80661aa435182f905d2) (ReplayFast.packedGroup 6 0x13ac0b183c7078a00bc17c82ef093e20fc0fa809903c2355451f84fd09e60e5c31c8b090d4a13ac17782e9052e125405885df0c56172a16cc20509fa13ac0b183c7005e0be417a82ef05d235dc41f8d550f5508160b1806d01662bcc27e84eb078a0f1c017803303ea21320b1c163031d068e2ad8776831f01b40c7416385f20bd417782e91aee01b435480330d4e153c1978b090d46058c2cd87770ab607d45818aad0742342c50a416380da1aa401986a70a9e0cbc584806d16062c741cf8d0b062a2c8468186e90b6614c2017cb0900da00cc35486a705f20bd417782e90002081400a80b3160635dc58b800f0aa220fc0b1802f155a068c0f083a1074a070c58e814700ed081600a800d16061a9c354803300da08142a881970f662ab41d2877a840b01b400a818f81662c5a0a6c5b90a0502666aa887680df279408a889480db15c4036814d008a000c28386a90d4600cc03785970b2a063c27e84eb1b7602641e3414d85b208145608b2b08e2144c0a68b2085b301b40c786a90d4a13cc27582f905de0ba41c0839d0a2e144c0f08b2105b22cac3348301092a0a5c56084711496159c2e5430185de0be428b81e109f10b6628386a50d46197c3308205008a04c403c406d8a0e1a8c03686a50cc20a54102c6a30d4a141c32f86a9006601bc2ca818f09e613ac17c82f505de0ba404d8491150a35da0a6c5b51a4d01c635486a50b4d01b60a68517031e13f4279839700e201b4595407185de0be40f486a50f56251a036c18f09fa13cc1cb806d0c7601c20ffc7810e8901c6351850700661aa403788f70b2901be28b806f03fe15144df830100660be417a82ef05d207640e881e100e20d8c3d5407180de07fc2a2818f05de0be40f082f503b20c04038870f066e2c72038c4fd00de07fc2a283850a26063c27583c505de0be40f082f503a20c0419780330d4e1a8c03886b70342185c03884fd09d60f1417782f903c21aa435382d9040a2cec59f8b410b4618844ad4205870e2a6454e8205152501c627e84eb078a2cf45a7807116ad0e160ff806f0a8a0bd417c834303b10d8e38781fd10990d7e13080f680df063c0378b08866f13f427582f905d20f2c0fe86b680df143c0374303830a0d8c17dc74b0e110b6627e84eb078a33e42a0406f8a26145c0ff82f905ea074416c806f16a216cc499406f964207fc17c82f503a20b64526838503b200240c7850700661a9435184fd09d616dc2d989a316922d84037865f0de20cac00183cb0802010c4bc42d983fe063c27e84eb05b22b8c5728ae100de1bc41cc83cb05f20bd417782e90f6e0e1c543804310850b6658e82d90f56140c3a581ff05f20bd40e881d9001200cc6e18b21162e2b0403789a7019e106458842d98afe34a446081ff83fe0b6458e41ff860607fc17d8311031e00cc35486a70d4a1a8c27e84eb14a628d448e83cb04e601f4008840f0bde185418d8a050dce112c31487a50bda0cdc1af8a1c866f0f5419b440f89fa063c27586a50d520c0c0ff8a3507960bec28b801100fa063c35486a505f20bbc1af8a1d081e01441c381e915be07744ae440f802201f435286a9123a1a9c52980310a1e103c1a1831b148a19bc2fb8ae7037629f2207c50f00221b9c331435f831e13f427983970602014428786e70cdd0c0e17d8517031e2c7435486a70a1e144c181835f15be2cec59f8669168617f429a8b410c42246c323849c86bf144c59082fb03fe0c0c3348b2b0a0e1a943518661052a1a8c35285070cc2197c0c7803309e613ac248809b006a103c2d9835f0be22bea207c6a30d4a141c261435f8d521a9c20743038a26143c0ff82fb031e2c7428386a50d46168c2b18b3b16a219a455d8b550cbe11941af41ff85f62c7401983990c4a0e8c28781ff0606168c3028ab506021922181c1ff0a26143c312839905f6145c019857900220ca41808303068615a46aa855916a22a641c385328ab31aa42ac8d550ce21eac1c389448ad31aa448285690ab223822bcc1ff0a26143c58e862507460e6417d85170d521a9c5518ab51572182418183430c4629aa0ffc50f163a18941d1857907320bec28b850700661aa435282f905d200c4262857503fe24741948301068628741c3866f14ba19c402181fc8ce32a240dd8a688cdf2ad4331cd551531138e6c484e28c4b2c742bc839905f6145c0c780330d521a9456f8625006213142ba81ff123a0ca4323c18f0a1e0d0c59d81bb14e918960c7851715be0e6417d8b1d0d521a9c287851316762cfc2d1860906060d0c53a86238376226c48d460980660ca40ff875a8c0b15d43c245fd8b6e16cc59c803516810bee0c78b1d19f2063c27e84eb078a2c7435486a505f60b6451a42fb8a2e0bbc17c81e1031e13f427583c5163a17f42b485410602143c17d45fd8a2e0bbc17c81e1031e13f427583c5163a1aa44a582d98b460b621e7c71f0b720f3a2f8c2230b87005c0d745c18b7228dc302458f8e5e15fa2b8c18f16110d7e358835e8a6b141c0c780350a6914ce35486a71436171c50944f9808a053c03c43858a0e0e142898b56870b16dc2d985b5168e2d645ad89a31b7a2bd215bc9910ae1063e28382b714aa2c0c35180330d5216541cc818f0b2e29644d188dd164e0c6439d83850b76140a15bc2b71639132602387a0870b063c58842b7856e))) (q (ReplayFast.packedGroup 6 0x1b231dc17902f618f4031c063117d18ae146822a8c4b12cc0ab46238d260a0c34b44218502177431b441d883a108404d460986560f8c196460586fa0f841bf45fd8ec61c122fbc343148517c61158277045917b61c783788bcb157c4da435f858606541af8a2285fb0f84065840905fa101a2efc4111b051746209842f0805172e2ae837e8b4f146c4864597945e222c6ca458383ba06122bdc68b1b9515e607b80fb002a1102251c17f02f200441dc809e893705e40be84a2856f19a42da82b68293126c0a4457782061d9435c457583b606222b8c17f02fa06cc00d804114cd15a632c86948acf09f413b81ae8ac70d2c005832883cf08a4153822c83c7078c17581e687a3083c1ef83d08ac3114c22041a184f2084c0d081d68ab3156411682c702da154621a85508ab30b34079816d0aa3135c204454d871e1b622a2c509036206bc114822d058a084c13e82410069150622c845106550f2e27284f1079514d625984928a67012c1dc837a8a630cb42cc859b0ab608121f2c5b107ca3672280c00f0a4a22d227ec55d077e0dea279c4550c5d13ae28b8192898b12c433d44c38b2a085e2cf82171b390e76268839c893f168c2b7449d8dc619ca225c45f0c6d1116007852503ea06c2207c4b501350f5e21f80fc87ab14ac50043c589a6136420443a5890e10221cec45301510e161d1836686d70e3419f809a86c70b0c1afc279055308641548034867705e40be835e866f05ec0be8d74833f149c0cf432382f605f406e431d862a0c6e39d877c86070fbc2d54301800e370a17ec45105f3136404d42f58a421a2c30a42ef84ca279c30c42e9890e0df216cccfb1a060c5c2fd819c857f18444d4429988aa18d2141c55b0a3225c211ac43b08090846141854c840b136c16786130d25070e0dc853f152e06720d1c9710cf905560aa80da833f00544bd416389ba1d5a0a3c4630c6d04ae2438406819712bc25a8406817301e403a821b019500be0178210816700bc4c640a9805e0f5a053c02f053102860178d90813700bc2804035805e0bf2018c6030b0500be01780310abe00d204cc7010e4901b603788d680c7045c44040338aba142a018c02f00da00cc01880630a15025e11785d4806f0e0415b40319656025c01886690c7a029c3c585a300da00cc35486a70d4a2c8458b85e305fe153a018c573006e00bc01986a70d460be417a82ef05d200c451686150c2e109c12480990eaa268c6bb88f30772067c58140998ae600c4516806d00661aa435386a505f20ba405081f9013226841cc85a3013628f2050c6a700661a8c2b980311bd628b204dc0330d461a9c30a857305f20bd417782e903f235dc04c823506362c0a04cc7550989025e036802f0066142c2b986a305f20bbc191833b145a348c05380310f1607842b2836f12b100de59586a700661a8c37b86170c8616d4320802f00da268c28586af158a01b4019850b05de0be40f086a70d4a00dc04b82bf044617945904097805e018e2ae8b1c806f00bc1b58373006d013e1c78338806b01b418e402f805e00d4595402f814200bc584806d09e613ac17c82f505de0ba4001804f008601240f28063070e02a418784190922275c236803680c701b404c8033005e000c02780490a160be4177804303ca1d7c05080630ede33fc04b865d02562b02031c02f0006013c02482f905de010c0f280a1161213cc2758491028d013e05c802f0006028401984fd09d60be417483cb03fa02cc04d804f00c61e2c2bb85751306158c26240b381321e4c0b1404f80660be417481fd005e026c0278063909a2bd2027c04f05d213ac17c81fd09fa0f2c05980631559051e01b8cfd158102860d180a1028e2ab20d1c4fd09e60e5c0e181a2828f2c240a38b1c83db133c16087bc828f0e8c0a341c3805e13f42758d5501720f2a0c7c6e90ec625ca0b1c4fd09d60f2c5568b0903da070a095c6a90d4a04ac35a86a90d4a22242b288c7022a221a095c93710ce045445240b980da1112059cb0907462ab2058c0b90075028601784fd09e635541cb407188d6349a01bc6a90d4a00dc4a189570ac6254a01bc1db0d521a944ce8070806b026401b80350dbe0282035c1b9033500d604c80a1006a2c5c036806b0b6a19a459386210dd21dcc3b187790a7e17440d9822f03261a9c35282f905de078456e818312c102865848b110b7a11ac04c802f161201b401980a10816349c1c0830e814334d41ff8427065a0e644b4409980da02cc58b812b014202640cb806d00661aa435384f309d60be417485510a9e02c40d9832f092a058c0f581f91606066c389873b062e109c6e2818f0812200a0c7c6f71a61058e05086a900661a8c0b183990b36158448641639612028409580b100da1aa401986a70a9e0cbc5818b2b15820c5423884a6825702640cb806d0d521a8c27e84eb05f20ba41e381f70b36063c0b1899e81430264050855b0255028610280990136065c27e84eb05f20ba41e281f90141081604c819700da13f427583c70346063c581877b1559058e58489a50fce2ada058c049005e000a04cc4fd09d60be417a82ef05d2058c1e283c70132156c6f78d768133026416c86a70d5200cc03682050aa206cc27e84eb02c60f1c1cc802f16122bf441f8ae91aaa15ec181409985b201b435480330d4e08142a7855109fa) (q (ReplayFast.packedGroup 6 0x61a1e9c7750e0d0f46334864e878b09946e8438b858600d2136c38b04d90e46161839086d714141b54391858a0f521b5c42b0a8210121afc0130212042c07681af0362084c0ec42f986fe181417c434b8d16197a0e3c009038e06ba1a4c17d02f6036a1a2c267035d0cd6258867485fb0f141e342f18cfe1932174c32f02850b7e236836485b7098c11442d9802a0d24219832a85af12b425a837c85ab10bc20984048583011c1d5838b06f50afe07682288347121c0d182fd06fd0a9622d8404853b12b404d428b80160d2c1954289887e005419542838492187c30d426f876e067a136c391013509a61ce837e8423148c298420f8a2a0d7a105c33d06d508262d985d2840f113410441ed8ab635aa0eac5131599074e0ea82f103a507a62ad857a83930d442ef41bd808e17b20d1c55f05d10686291834482c7002c13741038026040a037c2c900dd057e22d842082b7005424d41478096128a0a2c51d0ac5050e2958334824b0a140a3412388aa0afa08fc5170615047600981c882370b6429f411987ce032208ac3a703e21bea083c49909ca125a082c00102121cdc0b180f6820714a413381b0816f099411440b5896219e2057c5090a0a0e2418583e306f501be32d84d50d29018e023837c803705e40bd813f00362afa00ec2ed05ee0cdc0f0401b803a049400d401d803605e40bd801d0236215a00ec121003705e40bd81151172006c4f0801d05820af4057810512ed00760bd811510f605e445c84ff05ee006c4f085af1b3a02d403782a5095615cc0be8841003a278c2278275016e05fc407806302de040c05784cf0d0e1f043e187670e660f4c10389d90b1625da081c4ff05ee16bc0bf880f02f222e40b781050b0e25dc4ec8207099a0f4c39840b585da13d433d82830cf9006e0be8115108200744f1844f04ea02dc0bd887b02fe203c0bc88b902de0bb427a82f7041e0f7c081806f0cf619f405a8107053a0a840a289ab12721d6400d8acf11e902d60be884102fe203c0bc88b902f60b040ad82bd057602bc05a89771376047400c801b034223d2083c20f0aed040e107844f04ea0a94081815f0aed040e25583df0285007605b811502fa21040bd887b02fe203c0bc88b900c613ec179816f05da13d408f801d04e209a413688f5137626ac2a4811913c202bc1ef84cf020619f4319821100de17bc4e784ab089a07b2081c17d108205ec43d8179117205bc2df85dd0bb2277c03784a50892127205bc11502f222e4031817b05da13fc27a82f70d421a6c34e8a6513c202bc03786530b5e36742c281a2803b0454144811f024605f4420817b10f605fc40781791172018c27d82f302de0bb427a82f705be365c35c86e10dd600743da8717139e040c47a801b020e277c105867d0c6e01bc2978547037a27840c083df0aca02dc49c805103d1040e08a8289023e048c0318102851305e445c817b05820aec05781191375047e0bd811510f605e445c82ed09ea0a7415289ab023e01ba081c17d108205ec43d817f101e05e445c84fb02de0b7c6cb86eb0f6a00744e782110416277c2248102803b1bac226801c841716fc2eb806f095619ca091c17f101e082c10788f50a92278208fc5d90cf9046627d84ed05e60b9c30686350c4626a2082c4ff05ee16242d7401d803a041208ac1190229047627682e70ca60b54311411582f205ec08f885a80db1ca4390824e80c713b40bc82e702fa18e4036869300c6183430580fa80c701b427a82ed0c7219ec0bc817b022a018c091811d0c8a217a031c63909da0b9c34985ef0d2a05fc0bd83d10512018c16b81170fb20f7c1e9887d0b0e21e2031c28b089e09d427a82ed0c7219ec031869d08d2119c0bf816f02f613fc17b84e30ece14bc3d38d9d0c4e19ac39882db022e1f64107887c85b705fc0bc87e5041e22ea144c4f505da18e433d8063051613b417386950d2617bc16d828887a305e40bd88bd022e21fa031c17902f6018a16dc17f02f60b5c08b82bd0fb221b41ef858910f90b5e0bf81790fca0f7c1e988bb0b0e22da145c17902f605f4411811710590a2616b82db08d2119c0b7844f0ece1e9c26541158c7213b4173806d0d2617bc27a82ed0cf613fc17b817d07a23674314811513ca21044f18275089e164c3768102822b05fc0bc816f05120a2c31e811511aa235c3f5861311a518a60bf816f02f605f443d889511261f7c413889105120a2c309c69d04ea113c10787330b271ea4265c6690c4d0f4631c84ed05ce01b434985ef0d2a13d4176867b02f205ec297863b05120a2c32083d11126045446a43d18c7a17bc0bf816f02f61a7c13a844f0c521e743d287a90e421af4399864309c60f4408a84cd09961f7c446888f049e081c2c9861310d50f462b9817f02f21fac1e8820711a6162445646438ae605fc0bc8643022a1fac1e883d311a6161c46646438ae605fc0bd87df07a20f4c44885871119190627a82ed0c7219ec0bc817b0c8219b444a4641822a12ac46b463d82f205ec0be8833022a209a271c69f04ea113c27186288c7715cc0bf817902de05ec0be88b9101e279443d884113c61a742558275089e18a43d287a70d7a0f444f0858713b213341e987668a9313fc17b85491b3901b60bc817b015e13d417686390cf601b431d8179117205ec089887a80db05e40bd864b0c7e) (ReplayFast.packedGroup 6 0x359c0cd40858682360a040c5b31a4d015e0bc817d0bd101560bf81790ba2015402b80590fc602143fc405782fe05e40bd87d5010a1f4202ac17902f6015c040805510a1174630680550ba118360bf817b0ffa01643ed45e984ca03da2e8c17902f621c403f88588b93001c01d45c792de200404088a88b370bcc17682f705ce07c46bb44bf874e0c621dfc5bd0b3907e61df81f88973318c0678bf888bb107c211809a87af00541eb44378432075a210c0050159104e164829687ef13c41ad43f388b623b20e5c4250a2617a2061c21303620b4401a40418a2e072c061804086c70b1c306430189d60aa40ca42cd89aa10220d5c52903550ac6294826304250a9633b867d08ea12dc20342998c6a0a641524213835e084c0d842778d2e10dc26d840884bf115c22e8404848b33d4311821588aa1082102c045008e12520b7c2cd01f904be00380f6824f08542cd4123825205b2087c12f000503ce28b819081b3369450340bf897e19f2030c3f3048900b60848061000e00b458580cf157a091c06d8da50455018658f802d161602fc205810901be037413b82b112ce2c4c03082651645030e10d819080c304240ba817702e217bc3188621106a1f3c0798d39108e01843b583f7109102fe0168b0b02ea05cc0b7817104ca095412f8b23018602fc084823f006a087408780f3105e0364410410f82ea05cc0b18aff0852209406c8844818704241328b23005a2c2c0ba817702e21f1c07987cd0f4610a457f40bf84ca097c12a8b1f000e00b4585816f0212037c06d80bf0972043c01a8157018608743fb803f0cf211644d4809b02d20812087c1510183033c55e40bf82aa02fa05ac0471a7100b601680b5047208fc0608109021e03643128406821f05d40b9816f02ee05c441087c5059a156405d8034818305d40b981711a1215640608109104103060ba817702e2006406987c700c2190205ac9cd005a02d411582c302e605c420d8b1f018210240918301055a171c0ba8171021e03540938828821f05cc0b7817702e2036c3e8810f017d030611585c906c6104c0ba816f02ee05c415580d5052e1f1c06080b286c705cc0b883628b9305c40b9822b0b8f281c1b1c12710a502d611580f30ab210146848a070212036a016c0b5045618ac3fb802d02ca1024203898b163e048c33c80f3060305cc0b8820501aa214c42f85c910b908160ba81711afe20a205ac17502e208fc1238223163e060c24580b516520c0410280d901a6101441788370246171c41a420582ea05cc0b8882110ae217c06b863f080a08144304301826a34e20c1c2230812101c06c80f3027d049e117816f024e2b6428b8362826303a4001402d82e605dc0b88139026204dc00180db005a1f42093c22f04520924115817502ee02dc1308b2315d6060c0ce871319f61b14377802314da049c3fb8b290b721ba2093c22904560a1c0ba817302de05dc0b88abd024e11940848409080e18e42e8898b01b603cc04d8a0701821f1a0c1c22f0366060c0da8a6d000e0c04320810901b600e406f8061140d0c0605b8b2302e605dc3fb830116522a342dc805b0d9628ba320cd3914d90e2e13b838a84af095c11c82288c7b036c06f84b902ad0d8e114822b03260d8c0ca463b836a35821abc0c3039a0d5c020446f88de30245ff846b17f911be641847108de31da31cc43508110be616b82f88c53099430e4627846a10ec1328883016d09fe129801304fe08a2311c2630a52187213fc25504fe03da309c13b0c1b0b34116460b897e055a2f6c01313d9091611080c8841f0914114820f0455178620285130ba5177e6e882950f290f9e03a83e7012602e22eec2f503da359413d850f0c6d0be622882f88697156c1a545d9895a1144268809a8ba7174c18645d7829e01d22e9c30f073a101a207c30d0616114420745af871e0c2a2d6c1dd0311164e0268bf884230114108437987c60de2215c4510855068e2af81a28b1716cc52b457b8a1a15ea0fac00f03e902c600280b085b3147416c42c18aba0b02145c51d05150a2629382888677004c19d4589809a302a2c3c01101590f960a7813a843f087c1f24553836e287a1dcc3b71b8d051e02583b90022051a2a4c5490aa516166ca889d0629154e6818cfb062a154c0cd43df845e0f7a1f5c3eb043e16ba2c0c55d1ad515ee31685e28aef1df429f446d88da0d9a2b7c4db0d21154e0d985528acb00fc01d8563843a07422a4c5a10b01145628a85bd0b76338a1f4cc4b0b7614c21e9c3d30309051e194814706590de627884e907d2124c1bc42698c5a17a20a3c147077209a4299421184da026c23d8378805f159c01741f5878607d41088444850317ac2f18281053110ce2af84328a8f157c2854531986e16e461c4515999a16e466744e5887e1c72271c505087e186a05fc0bf006911262f08660886710cc2418479089110ce1bf843306f910c6218832a899f16b41818221043e00f2265c6cf06c912ae13d8636894f0e842538786894b1b3438444a38d16199a24ec21d0231126e28b8c64893307745d644979ae60c52234c22f030d119e283850509850f4e1e9856e842f141c282868b042e07a2227c14f01b91126023826d01360ea41bd4433876a09b2215c00108ae114c06e806100751086140863680e705ec0bf80728357098c0d543df8366))))) (q (q (q (ReplayFast.packedGroup 6 0x1364064412d8a2617ac06f822b04520384156860b025a04c222ec5b30c42286222ac223136d113629585c2818b08740624449825237820f4c68b0ab607a426185a913a50bfe1998607119505ae052802281930c2c18683e103dd010617f81090f4601041f68065019207bc21e800d02120a8401d816b017a07ba220c007121110ce2438d50883b375c0c3440f873e13821f4c0fd024a186a1ecc5030e7626144b44099887202621eaca0b01b9020e0cd8083004d0f4e0a783e68133026420443698212001c28283691b410f46283822308910f1e26983d906120f8c1e3840508e6029a0f2c40903ca101a1d7c1370ab2189a1cec26107a90bae1c382b685cf157c173416d8526199c167822c80870114021816c85c30b8417581fc85a7002c16e8343138108861698692824f0884093438b86a2360a15dc2bb17f104fe09d813f009a123a142c463050a18ca1becc5f03ba2eba1b9ccb10b4632ca1afc1f117bd0b460d882d101ee03fc121835e86df0a9c162803482f3147c00982610a1a05e428540718b7a01c2136c5bd04d90dae0ee83870597168c1e9402f802e14ac0d685c309d603cc165802e86d3159c130823f018603da1b0c467061d0d262dd829f1391077e20b81de86770e9c0f885d0866f148c3b7432588be0c8e1f1809a8603329c0dd8c5685fb115407e42f9880217aa17bc4dd08810bce26e812e85db0ebc04d416f82de05b2173c47906f90aee0ee8baa855310640fc4183891637440c187f6826f189c21d878f026e1022150c10901f10a762ad84a284eb0f841a6830a84e70fa42de853084e31144220426d88d625a2127cc19019e32ba108c0cf18c5051e2af814683f307e4202420f9a9a066a105c3e307de07a2103c2c108f2026a00dc01b041d07e600d85d2805f006c01741f78036103a0f7c01b08b9079600d82f883bf006c2f041d780360e2a0e7c01b0601030e00d80c2838b006c10841a3803610ca0ccc01b034505fe00d826c82fb006c20e417b80360e720bcc01b0a89056e00d82a88293006c10540b3803602ca054c01b0151029e00d80a68143006c0504117803636c204dc01b013500d600d80348133005400d8505065a134c304840506d60a72039c01b013e252403980010131027e19e838906f60c2c00089c0813317641bf407f885223f203dc4a500bd01ce28e832480b3000401d40578b6a0f4202ac70b08d1014e02584fc804b0e845284021836a37040ce401f836a061a00ec3a308d9006e00f801b02f205f400e800100a603da00ec021003a01cc547402182f205f4010800d01ee007c029801a80432aac0108337003a007c179817f02f205ec17682f705ce0cec0fb81cf1aee29bc56d81b5014a1fcc3e987e10fde1fb425082a1022e131c0f7814880430cdc179817f05ee05f400385c900720d5419d81d0803f05fc0bc82f705ce0cec00f8021001a012c0e281f9013d00863118021161a05f40bc842701f2000407d817b004a04ec029c223069100960be8179084e03e400a80fb04ca01ec21480cf1585008619d8aed02fa05e40108249025e29bc0be84fb09da05e401082490af203ec21f8b010676007c0be84fb09da05e401082490af20bdc17381f71556009418c831707320e9c197833300a60bf45a64025849205f427d84ed02f215e400f82f705ce0cec0fb80f7000218942f78a8f004a0cbc19982fd1629009639c86d50e6a1b040bf817b014a009401382710332021c04587d5099a0aec08981610132093a010c33b003e05e40be805504ca015c1eb812f00422aaa029c4ff05ee15742908599121a3672010c2f705ce07dc000862509f60bb427f802106b6146c2d3815b0aba0dcc0f2805900a6166c54d402185ee0b9c0fb80010c4a0bcc17e81d700420c2c19183690a4201642cd8b1a80b305fc0bc85c68043077c27d82f302f60bb417b817d0a26079431b80dd060a008403f886b1076238c4b6892700b215c2010c17f02f605f43fd88090fae1f2440587f100b20a842548021089a09d43dd407f82f205ec0be807f10aa227c451882b116609cc10343238a160dbc18542fd8a36143c0ad830a83bf05fc0bc880712d601fc458415b86de243202ac01f00aa011c312405585ee0bb402a833703bd01560be84fb09da05e42bc82f705ce0cec0fb801f02b637c4001837106ea015455980cf154101560298a95019e2a0a029c17f02f205ec02a851105fa24a4029886e85fb01fc04188c482b70bdc173833b03ee007c0bf817902f6001c07a8aab151e29bc0ad80a50fd21f743ff881900b20da440a415b82fe05ec439880500a624b203dc0cf15a9007e19d846509f613b40bc817b09ea05f400e801f0922123c6e48dd100020124022824904ca03e42208427160e0c8c205807b164a102c232817f02fa2c342dd83ff0e9e33ec19b819d15b606d43d18a6e80f70bdc17381f715e22be45528a8b0b760ffc3a8874906ca0d9c1cc8054803f2c1c0ad801d06761194179817f02f20bb427f82f705ce05f45808d770c620bf40fb8aab074201ec1b0860d0e8e109c6818cfb01f603e418a8249000e0674537801f00421f2a03dc17f02f60e0402a807b151d18c60bc817d001a03e420083228c4b007403945c982fe05f42e4462382f605f420c80dc8c1b0e843c38d1306c108d620c82348bd3147c48645d18116) (q (ReplayFast.packedGroup 6 0x141c4da42178a26143c10b84f70bb90ea63458d6503da0ea430b44a191f208a412980348927040c01a823908f7095411442d785ae1164236c3bd013511262af80aa88630eec04d40b189de115c0588132883b0cfc2184403872a0c2215ac2e303b102fe15a80be87d707c42cb43e78aaa0fac2a743e188e6026a1e9c621138e23c208dc33303721d8c08d43c3836a10721dac4af063e12521d8c1bb030d0ea62ed8214870716cc40e41f9830207e20f4c52103d10dbe02283d2848b098c122436980020f9a042c343010904b6212812c840f120c10342918522184a0e7c517039d0d1600a83b48543001c15042ed8a46257a0e5c24703950ab61e182ec82ef0ab40bb42db895e0f82164c5b30afd09a6316850d0bc60acc13440f78452035c07b428d8842000c01d8047141900ae28e802a84ff07744a0424189b2136c2cf41a985f20dea0b3cc19085230720afc4af09a2026a09fc97f029901be132878f087601bc09f412985b6098c2948128827f08a42048405027e187428d815e82a30054132878f0a4e0b24285409d84c2004c024816704fe04ec1168291006a06a40f9821d013904ee0a8828d027508ee11d824100690cae2af848706ed0c061c389fc85f30c3c18583e303dd0bb600889da85a30674145ca81030d06b600b852b035909d6130821305a200d20dec4850379099e236871e80570d0401540598212016212bc37706f60134249416f82de03e2104c1b5036e2e4a0fcc1f906022e2a0fcc1b5036e2e820fbc4bb0cf505de32b84c482eb05ec268839303ed05ce0098261025d05c6681893082c70ec4008833d064d054e1c4809a828706dc20e413f845a186c30c852100dd04d62de857e825f08a4094c10f0459027e1d4809e823303b406d410f842606c42b3836e8217143c1544103847e23e207fc14f01b503f6025819881cf354424380e7173503d62d98aef0411039e20c8d5103f2101423285130a1e109c5cb8b930b6a1ba43b88cfb0f2e0a1c116824911e2039c5cc40f18a2e090c0ad822881cf230c1168b810492098c3798b888193195c17c40c58a060e9c40640a98b4a0e0c2b540878a0a186c2ed822880bb0eb41bd402b8a1e0cac19482750a1e0a2a011c08700562c2c202802315fe00ac21c8b0a80b70424097402d88a61012011c087004600b40648a8d018a2aa402d830f07020c341a9832f00562c2c0b9817700ba1b246818317062a109c1d08403160a11fc054405b82e605dc28b8ad903ba016c365870714f60622062c0c9151a021c011802b161605cc0bb80c50a2e101c2108ad908ca2c140ee83870996016a064c0e701922aa2073c023010e00b40158b0b080e101411681f908ca109c1438513163e1dc45948279094e2c12064cd09004700ac5858a6d018a143c28b8b1315b206ec6ac8022818b00ac5858419005607e4585408780561064585402b819200b40038d39019e00ac55e87370212112407b402b810e00ac57f80cf157a375455480c507320e9c1d08b19160a01342e5855d090a0dec1c481ee8193021c0158aff02ea05c406480cf157a375455480c507422c146f880ef01ea03a441840d387a60dea064c02b15fe021c0ba817702e2033c55e8dd51ba22aa459484a9160a37c402680c507320e9c58c85cb0aba121423d831306f60e2404d80c7021a1f1c07887cc818b05dc0b880891ae20c6204ac7370212095c1b482f30ac20c32011c17502ee23fc3638022810f00ac57f8429164603142948013068a06cc08181eb04ce109c0ba817702e21cdc07f800314da025455480870da21b0401140c580562bfc2148b2302ea05dc57580c515b2034c53681b500461b0c38280c881a7109c01687368193061c11780b6818b00ac57f842909422c8a060c3c105d9021600585f701920ca2015c015010a030449180fd162609240168a6d018a0cbc015826115d500ae0ba8177037223a46df802a818b248c589817502ee050c57581b911d21c4c362802281830214062802d025e030400a80030f46058c10e834302ce370c506811907da0b4a062c43f164616ec04280cf157a034c21e801502ea05cc0bb8dc3000637c4546844902522c140f780c50f89034e00a817502ee05c43e387931be236cc54680c7160a031619e83ed018a0c2a042c085018103162828a7307320e1c3db4085802a0214073892301ca3744594816902ce039c0b9810d021637c40018b050eae04a409a846b0f1e21d44478b230c6a17ec4494085802a021456c8243021d021600a8dc302e605dc0b88109021e36cc53680d701a602143e88b13018a06ec427410f8fee2ca46e183f502e204246f88db3160a11ac09f80d502a2054c087812d0cf2235c46888af0b9a2c7a09fcdc302e605dc0b880e10fa2216c21180c712a213a409f44a9874209b2252c247016d128e12382288943090c05b449189a212521f9c3f30c5d122e1d3858488db227418c4467819e3062158c4f709cd095e12b800905b614a413182b1045a0dbc0d8432d88121014196860909a612b42a0809a8593149c196861d09be0b242c685688347011c0d141d7854e075a1f0c4d307c2026a161cb6f18320ccc60f428b89b207da0a2c50f0516259c16e814508a212d426c8275013509e6023819882b70b0c0ca819304f2056a1dac43d076a0c9a0d4c1f30351117e1d083148193) (ReplayFast.packedGroup 6 0x306c02180d107ea041c14d806906520574235870b072e0ee61a1800b0a890e5e0e98b7916ea18840db8187123208bc1f9432996fa0c1e1a184da85372fe421880d080ff057423584fb0e1609242a58186807703442dd8bf90086306c1558431007611ac3b98753050201fc5b8428187720ce203fc5bb085204fc49283fe80772df44b38339096a0e046188c1b00fe2f140848d1100760e5a0b8c381067103465fc804301a205c429e8281187230cc61a815d036e1174359832f0536309c0ce833304922dcc69c803f80b61cdc26e803e8537136c00f8b7285030cb4139c4191aa210142178435092a13c406584b30612356c1ad417180862fe4068817104e60b44619424b86aa1102068c50f050216e4183810b186a05743b9857f0e161de43c0866901a22dcc1aa89670672102c1c085cf0ad6187c2d0854e81a32b2456381b5120e13ec4a081870572092c101829b01a21ca2183c2ab050230742dc850f082e05944c3896709a2109c24a80cb060e0cbc00f813f16e10a0628782a9187109060dc826a83d70044015419b873e1b920b8c417130e059423c84908087010c61240f584921442021c17117f2306c02185bb183e03d4374820d036e340c385819b0b0630645d5844b0a6103d60f585bb1846307c37481b70ec61e5c22e832f0336002c19483d3073209243db8229070208bc184840b01e907ae2dd83f50a2625f43748d03033602142b1419b8b761582021c17117f20a0427e84bd183a010c2d98c228087308c60f86e9036e188467d87630a76168c27f8c210492066c6ab855b008607ac12044bd8ac216cc61e8c2d16f206dc19984bd00aa17cc47f428182e202ac2898c1d082e101c2028655050105c66128c1b0aaa0fd42dd82ab0a1e264c0b8456382ce30644988c2082e31ba40b38c1902e230822b0c01f16dd15560858c1c8aa311942138d188a8b1514194454b845e0894143865109e717e4301891909e6244a2a2c39904d915063798b748a7b16cc2dc8c488a6334245e04511845e050a27fc6f3183d13f61968c1c89f706d413543c3845e0f0a27ac3330691103600b802a8477360411d41ad836606b422681eb04921032277c2b70cd20e0448b85d481e303c446144ed836a0834135870b049229ec1d8434186820a22274c43f04fa0542020c51705ba25940208d3889cf0cbc4e4431b86362722164c1871a520b2212ac34304a9138e032805889c310a419988ff06370c6c4ea420f874e07c410744df8b3a09fa155c015005501a628984a3048e093421280df01c20aac18780690261136e39f825580b2110412a873f0e6e016c21e803e886316ec00fc1b50dd215fc67d8d29033a2a0400f406f8812101403782650c4e3594218440f93aa17f40c343638a3e05ca021cd3903ce10646a88d5b00b61dac1b1804286af10bc1b0849302120d5a1f4c50505510b460db82d0865b10e400a832c811f24c41cf884a800b16dc3748d0307d223fc5b58787177e001418b8265065e042402d808f00050fa6213826507d21cdc5b543e984ca109c2db86e91a0616fc2978333062a103c1d08c03177e148400683e889b310a41c1448b875207b21a3c1f109150306005809b01820d1c4ed438d873208821a9c3530719116e290868b05ea116c1d544bd8e7a1acc39a872f037223a42fa853e80d312f40348156899b35340ce435f86be3372265c40107a912ae1998d4100d511b61318529002604ba218c55111910cd633a833513150eae30a84ab0c390cf619e83e3013d0dde2ae8377075610c2053cd570832029c18443e38a0e0c2a08bc3e3022d0eb61d6846c896310e46ab44ad992a07c45eb445980960f245e9402d88b200b224ec4731315086610c881a8163114c22880b0807700141a780bd007511e62898281096205921f0c41508050f46005828c871b0d3c04d432382a6105419583230615054e1c6815280bb012c02e43b9870201c21dbc51705510d8604d80b30c710cee005834312ca035c2b2408f811e00ea10fc54b043d0cde2ae897084df07745d94257999e19a4665422180d622ac19d407380e60edc19b414988fe0f82039c3b70aba05241bb83d106f600041dc84d104ae12b4278826f076e15741bb837b00020ee4268852306520f44039836104421a4c2cc82e50b610f461db85230aba05241bd83770002120c23c83290772114c19e809a867706e429e4149876e148c5398db5087a052217ecba703ba2f1a039c3410a1e0c342ae83b700e50b3e052833a850b18cc14282fc8527141c149822d04560b3c1e889ae889710a43c343d78a86112a10ac2150c2d0a2e14586f283870cbc2204055838614fc124877f00aa08a2048c44100161414194873f00b2024424e42d18afe083469486b305a109f613282a4843b0ec40e8c5c511fd048e283829d0cbd036e11c8034807f04240038059007e087404781d105c609f409180da854b0f5c09284e284f7110402c825584aa158a0bbc4070a1a08ac0bb827a847708ec250429d854a0acc47c428f853a0d2c14782a4825b091c09644c7847e18aa262c98702ca109c23284a681b3000412180df0456036406d415982b2016a22bc01304c2115a14cc22f1b4109ee20282290bce09ec30882988753141405b82650751130e1c9830888af1414097415f88ae057a1b7c36f1b850f9602283e48977))) (q (ReplayFast.packedGroup 6 0x11c68740f7808e157c07b837b06fe120c0bf40f7808e0ef41d6817f05cd032e0108123019e03dc13c855f198e032c1c780af015606dc199814b00c6332c02a84270c42187c1778ccc828f1c24389828a824700842af80a0819702d45c840a5803e2d8a010c3310042033c2198bd68043008406784331765009e1d383ea804305b407b80cf004e00841d7805b0752051a010c3110196029401040cb8a26121c1498123074a04ac13b8451043902960cb8cc707e609bc119402781ee05b406781110a8e009c0f683af00b6051a013c311032e14b412d80cb004308246638ccd17220294199814b004205ac013425b832e14b40658cc7020603d608483f301ea18f2065c1df0195072e02c8d3882db033c0b6810b17ad05b60b680cf01ee157c2878911028e0e940958411086a0c8a0a3cb91036a051a0b6c0cf01ee065c2af850f122207ec0f1816d0396096c1548cc884b70e9c0f8892a83970aa4137416d86720db469c416b8d8a17ec2bb414797660b3c66440618c7a08bc207405b9a720994082878e807b34e439b805b05ee0d6427b8001051a00f423180610aad03de06780f682330e3c19f841f061102861c7831300c6143c050830a815f02bc282854d071e0c4c0508062815f011c282854d1a7a0c4c05782d681ef051c07b81190a4614740b6804b008e331c6648bd7036e291c3868d290e261b140888187045e23e431e8bb3020204240b58b9082db147429181970abe04440e5825b036e05b429982e706f607ec6648bd7073212b45238713034a023408981030e7e055c0e9886282db33241c081b702da2eca0e5c51d04b6068c2918cc909ee16ac690819703f612b40db81970396074c2d188ea84b71474663416d83ba0b2a08cccaf01ef121c67f8147090e101c20d80f71966032e06584870812101c228850506461a3c2f240cb890e101c2af80cb096e0cac2c8865e81ef121c20484070abe0794000827902da03f408885590ae6096c139851b04ee199c50380f704460462139c19701fa15cc1d7852c84b7121c67f41cb801635e20a3c55f121a072c12d8caf028e2f5c26481f1198e24843868d29036e160c5d9425b865a066413c819708b232c41be8a9e8397157c48681cb00e60cb466441cb839632bc07e8199025609e40008baf022215640db825b0e0a33ec0ce824901ed096e0db8582843b0c1420a83768397072c2198ce4839701cc1968cee829706dc199821d1502052a0c6c39f12d1001612d800504e606340e58c1c852f0a6c6228525182d072e2db82970a42310c251860f03950a5e2db85bb00d2311a0c6c2731836096c14b8c1d0b6e0e7c0c68c22852f09cc00282970b7616dc6128527094a30b214bc25b183909f60ed838113f909a61348c130a5630aa139c00504e609f414b429b8a521484609429798161494610427d800a09cc13e8529181509f660d825b04fa1ba46818c19183a27a4612427d84fa09ce5fc82d104e50a066d083df0bd909f6002852b181509ce0b38c1e84d314942918c0c846709242a941d588220d820b3c25b1836001428c851d0a36147c0b38c17182608cc60641679836001428d85190a3a096c5fc8167188a30bc61b839f031a311c2db801f0f6e05c45bd41679836001428c851d04b607546108c1d02ce16ec49a41d583aa001212dc3e9000908ce607821f8b760a7c4f4408f8c0217fc04741d58a3a30620c6c513084a0754187832f031907d620c84050aa235420ecc2610889074631081bb0a7d070e0e888ca83570e8c1364177802e0ab40fa821f0a0104be004829705c60b9416281d90355030e23a898a810f091c20d817680ff0b84061805a80af0924097400582e60014605403b8a2635aa002c07f00ae00ec60d8005010e01a40e180b70f1e041c1538412838708cc13283a903861cda119c50b0f1e19640834087800a00ec02b80850a2609f2002c03b00fe015c60d8087000a08cc0348b6f09da16dc611423396ea01a461e85b7003d00166008bfb000a01a46024231850e0bc210ac2fb0f31080e22d840483ef09241e14151873e0c744b940438086109413481f70af5015e03f803b1836080c0348151183608543b98791016e1e3c13282a7050e0a5c00f82c700b62de45be846b00ad08562de85b7189105461fa8c0908de0544602420380d20d0428781ed0a161e3c13286590c3a070e2138c23183230842db893482a31e3c1438770810f13a421f8265010e05420aec43f05120a9417a825b07ad01fe03f8c1c820f02dc13282150c5101fe01d806f887601ba036c43f0512150c17a406b8e36152201dc03b1815010e2128da28077306c021803b1896301c56b8ad300d2311c2da807f187e1ba467d80d1186e01ac5bd83b9082e1bca035c5b5041a1c2c3748cfb00d60ec427d8941057201b2068c4b104e501fe60d810b186e01fc1408b7a80ff16d456b8ad3036a083427d89070e160ae40c3818500db08cc118820300d900ee02180d107ea041c2dd8bf9183600ec034829b00fe0e5c0ae846b0dd21acc3cb83d3038616ec1fa826b082f09241f9cd3900b61cdc01f845305ed070e0d981b7185210a40e1813e87a7074c5b88b790a822dd421481b709e6162a1cbcb7d189230c462081b706360ca6197827b9a7200fe13d803e80ff16ec00c81b503a601fc6248c3109c2310214dcbf90076) (q (ReplayFast.packedGroup 6 0x60c0378025007232f466a8d11176a077c6698387010326e404040618062018404c80d5004a032c66480dd1a222eca06ec0250072122c6ea80cb199a00e40818069199603740908b9081bb0144188819701e9026604c80d5819600e466340618196008465d403180620184012843901aa1012030c02500c234445d74061807232c40db8183004201bc65b819700a2040c0148cb50b66018400f8b8c80c332c4084806104f500c60128031019600846648caf01ba375400240dd804a0ab419780cb09ca333401c8cc7036e044422e80691995035667f84750872058c0ea403181f200c406a8039004a12c40db85731a2203745d740f98062035404cc025019606dc688836b176500c60658039198e32c404c803081ab032c01080d5197503be5da8d0917250376658836b19650186197806081970094064c00d004201260018049011d02fe1cf80ba807300946ea803881771ba44b48d0307f20c6201cc50f055202fc0108025017632ec01c850f13262e4466481b51a2201a41cf8bb31996048466680b7045e08540c340bb817e00940f58cae8073003408483db0926073405d8038817f0084047c0cf0009021e6aa8bba80f7156c01d40318552331a012c0310042009400287f71ba208bc124807b02862f6203dc021004a00146e882490fee08bc0c18143198e008401280050fee08bc6e88249028632f414a807b0f1e335203dc1970b76023400f8cb1060e2e4a018c031122a0084012800500f6060c043829517ae2f6c10f878f17b9021e03d8021004a00145e980ef028a2d9a03dc021004a00140c1807b122a021a046c44b0b760a7a043cdd104921fdc1178295011a1e3c3fb822f1ba209241d0808719b610a42668115036606d41258b9480f7009448a802100f60012046c087199101ee6e882490fee08bc077807b010f0e8c0f88d2f0e261c34388874b1a52222c4e28188806300840128005030600845ea8031004232ec0108025000a374414a8915049232fc08a84290f1e330a018c02117aa00840438cbb0042009400280310a1a141c01087f7052a26bc65f868f195a005416c81a1013611f433280bf096e177c06e4087804232ec0108031197e35b465640318042009400280211ba20a5412682491a5e1acc66085b7041900960108031004a021c046808f022200a40378419080a109c0a58beb02422fb2047c10b0061023601881110ab2030c012810b011e2d9a043c0250062008404384b1022200a40378be102422f8a043c025006204142588b68805305944c38087049a091c0644025820a00c4010802901f202340128111021601bc66a8d5100d211940658cd2804b0ccc01240f9804200c40828029011a042c20c8405084e052c65e408d971e04441d08069172e01bc1ec85b3173100a608280310042065c08581d3011a035407c81b50222156400a8cff0872351c232848102de0924080819d0e261b143a58029065e1bf419340f9811a04440378069196e048465a40d5896232b2046c08d02822e32046cb8f021604440cb8147011a2e840fc855900de0b5400a84391a8e2e94202898701f228445d180d50c42219408988a0811b08240464147973e2e740db808d83e20e8c0468a46824316cc00f408d8e2606943a5808d02420e120a0c5230659046621384a6811f065c150827b086a0d4a012c025011d04160188105032e3544061848106a609ea082c03102221564061800702120f6c1ab82a081ef109c06fc55b03da00ec2ee82b1042d028619c835509c501ee6598145172900c60678bd7006201ec01080cf1976028448a8cc903e21e3c13280b7045e18ec5c881051a7100c603d8021019e32ec01880a0819716cc6a240a1832e331c047873b08be0cbc199827b1721023e0db8146806301ec01080cf1976333448a83a1199207c401887470dd20d9c0478121034d00c60f883a11a0633ec38d8787006234ba049c3a703e201aa03dc0cf00f604446578197198e06dc00a800300d2332c2748ccd08ba16cc197801f007e2e4203dc2ab195d00862198020807b143c1a885ae8043008401e80cb018e2ffa010c0c7004101de0ee807b04fd0086010803d0866307201ec0c7007a05ac5fc403d807a011c0b5855f071e0c4c03183990906046405080f708420be420f8d550a1e0c24049832f08c201dc18a80df03b61cd41178d291282062c5ba40a18abe00f405a80a102d62f045b781b50abe00f405a816b02320c4405780ab18460b0c60f831b068e30842458c248233011c687855f071e018c24180af01560c4c1cc804705ce028408c8c29178630b40db85b707d630ac160820703de0c241978453064a0bd422e8c2e807b05ac01e80c717f100f6198803c81df1fdc0fb8dd0807b031c01e816b175500f6063803c813f001c077403d807a027c188816b032e2f0460f812d036e308c0a0831b184a122c61082cf02b22dba0a0c32f04f60b0a01ec09f02d6157c2d38911007903be1aa810906720e24146403d86220fd45e08c25184210a41078115036606d4124803d16dd027e04f80c7809a03ba04fc16b18320054039855f013e05ac0cb8bc11756000c0158255184207ec06381d316de08240f88a2481df12346e88295000603bc0a0416b87ea032a0acc3a703e2225c24b824902b1046608c81a28247317c0398c6681970844010c0210196) (ReplayFast.packedGroup 6 0x1fe00b852b02720e7413081c700fd055e0ab8061030632ba0c7c2990e05055e0638061049d04a63458129080d000620c80011aa20f1c12f847f02ad062e65f8cc3024632ea0bbcbb30177033c5d54093812602ea062cd59018905be1d080ba82530d2c25b84ba820b0ccc0e840af8a1202ba070c5070551036e19981bb031d034e02380d2817b0da42698534810f0aec4658c3a80b3030c1b080bd00b100ae0308101010e05bc6648caf0e8632ec1cf802b0dba2eca015c00f0252333401583870f321edc3a285b31a52036c6654087820200ac043818281b7062c11d4087801e04a40bb802b01b636ac66f85b70afe34a46d08087045e16b206dc5bb0abe003c0948d810afe34a40c580e1020a079c06d418b83e60a020c1c83d011d05de62f8027020314940b940398b7600e206ec02718bd02fe24f81ff0e99027605f809387f60ff468c402b801e02740c1809301ba062c0028129199e332465d8ccd0a2a11c40158ccb049a0a1c0bb402b8ee61ba43cd8763020200ac663418b8b0e024e04e81830e8600140ec800f0252333c6578cc9197614540494183813a1d0c047417f801e370a0bbccc90f5e33320b7c02718e105b614c818882b316ec2de8ce682af054c1bd41438b6631ca09cc0170a5609840a1839c801300246bc41199aa2106423281190809046e08580d0812711c40c6406b8b6631a2021c3a107b1009e633804318c201ac021808f004e010c630839f0622258c1008bc7023631340fd81f102ae31ac69c83c50f1e04e4636846b131101ae0fa8c62804f009c63180430125009e021808f0086318408d8c4d073e37545e3802703e23194287815718d60f1428d8c6d00d611ac3564157873e10a40cd86fb102631b208dc46d18d6066c0678c6d107a2fe204ac31104c200240948109012a1cdc1798270812707d4630407b933607241a6849d0136052431c404380f611b403d831106ba001c287851b0a8e042c0218069189a319c631811b025e012c3748093178d010e05c804d018e01ec190835d0622001c28d8043023504be2db85bd1919046e2878c4d18ce318c63485b70dd2024c0ab407b823601ec28782a90971046e0268003002601ec063804d0a1e046a01ec50f071e013c01e85af00ce0dbc1a6812f0389046e1548c4d18ce31ac6318c6d0852046c0abcd0f178d01ee1ae831100f6001a097c3bd0379046e1d381f104cd01ee01d80b900f602e43a18c6302ae046c6314123874e27c208dcc6b178e10a42dd80c481730134009800280cf01341c7814f06de019c05c831307e20f8a03dc2630a5204a403d8229045a0004007855f0892091432d868d06fe18141e6407b84c604a40f3812f045901be0098d788077115c1544007800e00ec6378573024500ee003803b00de31dc03d811b18fa05640b1c12d048e10941ee806882b331dc03d87730f2231ec290848b020e31fa08dcc5118f2046c1a48329170501ee2dd85b70b7a31f463d807b18fd01be0378c5102b2140c39d8c7902362e0c20c8405084e0ca418b415980de16cc0ef8c7a807705640b1803b02de316a01dc55d02da1dcc3c8803a82df15740b685030e763154214834911fe0cbc13d8b7e8077148401d8c590916041c62e416d8b7616dc62d803b18b105660b18c6502b2033c2c94159804231b40ac87730f2215740b68c6b0a4200ec63481078cd21e3c118810682db046c69c8b8082b316f40ac416398ca31340b7816d18c605dc5c084210ab202d40848d5102c60a820bbc55d03720ccc0348c6908ba140c2bf820d18d61cec39786b30a420e3418a416f8aba008463685b50b7231a401d8c6a82db15740a38c62800f001c6304157819e300a013cbc702de2e02003cc4d000e009c632413f87020ada013cc6718be009c2108021170231b419981b90b7a063a013c02118da2f1c2de8026815b013469c4007800e3182037c06f18f9001e62f8c63189a319c056802102ae001c09f80030832354424e847f06e20d4c184413f815a001c010800302da10646a8840506e2109c21d8309065e04fc63540ad800e02b20b6cbcd02de2e1a003c1df001a319c010800702af32245e483a703e20f3c1d78c86800f008400381d3075e055c5b28b87170a16d4013415782ae0ccc0dc816d12060c0c2d1891e8237046c374416d82da05be1d381f1095505b65e68681179505ae1a18091010905961c3807080a316e4028416388e6132a0a2c5b902890576124814082b3008463641578ade0b343484147891201340f241458b6633aa0a1c213089a0ad44ff414198ca09045c0410382062fd42da8bf08243064c21b819480cb002c1a182dd0f46000c1f680651419040e2d98102822b044c67085b319c5044e2dc85b519bd0416129825d01c200d41598454820716e45f941019a3e222c31085b90d0217040d6842705d22752036c06d02b903e61a183d081eb0a7419a40b189ee02c2070cd8109410376295817680df04dc03740d58a4e1072065c389067900960c080248133004c13a409584c20252030c52b02e501462d98c8c807316dc6454031804a318a014cbb31a122e42012c03100c200840c1806f004a003401c80871a22040c01480c30832055c5dc8d5b0b66029201cc039036e00840c1806f00a2040c01480c302ae106420280e11ab6109c117814b172e0b245cc40398042)))) (q (q (ReplayFast.packedGroup 6 0x33845cd8bbd0666052c27081dd0aa60154213828319c500f600c80470006004401180b5071e019c283831300c6034c05e4029997232bc6588135036e34a42c18baf005202d45c6402982c6021c00f402382c6021c0368019004600a46678ccb007a2ecc13784df056e05c45c8403d82c6021c027801f172100a62878029013e00de1988163006e04d469480a503ba137c0c48b97045e0adc05b838117320c2c1978348806f2e6c5ef8bbd036a01dc13f809107021c142c0830b1a06139c6714029809e00f406785608047021c0368019002232e46578cb5026a19a4694802301260df401b8338804700f4233401980d2058c043820d0d6615fc3b087811a52008c008806d003232bc6638cbb161e095c66586f3036e02a4124858309da00a45eb8d4504b208a42218096803301b40348163010e15fc694801100d6006403781b70b06083435981970de6092402d8d0912c602ea037ccb1197a335c2358d2b1a8a03bc5ec406b8afe34a40b1808300d601bc2768b8e80df058c03d846b00de351468884ed16cd01ee2768b9a80d708242bf8d29197a335c0358cd280b7016c1f94069802201b40b1807b00d20d5419c8967063e108c05c807187da072a034c087014201a40478cce80d3021c050806900e1024e1be8941171901c6043850f00e2024a050cb8f09be2ec203dc07b014234e203dcd1100f5021e0438ccf0b6a332a035c46b00d501ee0b1806d0a1e0044049808700f5024e6678caf1976332c0498bd680f7058c038801f171d01c6281874b0dd2340c287806f0f72007c5b3406f8afe34a465c8cb5171a11ac0da806b88d201aa034cdd5027101961048090802300440398587055601b4034806f00ca0824048808700f601c41378cc903e22a7a048c57f1a6234a42c18bb703e22e9a037c4c9002101962c3806480230aac036806900de00446678cbb011f332c5d9826f05d50046008806900ca021c2bf8d29010708240438583176a2ec45b18bbd17720ec4235822f00d501ee67885b519e501961a1810901220192037c06d055601a46908083199e331c6658bd7036e16d41518cc9003e2e44037873e80e32f9c2da8be880df0d0c005852305da276c2fb83c1085607bc20180c080cf0cc405a80668093033c60f401180220122036c0f1000b0054198806d04220012036cdd50029019e02385af00ce34f41bc841f06b501ae13587710492089a028c0f1002900760c98191045e076c00e4039828a01ba015c0cb01f100260c08008804300ac030401d8b6a13ba00acbc700f600540308c4c802b014462f806b00720054010824d09460a54124800518ce31846978d6f003901ae00a8039094631b412485bd0736319a034c0690f2604b201cc073002a0474039808f002a131c12385130e3204b421285eb072a19ea00ac05118be01ac01080cf000a1e4c155806d002a00e403082950fee37442f8824900e2141419d814080e305ac0a0401580d600841558527002a0a2421f819f01aa0f2c08b83aa80db01ac01080cf000a1e4c155852300da00e40b5815d1ba101b603681ec80d731b406f806b04da0e8c633406b81be01c40354083819e0402038c26d00e20e04097820d0d6604d4360839905a62e044cb83990a4600546da8a7305da10f419781ef01060c3c0dc849a81bf037c63041018f26001206fc06b019e164c3d0406b98be01460358c6300a2037c1ae811d020104a623283fe823b033c472800481bf01441888061000e31840138519066d014602880df00d601840188c5281bf009c028855b0622018406f8911000e02342458c5a81bf0184028811d01be00e40b740df80c2014408e80df0b6e31a208ec0270622245400340df8042009c18880df084e0962028c02700a21484188806100f604741ae855d121a001a08ecc6102030e841368c6c80f701ac631405180a20184188806b00f60d740038c6318d6009c2148c6915620d2439d8d37065e27c41cc80cf1b06102c1ff84650b26172a05cc1ef0716026a03dc06b00f6318c0468c6080f7320463e84a9191d01ae2588c5f00d60d74258806100f6001a035c061075e009c25880b9122a001c6358043098a01aa05ccc6100861314028409583da156c2908487025604a4223834a80ff15740a3405180a2323c2da8c8a80c30404030800901b901be67485b519d9004e2d98042801300ec0048095020201fc004801300dd024e2da89d080df05cc28f8cbb172233240498cc68027002403f801308da1454037401397ae157c2f480131af209bc6638b9119920e9c17f406f841a1c2c0378da104de1e22049c3330376054203fc07f012a002203fc10108da01fa043c5bd0b6e338203fc00900fe021c0498bef013a2f92049ccdb19860e9c0494087810e2f6c10f8bd4810f16ec21482590a061cec0c5407f80fe033c05c8c2480ff01fc2dd859d002635e417e816c80ff002403f8349065e05e4287851f0026098408e828507ce0c2a03fc0cf0b760834281870b0e76048c009806f1be2021c5bb4009801201845e94009820201fc657815700fe002465c851f002609840d88213035e07f40d982c5044a08bc1df8186801311b4004807f02ae32bc65c8cb3035632b2004c07f02ae059c6578159031e00241be4167995e05641068b8d02ce01bc1be41678e16232c658407f881a01fa09cc0cf02cd) (q (ReplayFast.packedGroup 6 0x11b40ef819700ee003c2d9811500ea2eec07e802d1985003e0348023030201dc0088061032e15fc397800f00ea04145ca804b12c600c4068400f8302018c03b846d00c2003c01a8d8104ee036c037802d031a2eec232805680df03f40188b8e80af102432f84270a12015c1c14035945e222c2bf87810b46012c01a8bbd17622eec340839f0af900d62d1802d03ba01bc66240118302018423681df19b201dc5dc802d19820044210811501b600d2011c0790002008a03cc07b00f200045e7807d193e10cc08c8c9280fb16d4062407b8002326203ccd1100f600040168c9300e210842da807880f700045d6407981b62e22034ccd100f201ea025c04b00d101e60ef8cd30002325c36e8743176a32f41c38079130101ee0ef8cd319a22f640008c97018a01e62d9846d19a900260048bce80ef1b740304075993211b466d4071992603f464f406f8cd215b2036c1d702b501a624e8d5101c21064190847f07aa097c0a980a706f5019e2db8c9a804b144c012406383be03d202dc1df00c5011628385090109005603e8014807f16dc036403583be2e5a011c1df1935007e200801e803304645e74003808a370c001823f0276038c0aa40038006008c00c814f008a0004649838f00f1000e0228003006a08a407480fe806b053c0228239047e0a4401a805b00e20434038803f008a053c09e80e31b8500fe1c0835d007e01c423282db00de130426b84d507ca088c01f80230002091c64d822f0032053c0888d110f2600541b287470e8a1b4c69480670aea362a033cbcf06ba028c09380670112022c15e816100d2325437f8701011a16dc39187c1031a094434489c280df12bc247806f1ba100fe03880d7007e370a038c44f00e208fc00c84b500ee13e2038c23f0032053c022807100ea01e603c807780b6078203ac44f029e01141828393013605a41f2813d044605d407d4071883e113a037c22301ca0f9202dc14f008a01d410d84f8807f03ac2024023803205fc0304013993a0cc402d81df193616cc2588c910026327c0a686e90e761d8c03780f10832042c0118c4d007e325c08280e680df12c4648879f00fe109c25f8c98802732740b184331aa2326c64984650b66004c6958bcf1a222eb2036c01b193501ae4738c0a80d30f24651406780ce32841d18ca280cf0e9c1d08ca4803b145c00e40658b1e27e2031c03d12f9016e02d8001179d01760008c9080b703340304051855e08aa027c23d0449004600880fd00c101360668020807f0424203803f1ab5011e0678c94807b000429285231922011c01e80af00ba03c42928519009e148c29085050b7610a4028804d0a060d2439d8d37065e0c641868399081604a42e54051819e10a46088ba903ba058c0e18c1516da0fcc12484d8807b00f42928c92807b14942908523009e00f4648805117a2033c2928521009e05bc02d84a9195615cc472829680a302345e7403d809e15cc01e80cf1baa09a201ec04f0ae600f40678dd5052d00f62928519192e013c07885250a3213d401e80cf0a4a014202ec0f10a4a146402785230a42313c62a8c5b002a16ec21485030e76033c47f8bf712c62dfa02dc5bb0b6e32a201ecd39007a0d2202cc3bb009a12142e54055819e302a028cdd516d9013e292804980023252023c5210a4a327201fc4b3141500f6197803e8073149c055402d83ba00b2012c0cb12ca0d0c0124037846e11ea016c387017d00a6477821909d500961a2817c8033090c1148045026203fa008c279074a066412182bf01b1001e21d82028003065c000802500220aa428b810b096210640ef84051aa20064003801508ca141421380e10052007c0188b81005a050c63a402d806e16cc0168c84806f00b464340319aa212040618419080a10cc683835301620162016c8ff06661cd439c873d0e5e1d2435986fd0441007e216801e8053009425880dc803f02cc1d9820b03d20c2200cc001004a004415485171aa2119420c8405084e042c2588197000e1ba46938d0307020c24197831718bd004600080f100220324018401180020094028400181e2007c688801f00220aa4000850f007a004400082a9003e258c00c401f80020044154850f0832101420384d10962007c014802d02f600dc1ad84f107e2125410285d6806f004420c8407080a000400f802909a20d4c2598d5a8053134420c830909860f840af844f0929007e00080110832101421382a90a1e101c23281df096200a401b8137002a007c01c8103094e044c65c401f803e15fc104804e805300040088419080a101c268811b08ee0d4c18480710265006628780d08003004420c8405080e1344070849d0642008c1ea800104be00640a44023893a0384014400180220c840cb82a90a1e12c41ae8007093a10642028505080e13440ef80e107aa000412f80030292054c1ba8023061208d407683ef03ce08a4116822f0826165403280e702260d7c31d403d9baa00de6ab8419096210d42178d51076a12541fb830880530e3c053831280470d3c1c483088033054c02e401181e2008c0b1808700da00f40088cc704de21a42bf4011807a01b40088019004600a40b18087006e011c66b8bbd036e16742c14047826a34a40238583036e02b40244047815a05da01bc163041200dc0238135003e013e694858316c5011e282820919ae) (ReplayFast.packedGroup 4 0x7a004c007007a25f464f8513001200cc6494009800e32542de800b004605bc0048d1102ca2eb2005c007001601cc6498c95004e2eb424c8165193e016c0338703019e01aa005c027175a0aac64b818103c6126464c85a300162e240e981bb06d6238464980cb0b55002e0138bad0556325c64c85a30302078c24c834300160114267893d005a16741808185192614dc012802b024a256a016c007192a16ec03380391939009e0038c95019e1e4c6054023800e008c010805c804700040668c90803f2eb400cc00300a9004e1558c90801f003c008c0070099003e00780cf000e0122007c0011815001e000810b000e12c401d8c90800f00ec0ef8c9b000e003c009852100222f3c3b980430f22324c04a8107193d001e00780130076077c64d85b5000e327a009c4b10076324401d80110032004c649401180020edc688803b001e077c64d8c4d0932007c01d83b7189a34445d6849903be326c00882eb193d0046688803b175a0e1c0ef8c9b0022020464e4011801e2454008401f992601c409f80528023077c007828f003e080a007c10b0962003c1b98cb3196201740ef84b1196a11b465b85b30c4215fc032872f036614e4197801100c201dc5d7837d0602012c656401181e609f408f400f801e0edc013400f80d2008c008818100c2))) (q (q (ReplayFast.packedGroup 3 0x19c64d80cf1816031c64f87730ef20074121800311de00a402889dc801b033c6ea8c0a801700045e7800d1b66003a004c0070302008400080070032324c0048c990016008c04e8c948033001c64a801902c6001c00484991932002c0118c9500ce167428181890e7608bc05b8331193a048c5e74009800e007c2ae8c950012019c106870b0a061b341988bcf004a302c2c48059015a2e240018499175a232c02f8c970702143c0d44025800e011a00fc0070016325400480670a061d2c39d8c93003e327c0128d111baa2eb4605838705bd00960038c93004632545e7808d0f0e03dc64e401f800e3254033846b1a56) (ReplayFast.packedGroup 2 0x1400780410a5e090c01b8120801f14bc295802f0026070400782610132089200ac001007d004e01781c1037e005c295839100da043c0e7400b801600246328001019a325a007c261009d002e1b1800a801b0004006400b8016002400a8001001e324c00d806702de004a007c00b0007002400a80010036)) (q (ReplayFast.packedGroup 1 0x24000851700090006005800f0046004c000800d002200545e7800313a2324a001c0010022000c5e7400d80220032009c00700120012007c0070012) (ReplayFast.packedGroup 0 0x38001001203c46314001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22829 : (runProg 6 (evenMask 217) (s22829,get4 s22829 0) p22829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h53 h54 h74 h75 h85 h89 h98 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22829 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1200 u85 85),Z5776,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2110,Z7405,Z2110,Z2110⟩,Z3015⟩,⟨⟨Z309,Z5146,Z309,Z309⟩,⟨(R u96 Z1452 96),Z6032,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,Z7550,Z2333,Z2333⟩,Z3222⟩,⟨⟨Z565,Z5380,Z565,Z565⟩,⟨(R u98 Z1750 98),(R (R Z6458 u21 21) u85 85),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u112 Z2487 112),Z3465⟩,⟨⟨Z883,Z5548,Z883,Z883⟩,⟨Z1924,(R (R Z6794 u21 21) u85 85),Z1924,Z1924⟩,(R (R Z2810 u51 51) u53 53),Z3810⟩⟩,⟨⟨⟨Z161,Z4904,Z161,Z161⟩,⟨(R u96 Z1247 96),Z5814,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),(R (R Z7430 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3054⟩,⟨⟨Z352,Z5205,Z352,Z352⟩,⟨(R u32 Z1533 32),Z6110,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7597,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z631 9),Z5415,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1799,(R (R Z6484 u21 21) u85 85),Z1799,Z1799⟩,(R u113 Z2612 113),Z3572⟩,⟨⟨Z967,Z5582,Z967,Z967⟩,⟨Z1990,Z6870,Z1990,Z1990⟩,Z2840,Z3860⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5007,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1340 89),Z5852,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2236,Z7478,Z2236,Z2236⟩,Z3111⟩,⟨⟨Z392,Z5267,Z392,Z392⟩,⟨(R u32 Z1582 32),(R (R Z6304 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R (R Z7664 u21 21) u85 85),Z2401,Z2401⟩,Z3351⟩,⟨⟨(R Z670 u73 73),Z5473,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u98 Z1847 98),Z6624,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2664,Z3658⟩,⟨⟨Z1017,Z5681,Z1017,Z1017⟩,⟨Z2020,(R (R Z7070 u21 21) u85 85),Z2020,Z2020⟩,Z2947,Z3885⟩⟩,⟨⟨⟨Z275,Z5072,Z275,Z275⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5946,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2286 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3153 u121 121)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5323,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1643 96),Z6380,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3397⟩,⟨⟨(R Z747 u11 11),Z5506,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6712,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2731 u85 85) u118 118),Z3759⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5743,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),Z7142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2990,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1215 32),Z5786,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7410,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R Z3023 u51 51)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5163,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1476,Z6048,Z1476,Z1476⟩,⟨Z2339,Z7556,Z2339,Z2339⟩,Z3236⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5391,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6464 u21 21) u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R u113 Z2511 113),Z3495⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5561,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u98 Z1951 98),(R (R Z6806 u21 21) u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2822,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4924,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5824,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2203,Z7455,Z2203,Z2203⟩,Z3077⟩,⟨⟨Z357,Z5223,Z357,Z357⟩,⟨(R u96 Z1547 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),Z7630,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z646,Z5422,Z646,Z646⟩,⟨(R Z1814 u97 97),(R (R Z6489 u21 21) u85 85),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2616 113),Z3614⟩,⟨⟨(R Z983 u81 81),Z5597,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2004,Z6933,Z2004,Z2004⟩,Z2876,Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5048,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,Z5862,Z1360,Z1360⟩,⟨(R u48 Z2255 48),Z7487,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3118⟩,⟨⟨Z403,Z5283,Z403,Z403⟩,⟨(R u96 Z1602 96),Z6323,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3373⟩,⟨⟨(R Z694 u10 10),Z5480,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1852,Z6648,Z1852,Z1852⟩,Z2672,Z3665⟩,⟨⟨Z1024,Z5704,Z1024,Z1024⟩,⟨Z2026,Z7089,Z2026,Z2026⟩,Z2959,Z4739⟩⟩,⟨⟨⟨Z282,Z5101,Z282,Z282⟩,⟨(R u32 Z1419 32),Z5956,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2311,(R (R Z7509 u21 21) u85 85),Z2311,Z2311⟩,(R u54 Z3163 54)⟩,⟨⟨(R u75 Z546 75),Z5334,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1647 96),Z6400,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z7815,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3436⟩,⟨⟨(R u75 Z763 75),Z5516,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1899,Z6739,Z1899,Z1899⟩,(R u54 Z2754 54),Z3763⟩,⟨⟨(R Z1147 u118 118),Z5747,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2067 112),Z7157,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2996 u121 121),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4865,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1229 96),Z5794,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2164 98),Z7417,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3035⟩,⟨⟨Z330,Z5183,Z330,Z330⟩,⟨(R u89 Z1504 89),(R (R Z6056 u21 21) u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2343,(R (R Z7569 u21 21) u85 85),Z2343,Z2343⟩,Z3258⟩,⟨⟨Z618,Z5399,Z618,Z618⟩,⟨Z1765,(R (R Z6468 u21 21) u85 85),Z1765,Z1765⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5565,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1959,(R (R Z6822 u21 21) u85 85),Z1959,Z1959⟩,Z2830,Z3831⟩⟩,⟨⟨⟨Z174,Z4931,Z174,Z174⟩,⟨Z1322,Z5831,Z1322,Z1322⟩,⟨Z2223,Z7460,Z2223,Z2223⟩,Z3100⟩,⟨⟨Z374,Z5248,Z374,Z374⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3326⟩,⟨⟨Z654,Z5429,Z654,Z654⟩,⟨Z1824,Z6588,Z1824,Z1824⟩,Z2645,Z3619⟩,⟨⟨(R Z988 u81 81),Z5628,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2010,(R (R Z6974 u21 21) u85 85),Z2010,Z2010⟩,(R Z2892 u118 118),Z3870⟩⟩,⟨⟨⟨Z247,Z5058,Z247,Z247⟩,⟨(R (R Z1386 u11 11) u25 25),Z5868,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨(R u112 Z2269 112),Z7493,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3131 u53 53)⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5293,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1606 96),Z6340,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3382⟩,⟨⟨(R u74 Z703 74),Z5487,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u98 Z1858 98),Z6664,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2676,Z3701⟩,⟨⟨Z1037,Z5713,Z1037,Z1037⟩,⟨(R u48 Z2038 48),Z7105,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2968 u50 50),Z4751⟩⟩,⟨⟨⟨Z293,Z5107,Z293,Z293⟩,⟨(R u32 Z1430 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,Z7532,Z2315,Z2315⟩,(R u54 Z3176 54)⟩,⟨⟨(R u75 Z556 75),Z5362,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1652 96),Z6422,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7820,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5526,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1906,Z6784,Z1906,Z1906⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3769⟩,⟨⟨Z1167,Z5752,Z1167,Z1167⟩,⟨(R u112 Z2074 112),Z7170,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3000,Z4787⟩⟩⟩,⟨⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5809,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R Z7425 u21 21) u85 85),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,(R Z3048 u121 121)⟩,⟨⟨Z345,Z5188,Z345,Z345⟩,⟨(R u32 Z1522 32),Z6080,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,(R (R Z7574 u21 21) u85 85),Z2347,Z2347⟩,Z3264⟩,⟨⟨(R u9 Z624 9),Z5409,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6477 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2602 113),Z3512⟩,⟨⟨Z941,Z5576,Z941,Z941⟩,⟨Z1977,(R (R Z6827 u21 21) u85 85),Z1977,Z1977⟩,Z2836,Z3854⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4948,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5835,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u75 Z2230 75),Z7473,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3105⟩,⟨⟨Z380,Z5263,Z380,Z380⟩,⟨(R u32 Z1577 32),Z6160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R (R Z7659 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335⟩,⟨⟨Z664,Z5459,Z664,Z664⟩,⟨Z1843,Z6604,Z1843,Z1843⟩,(R (R Z2649 u50 50) u51 51),Z3645⟩,⟨⟨Z999,Z5652,Z999,Z999⟩,⟨Z2016,(R (R Z6979 u21 21) u85 85),Z2016,Z2016⟩,(R u49 Z2904 49),Z3876⟩⟩,⟨⟨⟨Z267,Z5065,Z267,Z267⟩,⟨(R u75 Z1394 75),Z5872,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2279 112),Z7498,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3146⟩,⟨⟨(R u74 Z504 74),Z5306,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1629 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z7682 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3392⟩,⟨⟨Z724,Z5502,Z724,Z724⟩,⟨Z1864,Z6696,Z1864,Z1864⟩,Z2680,Z3710⟩,⟨⟨Z1041,Z5727,Z1041,Z1041⟩,⟨(R u48 Z2045 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2985,Z4757⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5140,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1444 96),Z6016,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,Z7540,Z2329,Z2329⟩,Z3207⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5370,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1656 96),Z6442,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2482 112),Z3456⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5538,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1919 u97 97),Z6790,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2797,Z3793⟩,⟨⟨(R Z1196 u85 85),Z5760,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u9 Z2096 9),(R (R Z7399 u21 21) u85 85),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3006,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4817,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1203 32),Z5783,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7407,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3018⟩,⟨⟨Z310,Z5147,Z310,Z310⟩,⟨(R u96 Z1457 96),Z6042,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,Z7551,Z2335,Z2335⟩,Z3232⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5381,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u98 Z1752 98),(R (R Z6460 u21 21) u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3488⟩,⟨⟨Z894,Z5551,Z894,Z894⟩,⟨(R u54 Z1927 54),Z6798,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2813 u51 51) u53 53),Z3813⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4910,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1281 89),Z5815,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z7431 u21 21) u85 85),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3066⟩,⟨⟨Z353,Z5210,Z353,Z353⟩,⟨(R u32 Z1534 32),Z6116,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),Z7601,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z634,Z5416,Z634,Z634⟩,⟨Z1801,(R (R Z6485 u21 21) u85 85),Z1801,Z1801⟩,(R u113 Z2613 113),Z3575⟩,⟨⟨Z968,Z5583,Z968,Z968⟩,⟨Z1993,Z6878,Z1993,Z1993⟩,(R u54 Z2841 54),Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5857,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2243 48),Z7483,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3112⟩,⟨⟨Z398,Z5274,Z398,Z398⟩,⟨(R u96 Z1599 96),Z6314,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3352⟩,⟨⟨Z671,Z5476,Z671,Z671⟩,⟨(R u98 Z1848 98),Z6628,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2668,Z3660⟩,⟨⟨Z1018,Z5686,Z1018,Z1018⟩,⟨Z2022,Z7073,Z2022,Z2022⟩,Z2950,Z3886⟩⟩,⟨⟨⟨Z276,Z5074,Z276,Z276⟩,⟨(R u89 Z1401 89),Z5950,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2287 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3154 u121 121)⟩,⟨⟨(R u75 Z543 75),Z5328,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1644 96),Z6388,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3401⟩,⟨⟨Z748,Z5507,Z748,Z748⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6719 u21 21) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u54 Z2748 54),Z3760⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5744,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z7143,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2993 u121 121),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4846,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1218 32),Z5787,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R (R Z7411 u21 21) u85 85),Z2136,Z2136⟩,Z3031⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5164,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1482,Z6050,Z1482,Z1482⟩,⟨Z2340,Z7564,Z2340,Z2340⟩,Z3248⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5393,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6465 u21 21) u85 85),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3496⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5562,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1954,Z6814,Z1954,Z1954⟩,Z2823,Z3824⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4925,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5825,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,Z7457,Z2217,Z2217⟩,Z3078⟩,⟨⟨Z359,Z5227,Z359,Z359⟩,⟨(R u96 Z1548 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z7632,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3318⟩,⟨⟨Z647,Z5423,Z647,Z647⟩,⟨(R Z1815 u97 97),(R (R Z6492 u21 21) u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2617 113),Z3615⟩,⟨⟨(R Z984 u81 81),Z5603,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2006,(R (R Z6934 u21 21) u85 85),Z2006,Z2006⟩,(R Z2887 u118 118),Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5053,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z5864,Z1369,Z1369⟩,⟨(R u48 Z2259 48),Z7488,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3121⟩,⟨⟨Z404,Z5284,Z404,Z404⟩,⟨(R u96 Z1603 96),Z6324,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3375⟩,⟨⟨Z695,Z5484,Z695,Z695⟩,⟨Z1854,Z6652,Z1854,Z1854⟩,Z2673,Z3668⟩,⟨⟨Z1027,Z5706,Z1027,Z1027⟩,⟨Z2027,Z7093,Z2027,Z2027⟩,Z2962,Z4743⟩⟩,⟨⟨⟨Z283,Z5103,Z283,Z283⟩,⟨(R u32 Z1420 32),Z5960,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,(R (R Z7510 u21 21) u85 85),Z2312,Z2312⟩,Z3165⟩,⟨⟨(R u75 Z547 75),Z5336,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1649 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7816,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3437⟩,⟨⟨(R u75 Z768 75),Z5522,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1900,Z6779,Z1900,Z1900⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3764⟩,⟨⟨Z1148,Z5748,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z7160,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2997 u121 121),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4868,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1232 96),Z5798,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2166 74),Z7419,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3044⟩,⟨⟨Z333,Z5184,Z333,Z333⟩,⟨(R u89 Z1505 89),Z6068,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2344,(R (R Z7570 u21 21) u85 85),Z2344,Z2344⟩,Z3260⟩,⟨⟨(R u9 Z619 9),Z5403,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6469 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 (R u98 Z2556 98) 113),Z3505⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5573,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 Z1963 98),(R (R Z6823 u21 21) u85 85),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2833,Z3842⟩⟩,⟨⟨⟨Z177,Z4932,Z177,Z177⟩,⟨Z1325,Z5832,Z1325,Z1325⟩,⟨(R u75 Z2224 75),Z7468,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3101⟩,⟨⟨Z377,Z5255,Z377,Z377⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨Z658,Z5430,Z658,Z658⟩,⟨Z1828,Z6592,Z1828,Z1828⟩,Z2646,Z3620⟩,⟨⟨Z989,Z5630,Z989,Z989⟩,⟨Z2013,(R (R Z6975 u21 21) u85 85),Z2013,Z2013⟩,(R u49 Z2895 49),Z3873⟩⟩,⟨⟨⟨Z261,Z5060,Z261,Z261⟩,⟨(R u89 Z1388 89),Z5869,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2273 112),Z7494,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3133⟩,⟨⟨(R u74 Z497 74),Z5303,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1607 96),Z6341,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3384⟩,⟨⟨(R u74 Z704 74),Z5499,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u98 Z1859 98),Z6668,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2677,Z3703⟩,⟨⟨Z1038,Z5714,Z1038,Z1038⟩,⟨(R u48 Z2039 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2970 u50 50),Z4752⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5109,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1431 32),Z5996,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,Z7536,Z2326,Z2326⟩,Z3181⟩,⟨⟨(R u75 Z557 75),Z5363,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1653 96),Z6428,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z7822,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5529,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1911,Z6786,Z1911,Z1911⟩,Z2787,Z3771⟩,⟨⟨Z1180,Z5757,Z1180,Z1180⟩,⟨(R u112 Z2076 112),Z7171,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3002,Z4794⟩⟩⟩,⟨⟨⟨⟨Z158,Z4879,Z158,Z158⟩,⟨(R u96 Z1241 96),Z5811,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2172 74),(R (R Z7426 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3049 u121 121)⟩,⟨⟨Z346,Z5189,Z346,Z346⟩,⟨(R u32 Z1530 32),Z6086,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u9 Z625 9),Z5412,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1796,(R (R Z6478 u21 21) u85 85),Z1796,Z1796⟩,(R u113 Z2603 113),Z3515⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5578,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1978,(R (R Z6828 u21 21) u85 85),Z1978,Z1978⟩,Z2837,Z3855⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4967,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u89 Z1337 89),Z5836,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u75 Z2231 75),Z7475,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3106⟩,⟨⟨Z385,Z5264,Z385,Z385⟩,⟨(R u32 Z1578 32),Z6164,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z7660 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R Z665 u73 73),Z5464,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1844 u34 34),Z6608,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z2650 u50 50) u51 51),Z3649⟩,⟨⟨Z1005,Z5658,Z1005,Z1005⟩,⟨Z2017,(R (R Z6980 u21 21) u85 85),Z2017,Z2017⟩,(R u49 Z2907 49),Z3878⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5068,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u75 Z1396 75),(R (R Z5906 u21 21) u85 85),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2280 112),Z7499,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3147⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5308,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1631 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R (R Z7683 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3393⟩,⟨⟨Z738,Z5503,Z738,Z738⟩,⟨Z1869,Z6700,Z1869,Z1869⟩,(R u113 Z2718 113),Z3712⟩,⟨⟨Z1095,Z5728,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2987,Z4760⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5143,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z6020,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,Z7543,Z2330,Z2330⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5373,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1657 96),Z6444,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2483 112),Z3460⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5541,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1920 u97 97),Z6791,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2807,Z3794⟩,⟨⟨(R Z1197 u85 85),Z5764,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u9 Z2099 9),Z7402,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3009,Z4801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1206 32),Z5784,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7408,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3020 u51 51)⟩,⟨⟨Z320,Z5154,Z320,Z320⟩,⟨(R u96 Z1458 96),Z6044,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,Z7554,Z2336,Z2336⟩,Z3234⟩,⟨⟨(R Z590 u11 11),Z5386,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u98 Z1755 98),(R (R Z6461 u21 21) u85 85),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u113 Z2506 113),Z3489⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5555,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1932 54),Z6803,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2818,Z3820⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4915,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5816,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z7432 u21 21) u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3067⟩,⟨⟨Z354,Z5213,Z354,Z354⟩,⟨(R u32 Z1535 32),Z6118,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),Z7608,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 Z637 9),Z5417,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R Z1812 u97 97),(R (R Z6486 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2614 113),Z3578⟩,⟨⟨Z971,Z5585,Z971,Z971⟩,⟨Z1994,Z6879,Z1994,Z1994⟩,(R u54 Z2852 54),Z3862⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1342 89),Z5858,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2248 48),Z7484,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3115⟩,⟨⟨Z400,Z5277,Z400,Z400⟩,⟨(R u96 Z1600 96),Z6320,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3357⟩,⟨⟨Z679,Z5477,Z679,Z679⟩,⟨Z1850,Z6632,Z1850,Z1850⟩,Z2670,Z3661⟩,⟨⟨Z1019,Z5692,Z1019,Z1019⟩,⟨Z2024,Z7081,Z2024,Z2024⟩,Z2953,Z4733⟩⟩,⟨⟨⟨Z277,Z5085,Z277,Z277⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5951,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2295,(R (R Z7506 u21 21) u85 85),Z2295,Z2295⟩,(R Z3156 u121 121)⟩,⟨⟨(R u75 Z544 75),Z5330,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1645 96),Z6392,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z7776,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3433⟩,⟨⟨(R Z749 u11 11),Z5508,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6734,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u54 Z2749 54),Z3761⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5745,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),Z7150,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2994 u121 121),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4848,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1219 32),Z5788,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7414,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3032⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5167,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1498 89),(R (R Z6053 u21 21) u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2341,Z7565,Z2341,Z2341⟩,Z3249⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5394,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6466 u21 21) u85 85),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨Z920,Z5563,Z920,Z920⟩,⟨(R u98 Z1955 98),(R (R Z6820 u21 21) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2827,Z3829⟩⟩,⟨⟨⟨Z172,Z4926,Z172,Z172⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5827,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2218,Z7458,Z2218,Z2218⟩,Z3080⟩,⟨⟨Z360,Z5230,Z360,Z360⟩,⟨(R u96 Z1549 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3320⟩,⟨⟨Z652,Z5425,Z652,Z652⟩,⟨(R Z1817 u97 97),Z6572,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2626,Z3616⟩,⟨⟨(R Z985 u81 81),Z5608,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2007,(R (R Z6959 u21 21) u85 85),Z2007,Z2007⟩,(R Z2888 u118 118),Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5056,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5865,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2260 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3127 u53 53)⟩,⟨⟨Z405,Z5287,Z405,Z405⟩,⟨(R u96 Z1604 96),Z6328,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3378⟩,⟨⟨(R Z697 u10 10),Z5485,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u98 Z1856 98),Z6658,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2674,Z3670⟩,⟨⟨Z1034,Z5707,Z1034,Z1034⟩,⟨Z2028,Z7094,Z2028,Z2028⟩,Z2965,Z4745⟩⟩,⟨⟨⟨Z287,Z5104,Z287,Z287⟩,⟨(R u32 Z1425 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R (R Z7511 u21 21) u85 85),Z2313,Z2313⟩,(R u54 Z3166 54)⟩,⟨⟨(R u75 Z548 75),Z5337,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1650 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z7817,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩,⟨⟨Z774,Z5523,Z774,Z774⟩,⟨Z1901,Z6780,Z1901,Z1901⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3765⟩,⟨⟨Z1158,Z5749,Z1158,Z1158⟩,⟨(R u112 Z2071 112),Z7161,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2998,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4870,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1235 96),Z5801,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2167 98),Z7420,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3046 u121 121)⟩,⟨⟨Z340,Z5185,Z340,Z340⟩,⟨(R u89 Z1511 89),Z6074,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2345,(R (R Z7571 u21 21) u85 85),Z2345,Z2345⟩,Z3261⟩,⟨⟨Z621,Z5404,Z621,Z621⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6470 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2557 113),Z3506⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5574,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 Z1968 98),(R (R Z6825 u21 21) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2834,Z3847⟩⟩,⟨⟨⟨Z186,Z4934,Z186,Z186⟩,⟨(R Z1333 u10 10),Z5833,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u75 Z2228 75),Z7471,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3103⟩,⟨⟨Z378,Z5257,Z378,Z378⟩,⟨(R u96 Z1561 96),Z6148,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R (R Z7657 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨Z659,Z5453,Z659,Z659⟩,⟨Z1837,Z6596,Z1837,Z1837⟩,Z2647,Z3642⟩,⟨⟨Z992,Z5647,Z992,Z992⟩,⟨Z2014,(R (R Z6976 u21 21) u85 85),Z2014,Z2014⟩,(R u49 Z2898 49),Z3874⟩⟩,⟨⟨⟨Z262,Z5061,Z262,Z262⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5870,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2274 112),Z7495,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3139⟩,⟨⟨(R u74 Z498 74),Z5304,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1627 32),Z6342,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z7676 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3385⟩,⟨⟨(R u74 Z714 74),Z5500,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u98 Z1860 98),Z6672,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2678,Z3704⟩,⟨⟨Z1039,Z5721,Z1039,Z1039⟩,⟨(R u48 Z2041 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2971 u50 50),Z4754⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5133,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1432 32),Z6000,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,Z7537,Z2327,Z2327⟩,(R Z3205 u118 118)⟩,⟨⟨(R u75 Z558 75),Z5368,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1654 96),Z6436,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2480 112),Z3454⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5534,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1912,Z6787,Z1912,Z1912⟩,Z2795,Z3773⟩,⟨⟨Z1193,Z5758,Z1193,Z1193⟩,⟨Z2083,Z7172,Z2083,Z2083⟩,Z3003,Z4795⟩⟩⟩,⟨⟨⟨⟨Z159,Z4900,Z159,Z159⟩,⟨(R u96 Z1244 96),Z5812,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2176 98),(R (R Z7427 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3051 u121 121)⟩,⟨⟨Z347,Z5192,Z347,Z347⟩,⟨(R u32 Z1531 32),Z6092,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z628,Z5413,Z628,Z628⟩,⟨Z1797,(R (R Z6480 u21 21) u85 85),Z1797,Z1797⟩,(R u113 Z2604 113),Z3564⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5579,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1988,Z6850,Z1988,Z1988⟩,Z2838,Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4971,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u89 Z1338 89),Z5837,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u75 Z2233 75),Z7476,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3108⟩,⟨⟨Z386,Z5265,Z386,Z386⟩,⟨(R u32 Z1580 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z7661 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨(R Z666 u73 73),Z5469,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u98 Z1845 98),Z6616,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R Z2651 u50 50) u51 51),Z3651⟩,⟨⟨Z1015,Z5671,Z1015,Z1015⟩,⟨Z2018,(R (R Z6981 u21 21) u85 85),Z2018,Z2018⟩,(R u49 Z2910 49),Z3880⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5070,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1397 89),Z5930,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2281 112),Z7500,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3151⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5309,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1636 32),(R (R Z6356 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R (R Z7684 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩,⟨⟨Z739,Z5504,Z739,Z739⟩,⟨Z1871,Z6704,Z1871,Z1871⟩,(R u113 Z2719 113),Z3756⟩,⟨⟨(R u54 Z1114 54),Z5731,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2048 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2988,Z4762⟩⟩,⟨⟨⟨Z300,Z5144,Z300,Z300⟩,⟨(R u96 Z1450 96),Z6024,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,Z7544,Z2331,Z2331⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5374,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1658 96),Z6448,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2484 112),Z3462⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5543,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1922 u97 97),Z6792,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R (R Z2808 u51 51) u53 53),Z3799⟩,⟨⟨(R Z1198 u85 85),Z5765,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u9 Z2102 9),Z7403,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3011,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4839,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1209 32),Z5785,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7409,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R Z3021 u51 51)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5161,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1466,Z6046,Z1466,Z1466⟩,⟨Z2338,Z7555,Z2338,Z2338⟩,Z3235⟩,⟨⟨(R Z591 u10 10),Z5389,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6462 u21 21) u85 85),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u113 Z2507 113),Z3491⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5560,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1934 54),Z6805,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2821,Z3821⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4916,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5819,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2189,Z7454,Z2189,Z2189⟩,Z3075⟩,⟨⟨Z356,Z5221,Z356,Z356⟩,⟨(R u96 Z1546 96),Z6120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),Z7619,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z642 u5 5),Z5419,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1813 u97 97),(R (R Z6488 u21 21) u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2615 113),Z3613⟩,⟨⟨Z972,Z5586,Z972,Z972⟩,⟨Z1996,(R (R Z6889 u21 21) u85 85),Z1996,Z1996⟩,Z2865,Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5044,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5859,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2254 48),Z7486,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3117⟩,⟨⟨Z401,Z5281,Z401,Z401⟩,⟨(R u96 Z1601 96),Z6321,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3359⟩,⟨⟨(R Z692 u10 10),Z5479,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1851,Z6640,Z1851,Z1851⟩,Z2671,Z3663⟩,⟨⟨Z1023,Z5702,Z1023,Z1023⟩,⟨Z2025,(R (R Z7083 u21 21) u85 85),Z2025,Z2025⟩,Z2958,Z4734⟩⟩,⟨⟨⟨Z281,Z5093,Z281,Z281⟩,⟨(R u75 Z1406 75),Z5954,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2305,(R (R Z7508 u21 21) u85 85),Z2305,Z2305⟩,(R Z3157 u121 121)⟩,⟨⟨(R u75 Z545 75),Z5332,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1646 96),Z6396,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z7796,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3434⟩,⟨⟨(R u75 Z761 75),Z5513,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6736 u21 21) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u54 Z2750 54),Z3762⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5746,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),Z7155,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2995 u121 121),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1221 32),Z5792,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7416,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3034⟩,⟨⟨Z328,Z5178,Z328,Z328⟩,⟨(R u89 Z1499 89),(R (R Z6054 u21 21) u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2342,Z7566,Z2342,Z2342⟩,Z3251⟩,⟨⟨(R u74 Z605 74),Z5395,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z6467 u21 21) u85 85),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R u113 (R u98 Z2551 98) 113),Z3500⟩,⟨⟨Z924,Z5564,Z924,Z924⟩,⟨(R u98 Z1957 98),(R (R Z6821 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2829,Z3830⟩⟩,⟨⟨⟨Z173,Z4930,Z173,Z173⟩,⟨Z1307,Z5828,Z1307,Z1307⟩,⟨(R u75 Z2219 75),Z7459,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3099⟩,⟨⟨Z372,Z5242,Z372,Z372⟩,⟨(R u96 Z1556 96),Z6136,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322⟩,⟨⟨Z653,Z5427,Z653,Z653⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,Z2628,Z3618⟩,⟨⟨(R Z986 u81 81),Z5624,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2009,(R (R Z6973 u21 21) u85 85),Z2009,Z2009⟩,(R Z2890 u118 118),Z3869⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5057,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5866,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2261 48),Z7492,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3130 u53 53)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5288,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1605 96),Z6336,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3380⟩,⟨⟨(R u74 Z702 74),Z5486,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u98 Z1857 98),Z6660,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2675,Z3699⟩,⟨⟨Z1036,Z5712,Z1036,Z1036⟩,⟨Z2029,(R (R Z7095 u21 21) u85 85),Z2029,Z2029⟩,(R Z2967 u50 50),Z4748⟩⟩,⟨⟨⟨Z289,Z5106,Z289,Z289⟩,⟨(R u32 Z1426 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,Z7531,Z2314,Z2314⟩,(R u54 Z3175 54)⟩,⟨⟨(R u75 Z555 75),Z5339,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1651 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z7819,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3447⟩,⟨⟨Z777,Z5524,Z777,Z777⟩,⟨Z1905,(R (R Z6781 u21 21) u85 85),Z1905,Z1905⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3767⟩,⟨⟨Z1165,Z5750,Z1165,Z1165⟩,⟨(R u112 Z2073 112),Z7168,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2999,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1236 96),Z5807,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2170 98),Z7421,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3047 u121 121)⟩,⟨⟨Z341,Z5186,Z341,Z341⟩,⟨(R Z1516 u85 85),Z6076,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2346,(R (R Z7572 u21 21) u85 85),Z2346,Z2346⟩,Z3262⟩,⟨⟨Z622,Z5405,Z622,Z622⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6472 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 (R u98 Z2558 98) 113),Z3510⟩,⟨⟨Z936,Z5575,Z936,Z936⟩,⟨(R Z1974 u118 118),(R (R Z6826 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2835,Z3852⟩⟩,⟨⟨⟨Z187,Z4935,Z187,Z187⟩,⟨(R u89 Z1335 89),Z5834,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2229,Z7472,Z2229,Z2229⟩,Z3104⟩,⟨⟨Z379,Z5260,Z379,Z379⟩,⟨(R u32 Z1575 32),Z6156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7658 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333⟩,⟨⟨Z660,Z5455,Z660,Z660⟩,⟨(R Z1839 u34 34),Z6600,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2648,Z3644⟩,⟨⟨Z993,Z5649,Z993,Z993⟩,⟨Z2015,(R (R Z6978 u21 21) u85 85),Z2015,Z2015⟩,(R u49 Z2901 49),Z3875⟩⟩,⟨⟨⟨Z263,Z5062,Z263,Z263⟩,⟨(R u89 Z1390 89),Z5871,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),Z7497,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3141⟩,⟨⟨(R u74 Z501 74),Z5305,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1628 32),Z6343,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z7677 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3388⟩,⟨⟨Z721,Z5501,Z721,Z721⟩,⟨Z1863,Z6692,Z1863,Z1863⟩,Z2679,Z3708⟩,⟨⟨Z1040,Z5723,Z1040,Z1040⟩,⟨(R u48 Z2044 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2984,Z4756⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5137,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1440 96),Z6008,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2328,Z7539,Z2328,Z2328⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5369,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1655 96),Z6440,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2481 112),Z3455⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5537,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1918 u97 97),Z6789,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2796,Z3774⟩,⟨⟨(R Z1195 u85 85),Z5759,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2084,Z7398,Z2084,Z2084⟩,Z3005,Z4796⟩⟩⟩,⟨⟨⟨⟨Z160,Z4903,Z160,Z160⟩,⟨(R u96 Z1245 96),Z5813,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R Z7428 u21 21) u85 85),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3052⟩,⟨⟨Z348,Z5196,Z348,Z348⟩,⟨(R u32 Z1532 32),Z6100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z630 9),Z5414,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1798,(R (R Z6481 u21 21) u85 85),Z1798,Z1798⟩,(R u113 Z2605 113),Z3566⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5581,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1989,Z6852,Z1989,Z1989⟩,Z2839,Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5001,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5849,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u75 Z2235 75),Z7477,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3109⟩,⟨⟨Z391,Z5266,Z391,Z391⟩,⟨(R u32 Z1581 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R (R Z7663 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3341⟩,⟨⟨(R Z667 u73 73),Z5470,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u98 Z1846 98),Z6620,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2652 u50 50) u51 51),Z3656⟩,⟨⟨Z1016,Z5679,Z1016,Z1016⟩,⟨Z2019,Z7068,Z2019,Z2019⟩,Z2946,Z3881⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5071,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5938,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2285 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3152 u121 121)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5312,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1642 32),Z6372,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩,⟨⟨Z740,Z5505,Z740,Z740⟩,⟨(R (R Z1892 u33 33) u53 53),Z6708,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2724 113),Z3758⟩,⟨⟨(R Z1142 u85 85),Z5733,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2989,Z4763⟩⟩,⟨⟨⟨Z308,Z5145,Z308,Z308⟩,⟨(R u96 Z1451 96),Z6028,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,Z7545,Z2332,Z2332⟩,Z3211⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5376,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u98 Z1749 98),(R (R Z6457 u21 21) u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u112 Z2485 112),Z3463⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5547,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1923 u97 97),Z6793,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2809 u51 51) u53 53),Z3800⟩,⟨⟨Z1199,Z5775,Z1199,Z1199⟩,⟨(R Z2104 u33 33),Z7404,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3012,Z4807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22829 ok22829)
