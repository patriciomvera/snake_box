import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s10721 : Store4 := (node (node (node (node (node (lf 1122313) (lf 13893165199) (lf 9372081008709192351820) (lf 1122313)) (node (lf 1253401) (lf 106390194915959185433296928) (lf 639588116256112652) (lf 1253401)) (node (lf 1417261) (lf 1056881) (lf 13288128562) (lf 1417261)) (node (lf 12685107381) (lf 3424599) (lf 12685107381) (lf 12685107381))) (node (node (lf 1663119) (lf 1540295950055702615) (lf 1157533965281181708) (lf 1663119)) (node (lf 14698127515) (lf 8255266891) (lf 693632411296284686) (lf 14698127515)) (node (lf 11879702701) (lf 3211535) (lf 13556842570) (lf 11879702701)) (node (lf 2105535) (lf 3211625) (lf 2105535) (lf 2105535))) (node (node (lf 10671497359) (lf 14564368585) (lf 17248337958) (lf 10671497359)) (node (lf 270353) (lf 64329148440629) (lf 93468823470106) (lf 270353)) (node (lf 12416639143) (lf 3326245) (lf 12416639143) (lf 12416639143)) (node (lf 13826064583) (lf 3416479) (lf 13826064583) (lf 13826064583))) (node (node (lf 7674638256168252833928) (lf 8389369885) (lf 1157562556476244038) (lf 7674638256168252833928)) (node (lf 26940786663461) (lf 68727732002875) (lf 852004) (lf 26940786663461)) (node (lf 12416622745) (lf 3293509) (lf 12416622745) (lf 12416622745)) (node (lf 1486246156383649867) (lf 9371765743541136310324) (lf 1486246156383649867) (lf 1486246156383649867)))) (node (node (node (lf 110511187435657) (lf 7583965257) (lf 9372026973210245202010) (lf 110511187435657)) (node (lf 1253513) (lf 2105565) (lf 9224065668171392303116) (lf 1253513)) (node (lf 12684992683) (lf 2105585) (lf 950322) (lf 12684992683)) (node (lf 12684992669) (lf 3408225) (lf 12684992669) (lf 12684992669))) (node (node (lf 1155085) (lf 16577650887) (lf 141297579343898) (lf 1155085)) (node (lf 10537361549) (lf 17047617742) (lf 91268994875406) (lf 10537361549)) (node (lf 3691421747) (lf 3408153) (lf 950376) (lf 3691421747)) (node (lf 2105529) (lf 3482023) (lf 2105529) (lf 2105529))) (node (node (lf 13892968591) (lf 1794139) (lf 17248370730) (lf 13892968591)) (node (lf 1319057) (lf 66528440148023) (lf 108861986488346) (lf 1319057)) (node (lf 3825655861) (lf 3326247) (lf 3825655861) (lf 3825655861)) (node (lf 44535120453701) (lf 9372080975723843518480) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 12080873624) (lf 14832803997) (lf 17248993398) (lf 12080873624)) (node (lf 57727112224777) (lf 114248139087094465260372026) (lf 108862791794726) (lf 57727112224777)) (node (lf 32439015923739) (lf 3227975) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698520779) (lf 9371900852629469298742) (lf 14698520779) (lf 14698520779)))) (node (node (node (lf 109961364504713) (lf 16174948553) (lf 17247830049) (lf 109961364504713)) (node (lf 1269787) (lf 2105553) (lf 909804095509250060) (lf 1269787)) (node (lf 11879702695) (lf 3482023) (lf 137447141703730) (lf 11879702695)) (node (lf 4228309023) (lf 3539297) (lf 4228309023) (lf 4228309023))) (node (node (lf 1207006484530167821) (lf 5973385289) (lf 17248239642) (lf 1207006484530167821)) (node (lf 14832607389) (lf 1657395039200673872) (lf 78073110609934) (lf 14832607389)) (node (lf 7717969971) (lf 3391773) (lf 7717969971) (lf 7717969971)) (node (lf 178125984563269) (lf 3162487) (lf 178125984563269) (lf 178125984563269))) (node (node (lf 44531361898505) (lf 138003676356811) (lf 17247830066) (lf 44531361898505)) (node (lf 161631296618535) (lf 139654621749430) (lf 135250265948186) (lf 161631296618535)) (node (lf 3825639449) (lf 3326251) (lf 3825639449) (lf 3825639449)) (node (lf 57729259986953) (lf 9372026939125384740892) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 12282224793) (lf 6376054863) (lf 141304022384756) (lf 12282224793)) (node (lf 1400875) (lf 1144052860663316666) (lf 1125993373518676010) (lf 1400875)) (node (lf 138001394393259) (lf 3162443) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738507) (lf 9298059835337991585850) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1400973) (lf 64327672045637) (lf 76969169657868) (lf 1400973)) (node (lf 6107160603) (lf 66528037642281) (lf 108861046964236) (lf 6107160603)) (node (lf 7010555477762724118670) (lf 3211529) (lf 111063962566726) (lf 7010555477762724118670)) (node (lf 516153) (lf 3260771) (lf 516153) (lf 516153))) (node (node (lf 112711552868493) (lf 8120901657) (lf 141300532297764) (lf 112711552868493)) (node (lf 10671579279) (lf 7852679219) (lf 9530310670) (lf 10671579279)) (node (lf 12617973941) (lf 3178789) (lf 12617973941) (lf 12617973941)) (node (lf 179225630408775) (lf 3449251) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 114910844559497) (lf 6241869901) (lf 141304022384708) (lf 114910844559497)) (node (lf 11678318759) (lf 66528440393833) (lf 409636) (lf 11678318759)) (node (lf 12416639157) (lf 3408193) (lf 12416639157) (lf 12416639157)) (node (lf 118761216090310) (lf 9372026945722454507560) (lf 118761216090310) (lf 118761216090310))) (node (node (lf 12215107736) (lf 14967038111) (lf 91268592222216) (lf 12215107736)) (node (lf 102816082665643) (lf 2089087) (lf 11409358890) (lf 102816082665643)) (node (lf 4094074909) (lf 3342667) (lf 4094074909) (lf 4094074909)) (node (lf 44535523139655) (lf 9372081006510169096264) (lf 44535523139655) (lf 44535523139655))))) (node (node (node (node (lf 40134926016521) (lf 5436465229) (lf 9372026966613175435342) (lf 40134926016521)) (node (lf 1261056277933719577) (lf 1827033) (lf 78074720927756) (lf 1261056277933719577)) (node (lf 26941055131685) (lf 2105599) (lf 13556596786) (lf 26941055131685)) (node (lf 12685107357) (lf 3490135) (lf 12685107357) (lf 12685107357))) (node (node (lf 1400987) (lf 14564384967) (lf 141296640262156) (lf 1400987)) (node (lf 14698143899) (lf 8255266859) (lf 84671925010446) (lf 14698143899)) (node (lf 11879702697) (lf 3293455) (lf 13556940874) (lf 11879702697)) (node (lf 1548465) (lf 3342697) (lf 1548465) (lf 1548465))) (node (node (lf 11745239183) (lf 16711885001) (lf 141298653085738) (lf 11745239183)) (node (lf 1319071) (lf 68727597867093) (lf 10335174682) (lf 1319071)) (node (lf 16577405111) (lf 3162407) (lf 16577405111) (lf 16577405111)) (node (lf 14362935495) (lf 3506557) (lf 14362935495) (lf 14362935495))) (node (node (lf 417819) (lf 14832853205) (lf 17248632906) (lf 417819)) (node (lf 22542605918217) (lf 68727731871803) (lf 950308) (lf 22542605918217)) (node (lf 12416524441) (lf 3342661) (lf 12416524441) (lf 12416524441)) (node (lf 1486246157188956235) (lf 9372026952319524274228) (lf 1486246157188956235) (lf 1486246157188956235)))) (node (node (node (lf 110512261177481) (lf 7583965201) (lf 9372063014101892137072) (lf 110512261177481)) (node (lf 1515673) (lf 1810593) (lf 9395535884) (lf 1515673)) (node (lf 846773498580123788) (lf 3318163) (lf 16509747250) (lf 846773498580123788)) (node (lf 4228341815) (lf 3440993) (lf 4228341815) (lf 4228341815))) (node (node (lf 42333143965709) (lf 5973401685) (lf 1157536165243994138) (lf 42333143965709)) (node (lf 12684861595) (lf 17047617710) (lf 93468018163726) (lf 12684861595)) (node (lf 63225610018867) (lf 3473689) (lf 16509747316) (lf 63225610018867)) (node (lf 2105521) (lf 3506545) (lf 2105521) (lf 2105521))) (node (node (lf 927837191354318991) (lf 67626206978123) (lf 141298653528106) (lf 927837191354318991)) (node (lf 160531650773029) (lf 65428660084791) (lf 111061009776666) (lf 160531650773029)) (node (lf 3825655849) (lf 3195179) (lf 3825655849) (lf 3825655849)) (node (lf 48933166964805) (lf 9371765728147973521432) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 14228357272) (lf 14832738461) (lf 17249026170) (lf 14228357272)) (node (lf 97318121824393) (lf 140204713140443) (lf 111061815083046) (lf 97318121824393)) (node (lf 67623924949035) (lf 3293511) (lf 67623924949035) (lf 67623924949035)) (node (lf 119860593524939) (lf 9372026953419035902006) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 109962438312073) (lf 14027399313) (lf 17247928353) (lf 109962438312073)) (node (lf 50029859676187) (lf 9445732885817342951584) (lf 9395650572) (lf 50029859676187)) (node (lf 11745452199) (lf 3514795) (lf 13288128580) (lf 11745452199)) (node (lf 4228243487) (lf 3162467) (lf 4228243487) (lf 4228243487))) (node (node (lf 11611119757) (lf 8120901717) (lf 1157562553523453978) (lf 11611119757)) (node (lf 8117414157133615939724) (lf 1657395039200477232) (lf 1125977980355887118) (lf 8117414157133615939724)) (node (lf 1482805) (lf 3473693) (lf 1482805) (lf 1482805)) (node (lf 178126521434181) (lf 3252619) (lf 178126521434181) (lf 178126521434181))) (node (node (lf 82209907429036952849072140) (lf 138003407790235) (lf 141304022384690) (lf 82209907429036952849072140)) (node (lf 161631833489447) (lf 136356019486902) (lf 1125984577426096154) (lf 161631833489447)) (node (lf 8120639541) (lf 3506485) (lf 8120639541) (lf 8120639541)) (node (lf 57729259970569) (lf 9372080982320913285148) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 14429708441) (lf 6376054815) (lf 76974940848136) (lf 14429708441)) (node (lf 1342130966160048171) (lf 138555311210682) (lf 11409063978) (lf 1342130966160048171)) (node (lf 855787295844155546) (lf 3195211) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13758980237) (lf 9371846811632964010042) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 1663117) (lf 1531287651155116117) (lf 76974471397388) (lf 1663117)) (node (lf 6107389979) (lf 62129453998121) (lf 111060070252556) (lf 6107389979)) (node (lf 3288670225) (lf 3293449) (lf 13288407110) (lf 3288670225)) (node (lf 96718788214909369626001440) (lf 3309923) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 1171471) (lf 14564384981) (lf 17247830052) (lf 1171471)) (node (lf 8191210140627843104910) (lf 8255365235) (lf 9530408974) (lf 8191210140627843104910)) (node (lf 1499191) (lf 3195173) (lf 1499191) (lf 1499191)) (node (lf 179226167279687) (lf 3187075) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 7674566190327676371080) (lf 6241869853) (lf 13288128545) (lf 7674566190327676371080)) (node (lf 12215189671) (lf 113643749955258445950812216) (lf 557092) (lf 12215189671)) (node (lf 12416639145) (lf 3522881) (lf 12416639145) (lf 12416639145)) (node (lf 972891882211819656) (lf 9372080988917983051816) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 14362591384) (lf 14966972575) (lf 93467615510536) (lf 14362591384)) (node (lf 11745468587) (lf 17114816759) (lf 11409457194) (lf 11745468587)) (node (lf 8389107765) (lf 3391829) (lf 8389107765) (lf 8389107765)) (node (lf 43435743043599) (lf 9371900864724097204300) (lf 43435743043599) (lf 43435743043599))))) (node (node (node (node (lf 1188989886728896521) (lf 5436465225) (lf 9372026969911710318676) (lf 1188989886728896521)) (node (lf 10330573028833030774792) (lf 2105567) (lf 693631311784656908) (lf 10330573028833030774792)) (node (lf 33538124898341) (lf 2105597) (lf 1126010965704917042) (lf 33538124898341)) (node (lf 12685058221) (lf 3539287) (lf 12685058221) (lf 12685058221))) (node (node (lf 1663131) (lf 135804653068487) (lf 1157509776159227918) (lf 1663131)) (node (lf 10478164998020239958042) (lf 7181262891) (lf 9224065669270903930894) (lf 10478164998020239958042)) (node (lf 11879702673) (lf 3457297) (lf 135253487173706) (lf 11879702673)) (node (lf 2105533) (lf 3285391) (lf 2105533) (lf 2105533))) (node (node (lf 11745353871) (lf 14564270233) (lf 141298653233194) (lf 11745353871)) (node (lf 1319069) (lf 68727597867061) (lf 84670180376602) (lf 1319069)) (node (lf 12819292327) (lf 3211559) (lf 12819292327) (lf 12819292327)) (node (lf 14362984647) (lf 3539325) (lf 14362984647) (lf 14362984647))) (node (node (lf 14295670937) (lf 14832853149) (lf 2105448) (lf 14295670937)) (node (lf 57727112241189) (lf 69827243630651) (lf 93469628776486) (lf 57727112241189)) (node (lf 16711622809) (lf 3162439) (lf 16711622809) (lf 16711622809)) (node (lf 1486246157188972619) (lf 9372080995515052818484) (lf 1486246157188972619) (lf 1486246157188972619)))) (node (node (node (lf 110512261243017) (lf 14027448521) (lf 9372081028500401651824) (lf 110512261243017)) (node (lf 1777817) (lf 2105561) (lf 765688905822715916) (lf 1777817)) (node (lf 1433647) (lf 3350935) (lf 16778215474) (lf 1433647)) (node (lf 4228341791) (lf 3473761) (lf 4228341791) (lf 4228341791))) (node (node (lf 42334217707533) (lf 8120901719) (lf 10335035418) (lf 42334217707533)) (node (lf 14832345243) (lf 16107815086) (lf 909805195020877838) (lf 14832345243)) (node (lf 3959857203) (lf 3490073) (lf 16778215540) (lf 3959857203)) (node (lf 2105505) (lf 3277173) (lf 2105505) (lf 2105505))) (node (node (lf 9346855575561) (lf 67626072629275) (lf 1157562554597195818) (lf 9346855575561)) (node (lf 160532187643941) (lf 13798705064518622036022) (lf 10335617050) (lf 160532187643941)) (node (lf 3825655833) (lf 3244331) (lf 3825655833) (lf 3825655833)) (node (lf 57729259987013) (lf 9372026936926361485336) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 14228553880) (lf 6376087631) (lf 17247928424) (lf 14228553880)) (node (lf 101716168335497) (lf 139654890217690) (lf 11408916522) (lf 101716168335497)) (node (lf 67623924949019) (lf 3342663) (lf 67623924949019) (lf 67623924949019)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1171597) (lf 1744981) (lf 1157502079175065608) (lf 1171597)) (node (lf 3959660571) (lf 23757471850) (lf 1125976880844259340) (lf 3959660571)) (node (lf 12819226791) (lf 3547567) (lf 13556596804) (lf 12819226791)) (node (lf 12819292319) (lf 3195235) (lf 12819292319) (lf 12819292319))) (node (node (lf 13758603405) (lf 5973385241) (lf 10805084196) (lf 13758603405)) (node (lf 10551960966121102983182) (lf 7986913395) (lf 9530015758) (lf 10551960966121102983182)) (node (lf 64324987412517) (lf 3490077) (lf 64324987412517) (lf 64324987412517)) (node (lf 178126521466949) (lf 3309943) (lf 178126521466949) (lf 178126521466949))) (node (node (lf 82209907429036952849072136) (lf 999920078253801626) (lf 2105412) (lf 82209907429036952849072136)) (node (lf 161631833538599) (lf 139654554370230) (lf 11140382756) (lf 161631833538599)) (node (lf 8120639529) (lf 3522871) (lf 8120639529) (lf 8120639529)) (node (lf 99135754527527676485877768) (lf 9372026940224896368670) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 14429905049) (lf 14967070935) (lf 78074452492296) (lf 14429905049)) (node (lf 1342130966965354539) (lf 14020102025498824769596) (lf 108863060230186) (lf 1342130966965354539)) (node (lf 1126004373065261226) (lf 3244363) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 990906280989769868) (lf 9372026955618059157562) (lf 990906280989769868) (lf 990906280989769868)))) (node (node (node (lf 1269903) (lf 14765719765) (lf 88520081833996) (lf 1269903)) (node (lf 10671595675) (lf 1621357445551554600) (lf 9396092940) (lf 10671595675)) (node (lf 7583703081) (lf 3326217) (lf 13288505414) (lf 7583703081)) (node (lf 1564861) (lf 3342691) (lf 1564861) (lf 1564861))) (node (node (lf 43432789811215) (lf 14564384969) (lf 17247928356) (lf 43432789811215)) (node (lf 270365) (lf 7986896947) (lf 10335059994) (lf 270365)) (node (lf 65424633258023) (lf 3260709) (lf 65424633258023) (lf 65424633258023)) (node (lf 179226167328839) (lf 3219847) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 7674638256168252850316) (lf 6241820749) (lf 13288611910) (lf 7674638256168252850316)) (node (lf 12215238823) (lf 140754200232120) (lf 13288128548) (lf 12215238823)) (node (lf 12416639129) (lf 3178821) (lf 12416639129) (lf 12416639129)) (node (lf 118761216090248) (lf 9372080991117006307372) (lf 118761216090248) (lf 118761216090248))) (node (node (lf 14362787992) (lf 761937) (lf 9127215112) (lf 14362787992)) (node (lf 12550791339) (lf 17114816703) (lf 137450362978346) (lf 12550791339)) (node (lf 4094009373) (lf 3490133) (lf 4094009373) (lf 4094009373)) (node (lf 13893198023) (lf 9372026965513663807564) (lf 13893198023) (lf 13893198023))))) (node (node (node (node (lf 1188989886728962057) (lf 7583965261) (lf 9372026971011221946454) (lf 1188989886728962057)) (node (lf 10330573028833030774792) (lf 1810641) (lf 84671790792716) (lf 10330573028833030774792)) (node (lf 24741897609229) (lf 2105593) (lf 852018) (lf 24741897609229)) (node (lf 12685058205) (lf 3318163) (lf 12685058205) (lf 12685058205))) (node (node (lf 1663147) (lf 14967038151) (lf 1157518573057687578) (lf 1663147)) (node (lf 10478164998020239958028) (lf 138554572898476) (lf 9529753614) (lf 10478164998020239958028)) (node (lf 11879653521) (lf 3490065) (lf 137452510462026) (lf 11879653521)) (node (lf 1515697) (lf 3457393) (lf 1515697) (lf 1515697))) (node (node (lf 13892837519) (lf 16711884953) (lf 1157533967294447658) (lf 13892837519)) (node (lf 1319065) (lf 13724918087124272185396) (lf 10335322138) (lf 1319065)) (node (lf 16577388711) (lf 3309863) (lf 16577388711) (lf 16577388711)) (node (lf 1646665) (lf 9372026932528314974224) (lf 1646665) (lf 1646665))) (node (node (lf 14295670941) (lf 14832804045) (lf 2105460) (lf 14295670941)) (node (lf 57727112241161) (lf 69827243499579) (lf 11140481062) (lf 57727112241161)) (node (lf 1531963) (lf 3211591) (lf 1531963) (lf 1531963)) (node (lf 13893214411) (lf 9371846809433940754486) (lf 13893214411) (lf 13893214411)))) (node (node (node (lf 92369178460297) (lf 14027432137) (lf 9372081032898448162936) (lf 92369178460297)) (node (lf 12416393353) (lf 1777825) (lf 93467883945996) (lf 12416393353)) (node (lf 25841409253391) (lf 3416479) (lf 137447141605426) (lf 25841409253391)) (node (lf 4228309039) (lf 3514795) (lf 4228309039) (lf 4228309039))) (node (node (lf 1207006484530069517) (lf 5973401625) (lf 10335821850) (lf 1207006484530069517)) (node (lf 12684861581) (lf 17047339182) (lf 9529868302) (lf 12684861581)) (node (lf 7717953587) (lf 3522841) (lf 137455463252086) (lf 7717953587)) (node (lf 9445588753034933305504) (lf 3309941) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 44531361898509) (lf 138003542139083) (lf 2105394) (lf 44531361898509)) (node (lf 160532187676709) (lf 139654621749462) (lf 10335715354) (lf 160532187676709)) (node (lf 8120639543) (lf 3309867) (lf 8120639543) (lf 8120639543)) (node (lf 40136939708425) (lf 9372080980121890029592) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 14228553884) (lf 6376087583) (lf 141304022384744) (lf 14228553884)) (node (lf 101166882300040) (lf 139654890217658) (lf 93466273398826) (lf 101166882300040)) (node (lf 67623924883483) (lf 3457353) (lf 67623924883483) (lf 67623924883483)) (node (lf 42336231399437) (lf 9372080996614564446262) (lf 42336231399437) (lf 42336231399437)))) (node (node (node (lf 1269901) (lf 64327403610181) (lf 141296371826696) (lf 1269901)) (node (lf 3959676955) (lf 66528037642313) (lf 9395798028) (lf 3959676955)) (node (lf 11745419407) (lf 3178761) (lf 950340) (lf 11745419407)) (node (lf 12819226783) (lf 3228003) (lf 12819226783) (lf 12819226783))) (node (node (lf 112710479126669) (lf 8120901705) (lf 17247535140) (lf 112710479126669)) (node (lf 10551960982613844549646) (lf 8255348851) (lf 111060204470286) (lf 10551960982613844549646)) (node (lf 11363716799950966136882) (lf 3408159) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1630279) (lf 3408249) (lf 1630279) (lf 1630279))) (node (node (lf 97316510998665) (lf 1126021967399051418) (lf 17247928388) (lf 97316510998665)) (node (lf 100617059377319) (lf 2039929) (lf 11408850980) (lf 100617059377319)) (node (lf 8120639513) (lf 3350935) (lf 8120639513) (lf 8120639513)) (node (lf 119310502125705) (lf 9371765736944066543656) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 14429905055) (lf 14967070879) (lf 84671522357256) (lf 14429905055)) (node (lf 1342130966965370923) (lf 16980598973) (lf 111062083518506) (lf 1342130966965370923)) (node (lf 4094074925) (lf 3293515) (lf 4094074925) (lf 4094074925)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1400975) (lf 1761367) (lf 141296639967244) (lf 1400975)) (node (lf 12550643867) (lf 1621361843598065704) (lf 9396191244) (lf 12550643867)) (node (lf 7583703057) (lf 3293453) (lf 137452242026566) (lf 7583703057)) (node (lf 1564857) (lf 3178857) (lf 1564857) (lf 1564857))) (node (node (lf 1216014783430770703) (lf 14564384921) (lf 141304022384676) (lf 1216014783430770703)) (node (lf 270361) (lf 8255332403) (lf 91269800181786) (lf 270361)) (node (lf 11437512784544570728498) (lf 3309861) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 117661570236615) (lf 3277179) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 7674638256168252850312) (lf 8389369941) (lf 17248600134) (lf 7674638256168252850312)) (node (lf 1384489) (lf 69827377979499) (lf 13556596772) (lf 1384489)) (node (lf 12416622761) (lf 3195205) (lf 12416622761) (lf 12416622761)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051))) (node (node (lf 14362787998) (lf 729169) (lf 111059801817096) (lf 14362787998)) (node (lf 102266259734699) (lf 2105473) (lf 557106) (lf 102266259734699)) (node (lf 8389107741) (lf 3539285) (lf 8389107741) (lf 8389107741)) (node (lf 14966972615) (lf 9372062994310682837068) (lf 14966972615) (lf 14966972615))))))
set_option maxRecDepth 524288 in
private def p10721 : Prog := (q (q (ReplayFast.packedGroup 6 0x1ce1e581b080cb0c1418182ee80c30184299844080c3117c1818309055207dc155810d00ca14cc220845f08d20c0c18482a9055604340fb846500c2104c0394065860e0c0c16882cf0276087c03240b7870e0c8a05ac4470896073422240a785b20b32050c3a5077d027e0b9825305d9023e0678087852a153419c4085878a10c2039c54301a901c61ae81b480030b84172800080cf0e6414a40658a920352030c13d089d017e1ce8294809f0e5414a403d843e06f201dc2e705c6000201cc1ed03c500de0e681b080570a5429d81b88053023c036400d84260172000c001060a0c0c0d281a1003a007c010817307ee00ec12a803c8013042c001c1f5054d0006001830506060c1c207802b006e0a641ed802b035606a40778303060a002c1e4806500120004183840f001a0f3c11c815705fe0304014403788da10ec18283030352069409c8451026a0f92001c037036e0c141818307081e00ac1fc8209052e08dc00181d506de0ea4195841100720f3c0ab808680730c0c182802b060e103c1fc82970006022420b4003860a0c0c1fc81ad052206ac0d4800100be0f2400180ef07b500de1818305052206ac0d6803700be013c1e4403786060c140158307081e018414b83f905320f6c00583c9001a0194000802b04160c141818307081e0f3c11c8157017e0bfc014c087065a0e3c1d582b2801300041828303060e103c01581ad052206ac13f827d0416081c1e4840100ba002c0048039006e00a41ed83cf07ba0f4c0aa817d062901860308291051a0762032c02b060a0c0c08e811f07b6002c1e44061860a0c0c29c830506060c1c20782ff02ae0fe411b8001017e0214196838f005608241d582b080a30eac1c78326809f00ac182830305220a340d581a901de076c1ed829b07f100ee01d804f02da05bc221404f889a05a4229403d860a0c0c178403b884e10cc0b58428806b05bc07a402b834a00d414481ad06060c2401583d1007602cc182840d013e02841fa8471081100ee181830900560f44182840d060e102c16182c500cd00ae0158035007900ae1f4803b061e0cc418283030612103413080bd006a0a440d681ab034a0a9c08580a700560fbc1e3403b86060c2405e830708160ca401d83cd0472055c041403b806a0c0c1848291035a06ac01d83c70112018201dc303060e0c242058073080e08b41c48337060a103413080bd006a0bfc01d8199029e054c038808907aa09cc14080b700a2013c20a403b876e0c0c1848307081601cc203822d02360e241ac8337060a10340bf8261017a00d417f81a50342066c032808905b60b240a9807107aa09cc0c9818d05020f7c1fa80fd02e6024401d80b500a2105208dc3090606046c1ec8089064901ce181830906b20c14206817f017a00d4183840b05fe0a440d681ab00e601d41ea8153029e06440cd808900c20f1c08d832507b100ee1c48337060a0c0c184840d04c202f401a830708160bfc14881ad03560b240a9807107aa09cc14080b50076013c02e83c6806b0c141818309081a0c1c205802903ce0f3405f823902ae00d41894315817e14da189c3d104c2029c1e0808285eb0c2420f428586060aa2033c40500ce0f8a0f4c31306f9079e014830906060c1420682ff006a0f4405e826102fe029c19a831307860bd4032c30506060c24206830708160b0c162840500ca0f8a049c31506a900d61828309006a00cc153403d86120c0c1488289035a06ac0d281f503d2008401281e708120174059828508060f1c1e883d5007a024c2124413839a115214dc29b0825029e0bf80a6864b06ac0d480ee86230c44192454180e601aa29cc089079d14de04383c1014d115e183830304520b3a21ec08900f908ce11981b28827000c20b43ff87f606c21fec1b507f708cc06643ef803e01721f6c53b05290fae14a853703c10fa61828303060e0ffc200828d05120fa4161821d07f50fa61848303060e0ffc1fe830506120a9c080843d08da115c14b8299036208cc06543c186620f0419443a786220e9a1f3c3a906dd0f860dd83d783660f2e29e836482a70c0c18383ed060a0fbc0d481a502a6150423643c5849a118a1b0c53901e9097e1a180d284670cfc0bdc38706c1054e181830907d60c1c1f6829707ce0a641eb830507de0bfc148828d051206a40d2821d03ba04e41f48001001a0f84161823304be0f2c0bd815308260bd41e28087065f0c54197454f83620d7614a835d0a9b0eec1c94541858a04e41f0447185c60bc4238443783de150218bc3bb062d028613280a10165107e18182aa850b068414280ba883b107420f81ae87230c541c8437b87820dea21ac437086a06ba1a2c295068a034216ac2fb05a9150e2a181b886d70e1c1b5454b821e03da1a1c54506850d46044806a861b0c341a8453f854a079429f80f686930c341a44549869206f4186836c86430ef4190454386d60e1c1a3425585120a1412a43b38a860a521bac3b306e90d061868340868b0d141de83948a8f0394066454587760ce2185c30b03c514de29b83748a870e6c1bb81e48a83078c1b8c371036114fe1a78377870e0dda185c377052a0c2c1cd437186e214f61dd835c8a770e541b3c3bd06cd0d361d9834c872f0e5c14a4539852a0d3429bc3b3072d14d61de83448a670c241818113055514c623382b9089d) (q (ReplayFast.packedGroup 6 0x3a418b85450059023e012808f0a29020e07481d1019a0cec1b38193033206ec0038005053a0a7c1168157010609f41d3832a811f145c15c84db026a04940478017092d0496152823280b30364044801d001e003402c8124811f023c0838233804613ca103c2a5040d046e0e6811b006d083e00b801501750496092805c835b083c06040f785d203dc17c81ac80a3043c02841958466033a0c4c195017500ce04480690066062412242f1817201ea177c08900f5031607580ed0169000606280008183031406040b5818a02d2147c01101be071c04240c986f20322145c0e30199031e07180d0818b0a3c145821d018a031c03540f3854a03ca01dc10f00750bb608780d08247036c09180dc832b065403e4253850e017208ac11503550916034806d04d202ca0f1c1ef03c5027e10a809f036500d6151803480730a8c01c4165848a05920b0c161027101360e980e9009900b6129802d00090b9e0fe81c485cb006424542d385a613dc15084fc85a70a8c152852683cf079c1a9400183da0002164c50b056a14220b4c22902d1089611482d28283050416441ff819e05d619f80bf82f60ddc05f81b082b708940ff81c4809705a4100811702ea08e4005815b0095002e0b48201022e05d411c804b0016070201ec1f700790b7e0728242801b003c0068012858b0ae415f852c8203073c080415b824e056a080c2c50201056e06c80dd02b603ba16dc1cf03710b1e152811c815302a4035409f813e0b1a168c139030e01aa045c089011601d406d80dd024603ba167c24d06150b3617d82ec859303b406d4295828e036a149c01705310a4617d82d0851b073c0d941e5854a07920edc1db074509560e6829a847f073c1f0420b8452070a0f0c1cd05c506fe0e780e3010906b608682ae82cb08fc0df411f856a0952028c11f00a1032615281e080a7059406440518416014c02881ac8513051c06e41218242046213ec20b0359081e083808e835b047c103417d82fa06b41104247865e020a121c107019506a60fa81a884770994059420d828e05d20fac1c3041a07120f9c199067505760ae80da83db057c0ac80da835f090411d81c28357051406e41a983ba070a0d2c1ef0361068613c82b2830b074c0d8404d809a0012061c243018505d608b80dc829f08a403e410b83b60d8a080c1cf036103ee17d82ce81f308f4122807c815f02bc03440c9848e030a000c001030903060008292816b00040d7409f82f60eba042c3fb03650196188833280c3039c068403982de03da004c1ef07d5000e15a818c80030004001845700c10006004844f0002019423582bf00721122000c001034a06840ba853108c6027c224403b81ca032c1a180d08007000c2358009010a027c01d8448813f0bd4086830506060a941cb834d0181021623482bd089d00ee0008291051203e400c81f4801300042314003800603c417a82a30002043418483030012005c15481f7029e021401d834f01ee05bc14a842a80770ddc0f2846280070bd4224801901f60004184830505220a2400140098002002201cc2a3031a017c1bb830d05460bd40868309060a03cc07b8101007600e4153400185ce018404f810b016a000406440b5816a0a8c16d400185ce01840d281a1013e05d4085828d052207641828303035200041f982df07e106a60fb82e700c2027c22a845308c206e41b285450a7a0b942338309060a0a9c080827d087d042e085846b05ce018404fc305060606940d0809f05dd042e23382b708aa0b9c17a810d06120c1408582a703da07cc0d5811d0a7a06c416681a9020e0b220d5c0b50a9d042e17380610356069400d810a8057073401542e786120c0c0fe82a885cb07b40d840f985ea0c241828303054e03e417740c181820bba053c2b5014d0b8e1ae81b2852b06341bb805f061a0c2418283eb03ca07b401d8295054d0b8611481c485bb0a941f54077809e066414f404b80ee012a16dc46108b20734237400986120c1414882890356069400441a9835606a40d281a1087610d40e68438859b06ac0d481a50342108c21081cd08390b260308397031a0d340bd80f3088a02d40d84087820e021a039c1cd00e50b161e581b880e701cc0dc405b80ba016c0938012858702cc0c3806c830709a40c180b28577008405d42b3832e02ea158c241047606fa155c06309fd06160c28121035d0a6e16c829e8533128c14bc063095d0a5608080f4850b07ec0f040bf838e02fa140c36b037509fe07180ca81ab043c06a427d826a033a139c089002509861cb810f069a03ca12ac2d9058d02fe05f81c084a703a40654239822e036211bc1c7036108261b881e082cf0c3406580f301be043406c40c182ce03da05fc1f703c102f6054806e816b018405a40a5817a0292029c0c100a5020e05f8082840f0c0415941e7871e0e0a0edc357063906f61c3831e836b0e1c18d41ad87720e020cdc3a5075906661de83a083270ef418c419187760e7a0c6c39b052905fe1c6828082fb0e2c140417387120a02064c309050901560608054801b0324006405b8192016a02ec0c900b902ce06280b281870c1c16e40bb818602ea0b6c19b05020e441ad4169840207120aac0e501a5054e0a9852f057e142a0a9c2bd057614320a7c2bb08d1021e04380ca823b0e4c14a411b879606ea07ec3d70371) (ReplayFast.packedGroup 6 0x13fa029c10f00a60c8401f8097013214fa029c2a506960dcc029854a8023004414b405381360792008c0510022023400c805700de0a94031850701b2142402982b50a15015e031850280230aac04680630926018c02884af00c6024428181ef0a12141c02e850b002204cc035847d0112074403480f300d90046072805902ae015c1fe813b08fa071c10a8011087901ae026810b0309014602880bb004a12f2028c021003600940358051090e128c03f84cc80d7014403540bb80c6014426c40b3857212ea028c01b004202ca002c051000902ce0138063013b141c24984af00fe13b2046c0630a0101fe083803a80f304b40774041828e010201ec53506ce0bec06980d10276043416a803d055d0176114816900f207d40ad808d0312017203cc22902d204940d440538452082c02980fb0286030a02dc02d098500ce00c8089006601a4036818301fd012603c81a100f9010606e82e104520104024827b00b501ce08480fe80af0a6c0f980cc808f08a41708125008e0bba007c05701d6003a020c22900fd0046044807304e60d44008809d0586010409382528117139c03184be800300040fe808b03d60704173823d04ea03e4143826504c60d440ee406f80c613b2000c1fd0116009c01081c103d6093c12882e7047a030410882a905fa0ab403782eb054e000409040b181ce0a72045c1fd038a088c0f8808a80eb035c276406f83fa02cc0ce81a3017601b403781650162009c03a808b8382071411381ac80eb07f40b2802103d609440e082e70182084415680750232022c06d40b3816602ee0fe82b1017607ac131821c81af018c26040bb8562099c10e40b383fa0094037801b016608ec13581ea8147041c1a081668117045c05180d700f2022c03f40a3814602ea06cc0e5021e0d12029c14f00a6089205fc12f017e037c1a780d9021a02b2097c2a503de05d412140c5818a0362096c16302b904a6286824d0a05049611482e105de022413d8188823708d408d411f8402070208dc1510436091c1bf40f983d6009412b405981ca0162079c269043902ee13b82b2817307ec0dc4077856a0b6403b40ad820e03ca055c2a1059d027604e8540813f0af415c852a810b04c409780588107013c08e85350a8a02b4069407b83de0822039c08900f101ae01384c080bb070c177807b011a077202dc14705120acc03f404581f206a2021c1ab028a065c03c402d80d602ac0168063099e12f415c813500b6132426681cd010611dc044804300f2037421e8279008a0aca021c4cd0992051c26882d90086037c02e40438112036400780a700e6010c141818905dd016e25e84cf00b6037c06d814709a202140e384cd01d20b6423b809f0251021606f81c300ea004c23b80e90999016e25e84cf019a0cf40cd805b038e082c26884cd023e074c10a812908ed016e25e80cd0676064c04282150252016c23b406b815600b403184cf097a12fc09a8125042a046c26480b9019a0cec0c98535025211dc03581c700b7001c040805a80d700b4031820b01a604f4268405b897a01b403581870272067c0ac807900fa09e415d820f0176132c243801f00b61302094c08900da01ac0c38139033e057c0ac800f087a01e411380410175046e055802d00c6133c25e84bf024a086410b8135085e10b408d80b90156033419d833f06ce14d40bd80d3027a06ec0dc81b104e2080c0be4125805a018c2678135015602e406680850676071c29a80d3027a134410584c90237073426640b981ca1332056c129019902ae031802d098d029e009800f04260762047c2d100d901ce09d821f00ea029c00983b5038e0a0202ec0cd03e60a7a02cc25f019900b601281d7005a04b409781350a46005c24f8059004613ea02cc2a5006f041c1b0402d8046023c0eb8037005a016402e823301d203342a28017093e123c15c82c680bb07bc02d8157004613e202cc02d006e075c047801700b2022402e4059805a00dc0eb808f002e016402ec47300b6008c23d405b83de0a9408381fe80b3005c00e8059042a06bc10e8287015a01a402d800d00ba0a3a02dc1a3034e04e2016c03703ae00940478523002e126c016847f0112007401184f7020e033c19f817b00b208540d7821d03660a1c0e3805a80b30224035806d0156027409c815900f100b629081d301d2055c066802d06760ec40c9804d000e12dc04080b905e201e410f82290276029c292403783ae009404780370a46146409a8521039a020c23f80170112126c01184f7020e033c0ca833b042a0d9c03581bb013a087c1774037845a00dc28e82b903ae049400b84990046081c27a4037811e075c122803700e6046c1b181fb043e0d0413e8157019a037c07282dd052611d402c84a885bb02e4177823908f109f60eb8135003a12ea122c08f03de091415c8017093d09160e681ef002e00740118483091e07ec0dc82a507d908b6047822d03de08ce00b849c845b08b415c8528845b146c00e8023097213e40fd82dc83af13840eb822d011e08cc26e8017091607bc11b82a50046135a11bc3eb023a07dc29e8237038108ce01284de80b7016c008422d804a023c0eb84df045a0a9400e84a703f601cc0f782e509ad08b60e6804f06ce06e40fd801d094d075e15c84e283a3088c0eb81c282af074c07483fe824b137409a851c805b))) (q (ReplayFast.packedGroup 6 0x8ac138814d059604ac0bb822103ce04da00cc1cf0006020c11f81bf01c600ac14680fd06be09c40c98535000e031c069822f029a063c165812b002f088409f8093070900060008013802613a426e8019000a004401b8501002e027200cc4f50032144c280800309ba117422d8499005e004428f801b001e00741ba817b0682009c28c81ef034a00240128021046209b4102824b02e605fc1bd83e7043604d42a3828b03a900c609b821b03d20d4a017c03300221372005c013005a139a002c00b000900ae00582e28053002c03740258016078a004c00b001100860058070803b002c02f401b80160e5a00ac00b00cd003e005818c801b013c005c00d0016008c02d80630542003c281400b801600a2007c0270019002e046800d0007002c00f8002801b003c00a800d054a004402884de802b0054169802500e9005600782d30042020c012801b054600f400a8063094a01fc26940158076020a007c01309ca0a94275808f004a12fa006c01109ad002e011808a800b003404c84d909fe00c408e819100be0d240c681b5001a06dc00580e3010e0014283400d8a0213640068031003600840128397069a0044078802b0072041c13084b300821282006c50309fe1364018800d002e0054257802f098500361cb834d002200342828491020e098401a84ad003a132a006c00d001e124a006c04f0a6a0e5c1a6818d06ee02dc1b5810f04c207ec00680b9050a152c06a82ed015a0414081803f04b209bc0e581c90316052c20d841902d900c626c801100d900be0fd8052801f04742a28397069a06341bb81bd020e021c00481ef005e00c40f1800f04fe033c07081f900aa025412d817900ca0292005c501001611f2020c2a302de0adc1b0403d80c2018c2444039892a120401c8484805700ac27740338a020afc28f402b8a2212c401c84c48017077c0054013807a000a006c1fb0765000e01684d9001a12bc00680b30082000c006802b0066009425c84b7004612ac15281b703c2085400980428067003414c402b896a00360168041001a008c27f84ed004a140c02481fb00f2015a006c02d0082000c00684ff0a0607ec044804500660124034802b0a0d00ce08a81410136044c0848033030203fa006c02d0006010401384ff003613b42498089022a0504022809b0a16068c00680df0486141c19d81cd03320172024c4ed054a140a001c02d095e010402681fb0096000c016804908fa073c02c807b00ad01260258041009a07ec0168003004611f40e782db01fa0d941b482150a7a0dd40d284ed054a0794033824900d2124c16682f700910136016804d0a05018624a82a3091901660118096809b0094001c059095e01640268061008211f4284850309fe0a940fd800300d6142a026c059095e016428484ff0036124c020805908fa073c283806b009a142a030c29900b201842768059008211f427f8503039e07ec00c849305b60f2c0d2404d81d201340ed829a80c3009c03a40498152058405e40458512051c02440378a3e126415182bf006d010601684d9005a14040518061005a142428381df0096010423e82a501d2074c03b80450a15028e01680998002140a030c0990a02026427684af0002010427f80830a0e140c23e8061010902860008040813b018c2644099808e01ca048c02300b5012e01684fe807b012c00f8021007a140410684ed0a060a9411c80df0a1613fc2848069009e066412a850680f3028c0f780c880e700b42764029805a1432009c12d03da03b400980290482029a036c2c50a1a0adc284406b828e0a2414a812300f20122033c3ed05b501161058229028e0112030c1ef00d5011e0118058808300b400585028077041c259803b0a1d002e01680470016016c00b84ff09b2124c01184ed0082141a023c02d09ce13fc016800b0986011c02bc0170925011e01684d9008e13b4152809c808f00b4005802309850106072812e801f041c07a400b80ae003c08f81c70016007c03184ff09da139c152806d086e02340944039821e00e2007c00f0556018c02084d909ce12bc0308091008d018628682a102a602ac0f784930032141c06c84ec8083003c03182ab0122010428682a10252054c03380a101320e5c1d98493069a07dc00c806109d9003e007809100e6023402084d480e7003c0088073011f018c273407381220102007c069001d010e044808e801f0aac03184d90022139c00782a509da044c08a80730189003e26c801109ce07440a08099092602240578043001e02d2057c2f70112023c057821d04c60604179407382e201ca04fc1ef015502760f780be813702d408880c480c305bc030409983de08da01bc16b006d025e15282a109e1018615180f6800b039c0e98061000a02c2046c011010700b426c405980c6016a01ec063003a016a008c02d00b2004404184ed00da014428182a50a0e039416f8087067600f416440858032124a041c01f0021016602c80110a0e14040728169023e142c0e3801f09da0a9403b850880df0214041406d802a124a001c00306d60b6a034c09f05910046016801100b6008c00b809c80b301442814011852e0144008805700d2018c283805901ca02e41b2836d03220d2414f815505ae04ec14840698022014402b80630a16141c072805901720d940c8805d8536142202cc507039a) (q (ReplayFast.packedGroup 3 0x11c26c801f0006009c2814003800e004c257808503f6000c008806d0011001e050847c800301cc00680070001003601180030106004402d800d005a1434036809f01090036001808301c600a42814007810600640e7800301c6003416d801502020d941b6825d062e15141a480070516032c0698235029a0b040bb812b0061003600180190036073c00781b104ba003419d828b0582038c08d8007036a0c5c1a38365018e034c0dd818f02920b2c095822b04e2005a00dc1cf0006038c1b381930a6a06ec00380d3043e020409d807c801f038c0e7835f06c605ec1b381930a6a0d0400781bb000e034c14580cb0582) (ReplayFast.packedGroup 0 0x2d0016001400082ab012201ca000c0730002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10721 : (runProg 5 (evenMask 217) (s10721,get4 s10721 0) p10721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h114 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s10721 := ⟨⟨⟨⟨⟨Z141,(R u119 Z2022 119),Z5816,Z141⟩,⟨Z565,(R u48 Z2471 48),(R Z6890 u89 89),Z565⟩,⟨Z1095,(R u48 (R u32 Z3284 32) 48),(R (R (R Z7698 u41 41) u89 89) u105 105),Z1095⟩,⟨(R u96 Z1546 96),Z3719,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z2212 u11 11) u41 41),Z6068,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z653 69),(R u49 Z2698 49),(R Z7071 u89 89),(R u69 Z653 69)⟩,⟨(R u96 Z1229 96),Z3384,(R (R (R Z7797 u41 41) u105 105) u116 116),(R u96 Z1229 96)⟩,⟨(R u96 Z1647 96),Z3794,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨(R u69 Z328 69),(R u112 Z2279 112),(R (R Z6424 u41 41) u105 105),(R u69 Z328 69)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2956,(R (R Z7427 u41 41) u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u75 Z1394 75),Z3496,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3875,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z405,(R u48 Z2364 48),Z6600,Z405⟩,⟨Z990,Z3114,(R (R (R (R Z7546 u41 41) u82 82) u105 105) u116 116),Z990⟩,⟨(R u96 Z1451 96),Z3639,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5597,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨Z185,(R u48 Z2047 48),Z5865,Z185⟩,⟨(R u75 (R u74 Z593 74) 75),(R u112 Z2479 112),Z6945,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u118 Z1130 118),(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7715 u41 41) u89 89) u105 105) u122 122),(R u118 Z1130 118)⟩,⟨(R u96 Z1559 96),Z3759,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨Z247,(R u75 Z2235 75),(R Z6308 u89 89),Z247⟩,⟨(R u74 Z702 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7100 u41 41) u105 105),(R u74 Z702 74)⟩,⟨(R u9 Z1257 9),Z3433,(R (R (R (R Z7820 u41 41) u105 105) u116 116) u122 122),(R u9 Z1257 9)⟩,⟨(R u96 Z1654 96),Z3830,(R u96 Z1654 96),(R u96 Z1654 96)⟩⟩,⟨⟨(R u69 Z342 69),Z2295,(R (R Z6468 u41 41) u105 105),(R u69 Z342 69)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3009,(R (R Z7454 u41 41) u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1414 32),Z3506,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1819,Z4903,Z1819,Z1819⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u112 Z2387 112),(R (R Z6648 u41 41) u105 105),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1005,Z3131,(R (R Z7598 u41 41) u105 105),Z1005⟩,⟨Z1483,Z3645,Z1483,Z1483⟩,⟨(R u69 Z1906 69),Z5692,(R u69 Z1906 69),(R u69 Z1906 69)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2073 112),(R Z5930 u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z618,(R u112 Z2484 112),(R Z6984 u89 89),Z618⟩,⟨(R u119 Z1181 119),Z3335,(R (R Z7731 u89 89) u122 122),(R u119 Z1181 119)⟩,⟨(R u32 Z1578 32),Z3764,(R u32 Z1578 32),(R u32 Z1578 32)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u48 Z2253 48),(R (R Z6324 u41 41) u105 105),(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z716 74),(R (R Z2861 u54 54) u55 55),(R (R Z7125 u89 89) u122 122),(R u74 Z716 74)⟩,⟨(R u9 Z1270 9),Z3452,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3850,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z360,Z2335,(R (R Z6512 u89 89) u116 116),Z360⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z3047 u115 115) u121 121),(R (R Z7472 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1425 32),Z3525,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z1828,Z5189,Z1828,Z1828⟩⟩,⟨⟨(R u75 Z544 75),(R u48 Z2406 48),(R Z6708 u122 122),(R u75 Z544 75)⟩,⟨Z1042,(R Z3155 u117 117),(R Z7642 u89 89),Z1042⟩,⟨Z1501,Z3661,Z1501,Z1501⟩,⟨(R u118 Z1958 118),Z5715,(R u118 Z1958 118),(R u118 Z1958 118)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z2153,(R Z6057 u89 89),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u9 Z631 9),Z2646,(R (R Z7002 u41 41) u105 105),(R u9 Z631 9)⟩,⟨Z1195,Z3352,(R (R Z7769 u41 41) u105 105),Z1195⟩,⟨(R u32 Z1628 32),Z3771,(R u32 Z1628 32),(R u32 Z1628 32)⟩⟩,⟨⟨Z289,(R u48 Z2261 48),(R Z6368 u82 82),Z289⟩,⟨(R u75 Z761 75),(R u49 Z2902 49),(R (R (R Z7152 u41 41) u105 105) u116 116),(R u75 Z761 75)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z3488,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z398,(R u48 Z2350 48),(R Z6568 u98 98),Z398⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3054,(R (R (R (R Z7515 u41 41) u82 82) u89 89) u105 105),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1440 96),Z3615,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5414,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u112 Z2434 112),(R (R Z6811 u41 41) u105 105),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1070,Z3211,(R (R (R Z7667 u41 41) u105 105) u116 116),Z1070⟩,⟨(R u32 Z1531 32),Z3670,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z1978,Z5788,Z1978,Z1978⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R u48 Z2032 48),Z5834,Z160⟩,⟨(R (R Z588 u10 10) u11 11),(R u112 Z2473 112),(R (R Z6894 u41 41) u105 105),(R (R Z588 u10 10) u11 11)⟩,⟨Z1096,(R u112 (R u96 Z3300 96) 112),(R (R (R Z7705 u41 41) u89 89) u105 105),Z1096⟩,⟨(R u96 Z1548 96),Z3722,(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u75 Z2224 75),(R Z6080 u116 116),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u69 Z659 69),(R u49 Z2699 49),(R (R Z7075 u41 41) u105 105),(R u69 Z659 69)⟩,⟨(R u96 Z1232 96),Z3388,(R (R (R Z7800 u41 41) u105 105) u122 122),(R u96 Z1232 96)⟩,⟨(R u96 Z1649 96),Z3800,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u69 Z329 69),(R u112 Z2285 112),(R Z6452 u89 89),(R u69 Z329 69)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2958,(R (R (R Z7437 u41 41) u89 89) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u75 Z1396 75),Z3498,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3878,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u112 Z2375 112),(R (R Z6604 u41 41) u105 105),(R u9 (R u1 Z423 1) 9)⟩,⟨Z992,Z3115,(R (R (R (R Z7549 u41 41) u82 82) u105 105) u122 122),Z992⟩,⟨(R u96 Z1456 96),Z3641,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5649,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨Z186,(R u48 Z2050 48),Z5870,Z186⟩,⟨(R u75 (R u74 Z594 74) 75),(R u112 Z2480 112),(R (R (R Z6952 u41 41) u82 82) u105 105),(R u75 (R u74 Z594 74) 75)⟩,⟨(R Z1142 u82 82),Z3326,(R (R (R Z7716 u41 41) u89 89) u105 105),(R Z1142 u82 82)⟩,⟨(R u32 Z1573 32),Z3760,(R u32 Z1573 32),(R u32 Z1573 32)⟩⟩,⟨⟨Z262,(R u48 Z2243 48),Z6320,Z262⟩,⟨(R u74 Z703 74),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7111 u41 41) u105 105),(R u74 Z703 74)⟩,⟨Z1258,Z3436,(R (R (R Z7830 u41 41) u105 105) u122 122),Z1258⟩,⟨(R u96 Z1656 96),Z3831,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R Z351 u67 67),Z2303,(R Z6472 u116 116),(R Z351 u67 67)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3015,(R (R Z7461 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1418 32),Z3519,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z1820,Z5001,Z1820,Z1820⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2389 112),(R (R Z6652 u41 41) u105 105),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1021,Z3134,(R (R Z7605 u41 41) u105 105),Z1021⟩,⟨Z1484,Z3649,Z1484,Z1484⟩,⟨(R (R Z1918 u97 97) u117 117),Z5704,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u112 Z2074 112),(R Z5942 u122 122),(R (R Z191 u66 66) u67 67)⟩,⟨Z622,(R u112 Z2487 112),(R (R (R Z6985 u41 41) u89 89) u105 105),Z622⟩,⟨(R u119 Z1187 119),Z3337,(R (R (R Z7734 u41 41) u98 98) u105 105),(R u119 Z1187 119)⟩,⟨(R u32 Z1580 32),Z3765,(R u32 Z1580 32),(R u32 Z1580 32)⟩⟩,⟨⟨(R u69 Z281 69),(R u48 Z2254 48),Z6348,(R u69 Z281 69)⟩,⟨Z721,(R (R Z2864 u54 54) u55 55),(R Z7127 u89 89),Z721⟩,⟨Z1307,Z3455,Z1307,Z1307⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3854,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z377,Z2341,(R Z6532 u89 89),Z377⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z3049 u115 115) u121 121),(R Z7478 u116 116),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1426 32),Z3569,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z1834,Z5192,Z1834,Z1834⟩⟩,⟨⟨(R u75 Z545 75),(R u48 Z2408 48),(R (R Z6724 u41 41) u105 105),(R u75 Z545 75)⟩,⟨(R (R Z1065 u5 5) u17 17),(R (R Z3156 u117 117) u121 121),(R (R (R Z7645 u41 41) u98 98) u105 105),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1513 u89 89),Z3663,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u118 Z1960 118),Z5716,(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z2159 u10 10) u41 41),(R Z6059 u89 89),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u9 Z637 9),Z2647,(R (R Z7009 u41 41) u105 105),(R u9 Z637 9)⟩,⟨(R u32 Z1218 32),Z3357,(R (R (R Z7776 u41 41) u105 105) u116 116),(R u32 Z1218 32)⟩,⟨(R u32 Z1642 32),Z3773,(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨Z300,(R u112 Z2269 112),(R (R Z6380 u82 82) u116 116),Z300⟩,⟨Z774,(R u49 Z2904 49),(R (R (R Z7155 u41 41) u105 105) u122 122),Z774⟩,⟨Z1360,Z3489,Z1360,Z1360⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3866,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z401,(R u48 Z2352 48),(R (R Z6573 u41 41) u105 105),Z401⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3075,(R (R (R (R Z7524 u41 41) u82 82) u98 98) u105 105),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1444 96),Z3619,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z1869 u116 116),Z5417,(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u112 Z2436 112),(R (R Z6822 u41 41) u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u69 Z1071 69),(R u119 Z3248 119),(R (R (R Z7670 u41 41) u105 105) u122 122),(R u69 Z1071 69)⟩,⟨(R u32 Z1532 32),Z3708,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1990,Z5801,Z1990,Z1990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u48 Z2035 48),Z5849,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z590 u11 11),(R u112 Z2475 112),(R Z6935 u89 89),(R Z590 u11 11)⟩,⟨Z1100,(R u112 (R u96 Z3306 96) 112),(R Z7711 u89 89),Z1100⟩,⟨(R u96 Z1556 96),Z3724,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z2232,Z6112,(R u69 (R u65 Z238 65) 69)⟩,⟨(R Z694 u10 10),(R u49 Z2700 49),Z7081,(R Z694 u10 10)⟩,⟨(R u96 Z1235 96),Z3395,(R (R Z7801 u41 41) u105 105),(R u96 Z1235 96)⟩,⟨(R u96 Z1651 96),Z3823,(R u96 Z1651 96),(R u96 Z1651 96)⟩⟩,⟨⟨(R u69 Z340 69),(R u112 Z2286 112),(R Z6456 u98 98),(R u69 Z340 69)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2959,(R (R Z7441 u89 89) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u75 Z1403 75),Z3500,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3879,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u74 Z501 74),(R u112 Z2378 112),(R (R (R Z6632 u41 41) u105 105) u116 116),(R u74 Z501 74)⟩,⟨Z993,Z3120,(R (R Z7571 u41 41) u105 105),Z993⟩,⟨(R u96 Z1458 96),Z3642,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5652,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨Z187,(R u112 Z2061 112),Z5871,Z187⟩,⟨(R u75 (R u74 Z595 74) 75),(R u112 Z2482 112),(R Z6971 u89 89),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1148,Z3328,(R (R (R Z7717 u41 41) u89 89) u105 105),Z1148⟩,⟨(R u32 Z1575 32),Z3761,(R u32 Z1575 32),(R u32 Z1575 32)⟩⟩,⟨⟨Z263,(R u48 Z2248 48),(R (R Z6321 u41 41) u105 105),Z263⟩,⟨(R u74 Z704 74),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7120 u89 89),(R u74 Z704 74)⟩,⟨(R u9 Z1260 9),Z3437,(R (R (R Z7831 u41 41) u105 105) u122 122),(R u9 Z1260 9)⟩,⟨(R u96 Z1657 96),Z3847,(R u96 Z1657 96),(R u96 Z1657 96)⟩⟩,⟨⟨Z354,Z2315,Z6492,Z354⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z3023 u51 51),(R (R (R Z7468 u41 41) u105 105) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1419 32),Z3521,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1821,Z5053,Z1821,Z1821⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2403 48),(R (R Z6664 u116 116) u122 122),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1023,(R (R Z3152 u117 117) u121 121),(R (R (R Z7636 u41 41) u89 89) u105 105),Z1023⟩,⟨Z1485,Z3651,Z1485,Z1485⟩,⟨Z1924,Z5706,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z2136,Z5956,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u9 Z624 9),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6991 u89 89),(R u9 Z624 9)⟩,⟨(R u119 Z1192 119),Z3339,(R (R (R Z7741 u41 41) u98 98) u105 105),(R u119 Z1192 119)⟩,⟨(R u96 Z1604 96),Z3767,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R u69 Z282 69),(R u48 Z2255 48),(R (R Z6362 u82 82) u98 98),(R u69 Z282 69)⟩,⟨(R Z746 u11 11),(R u49 Z2895 49),(R (R (R Z7130 u41 41) u98 98) u105 105),(R Z746 u11 11)⟩,⟨Z1316,Z3456,Z1316,Z1316⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3856,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z378,(R Z2343 u105 105),(R (R (R Z6544 u41 41) u98 98) u105 105),Z378⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z3051 u115 115) u121 121),(R (R (R Z7494 u41 41) u82 82) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1431 32),Z3579,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z1843,Z5309,Z1843,Z1843⟩⟩,⟨⟨(R u75 Z548 75),(R u112 Z2428 112),(R (R Z6741 u41 41) u105 105),(R u75 Z548 75)⟩,⟨(R (R Z1067 u5 5) u17 17),(R Z3184 u54 54),(R (R Z7653 u41 41) u105 105),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1514 u89 89),Z3665,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R Z1972 u98 98),Z5749,(R Z1972 u98 98),(R Z1972 u98 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R Z2183 u98 98) u105 105) u122 122),(R Z6062 u98 98),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u69 Z646 69),(R (R Z2651 u50 50) u51 51),(R (R (R Z7016 u41 41) u105 105) u116 116),(R u69 Z646 69)⟩,⟨(R u32 Z1219 32),Z3359,(R (R (R Z7779 u41 41) u105 105) u122 122),(R u32 Z1219 32)⟩,⟨(R u96 Z1643 96),Z3774,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z309,(R u112 Z2273 112),(R (R Z6392 u82 82) u122 122),Z309⟩,⟨(R u48 (R u32 Z793 32) 48),(R u49 Z2908 49),(R (R (R Z7404 u41 41) u82 82) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1375,Z3493,Z1375,Z1375⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3868,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z403,(R u48 Z2359 48),(R (R Z6575 u41 41) u105 105),Z403⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z3104 u116 116) u122 122),(R (R (R Z7532 u41 41) u82 82) u105 105),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1445 96),Z3632,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5508,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u48 Z2462 48),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u69 Z1082 69),(R u119 Z3252 119),(R (R Z7672 u41 41) u105 105),(R u69 Z1082 69)⟩,⟨(R u32 Z1533 32),Z3713,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u119 Z2015 119),Z5813,(R u119 Z2015 119),(R u119 Z2015 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u48 Z2044 48),Z5859,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z591 u10 10),(R u112 Z2478 112),(R (R Z6939 u41 41) u105 105),(R Z591 u10 10)⟩,⟨Z1101,(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7712 u41 41) u89 89) u105 105) u116 116),Z1101⟩,⟨(R u96 Z1557 96),Z3756,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u75 Z2233 75),Z6304,(R u69 (R u65 Z239 65) 69)⟩,⟨(R Z697 u10 10),(R u118 (R Z2784 u117 117) 118),(R (R (R Z7088 u41 41) u82 82) u105 105),(R Z697 u10 10)⟩,⟨(R u96 Z1244 96),Z3397,(R (R Z7802 u41 41) u105 105),(R u96 Z1244 96)⟩,⟨(R u96 Z1652 96),Z3829,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u69 Z341 69),(R u112 Z2287 112),Z6460,(R u69 Z341 69)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z2970 u50 50),(R (R (R Z7446 u41 41) u98 98) u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u75 Z1406 75),Z3505,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z1818,Z4900,Z1818,Z1818⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2385 112),(R (R (R Z6644 u41 41) u105 105) u122 122),(R u74 Z504 74)⟩,⟨Z999,Z3121,(R (R (R Z7581 u41 41) u89 89) u105 105),Z999⟩,⟨Z1466,Z3644,Z1466,Z1466⟩,⟨(R u69 Z1901 69),Z5671,(R u69 Z1901 69),(R u69 Z1901 69)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2067 112),Z5872,(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z605 74),(R u112 Z2483 112),(R (R Z6975 u41 41) u105 105),(R u74 Z605 74)⟩,⟨Z1160,Z3331,(R (R Z7722 u89 89) u116 116),Z1160⟩,⟨(R u32 Z1577 32),Z3763,(R u32 Z1577 32),(R u32 Z1577 32)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u48 Z2249 48),(R (R Z6323 u41 41) u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨(R u74 Z714 74),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R (R Z7121 u41 41) u89 89) u105 105),(R u74 Z714 74)⟩,⟨(R u9 Z1264 9),Z3439,(R (R Z7832 u41 41) u105 105),(R u9 Z1264 9)⟩,⟨(R u96 Z1658 96),Z3848,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨Z357,Z2329,(R (R (R Z6508 u41 41) u89 89) u105 105),Z357⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z3046 u115 115) u121 121),(R (R (R Z7471 u41 41) u105 105) u122 122),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1420 32),Z3524,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z1822,Z5056,Z1822,Z1822⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u48 Z2405 48),(R Z6672 u116 116),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z3153 u117 117) u121 121),(R (R Z7640 u89 89) u122 122),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1486,Z3656,Z1486,Z1486⟩,⟨Z1931,Z5707,Z1931,Z1931⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2150,(R Z6008 u116 116),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u9 Z630 9),Z2645,(R (R (R Z6994 u41 41) u98 98) u105 105),(R u9 Z630 9)⟩,⟨(R u119 Z1193 119),Z3351,(R (R (R (R Z7751 u41 41) u98 98) u105 105) u122 122),(R u119 Z1193 119)⟩,⟨(R u96 Z1606 96),Z3769,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z288,(R u48 Z2259 48),(R (R Z6364 u82 82) u98 98),Z288⟩,⟨(R Z749 u11 11),(R u49 Z2898 49),(R (R Z7145 u41 41) u105 105),(R Z749 u11 11)⟩,⟨(R Z1330 u10 10),Z3462,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z1765,Z3859,Z1765,Z1765⟩⟩,⟨⟨Z391,(R Z2344 u105 105),(R (R Z6560 u98 98) u122 122),Z391⟩,⟨Z967,Z3052,(R (R (R Z7505 u41 41) u82 82) u105 105),Z967⟩,⟨(R u32 Z1432 32),Z3613,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1853,Z5362,Z1853,Z1853⟩⟩,⟨⟨(R u75 Z557 75),(R u112 Z2431 112),(R (R Z6786 u41 41) u105 105),(R u75 Z557 75)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u118 Z3193 118),(R (R Z7660 u41 41) u105 105),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u32 Z1530 32),Z3668,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z2189,(R Z6064 u98 98),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u69 Z652 69),(R (R Z2652 u50 50) u51 51),(R (R (R Z7019 u41 41) u105 105) u122 122),(R u69 Z652 69)⟩,⟨(R u32 Z1221 32),Z3378,(R (R Z7781 u41 41) u105 105),(R u32 Z1221 32)⟩,⟨(R u96 Z1644 96),Z3793,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2275 112),(R Z6400 u82 82),(R (R Z326 u3 3) u5 5)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u49 Z2911 49),(R (R Z7416 u41 41) u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1383 u11 11),Z3495,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3870,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩⟩,⟨⟨Z404,(R u48 Z2360 48),(R (R Z6576 u41 41) u105 105),Z404⟩,⟨Z989,Z3107,(R (R (R Z7539 u41 41) u82 82) u105 105),Z989⟩,⟨(R u96 Z1450 96),Z3633,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1871,Z5583,Z1871,Z1871⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2465 48),(R (R Z6856 u41 41) u105 105),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1090 u81 81) u117 117),Z3264,(R (R (R (R Z7690 u41 41) u89 89) u98 98) u105 105),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u32 Z1535 32),Z3715,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u119 Z2020 119),Z5815,(R u119 Z2020 119),(R u119 Z2020 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10721 ok10721)
