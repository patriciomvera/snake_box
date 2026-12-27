import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s14626 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 909835981346619428) (lf 286731) (lf 286731)) (lf 1522266157846519874) (lf 3359031) (lf 9371909873022863589454)) (node (lf 1319065) (lf 8523603999) (lf 3309947) (lf 141301337702436)) (node (lf 12282388647) (lf 1153054011328954544) (lf 8043618171436002656284) (lf 1157560359734657128)) (node (lf 614467) (lf 68727329366109) (lf 8043618181331607306286) (lf 13288128580))) (node (node (node (lf 10035389090458612408332) (lf 1126008766681628740) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 16577650887) (lf 3293515) (lf 9372081028500401651824)) (node (lf 1384489) (lf 1810593) (lf 1080976068271767587) (lf 1098969579348983846)) (node (lf 1531963) (lf 1675407238955171892) (lf 8043555122140730982430) (lf 1157562559697469558)) (node (lf 14362935495) (lf 9445881518900173848766) (lf 9298140896832749518900) (lf 134153975529546))) (node (node (lf 32437673631771) (lf 67626072694859) (lf 3195235) (lf 17248698450)) (node (lf 1450159) (lf 136904835670185) (lf 6862891440528599253016) (lf 1157562555134066738)) (node (lf 8389107741) (lf 16712130775) (lf 8043708244528061857822) (lf 97866870046746)) (node (lf 14631420107) (lf 3318163) (lf 8855355991966666555450) (lf 891810587452260364))) (node (node (lf 14832345243) (lf 8389369947) (lf 3211639) (lf 141303753916428)) (node (lf 11289668611578937106466) (lf 69826438094895) (lf 8043492070646436053020) (lf 1157540566511796298)) (node (lf 1056831) (lf 2056315) (lf 8855274917277769089064) (lf 15972810788)) (node (lf 14966972615) (lf 3359007) (lf 9150666026733141884986) (lf 9224470999834437779482)))) (node (node (node (node (lf 5033385995) (lf 945866977925742628) (lf 5033385995) (lf 5033385995)) (lf 119861130461395) (lf 3440961) (lf 9371927887421373104206)) (node (lf 417827) (lf 17114587343) (lf 3506557) (lf 141303753916452)) (node (lf 9076653869361651925158) (lf 2007219) (lf 9371783744745506291740) (lf 134151224066156)) (node (lf 1459208065542299714) (lf 1153060609204125884) (lf 9150485876150976970798) (lf 16509747268))) (node (node (node (lf 14295474329) (lf 9224317901636362715206) (lf 14295474329) (lf 14295474329)) (lf 5973385289) (lf 3293523) (lf 1318924)) (node (lf 1044936280432255142) (lf 1712289) (lf 1135039055815114787) (lf 1157562554328760358)) (node (lf 12685107379) (lf 139104933028021) (lf 8043591150937750011934) (lf 11945787404)) (node (lf 12101532535098593321028) (lf 1056889) (lf 8855337975369133785142) (lf 14093746258))) (node (node (lf 50031738740763) (lf 121510733439131) (lf 3342691) (lf 17248993398)) (node (lf 1958063) (lf 1117024664621220008) (lf 8043618169236979400728) (lf 141303619682372)) (node (lf 4228341815) (lf 17114783959) (lf 9150566932148176764958) (lf 115459056353306)) (node (lf 59928551710733) (lf 3482023) (lf 9298086856935755857978) (lf 1126008766681628684))) (node (node (lf 1302683) (lf 8389369885) (lf 3342711) (lf 141297579491354)) (node (lf 12550856883) (lf 140203907735759) (lf 9371657643955939688476) (lf 1157559258209747018)) (node (lf 1564833) (lf 69827243499579) (lf 9371765739143089799212) (lf 11140628518)) (node (lf 5436465169) (lf 3227941) (lf 9298276015816687157320) (lf 97861098684452)))) (node (node (node (node (lf 9887797121271134789642) (lf 1126010965704917028) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 14564368595) (lf 3547567) (lf 9298140915524447191126)) (node (lf 30239724216359) (lf 1056857) (lf 3408255) (lf 891803996489564198)) (node (lf 3825541145) (lf 2056403) (lf 8855419025868775440412) (lf 137449758998636)) (node (lf 47834058006599) (lf 69826975227999) (lf 9150548926545760272430) (lf 130855172161606))) (node (node (lf 14362591384) (lf 5973286937) (lf 3375457) (lf 11141390374)) (node (lf 1425580) (lf 66528037642313) (lf 5829873768000938803216) (lf 1157536166854606898)) (node (lf 12550824091) (lf 69827109511255) (lf 7896044219945569435678) (lf 14093533196)) (node (lf 50032947060747) (lf 2105593) (lf 9298140897932261146678) (lf 137453047332946))) (node (node (lf 120409073901723) (lf 9224371956933029675210) (lf 3211631) (lf 10805084172)) (node (lf 7583703057) (lf 68726792233005) (lf 6420178592157042720796) (lf 1157540566243360838)) (node (lf 4228309023) (lf 2039929) (lf 7379481348182792060968) (lf 137449289236506)) (node (lf 14765654221) (lf 3440913) (lf 8855401027962940342330) (lf 909811792090529818))) (node (node (lf 1826975) (lf 6376087639) (lf 3449251) (lf 1157540563290570778)) (node (lf 12416622771) (lf 139654084813006) (lf 6862972507520915324956) (lf 1157552661676752978)) (node (lf 1515681) (lf 16846119099) (lf 9371864818334892130348) (lf 108863597101106)) (node (lf 14027448525) (lf 3309863) (lf 9298239989218691383372) (lf 1107983372787269668)))) (node (node (node (node (lf 13825851536) (lf 1126035154961088548) (lf 13825851536) (lf 13825851536)) (lf 65426781003847) (lf 3293511) (lf 9150666044325327929434)) (node (lf 1324087980348203042) (lf 1827025) (lf 3539327) (lf 1157552658723962918)) (node (lf 16711622839) (lf 68727597867093) (lf 9298239962830412316700) (lf 1157562559160598638)) (node (lf 1468220762757849154) (lf 115457138711701987074490430) (lf 9150404814656219037748) (lf 115462277578826))) (node (node (lf 1261056277933719577) (lf 14564270233) (lf 3490145) (lf 13556596769)) (node (lf 59926403915789) (lf 1621361844068098088) (lf 8043492064049366286352) (lf 141299190431794)) (node (lf 4094124061) (lf 1684415537923154006) (lf 9297996769550045495326) (lf 16509747212)) (node (lf 12175256455500754599946) (lf 3219847) (lf 9372080996614564446262) (lf 108856349065228))) (node (node (lf 119859250970779) (lf 9224362949183415074970) (lf 3482023) (lf 141301337702412)) (node (lf 11879686289) (lf 1639378441399271468) (lf 7379409283991684235292) (lf 1157555959406379078)) (node (lf 12819325111) (lf 113643749955257345633878072) (lf 8855256902879259574312) (lf 13288128548)) (node (lf 16040730831) (lf 3490073) (lf 8855419042361449857082) (lf 1125984577425539098))) (node (node (lf 270361) (lf 8523604055) (lf 3187075) (lf 1157560354500165658)) (node (lf 65424633258023) (lf 62129856946281) (lf 7896026204447548293148) (lf 1157562557281550418)) (node (lf 2105505) (lf 68727732084829) (lf 9298276000423524368428) (lf 130853829984306)) (node (lf 16174948553) (lf 3195187) (lf 8043744299713359953998) (lf 115454224400420))))) (node (node (node (node (node (lf 141841429446666) (lf 945864778902454308) (lf 141841429446666) (lf 141841429446666)) (lf 120410953392339) (lf 3350935) (lf 8855419053356566134862)) (node (lf 1319057) (lf 14967070935) (lf 3391869) (lf 17247862820)) (node (lf 135801968418983) (lf 2023669) (lf 8855274910680699322396) (lf 1126027460996972648)) (node (lf 680003) (lf 114852675792889672658288700) (lf 9297996778346138517550) (lf 13556596804))) (node (node (node (lf 114361021759633) (lf 1126030756914511940) (lf 114361021759633) (lf 114361021759633)) (lf 9076798002144061571270) (lf 3195219) (lf 17247535137)) (node (lf 57727112241189) (lf 2105561) (lf 1080976068271767619) (lf 1157559255793827878)) (node (lf 67624059232283) (lf 16980549845) (lf 6862972508620426952734) (lf 10334978060)) (node (lf 14362984647) (lf 2105473) (lf 9371927873127721943092) (lf 135253487173706))) (node (node (lf 50029859676187) (lf 50033349713947) (lf 3228003) (lf 2105452)) (node (lf 1433767) (lf 136355549880520) (lf 8043483061248158040088) (lf 141300800766020)) (node (lf 12685107373) (lf 140204444672215) (lf 8043735266125826129950) (lf 10335322138)) (node (lf 1679437) (lf 3326211) (lf 9298077849736501100602) (lf 1125997771565187084))) (node (node (lf 990895282853224602) (lf 6241869853) (lf 3252619) (lf 141297579229210)) (node (lf 1378131176279400482) (lf 1648386740367253582) (lf 8855148809891132719132) (lf 1157552661139882058)) (node (lf 466993) (lf 69827377979483) (lf 9150422822457658785832) (lf 16375513124)) (node (lf 16040714439) (lf 3490079) (lf 9298239979323086733370) (lf 801731996492808228)))) (node (node (node (node (lf 24740957921293) (lf 1044946171204288548) (lf 24740957921293) (lf 24740957921293)) (lf 1744981) (lf 3473729) (lf 9372062995410194464846)) (node (lf 1315075283132653602) (lf 778329) (lf 3539325) (lf 137449758998564)) (node (lf 3825655833) (lf 2056439) (lf 8855355975473992138780) (lf 141303619682412)) (node (lf 1459212463588810818) (lf 69827243729007) (lf 8043699246124900122670) (lf 111063962566726))) (node (node (node (lf 1745053) (lf 9224480031222948347974) (lf 1745053) (lf 1745053)) (lf 8120901717) (lf 3342675) (lf 10805788698)) (node (lf 1044936280432255142) (lf 9445732885817342951584) (lf 1135039055815114819) (lf 141299190104114)) (node (lf 12685107355) (lf 136905641074869) (lf 8043600158137004769310) (lf 557068)) (node (lf 118761216090310) (lf 1056881) (lf 9150485880549023481910) (lf 130855977467986))) (node (node (lf 50031738707979) (lf 138003676356763) (lf 3211625) (lf 16778535034)) (node (lf 3288719377) (lf 68727060930637) (lf 8855419023669752184856) (lf 141303753916484)) (node (lf 4228341807) (lf 16577650871) (lf 9298140884738121613342) (lf 10335649818)) (node (lf 59928551661581) (lf 3514795) (lf 9371873833230728282170) (lf 747682203089272858))) (node (node (lf 12819095707) (lf 14832853197) (lf 3375481) (lf 891801247240732698)) (node (lf 102266796671155) (lf 140203907735727) (lf 8043537106642709839900) (lf 1157560357721391178)) (node (lf 2105535) (lf 1702429936701104218) (lf 8043618180232095678508) (lf 127554489745446)) (node (lf 5436448841) (lf 3309861) (lf 8855419052257054507084) (lf 891810587452260388)))) (node (node (node (node (lf 13892968607) (lf 1126015363751493668) (lf 13892968607) (lf 13892968607)) (lf 14832804051) (lf 3178821) (lf 9371927891819419615318)) (node (lf 10846928735012546469922) (lf 729121) (lf 3441023) (lf 1157533967026012198)) (node (lf 8120639513) (lf 2056371) (lf 9150566931048665137180) (lf 141304022384748)) (node (lf 12027664488512367419458) (lf 115457138711704186634747966) (lf 9371909855430677545006) (lf 134153707094086))) (node (node (lf 117659959279768) (lf 8120901657) (lf 3408225) (lf 11946696754)) (node (lf 1523884) (lf 66528037642281) (lf 6862891436130552741904) (lf 1157540564901183538)) (node (lf 16845856923) (lf 69827109511223) (lf 8043618172535514284062) (lf 884748)) (node (lf 12175256455500821782594) (lf 2105585) (lf 9150666024534118629430) (lf 137454926381166))) (node (node (lf 102265185861787) (lf 8191345281055680184474) (lf 3244399) (lf 17247535116)) (node (lf 11879702701) (lf 1639378441600868428) (lf 6641539521041959993372) (lf 1157552660871446598)) (node (lf 4228243487) (lf 66528440393833) (lf 8855220874082240544808) (lf 11140382756)) (node (lf 1695823) (lf 3457297) (lf 9150548933142830039098) (lf 945840589646364698))) (node (node (lf 1318945) (lf 6376087631) (lf 3473785) (lf 1157552657918656538)) (node (lf 1098981675520925874) (lf 139654084812974) (lf 8043564128240474112028) (lf 141301337915474)) (node (lf 2105529) (lf 1144052860663316666) (lf 8855419034664868462636) (lf 111062620389426)) (node (lf 14027448521) (lf 3326247) (lf 9372026965513663807564) (lf 1125997771565187108)))) (node (node (node (node (lf 113261375897744) (lf 7453286337776762372134) (lf 113261375897744) (lf 113261375897744)) (lf 14564384979) (lf 3342663) (lf 9298239996915272777818)) (node (lf 100617059377319) (lf 2105567) (lf 1116988373152940067) (lf 91270270517286)) (node (lf 12416622761) (lf 68727597867061) (lf 6862945487022662680606) (lf 1157560360539963508)) (node (lf 118211393167559) (lf 140204578889967) (lf 8043618184630142189620) (lf 127556905664586))) (node (node (lf 1261056277933719577) (lf 1794139) (lf 3514795) (lf 13557047370)) (node (lf 12617908397) (lf 136905372803273) (lf 8043618164838932889616) (lf 1157555958064201778)) (node (lf 8389107771) (lf 1684415537923153974) (lf 9371783745845017919518) (lf 16778215436)) (node (lf 120410416455883) (lf 3252619) (lf 8043681238323460374586) (lf 7248052236))) (node (node (lf 10478164998020239958042) (lf 9224371956382669815962) (lf 3506545) (lf 141302814277644)) (node (lf 16174686381) (lf 1957999) (lf 7600770212876601507868) (lf 1157559257941311558)) (node (lf 12819292335) (lf 9445854497302812229816) (lf 9150404808059149271080) (lf 13556596772)) (node (lf 13893198023) (lf 3522841) (lf 9150566947541339553850) (lf 7748524308352129875994))) (node (node (lf 270353) (lf 6376054815) (lf 3219847) (lf 1157562553523453978)) (node (lf 11437512784544570728498) (lf 111225898279995991998988336) (lf 7600896313666168111132) (lf 141302814310504)) (node (lf 9445588753034933305504) (lf 68727732084797) (lf 9372080991117006307372) (lf 134152364916786)) (node (lf 1728595) (lf 3277107) (lf 8855401038958056620110) (lf 7248314404))))) (node (node (node (node (node (lf 1812045835) (lf 108858899480612) (lf 1812045835) (lf 1812045835)) (lf 14698586323) (lf 3375425) (lf 9150566958536455831630)) (node (lf 303139) (lf 14967070927) (lf 3416479) (lf 141303216980004)) (node (lf 16577388723) (lf 2056437) (lf 9150422815860589019164) (lf 1157562558757945448)) (node (lf 46734412161093) (lf 114852675792889672121417788) (lf 9371783754641110941742) (lf 14093533252))) (node (node (node (lf 1286297) (lf 9076707920249398837318) (lf 1286297) (lf 1286297)) (lf 5973401685) (lf 3227987) (lf 141300800765985)) (node (lf 128105521160359) (lf 1777825) (lf 1144034160575987747) (lf 1107976778603741222)) (node (lf 67624193450011) (lf 16980549813) (lf 8043564129339985739806) (lf 294924)) (node (lf 1646665) (lf 1056895) (lf 8043618185729653817398) (lf 137452510462026))) (node (node (lf 32437539397643) (lf 67626072694811) (lf 3260771) (lf 17248927854)) (node (lf 16040452263) (lf 136355549880488) (lf 6862900447727854010392) (lf 141301337702468)) (node (lf 12685058221) (lf 140204444672183) (lf 8043744273325080887326) (lf 108861986488346)) (node (lf 59928551710789) (lf 3350935) (lf 7896134307331279798330) (lf 1098987168514752524))) (node (node (lf 10551960982613844549658) (lf 8389369941) (lf 3277175) (lf 1157516374034399258)) (node (lf 1378133375302656034) (lf 1648379043718479918) (lf 9150296715071022415900) (lf 141300801044554)) (node (lf 96718788214909369626001440) (lf 69827377979451) (lf 8855419032465845207080) (lf 16509747236)) (node (lf 8781650092566125297862) (lf 3522847) (lf 8855419050058031251528) (lf 909818389160312868)))) (node (node (node (node (lf 42334217707533) (lf 1098989367538040868) (lf 42334217707533) (lf 42334217707533)) (lf 64327135158341) (lf 3506497) (lf 9150666041026793046100)) (node (lf 1315079681447600162) (lf 778321) (lf 3359103) (lf 141304022384676)) (node (lf 3825639449) (lf 2023635) (lf 8043708243428550230044) (lf 135250735710316)) (node (lf 1459212463857246274) (lf 69827243728991) (lf 7896134300734210031662) (lf 115462009143366))) (node (node (lf 116560313417880) (lf 5973385241) (lf 3391829) (lf 1318948)) (node (lf 127555698294953) (lf 23757078562) (lf 1135043453861691427) (lf 891810593559330866)) (node (lf 12819325083) (lf 1135043461982617780) (lf 7379535385880762466334) (lf 13288128524)) (node (lf 1044953874766045382) (lf 2105599) (lf 7896134305132256542774) (lf 134154512400466))) (node (node (lf 102815008792731) (lf 120410684874907) (lf 3178861) (lf 17249026170)) (node (lf 3288702993) (lf 68727060930605) (lf 6198817663272125448220) (lf 141304022384708)) (node (lf 4228341791) (lf 140204310192311) (lf 9371927861033094037534) (lf 134150754304026)) (node (lf 120960239378634) (lf 3547567) (lf 8043735281518988918842) (lf 84666959036442))) (node (node (lf 14966579355) (lf 14832804045) (lf 3408249) (lf 1157533966220705818)) (node (lf 1482805) (lf 132507191861423) (lf 8043555121041219354652) (lf 1126010968322555978)) (node (lf 1548449) (lf 1702428837122097210) (lf 8043699245025388494892) (lf 11140956198)) (node (lf 5436416017) (lf 3326245) (lf 9298140910026889052236) (lf 909824986230177828)))) (node (node (node (node (lf 11678236816) (lf 1108019656671526948) (lf 11678236816) (lf 11678236816)) (lf 1098999269854716114) (lf 3293509) (lf 9298276023513268551766)) (node (lf 1324083581899038754) (lf 106390194915959185433296928) (lf 3473791) (lf 1157536166049300518)) (node (lf 12416639145) (lf 1728691) (lf 9298140883638609985564) (lf 1157559260625666158)) (node (lf 1468216364308684866) (lf 115457138711704186634616894) (lf 9150666020136072118318) (lf 135253218738246))) (node (node (lf 14362787998) (lf 14564384969) (lf 3440993) (lf 17248436274)) (node (lf 1523886) (lf 62129453998121) (lf 8043483056850111528976) (lf 1157552659529269298)) (node (lf 9224227824150620029082) (lf 66528440148023) (lf 8855274911780210950174) (lf 15972810764)) (node (lf 12175202411205714526218) (lf 3187075) (lf 9372026953419035902006) (lf 91262015537164))) (node (node (lf 119857371906203) (lf 9224371956933029675162) (lf 3285391) (lf 108862456250380)) (node (lf 11879702673) (lf 1639378441600868396) (lf 6715326497336932417564) (lf 108862456561734)) (node (lf 8523341871) (lf 113643749955258445950812216) (lf 9150368779262130241576) (lf 11945787428)) (node (lf 61028197556295) (lf 3522833) (lf 9298122885732774887482) (lf 1098962979258662938))) (node (node (lf 270367) (lf 8523604059) (lf 3506553) (lf 141297579819034)) (node (lf 1499191) (lf 131957436039342) (lf 8043591149838238384156) (lf 1157555960211685458)) (node (lf 1450145) (lf 2072701) (lf 9298140892434703007788) (lf 115460666966066)) (node (lf 14027432137) (lf 3359023) (lf 9298276018015710412876) (lf 108856349327396)))) (node (node (node (node (lf 13825851550) (lf 9002920926362240368678) (lf 13825851550) (lf 13825851550)) (lf 14564384967) (lf 3457353) (lf 9372063002007264231514)) (node (lf 11678318759) (lf 1826977) (lf 981886979388497978) (lf 141298385125414)) (node (lf 16711622837) (lf 68727329169461) (lf 8043537107742221467678) (lf 1157562559563251828)) (node (lf 117661570236615) (lf 9445881521099733975230) (lf 8855419039062914973748) (lf 13556875338))) (node (node (lf 1515673) (lf 67626206978075) (lf 3539297) (lf 17248632906)) (node (lf 1433647) (lf 136905372803241) (lf 9372080975723843518480) (lf 1157559256599134258)) (node (lf 4094074909) (lf 1684412239320891446) (lf 8043681222930297585694) (lf 10335059994)) (node (lf 13826097355) (lf 3285391) (lf 8855337977568157040698) (lf 135247849357324))) (node (node (lf 85837127663781805736280076) (lf 6241869909) (lf 3539313) (lf 17247862796)) (node (lf 1466419) (lf 69826572574799) (lf 7822131141761518780444) (lf 1157560357452955718)) (node (lf 516153) (lf 9445854497302006923448) (lf 7379535391378320605224) (lf 14093533220)) (node (lf 14966972619) (lf 3391773) (lf 9298140900131284402234) (lf 9224263834251578359834))) (node (node (lf 1319071) (lf 8523604047) (lf 3244411) (lf 141300532297764)) (node (lf 12416639155) (lf 111225898279995991730552880) (lf 7822257242551085383708) (lf 1157555961688080488)) (node (lf 565315) (lf 68727732019293) (lf 7896026214343152943150) (lf 135251876560946)) (node (lf 1522263958689046594) (lf 3309875) (lf 9150548944137946316878) (lf 135247849619492))))) (node (node (node (node (node (lf 5033271307) (lf 1107994367903711268) (lf 5033271307) (lf 5033271307)) (lf 14698602707) (lf 3408193) (lf 9298140911126400680014)) (node (lf 319523) (lf 14967038159) (lf 3473789) (lf 141303619682340)) (node (lf 16577388711) (lf 2007251) (lf 9297996768450533867548) (lf 141303216980076)) (node (lf 11953868503918762827842) (lf 1153060609606779068) (lf 8855337970971087274030) (lf 16375513156))) (node (node (node (lf 12147990681) (lf 9224281872839343685702) (lf 12147990681) (lf 12147990681)) (lf 5973401625) (lf 3277139) (lf 137449759055994)) (node (lf 101166882300070) (lf 2105553) (lf 1117024657037197347) (lf 1157560355305472038)) (node (lf 67623924949019) (lf 139104933028053) (lf 6862999530218191224862) (lf 11140382732)) (node (lf 57729259987013) (lf 1056893) (lf 9297996782744185028662) (lf 127557442535506))) (node (node (lf 50031738724379) (lf 67626072629275) (lf 3309923) (lf 17248977012)) (node (lf 1564847) (lf 131957033337000) (lf 8043492068447412797464) (lf 17247862852)) (node (lf 16980091053) (lf 136905775308983) (lf 8855419026968287068190) (lf 111061009776666)) (node (lf 42336231399437) (lf 3449251) (lf 8043708259921224646714) (lf 1107994367903711244))) (node (node (lf 1288081174635479071) (lf 6241820701) (lf 3309943) (lf 1157522971104264218)) (node (lf 1378133375436873762) (lf 1648386740299874350) (lf 9297870667660967264284) (lf 1157555959674814538)) (node (lf 1564849) (lf 68727731871803) (lf 9298239969427482083368) (lf 16778215460)) (node (lf 5436465225) (lf 3178789) (lf 9298239987019668127816) (lf 1125991174495322148)))) (node (node (node (node (lf 42334217805837) (lf 1107996566926999588) (lf 42334217805837) (lf 42334217805837)) (lf 12544308438262711230546) (lf 3522881) (lf 9150566962934502342742)) (node (lf 1368103) (lf 761945) (lf 3383707) (lf 1157522971909570598)) (node (lf 8120639541) (lf 2023603) (lf 8043744272225569259548) (lf 141303753916524)) (node (lf 1630279) (lf 69827243728959) (lf 8043708253324154880046) (lf 13288439878))) (node (node (lf 12215107736) (lf 8120901705) (lf 3318163) (lf 2105380)) (node (lf 12550791341) (lf 1908841) (lf 1144050653250650147) (lf 1157533967831318578)) (node (lf 16845889723) (lf 2023543) (lf 7600896314765679738910) (lf 13556596748)) (node (lf 1663051) (lf 2105597) (lf 9150512902146787754038) (lf 135254024044626))) (node (node (lf 120409073885339) (lf 138003407790235) (lf 3244397) (lf 141297579147276)) (node (lf 3288670225) (lf 62129722466349) (lf 6346391615862070296604) (lf 1157536168196784198)) (node (lf 8523341883) (lf 1144050661371592886) (lf 9298239963929923944478) (lf 135250265948186)) (node (lf 120960239378634) (lf 3326221) (lf 8043744288718243676218) (lf 891797393312612378))) (node (node (lf 1564831) (lf 14832738461) (lf 3424633) (lf 1157536165243994138)) (node (lf 64324987412517) (lf 140203773255855) (lf 6715398554930970476572) (lf 1157562556744679498)) (node (lf 2105533) (lf 1702429936633724986) (lf 9150503889449974857772) (lf 11945934898)) (node (lf 7583965201) (lf 3211559) (lf 9150666036628746534988) (lf 97863783039012)))) (node (node (node (node (lf 13825720464) (lf 1126034055449444388) (lf 13825720464) (lf 13825720464)) (lf 1761367) (lf 3211591) (lf 9372062999808240975958)) (node (lf 1324087979945549858) (lf 1827037) (lf 3506559) (lf 1157540564095877158)) (node (lf 12416639129) (lf 2007157) (lf 9371927859933582409756) (lf 1157560360137310318)) (node (lf 1468220762355195970) (lf 115457138711704186097745982) (lf 9372062977818008420398) (lf 137452242026566))) (node (node (lf 1261056277933719577) (lf 14564384921) (lf 3473761) (lf 13288874054)) (node (lf 1417261) (lf 66527500509225) (lf 6862900443329807499280) (lf 97867340283954)) (node (lf 4094124085) (lf 69826975031351) (lf 9150422816960100646942) (lf 16375513100)) (node (lf 12175256454401242972170) (lf 3195139) (lf 9298276005921082507318) (lf 4563697676))) (node (node (lf 981886983952629915) (lf 9224371956933029609626) (lf 3457393) (lf 115459526115340)) (node (lf 11879686313) (lf 1639371844329504812) (lf 6862900449926877265948) (lf 141300532609094)) (node (lf 8523341855) (lf 113643749955258445145505848) (lf 7379517376979811090472) (lf 557092)) (node (lf 14027448519) (lf 3424537) (lf 9371909862027747311674) (lf 1107970178647621658))) (node (node (lf 270365) (lf 6376087583) (lf 3539321) (lf 1157555956453589018)) (node (lf 65424767508519) (lf 1974385) (lf 6863008536317934354460) (lf 1157560358258262098)) (node (lf 2105521) (lf 68727732084845) (lf 9372026947921477763116) (lf 11946262578)) (node (lf 14027432081) (lf 3162419) (lf 9372081008709192351820) (lf 111055641018404)))) (node (node (node (node (lf 1225023082331373585) (lf 9224281855247157641254) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 14430134471) (lf 3244363) (lf 9298276037806919712880)) (node (lf 12215238823) (lf 2105565) (lf 981896874993221667) (lf 1157555957258895398)) (node (lf 16711622825) (lf 1675407239156768820) (lf 6862963501421172195358) (lf 1126035157578367094)) (node (lf 13826064583) (lf 9445881521099197104318) (lf 9150566944242804670516) (lf 130855440597066))) (node (node (lf 1269787) (lf 67626341195803) (lf 3162467) (lf 14094180434)) (node (lf 1360147564766560303) (lf 132506789159081) (lf 5829873772398985314328) (lf 1157560356110778418)) (node (lf 4094009373) (lf 1684415537855774774) (lf 8855355976573503766558) (lf 91269800181786)) (node (lf 14631403723) (lf 3293443) (lf 8043699252721969889338) (lf 137447141048332))) (node (node (lf 12684861595) (lf 6241869901) (lf 3277173) (lf 141303216979980)) (node (lf 32439284441139) (lf 69826572574767) (lf 7895918118056491204636) (lf 1157562556476244038)) (node (lf 516145) (lf 9445854496202495295672) (lf 8043618178033072422952) (lf 884772)) (node (lf 16040714443) (lf 3490077) (lf 9371927876426256826426) (lf 1125984577426128922))) (node (node (lf 1319069) (lf 6375989279) (lf 3277179) (lf 141300800765988)) (node (lf 16577405111) (lf 1153054011731607728) (lf 7896044218846057807900) (lf 1157559260223012968)) (node (lf 581699) (lf 68727732019261) (lf 9150404811357684154414) (lf 137450899849266)) (node (lf 1522266157712302146) (lf 3326259) (lf 9298122896727891165262) (lf 137447141310500))))))
set_option maxRecDepth 524288 in
private def p14626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49c339458d810e21ba22cc16b02e6042436c86df0dba1a4c22c86ae877f0ab400183bf088d14ee1d983ad0a7616322dec3650b6d16b605e885e8b2b16b419985fc8abb11c41d983b10b120d942ae85e1056e16f22c4c3b307620ebc2f3456787660ebc04882df0ace0d8c2b2458785660ad42c445538b2a154c15b858688b30e2c22c45f780d200d22d5c06900a6009401845a9882e17da1dbc17f0332000c20b847b076d155e0bc82a702ee008c00b43c587660ec42ab841f0b520acc2d5409982fe1c8436086f901f208641e280988b67192407c86348ab71c842d986c08ab31a642b8885f0d69155e1d983b10ab2156c15885568b270e2c173457d804a00ba19ac3b1075a0cd229dc60105be17ea19ac53b066a0ccc198857c866b0eb41d8853b085a0cd42c9461380d20072308c17302d604242b8842c8c1703e435946078c220d94309444988920ab22fbc2170331179e30f8567056e179a0d6c2a7054606b22f9c69d0e1e03e435c45a7875e10b42d283630b4d172e1b483670019172603480588b8716e430483650c0d16fe38381d50dad16e61d783ad0b8e172c1b185c88b6b0ebc24185c306c616fa2cbc1c50cd10b8617084708b23110c41f457f810e21f22a6c5ed0bd60b342b6403b80ee044401d453b8afe165c2c841f583ea09ac15542fd87560bf228bc3af023a0ca41ad438582820e121e9c2950b6a019a01bc29507a600da0e8c0c30169003615383af075a0a7c0e8800d0bed142610f803087bf10ec1ef44e98a76145c284804909d114ee2a6853b0086177a1f2c1db03810f361e683e48a9b011c020854c8ae31a6438080f90d6911c61e3857087af11c41eb440988120592179c3b3075a0bca010c07900410f461eb847107a11006247840084df09bc02e43d988760f622b4c6d30dc6075437e43cb879601e42b445b587c210c21e9c3d708e210d21e4c3c907a515ee0ea860a87c3123c1f0446188f611822bbc6d70de6086438745718906190c0bb816f017615c400644bd8d960714375400d875e0eb41d98621054e05e40bb816f004602ec25e857b001a0b3c32e457187660eb416582d10aed06ae1d983b1054e0a8c0d582c28ad30f6401b448581860272241c3ad075e17dc1d985f302ee05bc05d8571059a190a1eac3cd07a902b60bb81730159064e0c9846d90760ab222cc0f9085910fe21f82ac88af0f2422b441d88b21072055c17702e602aa1e3c2a7053e0742010c02107a20f1c1eb803a885b0eb41d785b9076616d432182cd109e15a218cc2470dc10996242848284570a9c0bc81770045083e18c822b04ca0d64107842d08d910be1f58415885e10521edc3cd07b511e60c48413855a104c23c843e912305bc0b581870269223e36f81d50e312236034805490df21bc04c488b843e068a329c295072a123421846518ca2194c0bd430187660c02203c40702c9222617c82e4910f221c0b2446f879a10f21eec3c708dd09be14a83dd090a10ca031c07f04de018a216c485085910e61e584390529221e202848d891e1232409c81304862042442c2c106bd1a360ac80b48d171a2c346817a91070514079442583fe1092240c42f09010e661d28398910312141ee440b87560bf40b2845708b2102a43fc46308f9113623c844c90fb21bc04a43b98772158e22082ac8ac309141de455d87660ec42b1855d05621582213c42703291066217841887e703d401a43c587e608041e2842a90f7074c42543c180060efe1e083be90db0f141f9486387e606641e2841a90c3060c1da485f810e218404c471b87660eb406482f28b67021c07c885f10b9109e20c842f07e1107e1d983b1056a0adc2d943bd830608641dac1990402105c23d842283ff118c20f4187810e0ebc1d6886d06e60c14185831106261c6c35e86bf0d661aac0c1820d055a060c21f8445076a0ef4209842703fe07f43338217043206fc35781c3030e06940d0471b8242021c43181830e3621ec1568445077a0fec42b868890f7060c432471b810e1c6c07c887a90c7021c36286f702fa218a42ec08710b921ee0c188530d79199e35882430ccd0fb61e283ec90eb060c106887490db0a7c14d831104a621b443d81830476021c18583130d7e0ab422283bd084e080410b821910e61aba43dc3130d6521e60c181fe90ef080421383bd088a060c156486983060c6c18c80e510d207fa214c42f085121d615681ff088a21c622a842690db0c44182830b06e219044368183010e0ab422083b9016a0fbc438487383b6068a438c0bd013121be15683ef08f61102436c1830476021c07c871b10b60ef421381ff041a1b2a435c1830402039c434c429085e0ff2433c47b07f12196043886381f2214e156885301cd21861f783b907f2039a42fc099105e0fe242ec0f901cd216e22282ac87ef0fdc1f3c47907cd216642b88530559215e07780e490ab06044234853888a214622a83fa909f05dc0b780ba8b2f0cdc2cb484d866a182a425c8430371212621784208cff19fc05186e2908f210c0db484587720fbc04a46878d0e028c37f48438776107a420c479082520fe0c082ac907b0ab40cc883b888220e623d841687770eec41bc443055920d630482df0c0520ce16782d10c3520c62318442905f11ec1f740c587660eb406282f2905b021c04c40e181120382071c08901c5) (q (ReplayFast.packedGroup 6 0x114422783fb05ca06f40e186d70ace0ddc16942e58e361b640e9836d016a02f42b382e486db1abc043812110ae19f219ac06301d20c2c186884d053e0a6c1b68335077307042d88254866b02d405e808703a60cd21b6c0e9035a22441b681c100a2155a1b6c063035a0c34448884d03a6021c034822b002a0d2e05e833587720fe216ec02f069600c2074c0e900c60b7418586de85bb03a4153871b05360794031830d109a0a7c16e830b0df2094437787190b921c1433d8243111e0ecc1d883ad0c12181430182b305be15fa16ec0e900c606b4186884d010e1c6c1d883ad0242224409986ef0d82223c2d440e981d21b3c031830d0da20904369871b053e0a6c1b0825105ba159c41a42dd81d21b3c031830d0da20904426808702421b5c30383030db503a60d68063061a0cd41b6829f05360d8412882a70e36079407481d50d62172414f829b06c209441d683190cde20d409382dd0bbd03a62dc85cb01d10db614d8361054e1c6c0f2816f02d616c409a433580c606b438d86fd061a1c6c35d829f05360d84128884d066a02d405e85c907620eb433b85e5024e108a19ac30d0e361bd437382410d760a6c1b082a703ca213404383b1075a05bc0b58121026a184c05e885f01ea175c31042e186061c520d6c30f00c503a61d783ad0b85018e03180e9011e05cc0b58315021206b412680690afa01520d6c08f02d605cc031831502120c1c188871b07620a9c14d81e5035a1bbc36087210e0a1c7444780f906a616ba0d6c2a70e360a6c0f2808f00c60c4418a845902d605cc084830707620ebc17086fd0e2e1c540ca81ad06a616f421642e18c92023c0b5817302120ec41d6838b0c2210b407c86bd0d620d4c2bd41ad8e36023c188831508b205fc35d88650e2d03a60748891011e1c6c0c38459016a02f40bf8087055a110423d83ef0b6620b20cac6bb01f21c5a074c31500c502ae36c86dd0dbe02661c5847080c70a8c14d8223011e05cc0b580e9015604242fb808f02d605cc08482a30536088c426871b010e0a7c0b7818704aa116405a80bd0ab2065436086730cf61c842ad8587013206fc07c804700c613e20cac29b053e061c12a808f02d605cc08483b3076217542d3860b0cf21bdc35f8127048a176c2ec82b30afd02ae38d83b1075a0a7c14d8313061206b412a80ab032906b607482a30536088c2d540ab81d20c4c05a80bd05360a7c12a82a304460b840e081d3002602ac2c383f30bf102ae04780e9062602d414d829f04aa0b840e0801303a602f41518223109a17542a981ad006a02ac07a857f0aba0ad421342e185360a7c12a82a304461c6c33983190baa20d42e2855305f215da074c0e91122023c0b5817302120a8c14d82230bed03a638d83b1075a0a7c14d831302620c2412a80e9032b1b6436e86d30dbe19b436886db07160d4c122861c81d30a6c14f83130262095407482a30446065417081c10162004c01a42e1862604c407483090242213438d80870ce60b8418c80bd055a1104221847b08c60fbc23e809506da19fc34383770aee16fc2fd419585360a7c189813104aa03a4184884d0e36023c057868b08f6105c17081c103a606540cc80ab034a17142a985870aca1542170c29b053e095415182230e360ec415381e50ce60c642c783350a7615a4170883d0e2a0d4c307468b8882213a2d4c853055a03d4220834f08f616a2300c17702e605bc0b5812110ae1a2a2ebc217069d108e10b85d687f30ec41d6841707de0664300882c865b1a9c044869302fe0ebc1d682a30536088c34b85550332105c23d83f9084608040fe823b065a039409085cb06e61aa2196c20b07620ebc076832d0d460d4c18e8614909f021c427460b8432182a35ac30d0d1e022434b866507620ebc14f829b02de05ac09a86a904aa049c12285db0bba21a418186a28ab31c142ac86b4909f0ab4426c17f03061b42422c3b1075a2114426842c908b0cc419b85ae8bcf085c01a45678ace1b622acc5e70ab120fe1a9833c8c03085c07a834e8bff09340e0446588aa1192046c085011911fe22a847e8b2b165430045c5907a1c5a29dc29b053e0954151822307660ec41d680bd0a76161c18c86050c06182419882df0e2d14ee29d85c50e31175e1a780f510bd15461d885508b0f1b7c41f87208aab211435345538da61c0410c86f08aa3154c2c38555056215422e2c3af075a0a7c14d86010bfe175c1b2825502621712422c69304321a5a41fc2190df120f636c82190de9039e04480e6907705fc0ca467180d208ac00a45b180d2155a18cc5b1063219c22d8c245048219ba2d3c5a70b960ebc21685a706ca16c241ac3b3075e11c430d83650bb1181e1bb82ad06da21fc221456785f21b5a2b2c471078a0b7c2b385650d2e091433245f982fe218c41645d7875e0eb42ff860106c617e2213c17f084e20b22eac3af075a181c2e585d706c61752371c46308a5163e1d983ad0e2e1bac37b81d50482163a339c673111e1bba339c7210df219ec377866984860ef22c7c8350b1d181e1d783ad0c0e173a1ddc36f077611f2012c02500aa08ec43b46358112214a310c8770de917f609088528bf7021c0bf883c8bcb021c1d983b10cee1bd40938245040217642ed8423056621122b2c3b30762179430c82b70ac9154e1d983b10aa516360bf858c8bcf) (ReplayFast.packedGroup 6 0x3e03b813f001e09ba03ac07502ae01941e68294856f0ebc1d883b30002187c25484ab036a0c34183843f089a0b4c25e83530dd2071436441b5800206941d983af0dca06040da858901420adc30d82410de6156c238838b0aaa1c1a15bc3af07620ecc00081b50c3e0d8414f829b04a20adc38783530ab10ade14f829b046f0c3412841b58dca0604000847106ca0d8c0da82b70aaa1c1c1c5870f061a1bcc11b830f0d710b3e10b8200846f0d8c20183030e1506d6012847106c20ecc1d8829f053605cc0b586190bc2094412b8051061a04c4387838b0e0e031410f81090069000631e81a5056a0ac4167849b05f20ddc165802503020b8438d8717046e000434f80870ac60ab42308849033e074c0d9836308de0682000c181013e06840cf80f5042e074c19e846708ca212442d8001036908de05e823701861a7a170c18105c20bcc06280bd0606157224dc0250302155438381a1042e126c2b1885b08c221c419c870f061a123c379433987160ce224dc0870936030c34e449b87620eb424d82df095d155617980c5017a15fc34e42cf85620ec41d782a7053e15542ab82cf039a17d22aec57f0d45156e186870e8aaf0ac42ab863c8ab30c1c385455787620ebc153829f039e19742fa81c70d8d15561d883af02ee05bc05d85788aa70a9c14f81ce88a7114c16c4095814602522a8c3b1075e0eb42cf85a10806168a23fc3070dd1110607a84408887110c0e043c987921a221b7c47f06dd14ee13283f889f321b4416448f84820802217c46510b51016043883687930f24045440386ca100a1e5c3cb02c90f26217818882c70bbc1d0407b80f610141fd83c907ae007c0b180388903007400b80d581aa008a23ec38304ca101a04bc0f9012d11ee07a863488df085c19c446d8cb2195c0bd409381f2024a18fc353063d08de0c0857e81b7036c17f4223805e08dc1114463843201e222fc887072511660fe81a5042e068222ac2170331109e0e2818c823304641ad441d834a109a0d4c1a9083a1012229c44d087d11460da81ff0b21113e2218372884b090c212444b88da111e0ea819887c70f8c0b2444588da01e2221c23b0401110607780e2887b069c03c442388460ab221dc3fd01c510de0348014884f109c0cf4435842e074c0d144338486067c0d081d3042e10960dc8425082d10c60e9819e87ef03bc07183f7011910b621c8496884f074c0da4423885207f2210c1c90369105e121820088070224434420f874e083a01dc22d00750e161d38384872f0ec4442418d82fa06321acc3a906b10d5e1d4835680bb01dc02e405b80ee016a1cac3a507290e4e1d2839686ab0e941c9418b82fa062a0c4c17d0311065e1d4835481170214045407982fe065a01cc07900710e0e1d38382836b06040da41b7830206da0d9c181036506e60c081b885f70eac17d43e388760f8a001c40300050ffe20183fe879f100c1e7441188aa117a207c463089d103623d844a855b111c1564295887a0a52202c43705290fee21a829487f310cc14a43c388620a520b2c40d02c9000e1e1800287eb0ecc1d682f083fb060c0fe420183060802032c07500c9007e03d801e81cb02240724097810e025a049c087012502560438094833305fc0cc406780ea019a08dc11b1105008e041802285ff0ecc17f4389875e0e221afc3b106bd0e861d683a086bb0ec41ae435b87620d6a1cfc3ad073d0e761d6839c870f0ebc1c343ef82ca0a54237840e877710140b243b982ca104420743b580d2005a0bcc17f043205e21b6c2ad1062114a1a7c009038a2152196c2170bed06560ca869e8357123c1fa4063817602c2012c1ab00c60c44031830d004902ae0908099816e02ca012c0250e3602aa031c063004a1a4c19a80f501321abc044884d0bfa074204cc0250e360c4c18780aa804b0094186809885cb04c405a402581320c2c01242dd811221aa0bcc2410769009604c810701320c3c0bf80630d6a1a3c34b8069011205e410b802505b905e604483b1075a0d3c2d580f50bf9041e0838334813305e418882e50132018c1b64179865a0fbc0bc832d038208ec172817f00c61a3c2aa8697011221da1b6c36d0d510cb60e9832d015b030c056809c86db030c1dc80b4865b0b940318699065a1a3a172c06301320c4c1a586a885470c4409a417980c6026415182a70e360a6c0f2817907750a8e153871b05360794151817302d61a7c35386950d520754189810905ca0c4411142e5908a0ec41d68594813305bc0b5836106da0b9404c43f386de1204210436d86c2018c38d816f02d61a7c172c2e506da04d40e842e5862a0b921f7c179054e0eee0bb80c30046006204cc06301321a9a172c2e501321922172c2e505460a6c111836102fe018c38d869f0d76171404483b90baa08ec31043b982de05ac09a836d818619c2172c2e50697040419ac0c3013d0b96151829b0446018c34c86a70aaa0b941a983090d450b961b083b1075e0eb414f829b0c2a185c1b283630ba6183c0988254845704cc05a41ad905e20b2074c38b0775018e14f829b00c606b418680e906160b941dc830b0dbe0c34426808703a608ac1a580b484570c2c36083030e3a021c44880690456005405e860110ce0fe2172c06301d20c0c0d6830d109a021c38d83350da61b6c15684410886111423d846308aa))) (q (ReplayFast.packedGroup 6 0x19e40b9c3330c6905ae0bb817302de05ac23680270c7a02cc09983710c9e090c053413f8502055c329400d801a0632062c4cf0a42011c28f405b826602ca028c48907be016a013c0010e26009c18886f2804f000438980510c7a06041d783ad004e0ab421484170cea04cc227402780021c4c182870b004e085c000871302e605ac062869d030e17dc080c31302110316341863d03020004389805110b62144189833508821ae2013c00106161c4a000c0250c7a0a9c14f81cd004e0004057848307161c3c18686f30d06090404281b4815f040431e4001804e11c41c580010c5d029e1d983af014e15b42ba82cb0ae500060d68027054e0a7c0e6863d02e605bc00080af038a12f4186830f03d61aac18186c901e603bc2a840af8766120c09f81930bd602bc16f858a8003073c1d983b100020b0c0d282c501420d8431e829f05360944062830d03920f2436541cf835a0a9c14f81cd0172031405341ad8c7a09040d6830d0c8106b6042800107660ec416181a50c7a060425e84790d95031614f8361053609441868660814f02dc1d983af106604fa013c00107620ecc162817702e6029c0628644801b021420940018c8600040e783070c8d00061bb800d039e0c340d6863d03020ecc1d78001004e0be41c584a9106e103c25e82d2804f073c0d681fb0c7a06041d883af004e0d4c256885b08220c7c10283150d750816077868480030004012830d07660eb40b9816b018a0bc418a81090c9200341d883af06a616dc2f48337033618520d6c1cf061a18f40c086fb0e02081437f8377001a0e2c37e80c505e61a6405e8087062a158c2b881ac840b0c1c0e741b5830220dc0ff885b10e206d40d941cf853e0d8414d82510c7a0eb410281cf0cba001c1038707045e022425286b907160c3c387422f8c7a1974003810110a9081e0c083b3075a031434e82f1010e21ea0e7c2a7053e073c31e8181045e081c32d422f854e0a7c0e7863d02020ecc09f849f032617ac057885505f20bcc003865e840f001c0e481b7093e210a102c2a7053e073c1b0829b04a218f41d983af02ee05cc0b7816b0482172c18c86f10de611b41028007039204c424186b306c602242f882f908a21bd40e983f4840b18f4153829f02ee05cc0b7816b039e11b40e485b483d71bcc0e286c4836b074c16781a2832b1774020851483270ebc24185ed06ca16d209fc3b3075e1532080c17702e605bc0b58101039219440e281018d8e071c32e40ad820200ba049c009037102461ee83fa80ef0db42c94075885e0ce2032c85b10a2038a02ec0bd0161014604483130d71013e1f3808c809b09340df40278e2e0c3437a400f8662064a000c025000219340078311034a05dc0b780c5004e04cc05d80b2804f061c33286970d2a0024219400f834a05cc0b5804d0302003c189830506161aec38a87170112158c4178461004e1a7c0ca8109030e107c11580bd0125009e0d08217107e03d419a400f809a009c188800f034a10c41d983b105f2129c0c0829f053620dc2b186e3081a222415c80bd014208ac04e818704a6199434b82430c3101360138311001e06941d983b10dce1b8417c84310306129c0d08217061620dc2b186eb0dc61034230888905720cf405e80a10122027434a4027804e1b940c083130186074435c809f024211ea013c00f034a0ec41d783ad02e605ac34e818706260c2c0998305062208ac35c870f0be604241b980b30e161bcc05e841f0b6e0f1411d809302360fc42cc8429063a21e2007c04d001e08ec23883af075a013c1b98313004e04cc44881810d29013e000864c804f0ebc1d6837306260c1418581210266009c0c386a6809b0abc056402786a60ccc31a86bc801f00040078713060a0c2c38583530e1d003e0078001004e1bbc0e286cc804f01340e283050616009c364404d860a0c2c374802786a612f2007c63d03020ac40d2800f055a21240d981d3033e0092007c3b3054e0a7c0e684a080030ecc1d182a7053e0a6c1b0800108e206d4007836506c60df41bf8377004e013411781cd094617ac25085c104a2095c156804f00a200fc424850b0a7e0a0423f807710aa06cc00381e704dd01361d983b1054e0a7c0e785ee804f06d40078377000211c41b1836107660ec40138619053e0a6c12883b30762081418380750c19009e00781b505a20ddc000847106c60d841d9829f053605bc0b58027007e095c41a8573026a02bc179830f061212f41c58714804f003c0da837708e2009c1c684bd009a0c0c364404d80ca06d2013c1b5001e017409f822f03d60df41d183f9004e2204026413f8c460714312405d8b2e19ba026c361000206d4238800f06c60df41bf804d06ee0174032c1c50c79017614f829b04a20c1c364404d8766144402e81cb03921b0a013c1b5001e0df411783a303d60f0c1f0843906ee0004238836306c20ecc14f829b004e04fc1288835009a12f42a3838f00c904fe007800108e20d8c1d9813f009a013c2a3815700c904fe0da800f000211c41b18365076620d425e8331040e174203ac1850d91009e23a8361053e0a6c19781970226043c11b83b30996009c2ce400f836a0004238836107660ec41d783a3053e0a6c255861f095208bc15b82510c36172c13a8319087e178c01f844d05a60b540f5825f001e146402680750a9d) (q (ReplayFast.packedGroup 6 0x11c1b384e680f70d8414e8169073a0cbc1cf808300fe066c07d807b024a010c25981ef03d2140c17484fa80f704141198113054205b41b08387014e0e9c11f823d010601cc03f82a902ea01ec21c82af08ea0c040cb837b07de058402184b301a2140a0b0c08300fa12dc068853481f70a840b68361070e029c082829d02d20e7c16d839d065e058407d419b80fa01fc29b80430a09029e03e807f014d0586041807f024a010c0a984b309e207bc1758502824b020c03e84b703de07a429a82e90a5d041603e807f0102130402184c481f7057c0ae8161047e08f403e807300fe0aa40ba823300f610e4157847508b60c040cb837705f614d40218502804f0d8414e8169001e0e7c16d839d065e0a840b6838701060aa40ba8081004e0c040cd81050976177426485db0bb2044c11980d103de03ec091c3db00710416041807d00e6048c0928091008215242a584b9020a151a0cdc08300e601fc04085010a2a144c25a84c30a22048c0928105874e044c11980d103de0ee407dc47708ba065c1bb82fa804f0d8414e8169001e0e74197839f054205b41c3807d00fe0abc01381270246049408280fb0a2601042a440fb81220cbc041807300fe0ea4089823306ae11ac23984770802115c1dc819b00f60894020827f04f612d4286850f01f6032c177834d09dd089616d808300fa12e412b80cb0a8e0bac292419b85b6020c03e811d008212e412b81e90a8e0ba42a0411d85b6020c03f84b504ae07a428882e90a190416150816d06c20e1c03e807f015e14541bc837d06061c22057c04104d2152a048c07d00fe02042638041098501ee1d48113046602441ab402785b6020c03e807300fe020429984bb0bba140426485db074e09a4089823306ae11cc23a845704ae176417485c704fe07a421c400f854205b41b08387010601f403f82a902ea020427483a5015e0b1429984bb0bba1404264828104d2009c00780d1019e17642af8301057a0afc2ed85bb046607b403d400f80fe1404150816d06c20e1c2ee8269028201f4299828102ae0204264808309760e9403982a902ea04140b283b9093211dc1cc832f023a176418082af001e176c15d85bb03da08c41f7400f80fe1404150816d06c20e1c2ee826900fa14cc14080810992020c25d849d074a07d403983310466173c21c835903da07a41bb85bb001e171c0cd86d4823b01cc1dc845d0102132404184bb054a05c40f7825707de0abc119835d0bb5041603e85330502055c04084c9010612ec1d282a502e201cc088810b022604342af85a50bb6166c03385d903de04141ae811d065e0d1c2e683990b9e08942164105855e0b0417e85bb08b608c421c4067855205d415e8300804f0a840b68361070e01f403f84e9015e0b14154817505b60bfc2ec82df004e0a840b68361070e02bc16282a902ea0b6c17f85d905be0e2c03e85330bba0a040ab83a5020a0b6c04184bb055205d417f85d901a201fc28081410102132403e8533093a07d403980c300ce1124436882d06061a92082c2a102da0d841c380af058a020c25d82a902ea0bfc2ec80d100fa14cc03f85010bba050414081570102132424e83a503ea01cc06180670b4a04141bb844909f21a82082c70d0d36217c08286b680cf042c1f18066815f01f403f836906ca02ba162c07d00fe0d8c053c0a70a7106e60048127048e06e41c583f281a7034c05d42c3830605f43c242b982fe069c22242b7860a0e7208ec11d06560d7a158c0d90045094e06480b48437021c0014211801210920f9c1a103e6068a072c1bf03e20702063c1310165030606380c102ed02ae04680ab01c90796108821b041100360be800c802f005c150829d03ca07ec129825100fe01f4099805284df0ffc15541bb8172022a00bc1bb002e074c0f2807d010208ec137429380fa0204018426f852621820ddc1eb04de005c0dd816e84df1a44041807d00fe1954002866b040a1ab40298121002a01f404080bd04de217a155c82d01ce0a9e05e816a8527085c01840f381e600b200bc08300fa005a0f2c629000a0a4c0f2429f810601f414dc1db002d0a4e315824d0c7d0796041807d002e005414e82a90192079431f828980fa0204284428782820e0a137c0f5005d097e122820084af03440f782fc846f044c119803907a2007a11ac1df0379081e0d3818882c7056c3464159830e0dca000c1bd0382067c0d182830001050e29d838282570a240b14115816a050c058405f8256017c0294001846a000204ec09d022a02d40ac8207016908be04280890ea9081e05880d781ae050c0bb40ad80fa0204056420580fa01fc098805283d7020c03e81ea83eb021431641eb818600520e7c28702f506e612381b8839b036405d41b58302212a0d6c28f05220a4c1b2814f08f9047e08f8396821f043c18d819683270e1c0c3c3050711000600081f482f700041554177800205ea0b9c337040100960e181d303790006000802503b60f1c0de416f83b606f20b5c121016902be0ca854a814f010c28340278b0616141b185808003009c000864c804f154c188817702de02ec05780270c7a05ac0b980b9016604cc1b880a70cc6090c340417388e20ec42b781870c7a060418980b30d660c2c09081730ded061e01383b10ade11c431e8181062602cc185812102660dc405382430cce) (ReplayFast.packedGroup 6 0xbbc05a4045853a05a4020c349074100ee154817505d20bfa010c04300fa006c005807f00760104010827104ea14c401984e8808701f400d807f02da0a841d283a709d214e405f8388808301f400d800b020a003c1138531006605b415081590c9500e61548175007100ee03e8083096e0aa40ba81ef03da14d4296803985760c02010c00b00fa01fc00d84d704c604140398439052a12241ed80210a6a019c28d811100710086005807d00fe006c26b8263020a003c0b682a100420c5c1c480a7070a0b34062816d02ea02ea010c07d00fe135c0b682a1050e14e41c483290a4e043401c401b854205b40c9801b00f5007e0b682a102b1006e041807f0016010c03e82a902ea007c00d8502803f0084005808300fe010c25981ef075609dc08280730076007c0cd803309fe089c1e9401f8466007a01dc07f02da0a84130825d0a0e13f4013c3230711007e041807f096607bc06883ab00e60a541ea801e8043020c03f800b008612cc082807d02be055c0a9815109d213c427b81610136140c0cd81ef046d002e03e807f001614cc01d85d90042055c0a984e902c21602010c07f0016140403e8533055205d401d85d905fe06ac0ca814104d20b6c04084c90042176c1198113004e020c25d800f00e6010427482810726125c24c8439077207a406585c705da1602020c2a902ea0bfc04184bb00fa14cc039816105d216042e380cb04fe07a41f7403b801600842ed8083097603440f780810992020c11b84ba8043009c0058081099201fc2808083097601f4299800f054a05c4039816d054202440108111021604342af85a50b36019c04d85d909d207bc140803b07120d6c08f8195065e16ec1348231027d00ee04084c900fe140403e853300e60c5c19583290b9a0654133822d0285009e005807d0a66003c03f816d05420e9c31381870329008600580af0122008404084c900fe140403e8533001e0a940b8807302da0a840ba8165080e0f6402082650b7601142af803b0b9a009c1c4835f032a0aec13483850bb20b3405d856a808b002c05780910042003c02240af80fa14cc03f815702a213a404d85a4812301fc005850100fa14cc0b682a1027a05042cd811d0329011604084c900fe140403e8533054a01cc0b2840707b2099402085bb023e009c2e6822d007101061ec82310071009e18b8327032a09a41c14021810612ec06780d10abe019c2ec400b801e020c03e807300fe02440138041027212e4005828b05220a3c1168227046208cc2a185450a7a1524010803309d2011405783b9019e034428e80fb0a8d02be152807d0222043428e85290656047a022c2a502e201f424c848b072a0cbc1ad8317064e0532019c2a5053a05c40b483430065008603e807f0292053c295809b09d1002e03e80270082020c25c809100fe011428e80cf022202bc27480cd0a8e07bc010807d00fe05b40ba800b01760312066c08300fa0aa40ba801b85fe0ba40b0801a815f0244088808300fa010425c813900e60e940a780cc808b01f40138041010612e4048800f00e601fc0b682a101b601140ae810b0226043429585490a52019c2a381ef013613a4080832f068e151413c8395092e10e4057811d86520e22080c07d00fe010404d84e9010612e40f78139054a05c4039851706ba0464057854b06e60abc18b871f0706121c244845708720e4412b409b854a0a740b48345056e0462022c027008201f4022800f00fe04740a58149029e149429584e9013605842a381ab0a96065c17781f5053a05c40b48101073907d60fa839b0e220b2c0e088550dd9065e14e8169032d06ae0b682a10325065e1d0830b073d0586154817505d60bfa08ec0270082036c041807d0972003c039807f02da0aa41508175023a032c06885250a8e0bfc07d82db05da0bac29e854109d205640f6827d070e0e4c057842c829b0e0c2a5411d80e6009c02080db027210241eb8039012103ee1548175057e0c0206dc07d07560ea42a380670a91033606783ca804f0a840b6807f004e064c28a40bf853a05a418182b6804f01f403f84e1029a020c25a809105520dd409d80270a26044c11980fb06e6058415780bf019a032c06884ed09e6144417580da817f0dd41b9823302260e9c03f829d00e605a41dc83bb08ee11740d58357065e0e8416d811d0816144417580bf09e5058608983a700fe020c25a8073055205d4180851101a205941ec8233024b044c01c40fb874e01fc04184b500fa1384007829d00e60aa40ba81690e2203ec1ce84e90502049415783010a22034417c845e824b01f403f84e105020e9c04184b500e6049428880d103de0ee41f7847707020d62092c07d00fe138414083a7010612d403982a902ea0bfc16d83930926125c24c83dd07720d64065838109e610e417681e90a1903ee1d3807f010612d4007807d00e60aa419780fb055e0d5c2358477091a0ee406680cb01a213b4279851101b60bac16d835509d103ee197800f0e220e9c03f8083096a01cc154817506021c0c28880d105660b341dc84eb09da11dc0cb810f062e13d4187811a804f0dd4013807b86e6003c3254027854a0a740b88169004e00ce1ce830506b5009e03e80810065003e14e807d02d202041b0800f073a009c019c345068600ca013c00f054205b41b0838700fa01fc013807b0092)))) (q (q (ReplayFast.packedGroup 6 0x392088c0850221034604280d0806f021401b401b810a006a086c0850219042e042810a824702140914157810a21d208fc085023d031604280c480f7021403d4155810a0ae20a9c08508a5054604283be829f02140da4077810a01da03ac08500e903a604280e8829b0214228414b810a11220a4c08510b50516042843e8287021441b413f810a0ab209ec0850ac504ee04283c0800702140014139810a0eda09bc08510a904be0978829048e1f6a097c24304821f72095c183078103f607e87d90fa609043e840fd9026091c1228808810b04ac042402181fa0082095c34b045d03f612a826b0379021e07e80f101d5021604280870ea504a600381c7036d049605e82e482470604224411f83020ab2012c0250311010e106804281af075441d40a582fa112a025c04b040102560f580c303a21214058812f014a035a045c1a70116106420a80948203086407c8101019901ce0be82ad00e60efa08ec21903f903960be80e4821b0024086405d90da017208dc1d5042104660ea8178822720bc1f3805c820b0e2c1b540938486024a081c105016503460be80d080af015c42e401b855a10a420b82430012006a051c20d0205006e10b801b034501160b482a102da04d4022405d8146017206fc82d01be0232088c85b08ca003a032c08700c900ce0f580c3006503ce04082a102da01fc0b882a5042a03ca062c17d039602e4062410f882a212420e818880e710542148073031902ae042810c8087010c055410d82fa0efa085c243069d041605881210b5900060ed829f0001040e22c818a808710542148043031900ee106803a820321b413740fb83a61152072c0050005036e1f883fd0555034600283c080cb019422440ab81de02aa067c24f038102ae1f583fd0155025641d8025040d022e05183eb07e20176045805d0129033620d842b0105032e1f683ff0155019e1068066818b0ab441b843f082a103c1f3818905ae0ad404540bf824e00e2057c0c9016102a610f81a0814f04a40a280b2813f07040de828304d6095204cc1210132023204ec08d05b2103c1f4409b838203940e74043808621e2048c1c50365022620c8429010706640e9844280bb02dc02e407b848600244234073836221e2006c1c5001901260be80ef0091019e077808502fa216c224800d08220fb419082d1011900de01b844880cb21b431a8057854e20b2024c08d016e02cc0908038808f049c12282dc808b095400540438476070c0df40418112019201dc183084500e60428858806f05fc10d4033813a027a013c269050d008612d829704b1007e1b9830b0255006e0e981b4801f0e2c19f400b80fa01fc02b862b054a05c4041807d00e601fc0b682a10102003c005801b0092011c25f84b10042138c1d580d103de00e401d82db004e13a400f814f070e0e4c2738491092a1234130813b04ca115c1e1838305fa08cc18b82af06be1392013c03b05b600e403f800b00360124041807d008e12c401084e303de0eac039816d054200cc01b825708b6009c21c40378016006c0248047006600ec01c807f010601f4258802109c607bc06883ab010212fc00782a502e201cc0b682a102ea0abc01b832f07360e1c38884e704c204ec16683f907f610e4062826507ba0e0c18b835f09ca044c159810f02ca133426981490236135408180a8806f0abc03f807d010212fc152817102da0a841ae84e5022600dc013c26104ba139c01384dc806f00cc03f808300fa12c40f783ab010212fc0398036807700e403f800b00360124041807d008e12c401084e303de03441d58081097e003c152817102da0a8401d838909ce098409d819709d2053c02082270466137c272834106b5010603e808100fe12fc152807307860fbc246810b02260e5426a84e5065e0462019c07f00fa020425f82270466137c01984e4807700e403f800b00360124041807d008e12c401084e303de03441d58081097e003c03983170076139c130813b0706122421c822d044e08cc26e84df09ca0cac01984d309d204340d6403b82da0a8418283868073002c00d804900fe01f4023829d02d209c413a84df09d2010403f800b0036011c024807d02da0a8401c813b026e139c2698325071100e600d800b0092011c03e807f04ea13a413984db05de13440a58081097e09c426f803309ca044c14580830962008427180d1075601cc1e540218016006c023804900fa01fc154817505fe008413a827309d20ba426d40218016006c02480470072008403e807f055205d417f81ab09ce04ec13083a7001e0a940b8807308720a5424483db07060c5c01d84e506b6192c1cd8372807701f4040807f024a12fa01cc07d010201fc25f82310466136401c84e48043006c03e800b0092011c03f82a902ea0bfc0d584e702760e9c16d80830962020425f800f00e60a340f481ed09b6136401d82ed007213a426884e5029e032c089845e8037002c007808300fa01cc03f816d05520a840ba81050036135c25b80430042066c0898045051a07bc0f485350a5e0bfc01d82ed03260b6c2748523014e0554065814108bd011600581050042066c119807300fa01fc00d84d704c6010c02284e904ea019a022c04300160414010819b046601f403f801b09ae098c039804500cf0a540898122808b002c03e801b04e209cc298852f008a) (q (ReplayFast.packedGroup 6 0x1a402f8169042e17dc0b180ff00fe02140b080b082d300ec181876282c3036400a415b810a05aa08fc21700ca03d401a807180e2004c01081c0810f04c403482e500be021c0424107820e1f9a079c81901e62042087c133045601a42e4805f0476021443080ff065904260258764805703d406a400b849a00ac44681e50412018400540d580d2088c2fb400f8432003a060c0f501d502fe06a83b48007000c0a740b38046047c3c2817f0e61014e00380aa804f01a40294011804e0042054c0f90221023e01f80fd1022203c093814910e2060c0b980c0810305e40e3810e80470c5410f88730102008c04787468103087c01881a3034207cc0f082390101023e0118773061a008c04783070eb602cc3d1408f8046023c019881a811f0c1c01183110066207c3f280bf1039008e18a80a9011e0584186821f00d200c42fb81170212059c0ad801d002a075c0114161835e020a054c31502c200cc18681af043e02a4004800d02cb00c42fb811702c604220b0c0330ed105063db80070fed027607783770139032e065814a815305e420a80a9111606940e9818b02ee053a04dc283013502060b0808080f70024121814e8033078c03d80c905ea006405881f9056104fe00380988207002400640f383aa0ef2033c06701a7016c079806900bd00ae015888c80cf0104006806b0082019c06940b381f2040c05b83f70f41019e0338041010701ac0064067810601043c180b30f42019c3ce40b3827e052c1f6886d016504fe09f885d01bf0c0c3d140b3824202cc05a80b7017a037a073c2190282105a041c041001a01ac04140d386221e62049c1d50125015e43683ff00ad020e189877280d7002404c405983920142020c31100b21d7400f831100821d2402cc01f01061cf400f805901060c4c3a187410202010c3a783030e99016604180010e89007e12781330456016c02c80d300d6007a041c04103121c92025c15f0852106410c8082808306240c680410312039c025873906061cac021873681cf0c4c394404b8276059410c80f902d20ffc07384290095064e3d783030f5906361888730808300041858313060a063404c80050f8a01043e3418d8f820626002809881c708d40ef80e282fb03e4032413b827605a2027c04f0289054610c8044828f106c2234045808a111a006c0330019038607a8182808b20e409e400d8e8600340a380e10e8e0c0c0228747048205f2022c7df008a1f820a3c749061a0382006c00d0e85044e09e8113028900360068150817f051c05f40c1828e0302032c14700c904460a3811082a7051c0a94077828e01da0c3c147080901d60a3807481d3051c074414b828e052a0a2c1470289050e0a38142827b051c09e413b828e04ea0c1c1470c6906060a3886482f70c0c3ea4045828e0834022842682a30c443a44099828e054201cc14701de052c01c83ed013104fe428814881c303843a14017828e005a070c14702f603843a3813f0ea105fe0e38007021d04fe120813f109204a4391417d82ae1d3200bc219002d03863a7873f0e921cf418a8307028e052c09e882f0e8203e41ff874d105a03bc05e816b01c100363a3873d0e960c14006820d0e9905ee3a7873f0626051c09e882f0e82051c07c817a8083051c07780f9008105ee41680bd02d62192031c1470396018a0bbc20b047605da0a4c147029105e60a3813e800710d4001415983e205620bbc21f041104de1208136829b07540a6414190e205020a3c18102fa1e0c0bf817d0f0221cc0bd821f02ee05e40bd821d03b605bc04f8069028d05ee0be817f0f01051e1f28147053505de0bb818102fe087c3c5417986220b0a0bbc18103061e620bac1cb031105c60be8045031105b610c815f0852097a0b2c2190199051e0fb816481a7051c069416981f2036a02bc0f900ad01761f6805c8037060c00d40178482005a04bc09701f2028419d8351059101b614c806c828305fc0a440278282009a03dc1e3033d00de0bf803680a3060403d4017802e0802013c02704d201420b2c26b050602020b0c24904260822051c4150852028a071c0c90162038c00c40eb826203aa0a6c007038e053209bc007026d057e0bf813e82bb082c104415984da0202095c61301f617da04ec1cb01720272012c419082a009441d40f381a608aa071c1f70561033e1208136803f033c115824f0266007a009c06f00d2004c05a8115026903061b78148815b01a4017409b850a068a018c0690061002e005809a810b002c0604081801605ea03fc00b02ed01b6036848080fb05f4031c18d008b21040a2402d800e1082005c02d0626002a016c293042e01f4040802f01ea01140b68175005a20b405e8062805b002c10283f1085218ac325825f0059011600580ad0c6100b618a863e8017002c31940038306000a00bc8710291000e0018200801701141448637008a002c03e8081005e0a4c10180f5002e05fc03f802d01da04ec21d400b808a03740b68169001604ac1514055800a0212022c0f30c7e037403e807f010200bc01880f5042e015410581fd08560ffc073812100a6011202ac0dd00fa01fc040802d01da038c1fe8429040208ec02a8045860a0112079c0dd01e5000e001842a808b0a74022412b80fa01fc02a4085810a04aa052c085014900ee042803a80e7021403940e5810a) (ReplayFast.packedGroup 6 0x1d12004c0230eb2002419780cb01de020c3c9400980660044007814303fe002441587c7048204a2004c00b0066050c0ff8011001e00240c08121002a1f240948027025d00560bc84290022002406e848f024e085c036800c8023002c0048033104a200403388270302048409380270e8d0026019804101ba038c3ca87910f2e03e40c08111024e085c0368744800f002c00380150eea002c3c2800b00221d7418980ab00120034005802a8023002c3cc4007802a007400380170f1618ec31c875b02f2044c0084017800e005400e8037002e00ba01ec75500ce1dfa00bc313002e039c006813104a6054441140378f02001e0058015003a001c3c5875b0ee6019c3d2816d001a00ae0988026800f00dc396802b000e071c0678796806f0864086800d005e0c4c0988253002e01143d9402f8eaa019c00b813f0f8500ae18980670ea9007600a87a3027e1ce200ac015003a1df40bc8739010e01543a7401d80161eba00ac033002a0074011804101c61dc43cb87910716061c371802b03a601641738245017a0b943a2402b837a070c02883090f25008e005878c803b002c00a804b0eea057c0438036802b1e2400a804b0f01005600587848023086420c842908c6066408e82010452079c139825d0351002e18a8011004600540198067003a02f4005806900be00ac042400b8022002c0d78103015500ae01e807f005d00561838014803b02c405a81150091005601587868027019c05780c904a6045400e801303b20ac400a402b862a0044026802b0016014c394404d80560c543b7402b80720042011c023005600cc0088067011d00ae18a808c803b184c015801c802300cc037802904a6032408a80af062a002c00880498176059c06c84370269011e01487588017011c049800b01c600a2005c09301c60c5418680330126002c020804703f604f40a5883900ba1df43b787790efe01d411d81bf038201f40f281dd02b1002e0198049008e002c002872a8017024c024800b0e8501260498047060e013402480390e990126019814b07da0014024873680fb024c02381c101f60822026c13d107217fc026824d03a6070c0cc807d042e0572049c75b0f060c1c049803300ce1e743d087a5013a1cba04ac2a70b19024e18a8772808f0c54023802301261fd40bc800b0f9e03443dc4093811a00cc0208023011f1e3c01183070f021e5c396809d0f250236011877081070c0c3ca407f81ea163203ac03302f200940a1887f00b204140e98191037a044403a81c301ee083c03e4077834a04f4417814908ca050c371838b01f2025c08882f703220b8a031c14507ce02e40e58063011a0c740a9403580d20324057805f039a10da019c033006a1d4a036c03302c9016e0ed83e502de08ec0e1817102920694438808e80b301dc15380e880a3083403e40318f4200c439b4019905a03b4060400f801e00460d78067005203241158082801f019c0d7800f0166034c006801100da0142008c7fb00b21eda007c067100a0d8400c8093038a06bc007800d0622016c40180b702a6048c1e787b9000e007c008400f80ce20141b0809302160c44007401980ce094c0908019061606044034061819202bc1298437022a04b406c807f01fe0182049c7f500ce208201ac0330eda05142268179082a052c1f687690e4e03140e580b9037605d401a876a811f0b3c0ce403585ae02840d2803481030c0c39c407b8296026407280070e8d00b601681f7076901c60e3813680c300f40564031800e0202013c5c9004e01840188250806f1d240688730800b001401b402180460082037c0230eb101b60e381c50f75011e011878a806b0bdc163400f801e200a018c28500d900860ed83e501360082016c0bf0c2500a600783150ec200a40ea817910921d7c0168724805701bc09a4029801e00a43ad800b02f21c94068873c805300a4188800e8053003c186802b0ffe1fa40d781d50ffa06e43e6800f028204e40a78217047600c44468029041100ae007830d001e00ac3fb87e900161ff43e6813b000a1eda015c0330ea5003e3b0875d0056003c3ab830f062600d4038800d01fa03cc2b0804680e30c4c09885c90476055c184880d102a046440b403583aa203c10c803b06122032015c00f061e003c043809900961f5c00287bc803f0834031400f8eba1d5c00f800f00e200ac01a87ec80571fb40ea818f0fe20864334800d026608ac0e885c9017a1f8c125802b0bf101c63f687f304821fbc0ea815f1092024201ac1d5021a043c006400f801e007c3ab8035021a0034034805f014a085c2fb80f501fe056c0c14035803e1d6a007c01f0eae003c01a807103aa0434006818f00d204cc115805f0b92021411d824b10c2035410b8117006101c6407817d0fc900d6061822b001a025401a8219008f0434407403582360554405400f803e00d4023800f101e07541208861042e059403d800c801f04643f280f900ae11a4007404790221f9c40c821900ae051a01ac0c303a204840c1817901ea1064424812b001a024c047401f8eaa1d5c01980350082007c3e5804701a2057a023c0410f6900d6084811f007e01c40668127008e085c0708034808f091401f804710c203d40e9809f0069033608380cd0bce03d406d80d10f7d033606680e50f7d047e08481610f96047c01d817a82c3))) (q (ReplayFast.packedGroup 4 0x1c3ae83090e62005c3d64007806603740098001000d004e06e8033000e05e418480a30061004606e8033000f0c3c0034005801600cc002803d0eea00443b980710e51004600580110012016c3ba4011801600cc3948775031e001c181877b003e1dda002c00b00660014009802900121d7439280010eb6003c0388766800b002c0198067002605e400287310f621eac00a87990022022c01287a700ee00e40c94011801600cc39880150f32019c0088008802f018c3d44015816605340044005802e00640028009002a05e402d8415034206940ba879c802b001400480170026016c019821700ce1e7c3d280a904421e8a002c03302f2005c20c80670026001400a8217087a01e401d879f0f4a1e843cd807701bd0056019801501ea02540c14015803200142fb807a800b00cc00c800502f2052c021808900ca085c07a85f70029006600b80330e5e010c39b805b001204040404017806605e40338013002e002402980731092106439a873b03aa035c12081850365005e019817908522124033817f0e7609042478733086a024200ac0330e9a015c181874e802700540098032802b038c3ad80e3021a00d4006401182de076c016802080131e04396800900221dc400a8033018e0b9405b80bd0296013c4368018802b021c3f540118312) (q (ReplayFast.packedGroup 2 0x600880050f9a002c01980050ff200343f48015001200043fb8141001e000c12087fe802b018401440118022004e002800d0edd0046019817d000a1e22006c00b001a00143c2400d802200040028783002200cc0a5801b10da003400980f5024a20b2009c0eb014e03c404282e4800f1e1c002c0050016) (ReplayFast.packedGroup 1 0x40018005000e1fda000c0330006000401f804101c60084023400780d600060008003802600e400383030021)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14626 : (runProg 6 (evenMask 217) (s14626,get4 s14626 0) p14626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h57 h68 h69 h71 h74 h75 h85 h117 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have good : Claims4 f s14626 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7531 u82 82),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z2109 u9 9) u57 57),Z3572,Z5827⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2411 48),Z3871,(R Z6376 u82 82)⟩,⟨(R u75 Z1400 75),(R Z2892 u118 118),Z5143,Z6668⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3175,Z5537,(R (R (R Z6839 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7740 u98 98),(R Z379 u4 4),(R Z379 u4 4)⟩,(R u75 Z2235 75),Z3668,Z5871⟩,⟨Z989,(R u112 Z2480 112),Z4605,Z6438⟩,⟨Z1466,(R (R Z2971 u50 50) u57 57),Z5217,Z6712⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3262,Z5645,(R (R Z6860 u4 4) u68 68)⟩⟩,⟨⟨Z621,Z2312,Z3767,(R (R Z6004 u4 4) u68 68)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z2674,Z4910,Z6532⟩,⟨(R u32 Z1535 32),(R u121 Z3028 121),Z5287,(R (R Z6782 u4 4) u68 68)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z3326,Z5721,(R Z6983 u70 70)⟩⟩,⟨⟨(R u74 Z704 74),(R u48 Z2351 48),Z3852,(R Z6096 u70 70)⟩,⟨(R Z1275 u9 9),Z2807,Z5068,Z6604⟩,⟨(R u32 Z1631 32),Z3105,Z5369,(R (R (R Z6802 u4 4) u68 68) u82 82)⟩,⟨(R u71 Z2021 71),Z3460,Z5747,Z7487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R Z7539 u82 82),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z2131 u73 73) u97 97),Z3616,Z5831⟩,⟨(R u49 (R u1 Z850 1) 49),(R u112 Z2435 112),Z3878,(R Z6396 u82 82)⟩,⟨Z1408,(R u121 (R u113 Z2928 113) 121),Z5147,(R Z6678 u118 118)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z3210 u118 118),Z5548,(R (R (R Z6846 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 Z498 74),Z7781,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u48 Z2253 48),Z3704,(R (R (R Z5954 u4 4) u68 68) u70 70)⟩,⟨(R Z1037 u82 82),(R u112 Z2485 112),Z4713,Z6448⟩,⟨(R u85 Z1497 85),Z2985,Z5242,(R (R (R Z6720 u4 4) u68 68) u70 70)⟩,⟨(R Z1844 u4 4),(R u48 (R u32 Z3283 32) 48),Z5668,(R (R (R Z6864 u4 4) u68 68) u118 118)⟩⟩,⟨⟨Z634,Z2328,Z3774,(R (R Z6024 u4 4) u68 68)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z2680 u114 114),Z5007,(R Z6560 u98 98)⟩,⟨(R u32 Z1573 32),(R u121 Z3037 121),Z5304,(R (R Z6786 u4 4) u68 68)⟩,⟨Z1934,Z3335,Z5730,(R Z7008 u70 70)⟩⟩,⟨⟨(R u75 (R u71 Z761 71) 75),(R u48 Z2364 48),Z3857,(R Z6312 u98 98)⟩,⟨(R u121 Z1293 121),Z2821,Z5072,Z6620⟩,⟨(R u96 Z1646 96),Z3121,Z5453,(R (R (R Z6808 u4 4) u68 68) u98 98)⟩,⟨(R u48 Z2039 48),Z3491,Z5786,(R (R Z7512 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),(R Z7545 u82 82),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u74 Z2166 74),Z3620,Z5855⟩,⟨Z941,(R u48 Z2466 48),Z3882,Z6414⟩,⟨(R u32 Z1430 32),(R u121 (R u113 Z2936 113) 121),Z5183,(R Z6686 u118 118)⟩,⟨Z1770,Z3228,Z5574,(R (R Z6852 u4 4) u68 68)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u48 Z2260 48),Z3758,(R (R Z5978 u4 4) u68 68)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2645,Z4751,Z6504⟩,⟨(R u85 Z1509 85),Z3005,Z5262,(R (R (R Z6724 u4 4) u68 68) u70 70)⟩,⟨Z1880,(R u112 (R u96 Z3309 96) 112),Z5700,(R (R Z6868 u4 4) u68 68)⟩⟩,⟨⟨Z660,Z2342,Z3820,(R (R Z6062 u70 70) u98 98)⟩,⟨(R u32 Z1221 32),Z2754,Z5059,Z6576⟩,⟨(R u32 Z1578 32),Z3052,Z5330,(R (R Z6792 u4 4) u68 68)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z3394,Z5739,(R Z7403 u82 82)⟩⟩,⟨⟨(R u75 (R u71 Z768 71) 75),(R u48 Z2402 48),Z3861,Z6324⟩,⟨(R u74 Z1336 74),(R (R Z2834 u115 115) u117 117),Z5104,Z6632⟩,⟨(R u96 Z1653 96),(R u121 Z3150 121),Z5480,(R (R Z6830 u4 4) u68 68)⟩,⟨(R u112 Z2058 112),Z3505,Z5812,(R Z7520 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),(R Z7566 u82 82),(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,Z2203,Z3649,Z5863⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2474 112),Z3886,Z6428⟩,⟨(R u96 Z1446 96),Z2958,Z5188,Z6700⟩,⟨(R (R Z1791 u3 3) u51 51),Z3236,Z5595,(R (R Z6856 u4 4) u68 68)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R u112 Z2286 112),Z3762,(R (R Z5997 u4 4) u68 68)⟩,⟨Z1114,(R (R Z2650 u50 50) u51 51),Z4779,(R Z6516 u118 118)⟩,⟨(R u32 Z1522 32),(R (R Z3020 u51 51) u57 57),Z5266,(R (R (R Z6729 u4 4) u68 68) u70 70)⟩,⟨(R Z1897 u53 53),Z3320,Z5707,(R (R Z6950 u70 70) u82 82)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2346,Z3830,(R Z6076 u70 70)⟩,⟨(R u96 Z1241 96),(R (R Z2759 u50 50) u53 53),Z5063,Z6588⟩,⟨(R u96 Z1599 96),Z3078,Z5359,(R (R (R Z6797 u4 4) u68 68) u82 82)⟩,⟨(R u71 Z2013 71),Z3437,Z5743,(R Z7410 u82 82)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2407 48),Z3866,Z6344⟩,⟨Z1375,Z2841,Z5132,Z6652⟩,⟨(R u96 Z1657 96),Z3164,Z5506,(R (R Z6835 u4 4) u68 68)⟩,⟨(R u112 Z2073 112),Z3555,Z5823,(R (R Z7524 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z7532 u82 82),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,Z2110,Z3613,Z5828⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2428 112),Z3874,(R (R Z6384 u82 82) u118 118)⟩,⟨Z1401,(R u121 (R u113 Z2921 113) 121),Z5144,Z6670⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3181,Z5540,(R (R (R Z6840 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z7765 u98 98),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,Z2236,Z3699,(R Z5914 u98 98)⟩,⟨Z993,(R u112 Z2482 112),Z4607,Z6440⟩,⟨Z1476,(R u121 Z2978 121),Z5224,(R (R (R Z6716 u4 4) u68 68) u70 70)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3264,Z5646,(R (R Z6861 u4 4) u68 68)⟩⟩,⟨⟨Z622,Z2313,Z3769,(R (R (R Z6012 u4 4) u68 68) u118 118)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R (R Z2675 u114 114) u115 115),Z4916,(R Z6540 u98 98)⟩,⟨(R u96 Z1547 96),Z3031,Z5293,(R (R (R Z6783 u4 4) u68 68) u98 98)⟩,⟨Z1924,Z3327,Z5723,(R Z6991 u70 70)⟩⟩,⟨⟨(R Z721 u70 70),(R u48 Z2352 48),Z3854,(R Z6296 u82 82)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z2808 u51 51) u53 53),Z5069,Z6608⟩,⟨(R u32 Z1636 32),Z3108,Z5370,(R (R (R Z6803 u4 4) u68 68) u82 82)⟩,⟨(R u71 Z2022 71),Z3465,Z5748,(R Z7490 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z7540 u82 82),Z261,Z261⟩,Z2136,Z3617,Z5836⟩,⟨(R (R Z906 u2 2) u50 50),(R u48 Z2457 48),Z3879,(R Z6398 u82 82)⟩,⟨(R u32 Z1419 32),(R u121 (R u113 Z2930 113) 121),Z5161,(R Z6680 u118 118)⟩,⟨(R (R Z1736 u2 2) u50 50),Z3222,Z5554,(R (R Z6848 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z7796,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,(R u48 Z2254 48),Z3706,(R (R Z5970 u4 4) u68 68)⟩,⟨(R Z1040 u68 68),(R u112 Z2487 112),Z4715,(R Z6496 u98 98)⟩,⟨(R u85 Z1500 85),Z2988,Z5253,(R (R (R (R Z6721 u4 4) u68 68) u70 70) u98 98)⟩,⟨(R (R Z1866 u68 68) u98 98),(R u48 (R u32 Z3284 32) 48),Z5669,(R (R Z6865 u4 4) u68 68)⟩⟩,⟨⟨Z638,Z2337,Z3794,(R (R Z6026 u4 4) u68 68)⟩,⟨(R u32 Z1209 32),Z2748,Z5047,(R Z6564 u98 98)⟩,⟨(R u32 Z1574 32),(R u121 Z3041 121),Z5305,(R (R (R Z6788 u4 4) u68 68) u118 118)⟩,⟨Z1943,Z3337,Z5731,(R Z7398 u82 82)⟩⟩,⟨⟨(R u75 Z762 75),(R u112 Z2376 112),Z3858,Z6314⟩,⟨(R (R Z1301 u73 73) u81 81),Z2822,Z5083,Z6624⟩,⟨(R u96 Z1647 96),(R (R Z3126 u53 53) u57 57),Z5459,(R (R Z6812 u4 4) u68 68)⟩,⟨(R u48 Z2041 48),Z3495,Z5807,(R Z7513 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z346 71),(R Z7551 u82 82),(R u71 Z346 71),(R u71 Z346 71)⟩,(R u74 Z2169 74),Z3632,Z5856⟩,⟨(R Z958 u51 51),(R u48 Z2467 48),Z3883,Z6416⟩,⟨(R u32 Z1432 32),(R u121 (R u113 Z2937 113) 121),Z5184,(R Z6688 u118 118)⟩,⟨(R Z1786 u51 51),Z3233,Z5576,(R (R Z6853 u4 4) u68 68)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R u48 Z2261 48),Z3759,(R (R Z5986 u4 4) u68 68)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2646,Z4757,Z6508⟩,⟨(R u85 Z1512 85),Z3006,Z5263,(R (R (R (R Z6726 u4 4) u68 68) u70 70) u118 118)⟩,⟨(R Z1892 u53 53),(R u112 (R u96 Z3310 96) 112),Z5702,(R (R Z6880 u4 4) u68 68)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2343,Z3821,(R (R Z6064 u70 70) u98 98)⟩,⟨(R u96 Z1229 96),(R (R Z2755 u50 50) u53 53),Z5060,Z6580⟩,⟨(R u32 Z1580 32),Z3054,Z5336,(R (R (R Z6793 u4 4) u68 68) u82 82)⟩,⟨Z1977,Z3395,Z5740,(R Z7404 u82 82)⟩⟩,⟨⟨Z777,(R u48 Z2403 48),Z3862,Z6328⟩,⟨(R Z1355 u82 82),(R (R Z2835 u115 115) u117 117),Z5110,(R Z6636 u118 118)⟩,⟨(R u96 Z1654 96),(R Z3155 u117 117),Z5499,(R (R Z6831 u4 4) u68 68)⟩,⟨(R u112 Z2061 112),Z3506,Z5813,(R Z7521 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z7580,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,(R u75 Z2219 75),Z3651,Z5864⟩,⟨Z967,(R u112 Z2475 112),Z4409,(R Z6430 u118 118)⟩,⟨(R u96 Z1450 96),Z2959,Z5197,Z6704⟩,⟨Z1796,Z3248,Z5603,(R (R Z6857 u4 4) u68 68)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z2295,Z3763,(R (R Z5999 u4 4) u68 68)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z2671,Z4854,Z6520⟩,⟨(R u32 Z1523 32),(R (R Z3021 u51 51) u57 57),Z5267,(R (R (R Z6730 u4 4) u68 68) u70 70)⟩,⟨Z1899,Z3322,Z5712,(R (R (R Z6954 u70 70) u82 82) u118 118)⟩⟩,⟨⟨(R Z694 u10 10),Z2347,Z3831,(R Z6080 u70 70)⟩,⟨(R u96 Z1242 96),Z2787,Z5065,Z6592⟩,⟨(R u96 Z1603 96),Z3101,Z5360,(R (R (R Z6798 u4 4) u68 68) u82 82)⟩,⟨(R u71 Z2016 71),Z3439,Z5744,Z7454⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2408 48),Z3868,Z6348⟩,⟨(R Z1383 u11 11),Z2864,Z5140,(R Z6656 u118 118)⟩,⟨(R u96 Z1658 96),Z3165,Z5508,(R (R Z6836 u4 4) u68 68)⟩,⟨Z2083,Z3559,Z5824,(R (R (R Z7526 u82 82) u98 98) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z199 1),(R (R Z7534 u82 82) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u121 Z2115 121),Z3614,Z5829⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 Z2429 112),Z3875,(R Z6388 u82 82)⟩,⟨(R u75 Z1402 75),(R u121 (R u113 Z2924 113) 121),Z5145,Z6672⟩,⟨Z1723,Z3182,Z5541,(R (R (R Z6841 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z7774,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,(R u48 Z2243 48),Z3701,Z5922⟩,⟨Z1024,(R u112 Z2483 112),Z4705,Z6442⟩,⟨Z1482,(R u121 Z2979 121),Z5230,(R (R (R (R Z6717 u4 4) u68 68) u70 70) u82 82)⟩,⟨Z1818,(R u48 (R u32 Z3274 32) 48),Z5658,(R (R Z6862 u4 4) u68 68)⟩⟩,⟨⟨Z626,Z2314,Z3771,(R (R Z6016 u4 4) u68 68)⟩,⟨(R u85 Z1187 85),(R (R Z2676 u114 114) u115 115),Z4926,(R Z6544 u98 98)⟩,⟨(R u96 Z1556 96),Z3032,Z5298,(R (R Z6784 u4 4) u68 68)⟩,⟨Z1930,Z3328,Z5726,(R Z7006 u70 70)⟩⟩,⟨⟨(R Z747 u11 11),(R u48 Z2360 48),Z3855,Z6300⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z2810 u51 51) u53 53),Z5070,(R Z6612 u118 118)⟩,⟨(R u32 Z1642 32),Z3109,Z5408,(R (R (R Z6804 u4 4) u68 68) u82 82)⟩,⟨Z2024,Z3467,Z5779,(R Z7493 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z7543 u82 82),Z263,Z263⟩,Z2144,Z3618,Z5847⟩,⟨(R (R Z908 u2 2) u50 50),(R u48 Z2458 48),Z3880,(R Z6400 u82 82)⟩,⟨(R u32 Z1425 32),(R u121 (R u113 Z2933 113) 121),Z5167,(R Z6682 u118 118)⟩,⟨(R (R Z1737 u2 2) u50 50),Z3223,Z5560,(R (R Z6849 u4 4) u68 68)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u48 Z2255 48),Z3708,(R (R (R Z5974 u4 4) u68 68) u82 82)⟩,⟨(R (R Z1041 u68 68) u82 82),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z4721,Z6498⟩,⟨(R u85 Z1506 85),(R Z2998 u114 114),Z5258,(R (R (R Z6722 u4 4) u68 68) u70 70)⟩,⟨(R Z1869 u68 68),(R u112 (R u96 Z3300 96) 112),Z5681,(R (R Z6866 u4 4) u68 68)⟩⟩,⟨⟨Z647,Z2339,Z3810,(R (R Z6028 u4 4) u68 68)⟩,⟨(R u32 Z1215 32),Z2749,Z5057,(R Z6568 u98 98)⟩,⟨(R u32 Z1575 32),Z3044,Z5306,(R (R Z6790 u4 4) u68 68)⟩,⟨(R (R Z1971 u98 98) u118 118),Z3339,Z5733,(R (R Z7401 u82 82) u98 98)⟩⟩,⟨⟨(R u71 Z765 71),(R u112 Z2385 112),Z3859,Z6316⟩,⟨Z1307,Z2823,Z5097,Z6626⟩,⟨(R u96 Z1650 96),(R (R Z3130 u53 53) u57 57),Z5476,(R (R (R Z6813 u4 4) u68 68) u118 118)⟩,⟨(R u48 Z2048 48),Z3496,Z5809,(R Z7514 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R Z7564 u82 82),(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,(R Z2183 u98 98),Z3639,Z5860⟩,⟨(R (R Z959 u3 3) u51 51),(R u48 Z2471 48),Z3884,Z6420⟩,⟨(R u96 Z1444 96),(R u121 (R u113 Z2939 113) 121),Z5185,Z6692⟩,⟨(R (R Z1788 u3 3) u51 51),Z3234,Z5581,(R (R Z6854 u4 4) u68 68)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u112 Z2273 112),Z3760,(R (R Z5988 u4 4) u68 68)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2647,Z4763,Z6512⟩,⟨Z1515,Z3009,Z5264,(R (R (R Z6727 u4 4) u68 68) u70 70)⟩,⟨(R Z1894 u53 53),Z3318,Z5704,(R (R Z6946 u70 70) u82 82)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2344,Z3823,(R Z6066 u70 70)⟩,⟨(R u96 Z1235 96),(R (R Z2756 u50 50) u53 53),Z5061,(R Z6582 u118 118)⟩,⟨(R u32 Z1581 32),Z3075,Z5337,(R (R (R Z6795 u4 4) u68 68) u82 82)⟩,⟨Z1989,Z3399,Z5741,(R Z7408 u82 82)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2404 48),Z3863,(R Z6332 u118 118)⟩,⟨Z1360,(R (R Z2836 u115 115) u117 117),Z5122,Z6640⟩,⟨(R u96 Z1655 96),Z3158,Z5501,(R (R Z6832 u4 4) u68 68)⟩,⟨(R u112 Z2067 112),Z3536,Z5814,(R (R Z7522 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z7609,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,(R u75 Z2224 75),Z3656,Z5867⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2476 112),Z4535,(R Z6432 u118 118)⟩,⟨(R u96 Z1452 96),Z2965,Z5203,Z6708⟩,⟨(R (R Z1813 u67 67) u97 97),Z3260,Z5643,(R (R (R Z6858 u4 4) u68 68) u118 118)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z2305,Z3764,(R (R Z6000 u4 4) u68 68)⟩,⟨Z1148,Z2672,Z4903,Z6524⟩,⟨(R u32 Z1531 32),(R (R Z3023 u51 51) u57 57),Z5272,(R (R (R Z6779 u4 4) u68 68) u82 82)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3324,Z5713,(R (R Z6957 u70 70) u82 82)⟩⟩,⟨⟨Z695,(R u48 Z2349 48),Z3832,(R (R Z6084 u70 70) u118 118)⟩,⟨Z1254,Z2795,Z5066,Z6596⟩,⟨(R u32 Z1628 32),Z3103,Z5363,(R (R (R Z6799 u4 4) u68 68) u82 82)⟩,⟨(R u71 Z2018 71),Z3452,Z5745,Z7460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2409 48),Z3869,(R Z6368 u82 82)⟩,⟨(R u75 Z1389 75),Z2865,Z5141,Z6660⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3166,Z5526,(R (R Z6837 u4 4) u68 68)⟩,⟨(R (R Z2107 u9 9) u57 57),Z3560,Z5825,(R (R Z7529 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z201 1),(R Z7537 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u121 Z2121 121),Z3615,Z5830⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2432 112),Z3877,(R Z6392 u82 82)⟩,⟨(R u75 Z1406 75),(R u121 (R u113 Z2927 113) 121),Z5146,(R Z6676 u118 118)⟩,⟨(R Z1733 u50 50),(R Z3208 u118 118),Z5547,(R (R (R Z6845 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z7775,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u48 Z2249 48),Z3703,Z5951⟩,⟨(R (R Z1036 u68 68) u82 82),(R u112 Z2484 112),Z4709,Z6444⟩,⟨Z1485,Z2984,Z5236,(R (R (R Z6718 u4 4) u68 68) u70 70)⟩,⟨Z1821,(R u48 (R u32 Z3280 32) 48),Z5661,(R (R Z6863 u4 4) u68 68)⟩⟩,⟨⟨Z628,Z2315,Z3773,(R (R Z6020 u4 4) u68 68)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R Z2677 u114 114) u115 115),Z4932,(R (R Z6552 u98 98) u118 118)⟩,⟨(R u96 Z1560 96),Z3035,Z5303,(R (R Z6785 u4 4) u68 68)⟩,⟨Z1931,Z3333,Z5727,(R Z7007 u70 70)⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),(R u48 Z2361 48),Z3856,Z6308⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z2813 u51 51) u53 53),Z5071,Z6616⟩,⟨(R u96 Z1645 96),Z3115,Z5413,(R (R (R Z6805 u4 4) u68 68) u82 82)⟩,⟨(R u48 Z2035 48),Z3488,Z5784,(R Z7500 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z7544 u82 82),Z267,Z267⟩,(R Z2159 u10 10),Z3619,Z5854⟩,⟨Z936,(R u48 Z2461 48),Z3881,Z6408⟩,⟨(R u32 Z1426 32),(R u121 (R u113 Z2934 113) 121),Z5178,(R Z6684 u118 118)⟩,⟨Z1765,Z3224,Z5561,(R (R (R Z6851 u4 4) u68 68) u118 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u48 Z2259 48),Z3756,(R (R (R Z5976 u4 4) u68 68) u82 82)⟩,⟨(R u85 Z1070 85),Z2628,Z4725,Z6500⟩,⟨(R u85 Z1507 85),Z2999,Z5260,(R (R (R Z6723 u4 4) u68 68) u70 70)⟩,⟨Z1871,(R u112 (R u96 Z3306 96) 112),Z5684,(R (R Z6867 u4 4) u68 68)⟩⟩,⟨⟨Z654,Z2341,Z3813,(R Z6044 u70 70)⟩,⟨(R u32 Z1218 32),Z2750,Z5058,Z6572⟩,⟨(R u32 Z1576 32),(R Z3050 u115 115),Z5308,(R (R Z6791 u4 4) u68 68)⟩,⟨(R (R Z1974 u70 70) u118 118),Z3380,Z5738,(R Z7402 u82 82)⟩⟩,⟨⟨(R u75 (R u71 Z767 71) 75),(R u112 Z2389 112),Z3860,Z6320⟩,⟨Z1316,Z2833,Z5103,Z6628⟩,⟨(R u96 Z1651 96),(R (R Z3131 u53 53) u57 57),Z5478,(R (R (R Z6829 u4 4) u68 68) u98 98)⟩,⟨(R u48 Z2050 48),Z3500,Z5811,(R (R Z7517 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),(R Z7565 u82 82),(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,Z2189,Z3644,Z5861⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2472 112),Z3885,Z6424⟩,⟨(R u96 Z1445 96),Z2946,Z5186,Z6696⟩,⟨(R (R Z1789 u3 3) u51 51),Z3235,Z5585,(R (R Z6855 u4 4) u68 68)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R u112 Z2275 112),Z3761,(R (R Z5994 u4 4) u68 68)⟩,⟨Z1095,Z2648,Z4773,(R Z6514 u118 118)⟩,⟨(R u32 Z1520 32),Z3018,Z5265,(R (R (R Z6728 u4 4) u68 68) u70 70)⟩,⟨(R Z1896 u53 53),Z3319,Z5705,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩⟩,⟨⟨(R Z668 u69 69),Z2345,Z3829,(R Z6074 u70 70)⟩,⟨(R u96 Z1238 96),(R (R Z2757 u50 50) u53 53),Z5062,(R Z6584 u118 118)⟩,⟨(R u32 Z1582 32),Z3077,Z5353,(R (R (R (R Z6796 u4 4) u68 68) u82 82) u98 98)⟩,⟨(R u71 Z2010 71),Z3434,Z5742,(R Z7409 u82 82)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2405 48),Z3864,Z6336⟩,⟨Z1369,Z2840,Z5127,Z6648⟩,⟨(R u96 Z1656 96),Z3163,Z5505,(R (R (R Z6834 u4 4) u68 68) u118 118)⟩,⟨(R u112 Z2071 112),Z3553,Z5816,(R (R Z7523 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z378 u4 4) u7 7),Z7611,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,(R u75 Z2230 75),Z3665,Z5869⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2479 112),Z4601,Z6436⟩,⟨(R u96 Z1457 96),(R (R Z2968 u50 50) u57 57),Z5211,Z6710⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3261,Z5644,(R (R Z6859 u4 4) u68 68)⟩⟩,⟨⟨Z618,Z2311,Z3765,(R (R Z6002 u4 4) u68 68)⟩,⟨(R (R Z1172 u7 7) u21 21),Z2673,Z4904,Z6528⟩,⟨(R u32 Z1533 32),(R (R Z3025 u51 51) u57 57),Z5281,(R (R Z6780 u4 4) u68 68)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3325,Z5720,(R (R Z6958 u70 70) u82 82)⟩⟩,⟨⟨(R u74 Z703 74),(R u48 Z2350 48),Z3847,(R Z6088 u70 70)⟩,⟨Z1255,Z2796,Z5067,Z6600⟩,⟨(R u32 Z1629 32),Z3104,Z5368,(R (R (R (R Z6801 u4 4) u68 68) u82 82) u118 118)⟩,⟨(R u71 Z2019 71),Z3456,Z5746,(R Z7482 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2410 48),Z3870,(R Z6372 u82 82)⟩,⟨(R u75 Z1396 75),(R Z2890 u118 118),Z5142,Z6664⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3167,Z5529,(R (R Z6838 u4 4) u68 68)⟩,⟨(R (R Z2108 u9 9) u57 57),Z3561,Z5826,(R (R Z7530 u82 82) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14626 ok14626)
