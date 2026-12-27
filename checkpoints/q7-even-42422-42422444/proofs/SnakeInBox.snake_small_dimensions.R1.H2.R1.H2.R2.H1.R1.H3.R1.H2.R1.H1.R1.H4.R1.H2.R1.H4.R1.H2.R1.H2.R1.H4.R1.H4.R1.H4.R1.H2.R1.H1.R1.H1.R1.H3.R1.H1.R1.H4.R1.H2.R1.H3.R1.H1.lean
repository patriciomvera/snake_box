import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s29787 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 954870334661230632) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 8043618184630142189620) (lf 15637749927) (lf 15637749927)) (node (lf 120960239378572) (lf 1157560357721391178) (lf 120960239378572) (lf 120960239378572)) (node (lf 61580100878382) (lf 9224443983734231646244) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7527046280383705464964) (lf 7822131141761518780444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 8855392030659290234956) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 8781559983183671934988) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023543) (lf 8781695129655400267858) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 9297942726354516951070) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 141296773808142) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 8781343814799604269076) (lf 138003542139083) (lf 138003542139083)) (lf 8389566525)) (node (node (lf 34636696870927) (lf 9372062974519473537064) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 1157560354500165658) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1071972167417741334) (lf 1826977) (lf 1826977)) (lf 3359023))) (node (node (node (lf 319511) (lf 5756068777307456864272) (lf 319511) (lf 319511)) (node (lf 368653) (lf 9371864823832450269238) (lf 368653) (lf 368653)) (node (lf 131405532717199) (lf 1157562559160598638) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696787118) (lf 8560235097389424853030) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 927828394321764490) (lf 8043564128240474112028) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524299813) (lf 9372081009808703979598) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003847) (lf 909805195020648462) (lf 65426781003847) (lf 65426781003847)) (lf 1144050661371822294)) (node (node (lf 32437673631771) (lf 8043681222930297585694) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 1157560353694859278) (lf 16845889723) (lf 16845889723)) (node (lf 8389369947) (lf 8781695095570539806740) (lf 8389369947) (lf 8389369947)) (lf 140204578889967)) (node (node (lf 270367) (lf 8855274919476792344620) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 1157562554194542628) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7748380193164053757978) (lf 1990851) (lf 1990851)) (lf 3539273))) (node (node (node (lf 109962438312068) (lf 8855364976076177129488) (lf 109962438312068) (lf 109962438312068)) (node (lf 7449600047) (lf 8855364999165921312826) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 9395421196) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 134153975529546) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850316) (lf 9371783744745506291740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460773) (lf 9372081016405773746266) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 9076536752677232869390) (lf 5973401685) (lf 5973401685)) (lf 136905775456473)) (node (node (lf 120409073901723) (lf 9298239963929923944478) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 1318934) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1098968476816801814) (lf 6376087639) (lf 6376087639)) (lf 2105597)) (node (node (lf 125906229469349) (lf 9298140892434703007788) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906183) (lf 1125991177113255974) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388457) (lf 8781541976481743814682) (lf 132506789388457) (lf 132506789388457)) (lf 3482023))) (node (node (node (lf 41784394874893) (lf 8043618169236979400728) (lf 41784394874893) (lf 41784394874893)) (node (lf 1071961176664227982) (lf 8855355999663247949896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6040485971) (lf 108861046964236) (lf 6040485971) (lf 6040485971)) (node (lf 139104933028069) (lf 8781560015069509140550) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108257235091) (lf 9298239962830412316700) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 738678858970333196) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 7748524301755060109326) (lf 16711884953) (lf 16711884953)) (lf 140204578791643)) (node (node (lf 85837127663781805736280076) (lf 7896107275837910876200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 141304022384662) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 16375513110) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 12215189671) (lf 8043708253324154880046) (lf 12215189671) (lf 12215189671)) (node (lf 120410416439435) (lf 17248993398) (lf 120410416439435) (lf 120410416439435)) (node (lf 137454927306954) (lf 134151425392676) (lf 137454927306954) (lf 137454927306954)) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 963877534855512118) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 9371864822732938641460) (lf 15637815465) (lf 15637815465)) (node (lf 61029271330891) (lf 1157555960211685458) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507192090799) (lf 127554489745446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 9150296715071022415900) (lf 1171471) (lf 1171471)) (node (lf 12550856885) (lf 9150666036628746534988) (lf 12550856885) (lf 12550856885)) (node (lf 121510330785941) (lf 8781596011980690964492) (lf 121510330785941) (lf 121510330785941)) (lf 69826975031351)) (node (node (lf 5838675991) (lf 8043600158137004769310) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 1157516373229092878) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 8560036929110215540756) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975676)) (node (node (lf 52228882882575) (lf 8855220876281263800364) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 11007172644) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1108013059601661974) (lf 1810593) (lf 1810593)) (lf 3391803))) (node (node (node (lf 11342585989) (lf 6862891436130552741904) (lf 11342585989) (lf 11342585989)) (node (lf 97318390243469) (lf 9150666024534118629430) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 1157562559697469558) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584161841) (lf 9003056034351061729318) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 9372081013107238862932) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215151126) (lf 1098956382188781582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144050111280234678)) (node (node (lf 49481915793435) (lf 9371864810638310735902) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094124077) (lf 1157509776561881108) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 747682203089190934) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)) (node (node (lf 1319071) (lf 7822338316140471222316) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 17248337958) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547813) (lf 9224119719063502241818) (lf 16443547813) (lf 16443547813)) (lf 3424599))) (node (node (node (lf 13624254603) (lf 9298275985030361579536) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 8043744288718243676218) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 7305604284502109274124) (lf 14027448521) (lf 14027448521)) (node (lf 2056435) (lf 130855977467986) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 8855355975473992138780) (lf 1269907) (lf 1269907)) (node (lf 65424767508519) (lf 9372081032898448162936) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 7453232281387094294542) (lf 5973385241) (lf 5973385241)) (lf 9445854496202495295672)) (node (node (lf 8043492070650799079562) (lf 8855211866882985787432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091053) (lf 108860308766742) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 891803990382395414) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 125906229436549) (lf 9372026947921477763116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874766045382) (lf 13288611910) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803273) (lf 8781695098869074690074) (lf 136905372803273) (lf 136905372803273)) (lf 3408249))) (node (node (node (lf 95118293049483) (lf 9372026936926361485336) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288703017) (lf 9150512912042392404040) (lf 3288703017) (lf 3288703017)) (node (lf 133605361361107) (lf 130851279847436) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205941) (lf 9076743949046417866822) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339658901) (lf 8043537107742221467678) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 17248124940) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 9002920913168100835342) (lf 52232909905995) (lf 52232909905995)) (lf 9372081034555501134042)) (node (node (lf 121506572230797) (lf 9298077839840896450600) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 10335035418) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 945864778902454294) (lf 778321) (lf 778321)) (lf 3522841)) (node (node (lf 57727649128485) (lf 9371873826633658515502) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 1157552660871446598) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389238829) (lf 7748524313849688014884) (lf 8389238829) (lf 8389238829)) (lf 3473791)))) (node (node (node (node (lf 1220741) (lf 1144026468625399884) (lf 1220741) (lf 1220741)) (node (lf 376876) (lf 9150666023434607001652) (lf 376876) (lf 376876)) (node (lf 114912858300615) (lf 1157559260223012968) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 137450094542886) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43433863667727) (lf 8043537106642709839900) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550856851) (lf 9372062994310682837068) (lf 12550856851) (lf 12550856851)) (node (lf 9003002018649834406036) (lf 9076897039547911536652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69277219209270)) (node (node (lf 31337759301653) (lf 7600896314765679738910) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 909815644944941070) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 130851816718356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 69827243729007)) (node (node (lf 86441664369572614550765582) (lf 7822230229749414133804) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 1157536165915082788) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 6125057707475405668378) (lf 2105553) (lf 2105553)) (lf 3440961))) (node (node (node (lf 13490266245) (lf 7526983229984559317008) (lf 13490266245) (lf 13490266245)) (node (lf 96768634421388) (lf 9372080996614564446262) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297806) (lf 8781289767206029213708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804336) (lf 127556637229126) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10035389090458612408334) (lf 7527109337371195686940) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685058197) (lf 9372026971011221946454) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164807) (lf 84671925010446) (lf 135804116164807) (lf 135804116164807)) (lf 66528440393785)) (node (node (lf 120407194837147) (lf 9371873817837565493278) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 1157552657516003348) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1044919782924828694) (lf 14832853197) (lf 14832853197)) (lf 9445881521099197104318)) (node (node (lf 1351717) (lf 9298077842039919706156) (lf 1351717) (lf 1351717)) (node (lf 117661570228418) (lf 1157536166049300518) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642281) (lf 127553684439066) (lf 66528037642281) (lf 66528037642281)) (lf 3375457))) (node (node (node (lf 909811796654784651) (lf 6862891440528599253016) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 131404458746023) (lf 9298140900131284402234) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 90169349013516) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 130857453863016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 8043735265026314502172) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 141302814277665) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384981) (lf 108861181181966) (lf 14564384981) (lf 14564384981)) (lf 68727731871803)) (node (node (lf 8043618172539877081226) (lf 9371765736944066543656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 127554154201110) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 1071947978161569814) (lf 8523603999) (lf 8523603999)) (lf 3358983)) (node (node (lf 1026919682362613892) (lf 7600896323561772761134) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6040420427) (lf 14093918290) (lf 6040420427) (lf 6040420427)) (node (lf 1117024664621449416) (lf 7305658340891777351716) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 6346391615862070296604) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 9150666034429723279432) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 7453376395475658784780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664330421) (lf 9224480031222948347974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670533) (lf 7600833264370896437278) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639541) (lf 1044923633632083980) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 9224416950041839468558) (lf 67626072694859) (lf 67626072694859)) (lf 9298289549712696230074)) (node (node (lf 6936696433977169445004) (lf 8855401018067335692328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325151) (lf 891797393312587802) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 1126008766681628694) (lf 729169) (lf 729169)) (lf 3359007)) (node (node (lf 97318121824421) (lf 9371927869829187059758) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448843) (lf 1126008769299300422) (lf 5436448843) (lf 5436448843)) (node (lf 8322121772) (lf 7748542328248197529636) (lf 8322121772) (lf 8322121772)) (lf 954870333587488792)))) (node (node (node (node (lf 11074183301) (lf 1144031966183538774) (lf 11074183301) (lf 11074183301)) (node (lf 401453) (lf 8043618185729653817398) (lf 401453) (lf 401453)) (node (lf 122609439695047) (lf 1099009158747635745) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788374734) (lf 9076689888258703278118) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113811198713999) (lf 8855211860285916020764) (lf 113811198713999) (lf 113811198713999)) (node (lf 133053390684306) (lf 9371927887421373104206) (lf 133053390684306) (lf 133053390684306)) (node (lf 1761367) (lf 738668406630432782) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 10330573028833030774804) (lf 8855274911780210950174) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11585104751533025091610) (lf 1157555955648282638) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224362949183415074970) (lf 9076689878363098628116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457138711704186634747966)) (node (node (lf 999903581619609754) (lf 9371765739143089799212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105505) (lf 1098968476816801825) (lf 2105505) (lf 2105505)) (node (lf 1990885) (lf 7748371185964799000602) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 13490266265) (lf 8855211853688846254096) (lf 13490266265) (lf 13490266265)) (node (lf 1433647) (lf 8855355991966666555450) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 7453151215494289850380) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 137452242026566) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940559) (lf 8043618171436002656284) (lf 14026940559) (lf 14026940559)) (node (lf 16443154581) (lf 9298239996915272777818) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568621101266) (lf 7305649321597894688782) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113643749955258445145505848)) (node (node (lf 120407060603019) (lf 9150566932148176764958) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107381) (lf 141297579147286) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 909817289648668694) (lf 16980353237) (lf 16980353237)) (lf 1056893)) (node (node (lf 3489988645) (lf 9371873825534146887724) (lf 3489988645) (lf 3489988645)) (node (lf 1477229061658452038) (lf 1071947981584711718) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 65978214719528) (lf 137449289236506) (lf 65978214719528) (lf 65978214719528)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 8043492068447412797464) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731410598) (lf 9372026955618059157562) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 7748380185467472363532) (lf 1728595) (lf 1728595)) (node (lf 68177774944308) (lf 135256305746036) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 46182978224149) (lf 8855419025868775440412) (lf 46182978224149) (lf 46182978224149)) (node (lf 135802102669479) (lf 137449759055994) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 130851414065166) (lf 14564368585) (lf 14564368585)) (lf 140204713140459)) (node (node (lf 51129237069845) (lf 9150422822457658785832) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 134151224066070) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 13556596758) (lf 14967070879) (lf 14967070879)) (lf 3440913)) (node (node (lf 3154452519) (lf 9371783754641110941742) (lf 3154452519) (lf 3154452519)) (node (lf 113813212455051) (lf 15973228654) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621220008) (lf 111061680865316) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3416479))) (node (node (node (lf 112711552835717) (lf 6862900449926877265948) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702673) (lf 9372062992111659581512) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 9076689873965052117004) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9224416983027188301898) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7822230220957885309074) (lf 6862972508620426952734) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 1157560353560641548) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 9932292116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727732084797)) (node (node (lf 1302559) (lf 9371927866530652176424) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 1157540563290570778) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 1098989367538040854) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 11879653543) (lf 9298276001523035996206) (lf 11879653543) (lf 11879653543)) (node (lf 120960239378634) (lf 1044946175029739594) (lf 120960239378634) (lf 120960239378634)) (node (lf 62129856700463) (lf 8781596025174830497828) (lf 62129856700463) (lf 62129856700463)) (lf 981891931620196380))))) (node (node (node (node (node (lf 1204357) (lf 954870334929666092) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 8855274923874838855732) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1157562556744679498) (lf 1695823) (lf 1695823)) (node (lf 69276682272814) (lf 108862791794726) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7527046286980976582794) (lf 7895918118056491204636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879653521) (lf 8855401037858544992332) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 9002920912068589207564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511255) (lf 9003083080138081812562) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 6862999530218191224862) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 1157509776159227918) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 9076491719979493965844) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658288700)) (node (node (lf 52228882915343) (lf 9372080988917983051816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1157562553523453978) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 1098993765584617494) (lf 1810649) (lf 1810649)) (lf 3391797))) (node (node (node (lf 581655) (lf 6346364587667236257808) (lf 581655) (lf 581655)) (node (lf 4094009381) (lf 9371900852629469298742) (lf 4094009381) (lf 4094009381)) (node (lf 131406606491847) (lf 1157560360539963508) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 8781596026274342125606) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414786698) (lf 8855220867485170778140) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987297813) (lf 9298239993616737894484) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 945833992576483342) (lf 47834326425623) (lf 47834326425623)) (lf 1144050661371822262)) (node (node (lf 50029859676187) (lf 8043699237328807100446) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 1125988427059118094) (lf 16845856923) (lf 16845856923)) (node (lf 6241869853) (lf 9076843000750429503508) (lf 6241869853) (lf 6241869853)) (lf 140204578889951)) (node (node (lf 270365) (lf 9297996777246626889772) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 11140382753) (lf 1630279) (lf 1630279)) (node (lf 133056612303042) (lf 8560036932408750424090) (lf 133056612303042) (lf 133056612303042)) (lf 3490127))) (node (node (node (lf 109962438312080) (lf 9150666003643397701648) (lf 109962438312080) (lf 109962438312080)) (node (lf 7449468943) (lf 9298086856935755857978) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 891789696731103244) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 135253487173706) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 8043681221830785957916) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 9298276037806919712880) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 9224110705267177717774) (lf 8120901719) (lf 8120901719)) (lf 9445854497302812360920)) (node (node (lf 120409073868947) (lf 9372026940224896368670) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058205) (lf 2105366) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 1107975676205760534) (lf 6376087631) (lf 6376087631)) (lf 2105593)) (node (node (lf 125905424130181) (lf 9371927868729675431980) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564270279) (lf 1157562554328760358) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 9224263834251578359834) (lf 136904835899593) (lf 136904835899593)) (lf 3506545))) (node (node (node (lf 86321394720907) (lf 9371864807339775852568) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719401) (lf 9298077857433082495048) (lf 3288719401) (lf 3288719401)) (node (lf 6040502355) (lf 111060070252556) (lf 6040502355) (lf 6040502355)) (node (lf 139104933028053) (lf 9002920943954426413126) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516339626131) (lf 9372026939125384740892) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287311014) (lf 1157515273583230988) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 8560181040999756775438) (lf 1794139) (lf 1794139)) (lf 140204578791611)) (node (node (lf 85837127663781805736230924) (lf 9298059825442386935848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 1157515274522755098) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 16509747222) (lf 14966972575) (lf 14966972575)) (lf 3424537)) (node (node (lf 12215238823) (lf 8855364992568851546158) (lf 12215238823) (lf 12215238823)) (node (lf 129207314768011) (lf 17249026170) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389533773) (lf 135250937036836) (lf 8389533773) (lf 8389533773)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 1144021519950659638) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 8855364995867386429492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556239) (lf 1157560358258262098) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 130853024677926) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 25840603766799) (lf 9297870667660967264284) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405011) (lf 9298239989218691383372) (lf 12282405011) (lf 12282405011)) (node (lf 134704470319253) (lf 9076743917160580661260) (lf 134704470319253) (lf 134704470319253)) (lf 69277286588502)) (node (node (lf 47832447000599) (lf 9371765731446508404766) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 10805690382) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 108861583835156) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606779068)) (node (node (lf 52231030431767) (lf 9297942734051098345516) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 11006910500) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1099009158747635734) (lf 1777873) (lf 1777873)) (lf 3506491))) (node (node (node (lf 13490069637) (lf 8043483056850111528976) (lf 13490069637) (lf 13490069637)) (node (lf 103915460010125) (lf 9298239977124063477814) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 78074720927756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 9003083055948826001446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10035244966473436872716) (lf 6863008536317934354460) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416622741) (lf 8855419057754612645974) (lf 12416622741) (lf 12416622741)) (node (lf 119311441748167) (lf 1107963581577740302) (lf 119311441748167) (lf 119311441748167)) (lf 2039929)) (node (node (lf 49481915809819) (lf 8043708244528061857822) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094124061) (lf 17248190484) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 10334978070) (lf 6241755165) (lf 6241755165)) (lf 9445881521099734106334)) (node (node (lf 1319069) (lf 8043699245025388494892) (lf 1319069) (lf 1319069)) (node (lf 963883583378350274) (lf 891803996489564198) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 134155989721252) (lf 108861986488346) (lf 134155989721252) (lf 134155989721252)) (lf 3539287))) (node (node (node (lf 10403045515) (lf 9372080975723843518480) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 8855401027962940342330) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 8559982881516640485388) (lf 16174948559) (lf 16174948559)) (node (lf 1990867) (lf 134154512400466) (lf 1990867) (lf 1990867))) (node (node (lf 14161240211) (lf 9298077833243826683932) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508503) (lf 88520216551438) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120901705) (lf 8781397854696597929998) (lf 8120901705) (lf 8120901705)) (lf 2056315)) (node (node (lf 8043618172539944263826) (lf 7379517376979811090472) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228341815) (lf 141300532297750) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 909818389160312854) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 810742502202318980) (lf 9298276000423524368428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 17248600134) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 9003056027753991962650) (lf 136905372803241) (lf 136905372803241)) (lf 3424633))) (node (node (node (lf 112710479093899) (lf 9298275989428408090648) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288702993) (lf 8855401035659521736776) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 134149814779916) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 9224317901636362715206) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525703317) (lf 6420241643651337650206) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639543) (lf 1157536164304470028) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905947) (lf 9076707889463073259534) (lf 52232909905947) (lf 52232909905947)) (lf 9372081034555501134010)) (node (node (lf 121508719730843) (lf 9371864816135868874792) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325175) (lf 10805788698) (lf 17114325175) (lf 17114325175)) (node (lf 778273) (lf 1044943972181000214) (lf 778273) (lf 778273)) (lf 3375389)) (node (node (lf 10920724719606218145828) (lf 9298113871936450363438) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058123378647646346) (lf 1157555959406379078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8322416716) (lf 8781541981979301953572) (lf 8322416716) (lf 8322416716)) (lf 3506559)))) (node (node (node (node (lf 1351813) (lf 963883583041880142) (lf 1351813) (lf 1351813)) (node (lf 475180) (lf 9298239976024551850036) (lf 475180) (lf 475180)) (node (lf 131405666967751) (lf 1157560359734657128) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 7453376409769309945894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96216999387275) (lf 6862963500321660567580) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266796671122) (lf 9372081008709192351820) (lf 102266796671122) (lf 102266796671122)) (node (lf 1098997070630109332) (lf 81373390077966) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 136905775538391)) (node (node (lf 48929945346069) (lf 7822257243650597011486) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341787) (lf 1157540562485264398) (lf 4228341787) (lf 4228341787)) (node (lf 8191345281055680184474) (lf 135249863294996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 69826975227999)) (node (node (lf 105014032031887) (lf 8855247897879028072492) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105529) (lf 1157540563961659428) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 90170288537626) (lf 1712289) (lf 1712289)) (lf 3473729))) (node (node (node (lf 11342651537) (lf 8043492064049366286352) (lf 11342651537) (lf 11342651537)) (node (lf 103365905588364) (lf 8043681238323460374586) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125265038) (lf 9002650696090946486284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731607728) (lf 130855172161606) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10035389090458612408332) (lf 7600896313666168111132) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16443220149) (lf 9298276023513268551766) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068487) (lf 7305604285601620901902) (lf 135804653068487) (lf 135804653068487)) (lf 66528440295513)) (node (node (lf 102814874558611) (lf 8043735266125826129950) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 1071945231933227028) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 747687700647411734) (lf 16980353243) (lf 16980353243)) (lf 9445881518900173848766)) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 945847186716147745) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 130852219371546) (lf 62129453998121) (lf 62129453998121)) (lf 3408225))) (node (node (node (lf 1155085) (lf 7526974227183351070744) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9371927876426256826426) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 7305649320498383061004) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 137454523727976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544570728470) (lf 141303619682337) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384969) (lf 111060204470286) (lf 14564384969) (lf 14564384969)) (lf 69827243499579)) (node (node (lf 1286173) (lf 7379535391378320605224) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 141302814277654) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 1107976775717404694) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 1026919682631049348) (lf 8043618181331607306286) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6040436811) (lf 17248698450) (lf 6040436811) (lf 6040436811)) (node (lf 1117024664621449384) (lf 8560036937906308562980) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 6420178592157042720796) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9298239987019668127816) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 7748524300655548481548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 8781596046065551425610) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136348821) (lf 8043555122140730982430) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 1157552656979132428) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 9003083042754686468110) (lf 50033349713947) (lf 50033349713947)) (lf 9372076526007534436538)) (node (node (lf 8117414157133615939732) (lf 9150548923247225389096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516153) (lf 891797397272313882) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 945866977925742614) (lf 1056857) (lf 1056857)) (lf 3408159)) (node (node (lf 101716168335525) (lf 9150666020136072118318) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241755211) (lf 1157562556476244038) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 8781559996377811468324) (lf 1957999) (lf 1957999)) (lf 963877532842246168)))) (node (node (node (node (lf 188431) (lf 1135039060579942512) (lf 188431) (lf 188431)) (node (lf 3020201997) (lf 8855337975369133785142) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717255) (lf 1157559260625666158) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788374702) (lf 7748542329347709157414) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 113810124955787) (lf 9297933718055750565916) (lf 113810124955787) (lf 113810124955787)) (node (lf 133053390700690) (lf 9150666037728258162766) (lf 133053390700690) (lf 133053390700690)) (node (lf 65426915254355) (lf 747675606019391502) (lf 65426915254355) (lf 65426915254355)) (lf 140204310421719)) (node (node (lf 14564139161) (lf 9150422816960100646942) (lf 14564139161) (lf 14564139161)) (node (lf 12685107355) (lf 1098966829294845966) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956382669815962) (lf 8781559987581718446100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843104910) (lf 7527109346167288709164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 1157559255659610148) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876163) (lf 9224110711864247484442) (lf 1876163) (lf 1876163)) (lf 3424585))) (node (node (node (lf 92369178460292) (lf 9371765723749927010320) (lf 92369178460292) (lf 92369178460292)) (node (lf 7449485359) (lf 9298077849736501100602) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 7748299120674179547148) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 115462277578826) (lf 16846332147) (lf 16846332147))) (node (node (lf 11879456909) (lf 8855274910680699322396) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 9372026973210245202010) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 7453223274187839537166) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 113643749955257345633878072)) (node (node (lf 120409073885339) (lf 9298140884738121613342) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 141298250317846) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 945846087204503574) (lf 14832803997) (lf 14832803997)) (lf 1056889)) (node (node (lf 3490021413) (lf 8043744281021662281772) (lf 3490021413) (lf 3490021413)) (node (lf 12101532535098593321030) (lf 1157555957258895398) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61579698176040) (lf 7453376403172240179226) (lf 61579698176040) (lf 61579698176040)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 9298276008120105762874) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 50033618231379) (lf 8560036924712169029644) (lf 50033618231379) (lf 50033618231379)) (node (lf 65978550091828) (lf 137455329034356) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 46182978256917) (lf 9150566931048665137180) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819292327) (lf 1157503178955145228) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 134149948997646) (lf 16711885013) (lf 16711885013)) (lf 140204713140411)) (node (node (lf 33537051025421) (lf 9297996775047603634216) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 141303619682326) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 14093533206) (lf 14967038159) (lf 14967038159)) (lf 3457297)) (node (node (lf 29689901285415) (lf 8855355985369596788782) (lf 29689901285415) (lf 29689901285415)) (node (lf 129207314784459) (lf 17248927854) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 115459727441956) (lf 16846282987) (lf 16846282987)) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 7379409283991684235292) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 9372081006510169096264) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 9224263826554996965388) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150688575524852891828) (lf 9003083075740035301450) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7822230218758660702340) (lf 7600842271570151194654) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639145) (lf 1157562552583929868) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 909808493555531796) (lf 121510733439179) (lf 121510733439179)) (lf 8389615709)) (node (node (lf 17044242358287) (lf 9298239969427482083368) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 1157552657918656538) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1107996566926999574) (lf 1827033) (lf 1827033)) (lf 3457321)) (node (node (lf 128104984289447) (lf 9372062977818008420398) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260748) (lf 1157552661139882058) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438094895) (lf 9076743930354720194596) (lf 69826438094895) (lf 69826438094895)) (lf 878304192522305566))))) (node (node (node (node (node (lf 1597573) (lf 954870335063883822) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 7822338320538517733428) (lf 12416524453) (lf 12416524453)) (node (lf 61028197556295) (lf 1157552661676752978) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735787) (lf 111061815083046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7527046286980775231620) (lf 8043492070646436053020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686377) (lf 8855419052257054507084) (lf 16174686377) (lf 16174686377)) (node (lf 119311307530389) (lf 9076707888363561631756) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511223) (lf 9076870056433054236754) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 8043591150937750011934) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 1157515273717448718) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 90169885884436) (lf 138003676356819) (lf 138003676356819)) (lf 139105067245789)) (node (node (lf 52231030431771) (lf 7527055302971760164908) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 1157516374705487908) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 1108000964973576214) (lf 1810641) (lf 1810641)) (lf 3359031))) (node (node (node (lf 581671) (lf 7526956208386795044880) (lf 581671) (lf 581671)) (node (lf 3020201997) (lf 9371909859828724056118) (lf 3020201997) (lf 3020201997)) (node (lf 122609439662223) (lf 1157562559563251828) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211049) (lf 9076743931454231822374) (lf 7584211049) (lf 7584211049))) (node (node (lf 927837191354318991) (lf 9371729701549977747484) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 9372026969911710318676) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003799) (lf 1044913185855029262) (lf 65426781003799) (lf 65426781003799)) (lf 1117028513516011702)) (node (node (lf 50031738724379) (lf 8855355976573503766558) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 1157562552718147598) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369941) (lf 9076870022348193775636) (lf 8389369941) (lf 8389369941)) (lf 140204578889919)) (node (node (lf 270361) (lf 9371783753541599313964) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 11141390374) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 8781397861293667696666) (lf 16443580645) (lf 16443580645)) (lf 3539279))) (node (node (node (lf 9597722763) (lf 9298239956233342550032) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 9371873833230728282170) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 945832893064855564) (lf 7583965201) (lf 7583965201)) (node (lf 2023667) (lf 137452510462026) (lf 2023667) (lf 2023667))) (node (node (lf 1220755) (lf 7822338307344378200092) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424645268) (lf 9372063014101892137072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 91268994875406) (lf 5973401625) (lf 5973401625)) (lf 9445854497302812229816)) (node (node (lf 120409073868939) (lf 9298275992726942973982) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 108856349040662) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1125990074983677974) (lf 8523604059) (lf 8523604059)) (lf 2105585)) (node (node (lf 99517413499013) (lf 9150666019036560490540) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012103) (lf 13288128545) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 8781596019677272358938) (lf 136904835899561) (lf 136904835899561)) (lf 3539313))) (node (node (node (lf 95117487743115) (lf 9371927857734559154200) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719377) (lf 9371864833728054919240) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 115458116829196) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 9076707920249398837318) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108525670547) (lf 9372080982320913285148) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1157516373094875148) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 8560199055398266290190) (lf 51133398278219) (lf 51133398278219)) (lf 140204578660539)) (node (node (lf 86322065875085) (lf 9371846801737359360040) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 747682203089248282) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 16778215446) (lf 17114587295) (lf 17114587295)) (lf 3473689)) (node (node (lf 1384489) (lf 9150512897748741242926) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456770) (lf 1157536168196784198) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389533741) (lf 137449960325156) (lf 8389533741) (lf 8389533741)) (lf 3408255)))) (node (node (node (node (lf 106662426919044) (lf 954870335869190202) (lf 106662426919044) (lf 106662426919044)) (node (lf 3959808045) (lf 8855392017465150701620) (lf 3959808045) (lf 3959808045)) (node (lf 61028197523471) (lf 1157562557281550418) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 134151559610406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789811215) (lf 9371657643955939688476) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953269) (lf 9372026965513663807564) (lf 16308953269) (lf 16308953269)) (node (lf 1098999269854716114) (lf 9224317869750525509644) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69277286588470)) (node (node (lf 47832447049751) (lf 7379535385880762466334) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 17248141326) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 111060607123476) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609204125884)) (node (node (lf 86441664369572614550798358) (lf 9371729710346070769708) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 17248321572) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 1108016358136594454) (lf 2105561) (lf 2105561)) (lf 3375425))) (node (node (node (lf 11342651525) (lf 6346391609265000529936) (lf 11342651525) (lf 11342651525)) (node (lf 846773498580074636) (lf 9372026953419035902006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 7453124193896525578252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 111063962566726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389081661512728588) (lf 8043600157037493141532) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443187381) (lf 9150666042126304673878) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415303) (lf 1125977980355657742) (lf 135804250415303) (lf 135804250415303)) (lf 66528440393833)) (node (node (lf 87421711769747) (lf 8855364983772758523934) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107771) (lf 909815645347594260) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 891797393312530454) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106302)) (node (node (lf 1319065) (lf 8855355984270085161004) (lf 1319065) (lf 1319065)) (node (lf 113263121064130) (lf 1157533967026012198) (lf 113263121064130) (lf 113263121064130)) (node (lf 1908841) (lf 111061009776666) (lf 1908841) (lf 1908841)) (lf 3473755))) (node (node (node (lf 13624270987) (lf 5829873772398985314328) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 8855419042361449857082) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 9076491715581447454732) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 135254024044626) (lf 2007157) (lf 2007157))) (node (node (lf 1728659) (lf 9371864809538799108124) (lf 1728659) (lf 1728659)) (node (lf 65425170161703) (lf 88520619204628) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 9076545759876487626766) (lf 5973286937) (lf 5973286937)) (lf 69827377979483)) (node (node (lf 8043618172539944263818) (lf 8855256902879259574312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341807) (lf 141300800765974) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 945847186716147734) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 1026919682631073957) (lf 9372080991117006307372) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 50033081294923) (lf 17248632906) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789159081) (lf 9076897047244492931098) (lf 132506789159081) (lf 132506789159081)) (lf 3449251))) (node (node (node (lf 112711552835723) (lf 9372080980121890029592) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 9150548940839411433544) (lf 7583703085) (lf 7583703085)) (node (lf 120410953375891) (lf 135249326424076) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 9076843028238220197958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 6862963501421172195358) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 945844441829752844) (lf 3825639465) (lf 3825639465)) (node (lf 52232909840411) (lf 8560235084195285319694) (lf 52232909840411) (lf 52232909840411)) (lf 9372081034555501002938)) (node (node (lf 103914386137229) (lf 8855364989270316662824) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 10335821850) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1071965570347876374) (lf 761945) (lf 761945)) (lf 3391773)) (node (node (lf 10920940896786848227366) (lf 8855419035764380090414) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478159274122) (lf 1157559257941311558) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8322416684) (lf 9076689887159191650340) (lf 8322416684) (lf 8322416684)) (lf 3539327)))) (node (node (node (node (lf 10000375941) (lf 1117009268907638868) (lf 10000375941) (lf 10000375941)) (node (lf 475182) (lf 9372026952319524274228) (lf 475182) (lf 475182)) (node (lf 114912858267791) (lf 1126027460996972648) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 7748524314949199642662) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113809185431691) (lf 7527046286976412385308) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390700724) (lf 8855419053356566134862) (lf 133053390700724) (lf 133053390700724)) (node (lf 1098999269653364884) (lf 8781316789903305113614) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204444672215)) (node (node (lf 84628054252200188107210772) (lf 7896044219945569435678) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 1157552657113350158) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029675162) (lf 137448886583316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 69826975227967)) (node (node (lf 122606218076303) (lf 7527091331768779194412) (lf 122606218076303) (lf 122606218076303)) (node (lf 1450145) (lf 1157552658589745188) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 7305649328194964455450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497))) (node (node (node (lf 13490135185) (lf 6862963493724590800912) (lf 13490135185) (lf 13490135185)) (node (lf 103365704188044) (lf 8855337977568157040698) (lf 103365704188044) (lf 103365704188044)) (node (lf 8781650092016033906830) (lf 9076437672385918910476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464106941382832) (lf 134153707094086) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9731956877) (lf 7822257242551085383708) (lf 9731956877) (lf 9731956877)) (node (lf 12148056213) (lf 9372081014206750490710) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061571270) (lf 6125057700878335901710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440295481)) (node (node (lf 120407060603027) (lf 8043744273325080887326) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107757) (lf 1157559254585868308) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 11006148630) (lf 14832853149) (lf 14832853149)) (lf 2105473)) (node (node (lf 28590255439909) (lf 8855364991469339918380) (lf 28590255439909) (lf 28590255439909)) (node (lf 57729796874311) (lf 1157540564095877158) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 134150754304026) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 8043483061248158040088) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458745999) (lf 9150666026733141884986) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 91268860657676) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 134156391448686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 8043744272225569259548) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 141303753916449) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 115458251046926) (lf 16711885015) (lf 16711885015)) (lf 68177976049722)) (node (node (lf 15944730714125) (lf 8043618178033072422952) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 130852689133590) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 1125991174495322134) (lf 14967070927) (lf 14967070927)) (lf 3375377)) (node (node (lf 1368103) (lf 8855274920576303972398) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 15570575464) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992018976014504) (lf 8781397866791225835556) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375485))) (node (node (node (lf 95118293049477) (lf 6641539521041959993372) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 9372026963314640552008) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 8560181039900245147660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 9076743951245441122378) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136283269) (lf 9297933719155262193694) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639529) (lf 1157555955514064908) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 9224443971639603740686) (lf 67626072694811) (lf 67626072694811)) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 8855419032465845207080) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 1157533966220705818) (lf 516145) (lf 516145)) (node (lf 729121) (lf 1044946171204288534) (lf 729121) (lf 729121)) (lf 3490079)) (node (node (lf 11342766245) (lf 9298239972726016966702) (lf 11342766245) (lf 11342766245)) (node (lf 5167996941) (lf 945866983227408458) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574799) (lf 9076707901557701165092) (lf 69826572574799) (lf 69826572574799)) (lf 878288799225069596)))) (node (node (node (node (lf 319503) (lf 1144046259834699888) (lf 319503) (lf 319503)) (node (lf 368677) (lf 9150485880549023481910) (lf 368677) (lf 368677)) (node (lf 113813078204559) (lf 1157560360137310318) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913600174) (lf 8781559997477323096102) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 113811198697611) (lf 6715398554930970476572) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 9529638926) (lf 48934106587159) (lf 48934106587159)) (lf 135805995245751)) (node (node (lf 972878685320454292) (lf 9297996769550045495326) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16845873339) (lf 1157559254183215118) (lf 16845873339) (lf 16845873339)) (node (lf 6241869909) (lf 8781596016378737475604) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186097745982)) (node (node (lf 999903581619609742) (lf 7896044227642150830124) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630403) (lf 1157560355171254308) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 91269800181786) (lf 1990891) (lf 1990891)) (lf 3457353))) (node (node (node (lf 109961364504708) (lf 8043618164838932889616) (lf 109961364504708) (lf 109961364504708)) (node (lf 3154436111) (lf 9371864826031473524794) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 8781316788803793485836) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940557) (lf 9150422815860589019164) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 9298276025712291807322) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 8560027918612425900046) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 136905775554793)) (node (node (lf 102815008776339) (lf 9371927861033094037534) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 91270269943830) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 1044925280483049494) (lf 16980353229) (lf 16980353229)) (lf 1056881)) (node (node (lf 99517413531813) (lf 9298122878036193493036) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 1157559255793827878) (lf 128107132035271) (lf 128107132035271)) (node (lf 65977744687144) (lf 7748524308352129875994) (lf 65977744687144) (lf 65977744687144)) (lf 3539297))) (node (node (node (lf 24191134990349) (lf 8855211858086892765208) (lf 24191134990349) (lf 24191134990349)) (node (lf 1071961176731410574) (lf 9372062984415078187066) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 49483795300435) (lf 8781397853597086302220) (lf 49483795300435) (lf 49483795300435)) (node (lf 139104664576213) (lf 137455463252086) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321931657363) (lf 9298140883638609985564) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577454263) (lf 141296639590412) (lf 16577454263) (lf 16577454263)) (node (lf 14564368537) (lf 135249460641806) (lf 14564368537) (lf 14564368537)) (lf 139105067163835)) (node (node (lf 51129237069837) (lf 9371783751342576058408) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 141303753916438) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 15570108438) (lf 17114587351) (lf 17114587351)) (lf 3490065)) (node (node (lf 100617059377319) (lf 9298077843139431333934) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243915) (lf 16375881844) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 127554355527716) (lf 16040943819) (lf 16040943819)) (lf 3506557))) (node (node (node (lf 6346382602072256233604) (lf 7526983236581629083676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686313) (lf 8855365009061525962828) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 7748542315054057996300) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 9076870052035007725642) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957683957892) (lf 8043564129339985739806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 1157506477624295438) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 84672327663636) (lf 138003542139091) (lf 138003542139091)) (lf 8389615677)) (node (node (lf 34636696870935) (lf 9372026945722454507560) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 1157555956453589018) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1126010965704917014) (lf 1827025) (lf 1827025)) (lf 3506473)) (node (node (lf 12416524455) (lf 9372080992216517935150) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989769868) (lf 1157555959674814538) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69276749652046) (lf 9224317882944665042980) (lf 69276749652046) (lf 69276749652046)) (lf 963877533244899358))))) (node (node (node (node (node (lf 1204363) (lf 963877534318641198) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 8855355988668131672116) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1071972167417741345) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090831) (lf 115459861659686) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980976582788) (lf 8855148809891132719132) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 9298140910026889052236) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 9224281840953506480140) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 9224480053213180903534) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691192343) (lf 6863008537417445982238) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 747686058359308302) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 91269397528596) (lf 138003676356811) (lf 138003676356811)) (lf 139105067245757)) (node (node (lf 34636696838159) (lf 7600842279266732589100) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 11006148641) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 1126015363751493654) (lf 2105565) (lf 2105565)) (lf 3359035))) (node (node (node (lf 1179981587828359182) (lf 5829873768000938803216) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 4094009357) (lf 8855419040162426601526) (lf 4094009357) (lf 4094009357)) (node (lf 131405532684431) (lf 1126035157578367094) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161873) (lf 9224317884044176670758) (lf 7584161873) (lf 7584161873))) (node (node (lf 927837191354310794) (lf 6862999529118679597084) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593222676) (lf 9298276022413756923988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1071934784021905422) (lf 65426780905495) (lf 65426780905495)) (lf 1144050661371592886)) (node (node (lf 50031738740763) (lf 9298077834343338311710) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 141297176461332) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 738675003700232214) (lf 6241820701) (lf 6241820701)) (lf 140204578824415)) (node (node (lf 270353) (lf 7600977387255553949740) (lf 270353) (lf 270353)) (node (lf 47284235075655) (lf 11141128230) (lf 47284235075655) (lf 47284235075655)) (node (lf 15638241445) (lf 9002758790178584969242) (lf 15638241445) (lf 15638241445)) (lf 3391829))) (node (node (node (lf 10403029131) (lf 9372026932528314974224) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 8043735281518988918842) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1107962482066112524) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 127557442535506) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 8043699236229295472668) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9372081028500401651824) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 7305658328797149446158) (lf 8120901717) (lf 8120901717)) (lf 9445854497302006923448)) (node (node (lf 6862900449933387776138) (lf 9372080983420424912926) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 108862456250390) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 11140382742) (lf 6376087583) (lf 6376087583)) (lf 3416479)) (node (node (lf 125906229502117) (lf 9298239971626505338924) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143177) (lf 13288874054) (lf 15638143177) (lf 15638143177)) (node (lf 128108474212521) (lf 9076743924857162055706) (lf 128108474212521) (lf 128108474212521)) (lf 3375481))) (node (node (node (lf 112709673787531) (lf 9150666008041444212760) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703087) (lf 8855365006862502707272) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 127552744914956) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 9224281872839343685702) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283283) (lf 6862945487022662680606) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 10805673996) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978075) (lf 8781559984283183562766) (lf 67626206978075) (lf 67626206978075)) (lf 138004481663163)) (node (node (lf 103914386186381) (lf 8855355982071061905448) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 1157516374034399258) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 909835981346619414) (lf 778329) (lf 778329)) (lf 3490073)) (node (node (lf 57727112241189) (lf 9298086850338686091310) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 1157540566243360838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583932461) (lf 7453376408669798318116) (lf 7583932461) (lf 7583932461)) (lf 3441023)))) (node (node (node (node (lf 1155205) (lf 981891933633462330) (lf 1155205) (lf 1155205)) (node (lf 3892690988) (lf 8855419039062914973748) (lf 3892690988) (lf 3892690988)) (node (lf 100949364644900102929432590) (lf 1157555961688080488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 135251071254566) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863553039) (lf 6862945485923151052828) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550840467) (lf 9298276018015710412876) (lf 12550840467) (lf 12550840467)) (node (lf 990910679573217428) (lf 9076870017950147264524) (lf 990910679573217428) (lf 990910679573217428)) (lf 65978684325942)) (node (node (lf 387339256781275159) (lf 7527109338470707314718) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 4094124059) (lf 1157533965415399438) (lf 4094124059) (lf 4094124059)) (node (lf 138003407790235) (lf 115458653700116) (lf 138003407790235) (lf 138003407790235)) (lf 2089087)) (node (node (lf 86441664369572614550798350) (lf 7527082324569524437036) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 1157533966891794468) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 1126030756914511894) (lf 1777825) (lf 1777825)) (lf 3408193))) (node (node (node (lf 13490135173) (lf 6862900443329807499280) (lf 13490135173) (lf 13490135173)) (node (lf 103365905588388) (lf 9372062982216054931510) (lf 103365905588388) (lf 103365905588388)) (node (lf 8781587041621250719886) (lf 8559928838321111941132) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731804368) (lf 115462009143366) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907429036952849072140) (lf 9371765730346996776988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9298239994716249522262) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631495) (lf 6125012664882062114830) (lf 122609976631495) (lf 122609976631495)) (lf 66528440393817)) (node (node (lf 102815008792731) (lf 9298086841542593069086) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 1157540562887917588) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 945840589646282774) (lf 14832853205) (lf 14832853205)) (lf 9445881521099733975230)) (node (node (lf 1319057) (lf 9150503889449974857772) (lf 1319057) (lf 1319057)) (node (lf 117661167575234) (lf 909818394999078950) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642313) (lf 115459056353306) (lf 66528037642313) (lf 66528037642313)) (lf 3490139))) (node (node (node (lf 13624369291) (lf 6346382606463792283672) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 9150566947541339553850) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 6125057699778824273932) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 137453047332946) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 8043708243428550230044) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 2105377) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 9224119712466432475150) (lf 8120901657) (lf 8120901657)) (lf 69827377979451)) (node (node (lf 8043618171440365453450) (lf 9150404808059149271080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341791) (lf 141301337702422) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 1044926379994693654) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 7600869301964008489006) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5235114059) (lf 14093533217) (lf 5235114059) (lf 5235114059)) (node (lf 136904835670185) (lf 91270471270436) (lf 136904835670185) (lf 136904835670185)) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 6198817663272125448220) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 8855419050058031251528) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 137448349712396) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461493) (lf 9076870049835984470086) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 7527046288075924013086) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 1157540562351046668) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 9076842997451894620174) (lf 67626341195803) (lf 67626341195803)) (lf 9372081034554964132026)) (node (node (lf 121506572181645) (lf 9150512894450206359592) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 17248239642) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 1107994367903711254) (lf 761937) (lf 761937)) (lf 3490077)) (node (node (lf 10920940896786848227364) (lf 9298140893534214635566) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 1157560357452955718) (lf 1679437) (lf 1679437)) (node (lf 7516815404) (lf 9224263839749136498724) (lf 7516815404) (lf 7516815404)) (lf 963877532305375248)))) (node (node (node (node (lf 11074117765) (lf 981902379597906006) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9372080995515052818484) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1157562558757945448) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 8781541983078813581350) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 8043555121041219354652) (lf 113810124972175) (lf 113810124972175)) (node (lf 133053122248850) (lf 9298140911126400680014) (lf 133053122248850) (lf 133053122248850)) (node (lf 1098999269854716052) (lf 693632409685639182) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140204444672183)) (node (node (lf 10330573028833030774806) (lf 8043618172535514284062) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8254873627) (lf 1071945231530573838) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956933029609626) (lf 7453376399873705295892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138711704186634747998)) (node (node (lf 122608365592719) (lf 8855256905078282829868) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105521) (lf 1157555957124677668) (lf 2105521) (lf 2105521)) (node (lf 1925349) (lf 7453223280784909303834) (lf 1925349) (lf 1925349)) (lf 3522881))) (node (node (node (lf 13490266257) (lf 7527046280379342618640) (lf 13490266257) (lf 13490266257)) (node (lf 846773498580074636) (lf 8043699252721969889338) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 81373255860236) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011328954544) (lf 135253218738246) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 11879456911) (lf 7896044218846057807900) (lf 11879456911) (lf 11879456911)) (node (lf 16443154597) (lf 9150666044325327929434) (lf 16443154597) (lf 16443154597)) (node (lf 999917878962176198) (lf 90169483231246) (lf 999917878962176198) (lf 999917878962176198)) (lf 113643749955258445950812216)) (node (node (lf 102814874558603) (lf 8855419026968287068190) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107741) (lf 1157560354097512468) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 891802890870751254) (lf 14832804045) (lf 14832804045)) (lf 1056895)) (node (node (lf 2953117733) (lf 9298086849239174463532) (lf 2953117733) (lf 2953117733)) (node (lf 12101532535098593321030) (lf 1157552658723962918) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 65978214719560) (lf 135250265948186) (lf 65978214719560) (lf 65978214719560)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 6862900447727854010392) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969049742) (lf 9298239979323086733370) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 7305658327697637818380) (lf 16174948497) (lf 16174948497)) (node (lf 68177774944340) (lf 137454926381166) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 46732801187861) (lf 8855401011470265925660) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405111) (lf 141304022384673) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 127552879132686) (lf 14564384921) (lf 14564384921)) (lf 69277487677498)) (node (node (lf 33537051025429) (lf 8855274917277769089064) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 141303216979990) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 13288128534) (lf 17114587355) (lf 17114587355)) (lf 3408145)) (node (node (lf 30239724216359) (lf 9297996778346138517550) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 17248878696) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020815994978472) (lf 108862657576996) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391869))) (node (node (node (lf 112710479093893) (lf 6715326497336932417564) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702697) (lf 9298276015816687157320) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 8781541968785162420236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 8781695125257353756746) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6641530511650192507012) (lf 9371720695450234617886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 1157559254048997388) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 9224470993237368012814) (lf 67626072629275) (lf 67626072629275)) (lf 8389615733)) (node (node (lf 8117414157133615890572) (lf 9298140890235679752232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1056831) (lf 1157536165243994138) (lf 1056831) (lf 1056831)) (node (lf 106390194915959185433296928) (lf 1071967769371164694) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169)) (node (node (lf 128104447402149) (lf 9372026949020989390894) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793849485) (lf 1157540566511796298) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 9224281854147646013476) (lf 69826572574767) (lf 69826572574767)) (lf 878304192388087836)))) (node (node (node (node (lf 581647) (lf 1144052856904466556) (lf 581647) (lf 581647)) (node (lf 499757) (lf 9371846809433940754486) (lf 499757) (lf 499757)) (node (lf 122609439694991) (lf 1126030759531855982) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788145326) (lf 9224281855247157641254) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 783713206245908618) (lf 6862972507520915324956) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 9372062995410194464846) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907539) (lf 891790796242731022) (lf 65427317907539) (lf 65427317907539)) (lf 140204310192311)) (node (node (lf 1269787) (lf 9371783745845017919518) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 1107974028549603342) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 9076743921558627172372) (lf 6241869901) (lf 6241869901)) (lf 115457138711701987074490430)) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 1125990077601628196) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 7453232287984164061210) (lf 1925315) (lf 1925315)) (lf 3490121))) (node (node (node (lf 109962438246532) (lf 9371864802941729341456) (lf 109962438246532) (lf 109962438246532)) (node (lf 7449468967) (lf 8043708259921224646714) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 9076464693983683182604) (lf 5436448785) (lf 5436448785)) (node (lf 2007283) (lf 130855440597066) (lf 2007283) (lf 2007283))) (node (node (lf 14027202705) (lf 9297996768450533867548) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 9372063002007264231514) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 8781388847497343172622) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775554777)) (node (node (lf 120407194820755) (lf 9150666011339979096094) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091067) (lf 141298384551958) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 1071946878649925654) (lf 14832738461) (lf 14832738461)) (lf 2105599)) (node (node (lf 125905692598437) (lf 8855419034664868462636) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 1157560355305472038) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 8560181047596826542106) (lf 132506789388489) (lf 132506789388489)) (lf 3457393))) (node (node (node (lf 41784394776589) (lf 9371765728147973521432) (lf 41784394776589) (lf 41784394776589)) (node (lf 8781505959783715618958) (lf 9372080998813587701818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5772050515) (lf 9224119711366920847372) (lf 5772050515) (lf 5772050515)) (node (lf 139104664576181) (lf 7748542346939895201862) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 9371927859933582409756) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577388711) (lf 1157509776025010188) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 137448483930126) (lf 14564270233) (lf 14564270233)) (lf 139105067032763)) (node (node (lf 85837127663781805736280084) (lf 7600959370658021179432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 137449758998550) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 15972810774) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 11678318759) (lf 9371864819434403758126) (lf 11678318759) (lf 11678318759)) (node (lf 129207314800843) (lf 17248977012) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 130852890460196) (lf 16846250187) (lf 16846250187)) (lf 3539325))) (node (node (node (lf 7526974222789667537028) (lf 7600770212876601507868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 9298086866831360507980) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045589) (lf 8560199054298754662412) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040562678857908) (lf 9224471026222716846154) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230220957885309060) (lf 8855220868584682405918) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622839) (lf 88520215674894) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 8559982885914686996500) (lf 121510733439131) (lf 121510733439131)) (lf 8389566557)) (node (node (lf 52228882915351) (lf 9298275998224501112872) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 1157559254988521498) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1044950569250865174) (lf 2105567) (lf 2105567)) (lf 3522857)) (node (node (lf 128105521160359) (lf 9371765743541136310324) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960038027404) (lf 1157559258209747018) (lf 120960038027404) (lf 120960038027404)) (node (lf 69276749652014) (lf 9076870031144286797860) (lf 69276749652014) (lf 69276749652014)) (lf 981891931754414110))))))
set_option maxRecDepth 524288 in
private def p29787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c3a4874b0eda1d8c3c987b70316045a261c5910b0e1002075c80b0e7e1d145168743145e119c50f85af09961d045188735072e0e344cc8a211216033c07680eb13fe22bc19882f10d76130c3e482370e8e06c47944a2190161cfc3a18a2f0e8228c432889ff01da242a4ccc73f0e8a28b43a08ec51461130e029873f0e8a28b43a18a2f08ce287c2d784cb0e8228c426185e3107601cc510490b8b1a0e641c9811c90171cfc51185870b221cfc3a08a310e8a28b42338a1f0bc62884200805307f201243a18a2f0b5e202c2c68399072617944cc807300f201ec41d88af12160bdc178885f13fe003406f811c92b30054006495180920032261c7410e7e28c419b852d0e8a28b42228273034e1d0c51787350732130a485c7410e7e28c419b852d0e8a28b42228273034e1d0c51787350732193c26384c38d761f243e587470e921db43ac87b502c202bc2bb811f030602240cd890a88cf1cfc3a28a2d0e8228c47b2873f0e8a28b43a18a2f08ce16c44a88037107600e442f8f691ece3d1439f8745145a11143a18a2f099e06943a08a3100a602cc3ab87590eb61d1c3a4874b0eda1d8c3c987b7022e062c457807b1d89062e3a0873f14621cd42bf8399070a14b419b857702c20dec0c5811f1d9d119e39f8743145e1d1451687411462202c2c8858d0b0e17942f1899914423db47b583f908020124029807300f620ec45781a704e614b419b8f5f0eae1d1c3b6816102c6033c7b1848f0986289423389589edb1cfc3a18f69145d3dae39f8743145e288c26387411462193c39a86bb0f961d243ac8745145a178c51085e5133216442c38f6708023d7e02980731076069c7af4f6985ea0bdc4a8803910bd3d9e138827312a200dc41d4f658bc628827b1c11f0e7e1d0c5178745145a1d0451887350b2216342c38399071a033c24b81730c9a22bc35d81550f9617942f18749133228843ac840100e620ec7b0c2731ebf11140594f5d89ee2fda3ebc7d90fad3d6e32784c70a4a1aec7acc4830f4e1f227abc5d118213d5631e85a28ed31d3c3b44b37966e1ab45984f53824a3d463688b829e9f03241924f4d819200327a5c14d06493d26008800c9e8f161c1cc838d02ee030c0ba4f458e7e1d14516874114620e5c1c685e5046626627a1c0cb00193d06324832301920a6a79fc5991d553ace2d4863f1d653cf60658f3b8096003279cc2a303753cde10b82109e6b14d409c81749137172c3644335866a0cb4194889a866b224c19a88be9e670e741d84f158afe1cfc78a419b870a15fc0cd4f31826e04cc0064f2f808e0202796c5770e361f843d84f2b874212da794c783054d3c9e0d5833d06be0e6a792c5a703a13c8e13a8232829b011c006414b829a001c0a546378e8a114c31b4ae995ce2ba41cd4f218afe16041cd4f1f8e8a18da78ec0c301ed3c6e3c7837a9e3318943004f059e0a0dea78bc39d00193c5621684330bba186a789c5e10b453c46023807c9e1f19043504f0d8e9e1ef2785c7490f953c262bb876d0fb21eca240c51d0a82130422d857709021ecc3d3c7d90f4d1ee63a687b90aed3c1e2bd842c9e0b1e343f0c7e30fc13c0e6fe84f31bed2e265c68b8907353c06190864905b60a5277fc32105b63bf6324829a9df7173c3644ae195c62b841cd4b9f973e2e841cd4ef98c82168a77bc34104fa0e6a77ac7290c353bce16d839a9de31c8435447878fc61e1a777c5db0b450eae1ce83aa8e3f1cdc38f4eed8e7214b41bd81630f1e3bae3ec876c9dd31cf4315837b0f7e1f043c94ee78e721cf42f64ee58b52168a771c6450b453b86062800c9dbf1d143a0873f154217dc54e4edd8e823a944ee4edb8b0e15fc06680c90a2925662c88587001a255e007840092a71d143a1895912a616bc4ab4ed988060f4a769c7450e863b4a147c025051e176c3a0873f0c921ba427181d50e8a0e5c1c286190c36100c12b8421084e0f4c5f24ed7880e0f4a76ac019001928a63a287430b6616d45144ed38b6616d45564ed18bb63a9e3a2873f0c310a3e3a0873f051e3a9c32486e89d9f06644854ec58bca2662753c28f0e821cfc76285991d4d3b162c3857f1d8a144c1cf828f1d9b19242d140e781ea039c0064ecb82aa04a2764c49908c5195632a84609d8f08fc1084b4f80422d3a762c28f0e821cfc3238ea79d4e1baa761c02517c93b0660e840517dd3afe00c80fc9d7b0fd41e84ebb8b1a161c00c849681b7055406d4eb987de0f42759c7430e820adc33b4ea9880a0f4a752c7450e823aa47524ea7861a3a345ed428f8e821cfc2ce85df051e1bb475384e303aa0e141cb825907a23acc11f8bda9d6f011475ac0cd00193ace75482109d631d0c39f84b10d413abe02280b501453ab61638eab819a0a6a754c7450e82179c2f489f49d4f161c2bf85130b3a165c5fe823f0422085c10e822117222bac06680170536073c16381e503b53a964c585e313110a3e1868e8d051d3a762028600851f0c342cf8597042a084c74e823d042e088458c8af5008a005c0e9828f00193a8e11283f51d4305540304e9f801e167c74b4e9d9d1a3a6e109821d172d3a660078e97808a00324e7c7430e82273c4f2865113cd3a5611083f513553a4e25b86a09d23179c2f48ab89d1f00840128b4a9d1b08fc10a4e8b872e0e4c0ee820a9d1316442c683a90791) (ReplayFast.packedGroup 6 0x1d243b687591eca238c034806300d6272442382a504d610fc05940f3801e25f439f87430e8a2b14134886905ee133c0298741158e20741c9838d0b5a28bc7c282c514ea033c7c0800d008e01247ad8aa501e6238c19b8ece9eb71d0439f8745158e1d0c56287350b0e15fc3278f5b16fe2ffc22c84f30a262aea7c2c97d0b4a1e0a7c1c7650ef71f043bd4ecf834a3b3a7c0c7410e7e1d14563852d0a4a238c0798aa48d0f1cfc3a18745158a16342bf8b5d09721a1a7bfc63d0ce93df63e687629ef728f439f8745103a202c7bcc57f07320e1406481989eef00547bac0c30019288e471852d01a23d9451181148f231e441bd4a3d8732011451e49f78b0e0e641c6812d02e525f639f874504d221a45a1897d13ee2074007800d018a1d045638743158a161c1cc838d1ee628543288f75166a0344064817311c53dd61348b430e7e1d14434897d13ee2074007800d018a3dcc3a187410b1a161c33c80cd091d3dce3a2873f0afe0e641c2828b019203ac0cc810312852b4e08180ea94eb0e4c1c680c5058927de3a0873f0e8a2b1c2c3857f071a0e14022804700922c2414783250a2e2c9452c86d1157525f65a1873f0e8a09a4434881d0afe0e641c28089033a250c081817b01d627dc405804712fa2d9a4fbc7450e7e161c1cc838d051603140648a1502e62ca406888e292fb1d1439f8397070a022411e825713ed20463a2873f0b223c5430f478f834a0464059876b8ec61f343ac474d84862eea168c7410e7e1d1456383370a5a068c39a85870afe0d5416881610ed61dbc3a9874d0ee21f740c687030a8e1b2c28b8aba85a30d5439f87430e8a2b141758741158e0cdc29687350b0e15fc0918abb0a2e1b2c147870305a21f543c2c7e30f0909a600780530e8a1cfc40e8269001a0e641c9858d023a033c3a0873f0e8a2b1c3a18ac50e6a161c2bf83850186031c07080df01ba06645528a150cf2238c4a185250c9e0cc45698f6516fe1dbc091874d15761f7428a86cb0e0509a61cc83930b1a047406787410e7e1d14563857f070a01140ce894304d21dde471875780d601a440882a484d3068402280530e821cfc3a28ac70e862b1439a8397070a14b419b8f650eda1d1c3bb878f0eae272453a897d05ea09a41bd835906aa0d3c4fb80eb14b2095c0ea828903d606cc50a4a758e7e1d1401c803314ea211c1358f728eaf1d0439f8745158e14b40d080531eca1db43a38757008a0e5c1c6838500ca01b442382a5087e02cc132826f13ee25f412b81f5045d3dce22181a30eae02ca784cf0902c13dc63dd87669edf2f842508bd29edb2f6c11f8ba89ed701340064f698e8a1cfc129861a9ecf030c79d4f65866e058a7b1c0c708e5282617886ba92cb1d1439f89650b5e28224b2c7450e7e259453a4f5f9eae1ec23a5c74b0eb53d5e3f187709e5316342bf80c7096d3b3e08c8a2302c53b16163869095231d0c39f86390d42126422f4929854a3acc4944a8d88623cca532c5a90ced28f6023819a9253242c466c7450e821cfc4668929158d28b63a187410c7e0ae433b4a2589e2118a504c5b512f9277e2d481d092cb16c44b246878d0e2ac24b5c7430e821cfc5648687156924a62f389cc919b1d1439f85e3102317a44e440e38e861d0407280e30cf11f26081868716b91e0e3a287430402174a3a7c74f0ebd0a9e0bd8b14854b0a944858f28854b1cfc3a08a930e8a2a347628eb3054e071c51687430e7e2a443a28a8d054a25ac2d8801710221d0454987830f921bdc60b88cd13be24a44d9c5db1d9924a61cb838504b2097402281e105160032466c7430e7e2a443a28a8d054a25ac2d88239119a176c607823f03be2eda466c73f10223b32431c30d04251f263a182a7038e1d1415285d28f070a9c0e387430e7e2a443a28a8d054a2892153c7430e7e2a443a28a8d054a25ac2d88a2d002e1d045498a0903a219442d485a718210a960d8873f0e862a443a08a930e8a2a3439a82a514ca132c2d785e5136606f40df8a090ca20cc417886bb0f921d1c3c182a7019e3d5c41fc7430e8216342c386770cf218f424742a58e7e1d045498745151a3b3c39f803910c600dc41f874315221d0454986510e861cfc54882f10e822a4c1988a2d002e06c42c38399071a3d7c06780d1119a05cc02389290e8e1e0c15249298e861cfc54882f10e822a4c1988745151a09cc0d388110e6a1e3c1bd8f31001a28f4096834f12513d7e3a1873f1522133c178874115260cc43a28a8d088a09cc0d38a2d00a606c439a857f07320e1415387830e8e1d5c3b0878f015e04541bd8089030e06744944f45899e0462794c73f0e8a2a343a08ec515253b3e50481bd1d8b17944d94a2f8b4e1d143a181f70ba528b61c683970e7e1d1454687411526179411989b2944b25ac2d885d31821288e3b687d90ec128863a587be943f01940064999872e0e344cc81c513ff003c11b4999872e0e34006890b037a00fc032823292170e5c1c6822e915f1d143a185d30072174242fc7450e8630445cd883b840e176233fc7c10f3919e633f85990cf1202e007800c88cf004c00640eb8e8a1d0439f8a31145a3b1439f8745145a1d0451880eb1ec9062e067849681d71cfc3a18a2f01d6217c17b81a508ce287c2658745145a1104261805300f601cc457883b04e63d7c3ab87590eb6)) (q (ReplayFast.packedGroup 6 0xe640ce8947103e164458a8be916a605ec5bd80c3001a013c460410583421d0439f87431592132c07185af088200bc39a858d0b0e15fc17b8105156a12f434086b90f961f443e687bb0f6a1d9c2bb811908fe2ac60678aa5892e2aa2457c43304be22ba52cc25f13f923065fd842d080e2a82457c7410e7e2a8407189fd0bf21d0439f8aa10e8a27f430f808f16311d6e3dd875c836709cc22280ae805f1d6c2d681b3118219343a0873f0e862b243a287350732161c1c6802f14b22b140bb88e5115e21b417b84cf0d761f2c3e687591562068c07187410e7e0e5c1c6884b007609cc2228207154922be3ad81b3115d2b163ad81b30e821cfc56288af10d92b16029875b0b5a19343a0873f0e862b240718735034a0bdc26786bb0f961f343ac8ac51ec2212a562c7430eb629640d98745156300dc2e9402f8eb616b40d988c10c9a1d0439f87431592207c07187450e6a0e642c3838d0006003c41f817711ca068c0178a7b0bb21104265802d005221b442582f704e61aec3e587cd0eb202cc02a8999139900be3a0873f071a23042c38399001e05dc47281a300261d6c2d6864d0e862b240718735072e00bc015886d10960bdc2678273088a1aec3e587cd0eb22a960598055046e273252cc7430eb606cc3a285d08eb70e34460858707321d6c0bb8173008e1d0439f881f001e3d323adc73f0e8223940d188c10c9a1d0c564881f01c61cd42c6858707260e1452c82f7099e2f5c2d785b114f6260c0188037045a212c0298273088a1e3c05980d30eaa1d743ad8aa90fc61eec3e0848f0f021f443b286b7022e1a04066800d147a251c0828103156a28c474482e303ba2a840ea89fd011a0d642fc8246854f1d0439f8a3d008e01144a382a716f52976032806711c6273252cc7410e7e23044bec3990b1a0e4c08e886c90d30bd417b8983007221b20d9c7410e7e16a40d9890b139906ce39f874110d2003c4be88c1103e0e642c3838d036605cc516c0471e8506ce43485a90b4a003c10b85910b0e238c1fc804900fa1d0439f88e5145a19cc50b88c10e862b240718a5914f616bc5ca8b31036603444c1803310d928b6434800f145929662d485a510d2003c3a0873f0e862b240718037145a260c33985b1142e06cc5ca48e38e821cfc07185e7152521a64718868945b25f43a080cd0e7e207c006859912fa1d0439f881f11820e4c3a18679019a11d42cb83990b1a161c2bf822d009228f4023811d1686251c28b886d02061bac1448a3092fb169446087410e7e1d0c56480e30b1a161c2478aa917ae16bc2d88a7b130600e401b886d109600c413980e3088a1d0439f874315920bdc26388c1103e0e642c3838d045a014c3c780d311ca05cc494c0471e9923063a0873f0e862b2440f80e30b2216342c3892912fa28b42d284c307f20f2400a804914f600342d780c71e522fa46028b5309462ad2353ca310d4e230231cc639144716942d1497d845a25f40248a2294a708745ca4a23925228562c8858707f125f61ce822d12d70054770495d843a2d8a4a1c0471eed23063a0873f12d6230455a48df81863b523b7c7bb0edd23060858b5c911b18fc2d147778eee237c460812711191dde3bb891f0246294a49ecb7d0c4a2dea471c397071a16a411b48a5873a168a116c38d072e3acc1168869898603aa423c127170520761c9811d00791f2607187430e7e29742d8895c8eef0494090893c8eaf1cfc3ab88a48edb0c5c10947578e821cfc4fe89f11ea627623a9c12517051a1e0c6800c887f2ddc1fa8ade85a308cc07542698b1a15fc1d684b681c7038c2c8858708020a940718397071a08cc466418d8b22161c1cb838d009e03ce11983fd01d7233415240e38e821cfc3a28ac70e862b14029826910d2069426782f701d628540798a2301e6003c39f87451ef6250c1348869034a20742c38399071a038c0b9811f008e3cc421f800d14b21f5409a834f0ea62aec3b885470319038e07987410e7e1d145638743158a03ac50a8651001e2074168800d01c62d6a21fc7410e7e1d145638743158a03ac50a86510662003c40e8735008e3cc40068a59026a2aec29086d10e050b463a0873f0e8a1d5c56340f38e8a1cfc13488691ef6250c0828ab10e822b1c0758a15001e25f440e858d0afe1d2425c80cd001a0114023877702a6034407b8b2902f62bf2075c00f0e7e1d147bd894312fa1d0c562826910d20bdc26780530e822b1c40e858d0b0e15fc1cc838d087e1d24079863f0d0e0034023817311c614b419b8ecf01a62a94168810502062ac407584b908ca0a2455d86ed14b2048c7a842d18e7e1d141c6843f0b0e0e64007881d04d221a44be874901e61a1c006804702e6238c024864d1ef6250c02982d101d60a2459c812114b11a1e066828b1ee61a1c07540f3801e1cfc3a28f7b128609a4434881d01e61db4006828b15a62d6a3b6c73f0e8a3dec4a18045008e2c745bf817b16b503ce4be8749087e03cc007873f0e8a3dec4a1826910d21d04563881d0e862b142c6858707320e343278aa509220334006804702e6238c3b181210246296455d828908ca03ac3e48ab08ec72dec3568b808ec32cdc59a47498e861cfc16f87478c8a1a8a21fc00f0e7e1d0c3a28ac504d221a417b84cf034a014c3a08ac7103a033c0628f81001a04643b087630e8e) (ReplayFast.packedGroup 6 0x25f206bc397071a130c16840738b22161c1cb838d01e5018e03180d71589018e03180e1078a038406b802f0e821cfc3a18ac901c616342c3839707260e3407482c5044e285c2d88983041600e4039849710da035455440e981c2035c03187410e7e1d0c56480e3073215fc1c280e90b62260c01b8039109621b40ce8947011602344fe8aa11d160ea435340e980c61d0439f83990afe0e14008819d16a6251c0bd8b7b01863c5c153818c81c3035c03183a30e821cfc3a18ac901c629ec22085af09960eec3ce87c10eca088c5688227019e038443682f70231038639f874101c2285c06b80e30e862b2453d85af0446089c56884410996018c1d183bb0f361f343da8735073215fc1c280ed01d206745a98aa911ca251c0c485270aed038607187410e7e1d0c5648a7b0b5e088c06b82270022033c568802f18222e5422084cb00c60e8c1dd879d0f821d943cf87bb0f2a207c39a83990b2215fc1cb838505e2194c1508119155221b4070800d033a2d4c1538947030e03041bd82731095089e0178c11172a1d0439f8393071a2972111c0e30e821cfc53d84410e862b242658063074616bc1dd879f0f761f4406b802f0e6a0e4c1c68223058a11fc5048a1684471d0c3a280630e821cfc40f83ad075e17640718a7b08822b2426583a30b5e0eec3cf87bb0f861e543e88245018e12c43a0873f0afe0e141cc819d128e068406b87431592207c071873507260044100800d12160b8c4e68a3104da0bac1aa837b119a089c1998223152623940358ae2848b035c3a0873f0e862b2440f80e30e6a16442c6857f09721a0400886b906f20314315800d121623342f98a9307b210c2082cb1d162a1ab459040d781ae033c0d887410e7e1d0c56480e30ae209c40828037006a260c43685b105ea1a1c0d284cf1f060462082c571087a09c406b8019019e1d0439f87431592038c42582450b62260c01c886d05ee133c3c780530e821cfc40f85910b0e041420088e500ae2a4a122c73f0e82212c0d38571087a09c406b80cf03621d0c56480e30e6a09142f9862b0f7e1f143e087990eca1dfc3438983007221b417b8f448d0f0bd40f7424580c615c41e28397070a09140fa825d03bd09166078b150e821cfc1cb8385176e091452c45718ae21d0439f8a7b01c61d0439f8743159216bc5eb45718e8a1d0c41d40d78362018c01787410e7e1d0c56480e30e8a035c425868714f616bc42f883b0ae11a1e01787410e7e1d0c56480e3078a00dc2b889830b62304206bc063005e1d0439f87431592038c1cc858d0b0e0e34343817711ca1d741e284970ae22aa46088b3515ee035c2d88055142e260c0de89cc8ebb0e6400980a90b1a2072343c0e3088a09cc0d3806307461d0439f87431592014c059875f0f321e843438a7b0b5e132c1dd468780c600bc1e28bdf0ae31d0439f8743159200bc2c68587092e2aa4595847d17a62f5c356856f97c214ae3218eb080c71d0439f87431592038c2c8858d00c616b42d783c914f504161cc8587071a3d1c343817480e700bc3a0873f0e862b243a4876080c71d0439f874315920414434810504e22ad421e873f0e82018c42581a700e61eec3ae80b1016615bc3e287990efe1efc3e087cf0ece1d0c56487350a56260c01c820710da133c08c86bb019e11fa2b7c0e30e6a18ac4608bca8a57014c3a0873f0b22161c1cb838d03de06c42008237152601644e640738e7e1d04031884b020a2ad421e82710e862b2407187350efa1f0c31585f3115e0754100898305ea07b2031c10504e200bc3a0873f0e862b2440f83990b220e5c01580c1006e00d4029898310da0bd40d284cf00e6018c55488e3139a01bc03288e5001a034c2b78119065e1d9c50b87bb14ea1df40d881ee80c71cfc3a0807315261d0c56484cf00a600bc40f858d0b0e125c24680cf018e0034031806511ca273429583331d9d01ce3a0873f0e862b242678053005e207c2c6858700ce01cc038800d139a2394199856f1552125c063848c8adf034c2938ece887b00bc3a0873f0e862b2407183990b2216342c383970ae215bc222843d10962a4c0608037006a01cc0388053130621b44e688e505ea0ccc76780d315612ad60828aa58b2216341e44a5d96620b141518a1684e3038c3a0873f04e209cc4c18037109523063a0873f0b2215fc2f9840d08662a82457c5910afe0e5c1c288ae88ff00bc3a0873f0e862b242c6858707260e341628497142e194c55441058e821cfc53d802f073215fc1c2819d128e11fc43688c118222c540828b5291831cfc3a0847f10da29ec40f87450e861764100820711822b1c5528011007a29740064aa58e821cfc017858d0b0e0e4c1c682c5142e2ad459a80d515492b1e39f874108fe21b42bf8385073206744a38a7b005e2b1c42f48c18e821cfc2bf8385073206744a3802f14ea031450b88c1156a2b1e59d810516092306017858d0afe2d6c06684b711812ad63a0873f0afe0e141cc819d128e0a8c5938afd020b06240824a5d8b220e5c1cc80c10e821cfc52e447f8e821cfc2bf8385073206744a387450e8616341c9811d002211fc2ec8201040e00cc4258ab5158b2c143a0873f121608744e64ab58e821cfc1cb83850116095c4fe48c18e861d0439f8393070a2ad40868a3105c61f2e32286a088ff1d0439f857f070a))) (q (q (ReplayFast.packedGroup 6 0x1d463d8857686f71e541bd41918f260dea013c751004d063e0d0818e8163069c05840f18342064203ac07501e10a9e39f82a684ff06bc13f4227835e089a07fc3a101fd035e0d680d6958f0cec79140638026018a0d9c1a703652b161d08f62958306ac79a4abf8ec23b7a0b9c1ab02e503060d780c082e306ac0b84175835605d21f4c39f07d106760d4819c833306a40cc46358e8a18d2319c7450c6518c63a286308c5f1d143174473874211ca238c3a108e111be1d0846e875f0e741d743ad873a0eb223ac3a108e911de1d0847687cb0e7c1f243ed873e0fb208ec1ad02390f9e1cf83e687d70e7c1f5470d8e821c32364c7430d911cce39f87328d8f1d0c36346c58e861b12361c7430d851cc639f87308e5f1cfc397472d8e7e1cb2395c73f0e551c2e3a0870a8e131d043844189835a06223bcc7cd0ef12ade37a86f0956b188c201861c8f2f0dec2bb8f0d0f2d2ac62528d3295531a44231870f09c62a1a550c21d04212a7e0eb81b68f1b1e341bd479986f61e643cb4a97808a02d40404a93804234fa543c5db0dde1bd42f68a7f8c46186a1d8c39d076129ee311861c8763109c1d841d9843a08440ec81b694f3079c53ac21d036d10d605a809e885f13c41e94261886a15f4217425b84b60e041304a6f96c229b600d8b248f031f8c3c04a6b8046007c580494b8e861cfc2c6857f129529a627183d294cf2c842538b00915f00a404f486990d223044574a4181c61d143a08a4094bf1bdc60848af8e821cfc4574a4194821b3c54e4a5d8ce6039c24b494b8c8a3a4a47dc94b11f5251e6008947185129661cc8591072e003c0604a458d5a1a3a496c745125a29142da85b114cd29163a28743153616cc534494b92962392521c50b07d928ee3a0873f0a121ba24a5c689129528d6287828e92cb259460e492d8e8a1d0c4964a318a1e1ba24b0c7450e82278c2f289e68e9b08f43a648e58e8623944b04a29843a084a4b2cbeb09423022472c74312ca3b4c472496192ca29b42d88960943b28747ae8b78943b13d42788b7692f31d0c39f80e3157e16c44bc4a1b98521ab46124a178b0e15fc28b80cb0a2128265e1802116c127f63a2874101c62ae43678a4c93d3138c23149e58dee1b5236bc7110dad27862f182a481d7300438880ea8ebf161c2bf85170e8a1d045fe875f0f3e15c24eec4f707a5273627a846292eb1d143a18a6f156e16d44ba49839ede260c5f749a7953e27942fb8a9a930f086c109498397ce12945a549658e8a25924c0c48f0ce925f611c821492e7100c11c861e92a723ec3a28743119a1b3c4a98a550b6a28d2466c7450e861d04466497197d2008c5a9496592e23b4c53548fb8e861cfc071896511f616cc53c496f97e6008c5b0494f8bee08524a6c7610e8a1cfc52085f71489252e3a28743129628a450d85b11439252e3a28743129a253c2d7894a92bf275436789f4928f1d0439f89e913ce24c636683d2925b25b44b785af12bd23ee3a1873f12ca2602301c7110c0523962d7897291c71d143a187410bd2179c466cac312f616d453948c18da61b4401748af90d22a643678a9690db0c5c10a48698e821cfc51f8a450d9a290a42fc6f70d5a296a425c9890bea261a41ac99b1126015c41a48418bea27b240ec22115c9197639f865d13711e7611e82108cbb16441e5858707fa1d144d389b5130e17dc3cf419b872e02241c2825d0796161c2bf838d064a145c32e819b13a228fc121875e83370f2c2c3857f0a2e0e64044819b08161d7c48b809113a519761e585870afe145c1cc808903361d0439f875d0486102c32e89e913ce278436788468f371b344d1477f8796161c1c680730b220ff43a287410afe0e1419285170f3a1e6c3bf881d107728e440fc5e5147520761e5843f09ee1d9a3bfc7450e821dfa3cdc79d0b220f2c2c383fd0e82083440e89dd0d9e1e6a3cec3cb0b0e15fc28b87410f3a10fc3b384f70ee11e761e585870afe145c2c883fd0f3a1e6a40ec3cb087e0c5c3b347c187de0f3a3dfcec317611e861108af48f3f0fd457a479d93361b4c4d5479b8796161c2bf85170b220ff457d8b831d2a08844cd812711dd1dfe52685e514a11dc64cf86cf13811d9e1fa8afa8ea71d4c3b0c5fb0bf2038a3a9c7450eae17d44ea88a30da61d4a3afcb7d09ee30823aecb7d062e3082353c08d011e23f232ec7450e7e24c449685f711f505163a0873f0dd60514374462b856a3afa2b8ca87150a17944d5447f854a1d143a0844194fa10f62fa89a70bca29fa033ca3d0e8a1d044f1892d153a022c420806700ca29f42f489b48777068c06982f302310b4632e866d0b4503c6078834702ed09fe13f80c0854f155c39942a18bfe16c434642718742054423b855f033909b622785310b29091639e862a844f115406042238e820c1433286c482ef06ac0bb418d84fe08ca07fc645019a11da07cc0ff000603e20c4c2fd01ad061e269855b08921652079c5771ebe0642074c0191e49038631e83a1018e122c23a40d789ae0472031c0b7040600fa017c0d7005e003c03180450e821cfc40f8ee0805f003c031804501121d0439f881f01c60e642c3838d016a0034425802f034e09cc22280b111ca1d540b98f3113ee04d43f1811f14be251c5608771069e151c0c7402f805e1d0439f858d0b0e125c5548b2b01a6) (ReplayFast.packedGroup 6 0x1e5a7c9c011008136fe2798d9c8f3b17cc17385db0f3a29e47c987d91f2a2b4c6df4f958f3a176c3248a791f261f641ce85a30b56364c3248f4116960c8c163866f0d221c3c3754f9389322aa432485db073a3ccc2d184030b560f4c27184f31b262d2c191866f0de136fe0128a791b291e763ce85db1df61f6456980251b7d1e763ce8f3309321f646ee8db1043a3e465218b4a8f3b109c6ee879d19ad2ade11083f5156e138c1e8479d843a1e727a8c29d1a9f08740dd4627823e1b2c7a88e550d5a189c10f868f0d160b1c1ab871d03c61f9411c878906320852313c2110bde189c11c85af1a9e078a7a8c11f0d9616a47a84f8f87ea31a4719801708c60f341d383b3003e33640fa8f8d816a00fa7bbc4a11c652ade10985f1061a2ada7a8cf771ea13d7e31487d91b6618a460c83d1079e13a42728403075a0ecc7af86271e8e1ab472a4f5f8d9618a460c87d91ea2085c1108f5f1f17005c6344f5f8b523d8260cc39d07ea369c6344629894a357a313c6291dce084410985ef0be208e41a68627065a077c0f285bd0d5a1acc35a8c190f2d3d463148211042608e40f182c70be20cb42b5445b95e21f342ed845b1e8608e41088f5f0bb63d443568f4304a63e2c7c64f518d1e3d4416381e503c13e3671a801f19b53e2e10b85db0b522c9c0028f609ebf176c7a1823904221f6459a8f470d5a36d459a8f5317ba2f7c7af4f8989e636aa22dc45b1f0f12942508d569f0b07d40e5445b894a126459a83af1e660ecc20183d3079e116c5588d609f070d9c1cd4af195e239427c0c013039d3dee0fa81e09eef085c7b04f7383ea077a7b2c47908bd3d8e18e829895e31f345788efb15e2176c7a182531c62007c66b4f6183ea073a7aec4f307a12bc65788f299eba100c799849915e52bc67b08af104423ca27b0c4a51ab93d7e7a08b4b05aa0b6c157839a95e30e745788da7802e24a2579c7d91b612bc65798af11b4d3d761e98f5b89e636c27a9c24b03e2077a79ac29d0395369e2ed86491e822d2c16a82db0b460abc0e0839b0496077a5ccc1f51b4d1f363e68b989e1b37ac0118d3e97333bdc6ef4a7f94fe1a2a554c4a1094a34da3e6cf0d1dee176c79a8b991552086410f8f430472094c10a87cd058e0d2c0f081e51ea21ad4359821f0432118c39d84e909ca375c5c38cb70f2e101c1da83a69ea31a2c2dc870f0c46179c7a2cb370c311f3618686910d1e0d44356846309d21f327a1c1e303be0b1c348870f0c42186c2258f4295533cd45544b999e1a3cd43ec8ef70bb63ca47a28239042a2e646c94f478d1e0b1c0f081e50b7a16e41d985e7166e0eb25ccc21f04321f643658dd30ad71a44347873706a21ad418c87870f121e343f2856b0e391f3636586910d1e1f3439b871d0d6a18ec3f68b990f313d160f181df058e1a4438786210c36104c7a1c2851e3d3ca61098211061a08e47944f35894a3bdc69a4f2995fa078c762c70f1d893c963468a7f8b721c3c53f4aa984260844186823915520b1c0f14f0d9dee377277dc4a1094a35aa77bc21d1d293bb60f281b69dcb1f64770c3d31dbf12645f947e383760c343f14ed984a6077a76ac42707592ad610883cf0bde08e455a4ed388fa117a767c1e31d8708e41084ebf88060eb2758c63b0e0a1bc253dc2110bde08e453d4e95836e0844715c1e51b4f08e40ef4be7842e074a59ac5db16630e7459342e7966a0b9c5988e0b17ce369a714c33b0465369e3ec8d9c97cf12845f38e028c5318a410c85ee97cf12642ed839d164e0ebc79983b308060f4c1e784f308b62ac46d34b31823e2f9c7148b3116960b1c15b868f0d5a38aa745c7b90fd538a65f385db15a537561d983ac95a719245694dd3858e3d026d2c30d0f99368e7018d918046351a6a7c2c70d1d342615b8b4a980b0fd462a4bf388063cca5f3c4a51a8d2f0e3568b7988fa196a5b2c22107ea17c2558c6ad0cae178c2db42e785ce37545588d9109e61f641e984990942100c7998dd0956319242ed83231e820b1c55887cc96bb3ccc59bc403079d2cd61738dd3166e2d2c6d18b350fb12d2e324832301920a6259bc2b7056a38a4684847d08be2cd62528d4e964f18ec7724b05808e030c0b2814e95cb0fd41e74ad386463d0416387cc85cf1b2c10e8ae5058e08441098ee715a61f645828b2903760d4c1738b2696633d046d24b299e822d92593c32706321e1c3c681e9036d2c167a08da295a712842528d4909322b4a572c21d0422084c11c830d15ca1f645548da50c92032444d4afd8bb62a1c3108af789c63b62572c4a1094a35242528499043a084c569c1bb061a0a74324829901923ccc6948ad188062b2627983d294870a740dd489b83761f8e14e82988fb313cc23147cd8d22118c38784e30de509c606582708ea7138c3a947bd83463bb23ddc04f14850eee26483ba8f6f1d0c44d47b586023bda3d9c7431df51aee39d86ba8d731cec35c4161834605820afc1a302bd058e0d181628e371cdc38d471d8e6e1c7238bc7370e2d1c6639b87188157069c05540ad834e02b235bc73b0d6d02ce0d380b2815f069c0574119834a046208ac1a50229045e0d281168e071ce438147af8f761eba3d1c7bb0f451dd63dd87748f531f343d447898fb21e22013c7e3004d15de3de85768f631edc2bb47958f6a15da3c9c7b30aed)) (q (ReplayFast.packedGroup 6 0x3340da8fb50c8e0e842ed85a30b563ee47e5866d17e61bc435a830d0932085411c8f429f97191c2ed847309323d0c12980879a6a006c65b4083810e00040414fc98c8e11d423984ab0a093f1e37886eb06d60a9a7e2c6f30dd20cfc3864fc383ba17627e0c3450e192fce271846517e60f4a7dfc3c504020eb41d781df03c212ac30785d91f7b0bfc3624fbb88260ef41d64fb99dee06d27dbc0cd05313ed60da810f1dee376a7d7cf33075e100c1d983cf0bce16da7d4c0231ab53c963568ec583be078c0f282c71e493ac638782c70d193a062718eb89c4301fc13a8347045d2ad62ed822107ea2ad2603c6f50e1e1ba20dacc07036a33b2690c3ab15ef2bdc35a4ced804234d2603c1b51b9d2d76063848908e929ee2018a7a9137034408c41b5821e06d45ae821d04260334186864711352d767038afd804a38ba543c36b05351f3624c86910f130b1c14d450589fa14142ca4481860e082a0dac7890902043c3e681b503b2382a0dac1b5150d2ac65d48ba50b2a191c55886f11e7214e468380c708e906d6323821d04260844186823916ba2bf43878691058e075c0da829d05292d7618684af0956191c2ed8b5d075a104c5d28ba90b2a13f437885391767033423a4b5d8c8e176c1ce83a90c3a16fc2d14a87843a08441e283ad084e29e23e6ca870f992a7e378870d06fa1cca543c78909022a1c1d684d30bb63a9c10e821304220c3411c861d0c42188c31b84530e4e0e542ca8a9f0c8e13f47d486f0953f134c34084b8950f109c209855b0bb608741098211061a08e454384ab15fa1c3c348868b153e08f41678c9c953f38243568ab0950f0874108810f14f11e261d783c5075e3ccc201848107a6138c3c48a9f0c8e3a0a3c4c40307a6138c10e82110472084c186839d0bb62a1c387868b0f12191c35a846f0de2031c26c82d10a72125a3c4c427061a043c3c486ad19da08f4710448189323e5c2404ab19c1a2e945d4859509fa3ac253cce07047a3352240c49909022d723e6ce0b14f23942240c4991e660ebc20183d309c60ecc1f8821d1dce126408787cd1e722ecc240864708de11dc063847915623482240ce81180e12025d9c64d07660e742ed84271766191c2d585a29767087479c83f10422043c5d9823d14f233b25d9ce21176612062408ab08f9b100c1e984e3043a084c1868211021e1e243e68a9f1d07033423b4a9f821e388c53c8e808f9b191c31d8e828f13100c1e984e3073a176c21387cd047a336c31d86f10f1233523e6ce0d0c761bc4703878985a211ba35ac64708ed11ee0ff81de8477176c511410f8f1208ec087847b079e100c2028dd7075a0ecc7d783c51bb911ee3c48d3508f6008c6eb447b8f1208ec7da810f1bbe1f343408a9f1d8a3142087c789021e0b2e6eb8111804634d2087cfb50fb21e2411d8fb517162e1c7db839d07ea31446c989431a0a34d41f883f31f56086410f85e70e2a1ad422f846308f60f343a887970c023d5c16581110486063c0874f4787463eac38a8f470d660ee27dbc23b0f120fd462886810f9a377c54fc459001e2a7a7dac4a50f1234d27d9c405079d3b161108ec49f63112c3194faf8c4a3e7c71585ba9f5708441098239061a078c16386910e1e17ec2fb8fab07a53eb610081de9d8b0f4410882130be2138c11c830d0dea078c76286ec9f57138c3768fa98dea17b27d2c6250b753e861258f9583f6077a6e4c149035605a42ca4a238c76288a54fc201078a0eb41d780410846135c25c4a938d56174a3c4cef704750a7e279846084772a7c11d829f0d961e24549823f1b921f641e883cf042208542718219043e0c3437785f50d220b3416483190f0e3e926e4c49916ba3e8254fc23b0f120a7c5498f91170e2e2c24c84a10936127c6eb83b91f2e377214fc23b043a0844109830d053e0f442f884e30dea1bb43878a9f04760a7c1e7821d0806084411f8789093212847998e32853f087411d8213061a084411f823d04721e241f783f518d23364022800f016a028c040807f08060d1c1e9822f09c613cc1c7827d1b66372401f803b160a0f1c08e423b9b9e1e2410e8e0b04221e746d1821d04222e8c1fa8c5507e20fcc109830d0476090477387151f2a1f646ce829f1a0e27a4582429f88be06ec23d829f064e1e5a7cac7150932126c7ca4fa1879e10140108d369f3f18942ff83d1042a17ac38784e3061a1bd437646ef8bd617fc37a870f0ddb1bbc2ce86ec9f2308fc10885e716521802344c6890bfd372610e8211047e29e47c88dc89f3b090c108471589d210241e943b98c4a14a435a8219043e0fcc1dc46b584821c542ff45298c4a084c10885ed0bde0d3411d8529065a0ee61f887970f621ad433f83b90b6d1e761e785f90bdd1e263ce878900423e7400e8f9f1f423e9e1e283ac9f4b2e2c5c3878c8eeb1dd41bd4fa38c42134c39384b89f43109c65b4f9f804a34da7cec21d042608441868f9d04722bf43878a9f953e1a427cec499094212946ab8f97878a0eba594c3cd08c51e267cb8dcf043a1f6410982111dce0c3411c8afd0e1e1a4434582eb058e0d3436581bb036e0c9c131831916521e227cdc5d50ba20c247ccc4d50d891e263c48f1a9f2f128424d849f1c0612647cacf330806373c10e83d3079e084c1088ee7037606dc27283f117460c9c1a6826305da) (ReplayFast.packedGroup 6 0x84c7d7849914fe075c3474ec58bb6109c310861d075a1c9c39481990c6e0a1c0524dd5821e004c08783a1019a00347b18dd5156a08e42ed8f431ebe3d4c0ef8ec503e63bfc3568ae9008a336a7afcc55008a33127a1c239021e3dcc77ac01b1a8d3ac677a8eb11e7d3c166d28a2d185518a62d480cd0c51319e1648c671e093cf613e823298cf043c55a8f3d002e319a79ec23d156a3cd61d08c671d6e335a782c2c9021e191c2ed82390742168c70481df1e86070424c80cd1f6e1ad427186e507a6100c3104ef58bb6191c310861b0de61bac20984fd1e3e0e243864a2d874228b26eac5db07422c9a6d2c3a11e790b361a0827507350b2616682c91c910b3616682c918b300846ad44e5875a134c25c42cd8bb60b24272810f079636942d382cd1f4207dc5178fcb18a10b362d38211156a085c62c801705993696164810f1b4a07d47034da5859213940878211042a085c18680130bb6073c0e585990b52381c0f082c71c8e2bbc387868d0d5a392a577c6f30dd614cc7e04aed95de2bb41cd42e78bb6094477a42c989ca0b2417380211abd0b9e08782e71b4a005c7df8c689b4b36940fb8e0a9b4b169c7dc445b86822f647058c5103c209d417c8f8285cf043c1738f5f0422085410b822108b63e2c7b0810e88b70c340878f770b32116c16381e103820a522dec6ad0b79116e2cc85971b490b26164802508b52de631d86710de1116e272845b021e084410b8b71840e169c7c042c989ca0b24782810f0b4e084455a82170f470b343c4c01718c113a610b82cd840e073a164cfb509ca043c365878909d2084410a8ab5042e086410f830d0cb20f4427184f30f4607940ed82c7059a0b2418c87871e822dc23d1ce3118c238d46d580170d5a2c140e58d0b053a2de232cc2170bd2179c7188c611c6a005c35685b90cb215ae0f28f3489d313947da87890422085400e821f0bb615ac1e783d10806138c27484f31e661264324830d0d961bcc378870f0dea1a442f582cd086e0c6420787a30f1515ae10f8219156a176c2f38dd51e660eb424c83b30fb21b2c7e7856b0b6e0b3c3568d609f9f1f645698db096e71ab432c47898bb6043c31d85a9164e00140058fb903ca08540ed830d0f112dc65b88b730f193f362288f1e9f733cdc0e74fb58bb6043c1e5845b0b4e3ed47dc8fa103ee28bc7e5c251002607440e782a906821924791839b0b4616242c981ab035e00241fc807e9f7f08841084fb99e0a380a7dac10f0b4e31447728e029ec719241578f6288b7116c1734fa3850218ca314c2b71f451396087823909ca31443148f8f804a3642578cdd30d2118a631484e5047234845784f259f120f4a578c10f18a2380a272c6290472043c2728e2f004a3dcc70346278e0214843cb44e59e4a139471984a10fb236ca272cf2504723ee47da810f15e23e3c1e783d1080613a427286270002005c719801f19b2028c054805f18d13ee67928f769f6b0b9c01280211ad93c9622d82e71bbb0094690c0211aad29e60128cd08c5329e43148e49021e08e4690823d0d02377466a4d2198a2381a314c10f047229e46288f051c1608f43144063878a06d403186331833112c1d646298d0218a43ec8c19079e100c1d68f33078233646908db298331f6460c8db29e0b043c2d38ee49bab0e74201842707a637542798cb09dcb0e744d94c5183ee077a53ccc5114f2392259acf050e3929e611c8681166a07546ee8a78966b043c59a85db1c0e391c7928e4a98a33b947af8c509f47074c14c821710c53d7e0878f5f15e13b9622d8c5198a20b9a74ec4990755314611e823918a23a746d986290fb13ab615b82969d3b1a046ee8cb11bd313cc7724c51847a08e408786811bd233640258c19079e100c1d68f33014e134c6284de9873a043c3408b351bba2ad46ea4ddd8bb6109c1d68fa31e6537566158cdb128632742828c929a43012c0538c518abe12e215dc2bb03a10af615e89de97e711e45c5c4e308c12e1e1fa8c55198a1f3600b8e968a0b1294769405f8442017a0dac5a7040e0f142ea410f8f9a14140da810f04222e1c2f38e9d1bad043e0da87cd0a0a043c5c3c3cf080a375a087c1b50486043c1d0850507ea03345f94ab1879e179c30047cd8f9a043c3238505036a08541868ab1079e0f4420184e31e661bbc24c85f51d5a1a42558c21104420e842f380cd0c02102c5f947cd8f9a08e40f182c7036a2ac40da87cd0472077c0f2850517162e1c5d282011bb92e961d186251f4a16e41d984cb075a0ee420187130bf92ac61e785fb880617ec79984990d211f360878505036a2ac41e783d109c62e9410a830d0dde17d406686470f9a1ad25d2c23f1b9d2ac60da85051b9e08fc10885e70c02100c2048ab11f4e3772558cb8717160e8c55846b38d6637542db4af79bd2008c69d410f8a0a043c6ed4ab1875a0ee41d986b30b6d14160da8c511dee141410e8211047e368a282c0cd043a08443ce83f5048608fc11c8213061a2bdc323821d198a31547da8e0917522e941e28eaf1d3e348420a8425095614145584fb5843a18942f686f51d5e3a7c2018a690de12bde7d5849915ee3cca628c1b5043a0844087823f1d2a381a0dacfb91bbe3ed406681b51f6a3ee455a83a11bae007c5f9cc511d3232da0dac1b51f6a0e842ed868117e6288c7df4bf39f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba23d1c7610e8a1cfc4da85f713711e7610d81b681bb003c05a803d00fe003404f80dd13ed1e2630b87328e2b0bfc3634379834e1ec43ca874b1efa02c41bc81188ddf0004060828300811ace29785168cb3192406285fb856a0a622f7c347046514a60ff81e08a0b09ec31944e9924e0484465425b84b6097413b81e08757136426883aa8593043c00982c8893718942f742c984a20b2403183a1021e126c274823f04ce101466880cd001a01147df8c6089d3380c20284e904cd13e65858b0d0b29126e12885f3021e13e4128810f00c613a410a830d0422088410b82c90c8e126c79a86250bfe1c3c28281e5039e072c2cb85a915dd14160ed86850b71126e087825100c613a41648e0909363e7a274c2c9074208fc24d879d04423d7c75a449b874203345c3445b8c8e1434065847487731ab42dc406384a2043c1dc806303ee314411c85a708b6084410b82211562073c202878888b707dc0f082c718a208e42d385f30592084410b82211562073c2018017075a3ccc61583bd0932092434786331525018e22d82510592043c1dc85f31c0e33540318afc88b7094408783b90b4e116c108821704422ac420287a304a2116c1088ab108063e9c1dc445b84a20ee42f9810f047e116c20184051c0617ec79982c709321f647a08d9c88b7368c1e78c05002e13e2204c28b03950ee624d825108b6043c7238bd1179e18945cc86011f3e100c202840907721acc717449b84a2116c164810f1c8e381c66a823f1f3e08441f783f5042e31940098a9688b7126c274825108b614141e783d1080a3e22282c5290e2a10141e68e31178a2f245a8445b88b609442828ab108063ccc24c87d90cb23e7c6d846599b622da45b68f468a0b08e40ef81e303ca0b1c2fd83cf0bce0f4c2fe84f30e6e36c45b48ba488b7094438a82111dce1e742828529080a0f347188bc508b6118a294cf2507a6008c2798d2a8a0b09447d584991e660ebc20183b307a614a47ad44e9821e126c00982510592043c2748ab70442196455884050a0a3e7c77d8ce301922b4c025859f001919665cc810e8a0b342432c44e984a21414274821515620c342018f3309322ca41e884e30dde17d457844e98a0a08841ce82510592043c11c84e903bd2ade1288f871f551a262528d568a0b09447d58499094a3ccc1d78403076614a46ae449b84a2043c55b849b0d12004c282468984a208fc1088ab1080a088408785a915e619647cf8e308a0b08fc10a830d0422085c08781cf03a607940ed82c70d120f447cf84f30a0a3bf2344c23f0422179c3448f9095e708fc1088ab108063ccc24c8af308c60f347cf449b96a610146ce871509e61f641e8849b17462e9c1dc8e0896a736fc1e94ab7821e004c12882c9021e2adc11f8211042e2ac42028b5319a2012c5b2859b1e992d4e128823f04222ac42018215061a085c0878b5316cb073c0f28dd303b52d4e2cb85991e660eb424c84d316a627a43794b538d02157425c4ab79b460944164810f07460e745b28ab716a6085c11081cf09d307942748f4c956f043c2cb8599156e0e746d38c5496cb0f3c0648b8696a71c541088ee70f3a0f345d18e0916a3118c24d83b894f3158421547af87660eba3d6cb5316a20e6a282c0c5056e34c467f85051b9513a608f8047009613a431285b91a121ab4619478b8e061f5c78d456b894a117a294c6250b6e1a0c2fe44e9985e012c625445b893614a2164c40b0486099e558821084a3043c22d8019002e15ac2d68251059211643658c691a2208841fa8ea104cd116e22d810f0ad6169c27482128c4707dc0f0445b861a043c2b585a704a20b2422d801d0f160f442718207039e085c2f885ef0dea188c37685d30d56375222dc10f0ad6094422d478b87420fd46348eb719b113e62d38207078a06d40e783ad05023ec2133c22107ea0f3c13383d0886f088410942678a8608442f885ef0a42099c21b84f9048a28843d6445b8b4e2f6c70581f7039e116c0e846579f8e0dac32b870c8c530ad47db456b84a20b2422c810f0d9615ac00b80191a2231a411083f516ca01841088213079e0f44196852d02aa0d342a1878a8ad7094416483a1021e18a410a8213047208845ec8bdb18d203342b5800d1c16011411e8cd88c5329e412882c90c8e043c18680cd0c523edc14d8e55053a0b1c356868f0cb6126423c84728f170c6427c87af0f1529e61288e508ad7077c0f181f30ad5195e2bc87328ad707c40668f631de5094616486470742043c2ed825108df169c2d14251821e004c53c82c904a2085432b810f0bb6084410a830d08de2ad41d08b27074231ac066800d008a007466d446f842e1ab423784e307a2179c2f485b90ad62dca237c6ad08dd195e08783a10bb6191c2d18b27061a03347b18f3f1f6e0be4577873f0e5237543568e0d17ba3d4c1cd446f8c8e1bcc378870f0dea1a2c32b849908f211ba173c50d01961ad2128c25105922ad400e8f3484a30b2408785db14f238247a9821517aa094439482e70c42112c78f4bd597ae2f54323830d019a3d8c7db82a9073529e6164810f18ce004c53c4dd5819a191c387868d0d160b1c24c8eab0dca1ad253fcbe7042529e61d08dd5047a2ad478280cd001a29fc53c8045004a318253fc10f0742176c32385a3164e375411e82391d8a336c3568eb1061a) (ReplayFast.packedGroup 6 0x69e1c68397045e038c2a284cb0e8a1d0439a8587001e0044014817708d620e44e3898910ba22640d3844304ca14841ad82f7066e1e5a076c3b30b5e16d40c7839d075e0bac1c68397045e00b407182190a8a132c03a87450e821cd42c8858701da003c1fe846b138e252442e89ad0a4207740d2843b0f72265c3f583570d0a1c6a076c02d0766063c1ce83ad00ea16442bf803d013210c430a85a30e921a72016c3b3031e0e741d783ad00ea03b40f081e3005a1d245d2800d013a168c34ec6490c7e286a235c21d04422b8a076c3b30b5e063c1ce83af05d6086427180750d3a03b43a187410cee0e742d1890b08d617843a486fd1846043c5ff46fd8d5a2f82235c7450e820e5c1c9838d070a176c5cf8c25043a271c32889928667161c1c68045009605d204ec5910afe185404e843081db1a740c4858d0afe03b406f84750e9212e2175c2eb03ea004c0e781d103c2266406f8188831f086427187430e821cfc19984690dda1904351818f051219da0c7c18f17da008c5ad418f979616442bf84690e7e1d0410c84e30666190437485db085616d42d78bcd0e8a1d041cb838d142a063c1e68a9d12da19442f48a0b17a226d20c7c745031e29f2234c07517c50cce03a8be30c920cca1dac9f717d90cce3a0821909c61cfc37485db06661ab41da8bed17ca3acc08743b58bb616442bf842b0e820864271873f0dda0c342c68587003e084c10a8221047213e475788ca866716442bf842b0b5e038c10c8545099601d43a287410e6a2b546008bef183a3b041da8a9d0a4218043dc835b0fd61c6a175c01303ea0102134c0131ec108662d780e309960ecc3a287410e6a16442c685870afe0e5c1c9838d070a09a42f585ed08762b3c10c8221179a0fcc57483d3080615342bb874f075a2f2c76b80b309f202d44224269827617a45e681a384220f4c4b9876117b5063e2028bda82770f445e640758e8a1d0c3a085910b0e15fc3658bd501c6063c36686f700ea04ec1fc8a850a22068c1e88f7f17fd068e3a285910b0e0fe42bf8a850a22038c3a1873f08d225dc35081a3150504ee3a287430b22161c1fc8a8880eb063c37b8bd50e8a1d0c2f48075138a0e5c1c6822f1d662f7a03ac18f17aa038c36686cb0b0e15fc1c6838500ea047c28b832513f901d65ea818f01c601d42a680e312622f3203ac18f16de2b3c265843b0df61cd43c980751dd61b2c5ea80e3031e1b3437d86fd02761bdc2c3857f0a22038c3a287430e821cfc5e68bdf07ea18f433a816112ee1a8446b81a38d062f8209dc74511b205841fa8bcc80eb063c37d84cb0e6a10ec3dc86f717aa038c36686cb0e8a16342c3857f034601d42888be10d0612e45554075831e17a45ea80e30d9a1d142c383a1019609a409b813b137e2f843418aab15e211d403a800c84d3063c37b8bd501c61b3436786cb0e8a1d0c3a089fd17c21a0c525846b12ee19d45ef41a38fa21fac07186cb0b0e15fc34086b706e60bac178871f0be6068c28883a10c863c4a0d1c74513fa289c1448a0e831f2f5407186cb07661d143a187410e7e1cd42c3857f1586206c2658c4b0a222ae44608545143a295c08f85eb0bda10ec28f8c670d02068c470812f1282063c3e541a383460ccc02d8f08831f1cd42c8857f03420d743dc87510fd63d5c38f818f0be60224218826898cf1d143a0857f01c61d0c561858d17c21a0c25c8aae98971d043a28bd50d9616442c3838d070a319c52b832518560ff46258a8a98cf1d043a28bd50d96161c2bf88c11572145c2f58c4b985630ce5e68c2f87ea232a615c00f14592f565e68bd50b5e18942f286f70bc630ac3a185910b0e0e5c1c68eb3045e0fe44d74c2b93a2306a345c7110d152f565e685af0e861d042c8858717aa179c1fc8a8e97bb2ef400e8b1c97b31d1439f83cf07a2100c460897d0c3d2f563128bdb13a327444b9c7450e7e08444b983d297a306f41174bcf8b1a15fc323864109712f265d4828f17c52f165de828f18492e9e3a0873f12ff29a437445b387661d0c3a088cd0b6616bc4bf4b2b84363ce252dcbd308fa2caa4bcc1dd0d4525de2c3857f08ca14424adc6eb0dd20c8c28947c992b61f24460897892b71d143a1874112ee23043668a5714b616c44ad49778e8227f455e85b112ee1b3c4aa4abd8e861d0455e86cf149d2e962c6857f019a12e25d1c38d070a3d3a5ccc7450e7e0e5c1c2825904ae108430c4a3b8c8e28ea5c3c00d005602825b6c41d16d92dce3a2873f083618625b6cb1900362d5a5b4cb1d003e2fb25b2c1df177d29063a48bb4928f08543b083d290d31c4436585870afe29044af85f510d2251c295851092bf1d143a0895e94831d842fb8a40838b000c0e2829896a70e742c88397018229640a649f38fae1e4a4d3c9f30e8a1d0c39f89a696a300845db4b4f969e2d340108bb0969f28245128b4f17692ca62fa89f493a32304109468d8d5a1a32420c9d10e8a1cfc59489d88d3b1a745784757878a17423a9c7450ec21d4c4208756965317d44ea4af3982e1c446094af18b1a15fc32584b895a715fc1c280a3014a2ade02581989563090c11f8b088337066c59249278e8a1cfc4934a9384363a524fdc4e3061a1bb24fbc6ad17dd27ce3b087450e861cfc4f985f513f526e62fa89da924f1e8c425898c91970e5c1c9838d070a)) (q (ReplayFast.packedGroup 6 0x24f42d285a716fe08bc5b186f7043a23d241ac75d039217dc40888cb0b2e16643a085910b1a161c2bf804f0a16032c1cc814904e211dc20e84bd0e9210045cc807b1202179447548118b2e15fc1c284c3833a066426183988ebb19cc0e485f3119615fc1c280e3005e178c15283d507b21d740ce81990987369400784c28ebb038c01785e3054a179439f8397071a23dc117823300f6169c49e80cb029119ce2cb8a3b0b321cfc2bf8397071a0e1408f8199064a1d74071802f0bca19cc47b475d8b2e28ec1c2838d023e0c942bf819903921d143a0875d1022250448c86cf12dd20462fb886d12dd1d762cb8a3b070a0e3408f83250afe06640e485f311960e5c295841d04ba0f8412188f9062e29ba138c59704e20e621f0cb2516421c44071802f0c4a1bdc58a85a51639072646583e1125a072420e8421113119ce11781c71f6d0f8604481c98392232c40883e10b2e247c1cc859b019a00342c38397071a005400b8a5902e608bc04141c9919620441f08597123e0e6451d859b0b3216342bf8393071a0e1442e83250eba106c41a895d019a3edc25e847301ce003433981c9058920d61cb838d0b220224060858702ea006c1cb838d04662b7411088348ebb0e5c1c68233070a0c942bf819916ae2df43d0817b0eba23b242ec597123e0e644658a3b0b1a15fc1cb838d070a0c94119885d10be108420d8b03161e2c9456d84bd062e299c110899c90bf0e341c28325184230743ae885e90bb0e5c1c682330b2e28ec1c2891f07320c943a287410e7e25743a48b990c361e8442e48118b2e247c1cc88cb147616642c6857f071a0e141f58007009a11dc19288e1083620444a684bc91c315fc1c2819916ae2df458c817b11c10e66027850b07d509c62c885870b32232c1ea80cb08020f642cd83990afe0e140ce8271029201dc798491f9196165c3a28591123e25244ad8089129a3c524aec7450e7e1d245cc861b0eb9256e465892d1292247c44c859711961084408894d8e922e624a4c91f0afe232c1ea85990b1a12f4741492d96ae1084580410b922a241c0858856923f232c2cb8b7316d9238661087410e7e1d7448b891d0d9a247a465c5971476166c1c683850f760c94465857f070a165c2cd87bb03323a9c51d8599072e0e4c1c6875d019a3edc79f88e10a560b8c1d6894904ba3dcc49649498b3601345c348e18b2e28ec2cd87bb019a3a9c470875c925b08bc49388e3834e0c5c4ae48e18b2e3a9c2cd85910b1a0e5c1c9838d070a23841e485a50b4e0b141178011001a0134024825d08d6249a470c59b13322384024880a91c3165c75385910b0e0e5c1c2840107d20004026825d0182249c01f81c108d5232e46588410afe0e142cb859b0f76066475385910b0e0e5c12e804d01420fa446bc0b50801232e2cb8ea7147611645ab8c2111321d3442fce9b0e861d042d485a71836217c607489980462faa420c94d108121764d089a30bc6266a40fc5e7103d211601d85c70079206e40d8405179520e65508b8e903717cc1e583a70b2215fc21586250b5a19343a287430e822a7454d865114162a9449681c10b551f2e3a287410b2215fc1cb8385086209743128a9d13c61f0453e85e9059119761cb838d046619744b0822104862bd23dfc397071a08cc20587a1106e023c4c2474d983a14ac60447478e021e5a234c7410e7e068c2718213061a230423443a7805a16b43a287410b2216342c383a707f20f243a385e70bd229ca3a3c7450e8229842f28a628dfb128422f46158bce27f21d3c74100ea1cfc1d389d1042625cc18684e308d31bb45f143a78b2215fc2158bdb04220b261cb838d04721e8c11782331ee63abc55842198d060e9a03acbe500462d32016c7450e7e16442bf807508d200b42ed861b0c3208e4201842d1ed208643df402d80ea00b42c8857f08562f6c2348bcd134e08e43a287430e8218945618f9f0bd208420c7c6490e821cfc2c3857f12b501d603a818f17c5075e3a1873f0e8d063e1d982c90e8a1cfc2ed861b075e126475384030472075c10c818f17ed0b265ed802d0766189475f8f190b7208e40f281df1ed9075e323869d005a0ecc30a81d704a22ff20ebc6251d7e0ebc78c85b9093208e40f2868f03be075c1648bb08c2b191c34e852b0c2a189460e469d873a3bba30ac39d0c8e14ac01683b30b72168c0f285db183a3afc78c8239047e2d92175c74d163108663a0873f042a27ec1e9418f8e821cfc10a89fb08c500b630a802d031e086403a83b317c6138c3a0873f0dda1a74175852b06460a3c5b384f317690bae175828f177e3acc3568bc485d716442c6857f075a0bac0098431075e369425c469d97620c8c14746158b5e00b42d683970726082c2da8745071a08bc4a483b30b22161c47183f912cd0bae3a2873f072e0e1421385db04ae186a0d3c39707260e341c2821d173d06961cb838d174a0a2400681d301db0114119402d805a0ecc2d7818f073a0ebc17583ad0806038c10c8545099601d43a287410e7e1cd42c8857f072e0e4c1c68385045e03b40ef81a7007a069405a84310be6186c2ed8c0315ae2e7c10e89c7131214841ad871d0fd61ee41f883ce834b0e341cb822f01c615143a287410e6a16442c383fd08d603044e3898910ba26b404a852106b6069421d800d0f722e943f586810e35) (ReplayFast.packedGroup 6 0x127c3b084051071130e01785f5138d127e095838d072e08bc03885910afe10ac5ed8587093e1e8c55f85e907f211fa24fc26717b504ae038812b179907260388bcc8257169c5ed8bd70b5201c43a287430e82161c2bf862502562f7c40d827115861ab45f0852b03922f4c5f1851109e22ae2138c5a917be16642cb87410e7e17a437b8be30dd2138c0d141c98e7e1d042cb85990dd2138c3a186a10a5612642318bd2825718942c880710b0e0fe42d385a90e8a1d0c2c6812b1512259c2da8a6107922f7c3a28743151216342c386ad039215bc24641c98e8a1d0c544864f150104ae3a287430e822a2c4b485b1151d04a61868a2880e3165c094812b071a0e5c11785a7037e163403885990e8a1cfc2c8857f17b62dcc30c84210792072425a898311ca05e65358be8825704a42cb812b16e62f6a095cbcb0252165c3a2873f0256186c5ed412b80e216640e48f6f02563b0c2f287450afe163403885990b2e072425a85e91506038c3a0873f02f2186421083d50dd22aac00f86cd164904ae09480710b2e1d1439f812b093e09c430d449f92961d042c6857f096a25944de42719d8604ae09582710b4e2f5a0e4c7430e7e16342bf8e928257165c3a2873f025605e430c861b080607241384219818a05ca0e4c597173216b42c8858d079207240fa85b2839300bc2cc87430e821cfc53b82190b622f844bc896282f304a45ed412b8252165c3a287410e7e05e430d89f5043a2e5c0958f6c82f316b42cc85970b2216345cc812b02f207741e488cc82f31d043a18745158600bc39f86a314561a1412f412b8b5a16442c683c903ea2332094c12900e22f4a094c12b0b2e05e431281c90bd60fbc094849f0b52130a24fc597025607240bc86250bd60fbc0948071093e130e235804907d6138c261449f8e821d0c3a28ac30b1a161c2468aa317be194c52d82b5142504a609481790c4a0ee407141c9825205e431280e30e2204ac37b81c9184616a412fc21d1739072631280e30d9a130a0bcc129025605e42d285a703921bdc10e8b9a839304a4017871117c201c44a581790b4a07245ad87490042127a0e4c5970e92072412f8b9907b300bc3a287411652279a12fc12b042e07242c385a50b1a01c424685f30b361d042c88397070a107412f89eb1dba296c20083d912d5072655f841d156105e6094839707260e341c281790c9a058c3888c130e922d443d64179825630442d48a52825704ac0bc8129025600bc37b81c8825701c40958bd28cab00540b280c301f9127e5db85a5177904ae095849f0252130c36685f08987166439f87431d921a8224fc1290b321cfc3a1812b0d4212642cb83ef13d21b2c3a08397071a0e141f5804f00920c94119877111821e6a095c1290256087c1dcc71117c1090660986250bd9087e07185e3005d04ae0958711005e1bdc0bc81c98b4a2f7a0bcc0e30c4a2f5a0b1c0e3005e189452f412b8936304c2f885a50dee308a094c73f0e8216642cb81290dd22f8a094c1790392138c03885990b2e1d0439f85870afe14543758a3502522ed418680710b360e5c1c9838d070a085410982390486088410e8b1315da2e4c026801703c60a440064129861a2f8409485a908c6084c252821d167504a618685f3098604a45bd893d16fe1d8c1dc85b703ca0ecc3a087430e8a2b0c23186550932284414488fa8253118c10a8461042604ac09484a5093e090c1208527043e088407887731dd6058c23e8bde8987169c1098271843a2e320bcc1c909c601c40bc8c0d1852118c2528b608393138c03885990e861cfc35084990392118c60641c98e861cfc2cc86a100e2165c2c6857f070a28d40bc84b703321d245cc8b3f00362c2420e81c7809a029a0bcc5990b2e1d0439f8a3080f7129423140718b2e16442c384c302f201c4027850b01960e640a48271080201dc6d24071839201c40e3894f0b2e28ec03881c70ce625bc1c2838d064a130c0bc88cb0e7e0e5c01785e30bca1bdc15289a507aa08bc119807b0b521ddc5bf4673838e165c51d81c9119614ac20e83e1048608520e3c59714760e141c68325098607242f988cb0b321d0439f839707263edc79f81c70a561074171825d07c2077c12181c1045e238c4c6898b0d9e2d840bd8b82838f16642cb8a3b070a0e341928fb7053a0724038862512de0c5c5bd85a711c606ec5b14071898605e40e488cb0b2e28ec1c6838500e20c9433983d5038e1d7440883171672008c5ba481182f201c42cb8a3b12de1d762cb8a3b070a0e3419280e3039217cc46583970a56107412e83e10486257c53741c781c61d143a187410b2216341cb838d14ae295451c85e9134208bc0df85a90b4e071c5018651184a30443888953184614ac1e4467382f201c43ae80cd0ce51d762cb8a3b070a0e340bc8071064a038c0e485f311961d141cb852b083a09741f0824312be275442389ec8ce7166423a859714760e141c68325039217cc465859b0b2216342c3857f0866013452e8fb680e3232c2cb85990b2216342c3857f009e142c0658399029209c423b841d097a1d242008b9900e2027a261c5970afe0e14339875d1022130c465859714761d143a08941106a142c1388937083a1b344b748358e8a1d044a0838d070a0c945c186cf1231204633981c90be6165c51d8741072e0e3440888351706))) (q (q (ReplayFast.packedGroup 6 0x39c0088f1c81cf07041ce80e6813716442c383fd179a1d14617809b13510ede29681530afe0e140cc811f027607041ce805302c21dbc3ee87030c9a193c32889430afe0e140cc819d00961d142c6858707260e3450a83b707c2005c24b82c5140a178c50643e19e2e07021dbc57f070a06640ce804b00060e9e05a807e85d716442c383f904590b263a0873f0a1a0c8c37642a580621d143a18756845b087c15240758e8a1d0403a89ab1382178c4df4075842e1d143a08e9100e904ee3a18745006204ec2e883c5038104ee09d8bcd0e8a1d042c88587072e0e341fc822d185e08cc15286cd13622a2c1e785f517b21e82116c5910b0e0fe45eb813b118200c401686cb0e82084c11681e50b76003c40f81c1073a0e341c28ba31e9508b65eb813b09c61b2c0e0839d071a0e143e48ba3064a068e023880a82772f3436585870afe068c28b8511027630ac61741a3979a0f445e681c303460c3430a41c3842617a436a41c19d1e00c41d389711752063e0188782829b1d143a089e7079e178c4f1414595620baa0a1c22115f103ee0f28a7481d700c4320869c80e30874767403994a2048446e403180e200e4018873f0b2e1d143a0859901d61bac601861b047208541088317044208745bb8aeb01f62e42075c73f0b2e0c343a2803100e725f430d40398072165c39f87450062186420185990c3608e45d38073034e0842039c0730b2e1d1439f80310c32100c4ee8b6f001e03aa01cc073002e00e42cb873f0e8a00c430c84030b322e9c5f1807302861d0410f8931028a2ae42f389d0828b01cc27b84f116de28b45e9414380e2166c2c3857f142e053428b40fb802e03ae2cd8928813717945404085824623ba03ac7450e8215c2039cc2f00731cfc2cb87451e8a00c601880750b2207d40e180710b32165c3a0873f0afe01cc21880390dd21bac042828f176213e45dd40858b36012c0a1800c8073166439f8743010a16342c880750b8e00c41e4807307521a84038857f086200e40fa8397070a096401b81c3037e19cc2cd809b001a3de404f409b8b2215fc218804b01361d7c3bf80ea80e700c403a808503ea0e5c1c28259006e2b4c03a80310386166c03980c9001a03ec2cc8597028903ee03a803100e207040fa85a901f60e5c1c28259037e19cc5ed83e1156203ac20589cf17b903ee04280750b1a171c2c8803100e207d41e48f330b2e14ac0c78499169d01ce2c68591010a01d42e3803107923ccc01c81f5072e0e1412c81c3037e19cc038859b0b32165c3a0873f0b0e0e340ba805100e6003423686e9064a1d7c3a988690592300a01cc03100ea163404285c70b2207d41c28039006e0f240e081c3037e16a433985990b0e0e4c1c6808101063cbc003817301f6123429582e3052d00c604280750b8e16442c683c9071a0e5c117808500ea00dc018867300e2166c5ed822d1e5e11ac13882f580963d32116c07100ea079404283b30b8e2f6c1168fa517f508b639f87410b32165c11686e90dd60c34271894717b508b61cb808500ea0e4c2e3820b0e92161c2bf80710a2e0e3403a80850b8e0e5c2d5822f006e19cc2c8858d045a0724041843102e63ccc07084b8845b0e341cb822f045a0ee43af42c98e8a1d043b3844081d703ac601408580e202145e642718b2215fc1cb83850862097449341c9801e2a5a042c0850b4e0e4c1c68397070a2e2410e846882570a943a289ad01cb17d41e7408597b62f5c3128397072602142d4859100e2161c1fc890b0e8a15fc1c6838501c603941fa8b8915d208740078a9708620974164884a81cb0e5c03887450b2215fc1c289ad08d6003c54b843104ba11fc3b089da810b2f5c0428bda81bb1d0c3a08a8f0bca26ba042cbdf00ea03740e0859100e2161c1fc81c3037e166c3a287430e8216342bf839707260e341c2862510360eb4218812b07ea09c45748a1315860114329800d010a2a8c072849682571d143a1874115162a243288a0681bb01c42c8857f02562e5c5cd8b9510360eb420184310b360e5c1c9838d070a099c1e7823907de0fd4570804501b904ae10e8eed00eb01d45ed85b5005e17dc24f8267039101d62da849f00ea0e8c03885990e8a1d0c3a0873f0b22161c5618a9d12f60bd409586810d420ea453988cd09961ae43e7867f076e0fe454543b788760eda095c7410e8a16d424f8a9d0e862b0c017807502561d742d28be10d062abc74488cd17ad1d763a087430e8a2b0c01785ab17c2176434183a9155d19ce0388a148b6b01d409587450e8619cc2da85aa8ce719cc24f81c90bc60f3a339c75d0392127c339475d81c6127c03a8bdb0eba0ee61dc8be28ebb16945eb858700e215fc29585110b321cfc3a186a101c61d743668be28ebb1d1454a83a912e919ce39f87410b32165c4bf44f98e7e1d042cb85990dd60c3437484e3128d11b603885990b2e1d0439f85870afe11b450b851302861baa24fcbdb00e21d143a085910b0e0fe427c82a5093e17d454544f98b2201c42c383f917b60724205812b0b1a15fc1cb8393071a0e141fa84f915d2011400780b51216020224fcbdb0b2201c42c383f9093e04ac1cb8393071a0e145c4859100e2161c1fc8745072e0e34117821d135916d61e285d88b673c2c3ca449f8bea278203ac071093e01d2261c7450e82130a24fc12b17b6) (ReplayFast.packedGroup 6 0x2f340e08bdb04a203ac5f0405180a204ec5e68393071a01a40368749027a02146178bc9002a005c0b0408580da1d2417581c1027a03ac1cb838504b216442c383f9179a2f6c7b6831904cd01b602880690276070401887450e8601b46148c250d5a1d5c60b406d979a19240428c2f002e01b2042c03103821a742c8858707f22f340428013021d02165e68397071a307404280170466050c0954085979a0e5c1c6822f04be04aa034c1c11d6618fc034852b027a01b65e6810f17c101a601887430e8216342c386750cee03d4247405180a20f8406680c900d101ae11c843480d3026c0348051010a04dc0e08bcd0e821cfc2c685870afe01ac28986ed0522075c25c8139026a3ccc03681e3080602643e0807e826f04ec1f08ba3142e052c5c180cd027630345e681c1029a126409b414d8fb22f3209bcad11e6504d60e0857f0b1a12e47998403179a0a3c1128b66813b231c4918121146d0216034805107c2026c0428a171746052c09a408580a20f8403380c9072e0e3411985910b0e0ff40e08bcd0e861d0439f858d0afe144c37680750522192435184b902723ccc27984030299019e0e0839d1d690146034809b05d60704018800700ce04dc028804b16a60214323869d18660272042c2eb179a021404e8b371da102761cb838d046616442bf83850862097404e8adb16320884138409d8b22161c1fe8bcd0f7e1972042c397071a08cc2c8858707fa07045e6857f070a0fd456d806315f203ac218825d0cba0b243cf4051872e0e3411985910b0e0ff43a0873f00a21bb4271808518661d143a0809d10761d143a084e90bca249409088c8813b266c44a812111dd02165e6843f07a101460358051051e0e5c1c682330b22161c1fe8007179a07041ce80310b1a15fc1c286490b461b9c03a81530336096404e8749097202145c0843f15be1a140878221034a2652042c459072e0e3411985910b0e0ff40ba8c33010905d61cb838d046616442c383fd179a1d143a08175043217a42f383cd153908663a28741087a249409188c883370e5c1c682330b22161c1fe807503822f340cd821909e614ac5204219872e0e3411985910b0e0ff403a8397071a08cc2c8858707fa07041ce803118660214235881d034a078a042c0851129066e2c8858707fa2f345be843f06320f3a0a9c397071a08cc2c8858707fa01d40e08bcd0e861cfc79986b50d42100c09c84f3029b10fc1e74139979a018c605413782a604d609d8afb179a1d9c2c3857f0a2e2e0c2c883fd072e0e341c28233064a01d41108133024e266a033c06902760114033806b14d904ce43888f3024a23b2035c1c100623b92033c045008e2f340e0806b00da019c1db406d80d60a3c0e085910afe10c4799858d08b212e43a4801b161101ae2c8857f086204ec0cd8bcc80cf011c1478045072e0e1412e85910afe10c4023809b05d62f34035806d121604cc09a80670bee053209acbcd0f962c245178b1482672f343a28761081617d418c8b0311fe228c1e68121128d01ae1cb838504ba16442bf84310b0e249c03583f9059101ae1cb838504ba16442bf8431179a258455f85e9079d01a604d82eb038200c42c885870afe0e5c1c68385027a04cc1998137158204e403580690a261164323869d0862097409a8175124e0b2410c8b0c85931d84752831882eb2f341db81c0826f0ccc04d82eb179a070401887410e7e161c1cb838d070a1bb409b817500d601a432480750d3a097409a84f305920f3418c83b784a21d3218cc7450ec226e2164c5910afe10c4586817b11e208663a0817b00ce17944974135872e0e1412e85910afe10c45e68b0316fa102c1218961124d04ce09e81c1073a1d0439f81350dda00342c3838d0266086209ac1c1073a161c2bf838d001a04d40b980c70a2508965648bb482a704ec5e685910b0e0e5c1c68047009608cc1fe80c10ece2bec592822111de20dc04683ce826302d401e409b8afe0e140cc819d009604ec04d83e101ce2f8a04dc13b17c616442c383f9013615fc1c28199033a012c0e0839d179a1d04098801511be054c617846b136104c62bf83850332004c5a580310e861d042c6858707260e34162863b0592260204dc57f070a06640ce804b01360cdc7bc813107c204ec5f180310e861d042c685870449026e2bf83850332067402580310e861d042c6858701363de41f08131027a089631d86770cea03d4164848e82a707041ce8397071a005446f8236826315fc1c281990e821cfc09e8153025e04c43764153827a15fc1c2819d1ef2066402583e1142a054c3278bde82a72f343a28397071a054c1128015185e08dc46485e5112908965e6815307260e340b0c2c51695054e00b8ebb185e231209ec13b17c5026e2bf83850332067402581c1073a16341c9809b023a00447ba409b8136004c2bf83850332067402581c1073a3de400640e78e821cfc09f813d0dd9026e2bf83850332067402583b7013616442c383fd0a5a047c175813b179a0e5c1c6823701ce1c0c3ea87dd0f0e1dbc0b083f502a60a74112832308d6266c1a88318844b04ec5d0815f844a06ea0a9c031107e04ec5a58c2481cf1d141c9838d0c9a194416280e7132617a450340e78bc617944c7409b8a5a054c08f813b03820e741cb838d019e237c0af82370ede1f74381864f0136)) (q (ReplayFast.packedGroup 6 0x18ec38643db8ac20dac39743d98c420f5613d8f1e879b0eb479982718aa609c21dcc9f30e050ede2788460876b14fc0bb439b802608140e74397802608140e8439389a212f21c6c4530c690e1600981f506650d1e12981e2820b0afc0824333839e0d040e843198672074a178c3ff0b0a0fea175c0131f090b3635186a909aa1b22164c33d00f90a962b08788851f142435a427189a6025a136c40b07a5099e17d821e84bf0da42af819c84830d8c0ce422d8ac615943104225880602a4051421f84fa0cec0174219835e06b400981f50075083e325847283af114c31741c189a2069e2ad8030834b1c8435041a18a120faa0cdc649053105061b18559028206620c7c2b70529061e324829682f3011405a800f039201fc1a3817282eb1a647de416389aa1b1a0b0c4b9091604720a9c34106763edc25c414d8ada15cc2ba86cf06a21e2a0a2c3090f65050e17886510d6d04ee2ae813a827b0294051855f06d22ada09dc36b0d3e1cba09cc63f05660a5209bc4e1023904d63048632825b3c7c319812b8e16176c089ca230e1904160b680f7802a03da075c65f068a168c2ed870a81cf14c429b8474805b00b416640e3805a372206ec02d1f91025e016826c80e700b40c34067805a1ed2032c02d1e4d00c60168594805f0e6c016c02d005e177c1cf80311d9900be01680670b3a1d1439f80970c362e640c780670b3a00b404b8b730c7e3a9c2108b6900ce1674016809716e6191431f806500e6230418687450e7e186c11c8ea70e861d0437b802f01c6039c1da8ac3157a08442f383d5042e0372073c0670b3a00b404b8b730c96019437b857f0b1a191425a863f1d4e10843a18741003e04145908b1309422aca071c067005a025c2ce8ea708422dcc0bc407380ce16743a2873f00e6025e033863f00ca039c017809701c600c43a2874301d617940b185d303ca084411f8bbd145e06dc5cd40f5853a06e2075c0e7005e1bdc03240e780ce19141dc8bda812f1bdc60d4085807224ea03cc123117d01d64eb89d90d9a274a036c04f073e0032033c067005a00c41cf85a30bba2f6a033c02d073e00c42d1806500ce230403686cd01c61794016822d07ae0f7403a8397071a02147598078810b01941cb838d02c628bc03cc22f0f46083a03ac22d0be600b41cf8397071a0e1412c8927108208cc03c8ba3001901b60328067118217cc0168397070a01b403a8259012e0f5c76e8217041d01d6032802f0e221d245f0406d80ca00bc38880671182138c2f9802d0e8a1d042c6857f047e17dc1218abf14ae2e8c0368749164210745f784bd155e11dc7b7406d805a051420e8b3f00462eb2033c5f300ca00b41cf80310e8a1d041cb83850b4601b403a874904b2019c7598085012e0f7c4f785f71571025e55f83d8810b019437b8b5b00422ef2033c5f3072e0e1403a874904b200c4016839f0b460e341178067124e087459d8021170901d60328031005a0e7c2d1806d0e220e5c1c68075045e097c03387a3010a1b3c10740858e82130c4db407580ca01b438885f3005a0e7c3a28741072e0e147598c230dee01d455c8edb07c60f7c55f83d904b228bc120800d002e050a03ac5f3005a1d041cb83850c4a17dc2fa8af3145e09644f383df13dd01b62f9802d0e7e0e5c1c6838501c600bc11685e507ae0f6c54c89c30ec208bc4f88eb304b228bc0b14067805a0f5c1ef807480cb25bc03282a5182d0196033859d00ca01b461286ad18521d24504406d80621d0c3a08eb30cee2e840d38a4280cb00b403385dd184218940324069883a0fb2033c02d16e63084312839f0062168c31f8645184a30a435680658b6e0ecc1d68ebf083a3c641218b24805b00b45a1405188fa1182016c13b03820e745e687450e861d0439a858d0b0e15fc1cb8393071a0144034821f07e20fcc042813d005a2acc56185e7139608cc117801701ce25140d0806507c2019c516894309720474340809701ca13240898aa7165e2a44248406580a200b43a1874101ce25140e0813d010a2acc1cb838d00d21d1456185e7139608cc0188bcf0d3a0e14022806500da09744248b19011627e2073c13d0e821d0c028802d072e0e3403487451586179c4e58233045e005c2bf8385033228f407383e0805b04f4042806907de01440e0839d00621d143a18397071a178c2f48aad138a2f3c119822f0d3a168c00b81b517ae2f6c016806d14e2011405a8e9f075201fc033812d014103962a8835d1e59025e3a287430e82025a042c13b010a2f8a04bc8670bc621aa042c085179a025c031409b86ba1c7204bc06903821264799805100621d0c3a085910afe0e5c1c686470d3a10c404b85e30bce272c1178233019a005c02283e0812f01a40e08051073a00c43a287430e820e5c1c68ac30b4617a44e280cd1d3e08ca042c4990276070404b849d0ade30340428c0a812f04ec24c809b03823ccc034821f0a922f341f983f507e201443a187410e6a16442bf87b90f621fac3a587170e3617cc1ba835d06b610c404480af012e178c4fc80991091025e3a28743127e025c421409b95ae2b54042c7430e7e3c3a034ca1500d1019e3a187410e7e16342c3857f179e019c28984b90dda0a443514067800e019a036c5f300a216442bf8397070a10c412e89a680d301443a28743151204f41168bcd01ca) (ReplayFast.packedGroup 6 0x2d6435e8f1f149a09cc222879682171b2c2c083830e5e1a04398858907161c2c0d4819f035a139c27a84ef06220ddc03c87390ce6048c260810b122a13143ca87a9095119ce0d481ab10f222ac45b810305d2131425487ab0ed2045a188c1a9035619ca042c0750b120e2c365870b035206ac04283110ce7049c09286d111150c46365858107061cbc3408731035e06ac2e583110ce613040918829088a10e445d860b116519ce1bb84cf05ee16241c586cb0e1601e439c84ef09ce06bc0cf81ab0b260e5405687b90b5a1f4478f86b70df21e5c2d98123105209cc45d45b3835e06a4417827312310c462c4838b0d961c2c03c83770b020e0c398872f0d0216cc18845cb835206ac48d8123117901e60d481ab00f116ce0d781ab0982048c1ac8829113e111430688ba898306bc0d4882f088a10e448c860b12210dde0d481ab035a2144091885686230dcc1bb84ef09ce067c26787b90fa21302042c6cb0b020e0c03a872f0d0216241c5870b035e06a40cf8593072a06b40428f1f0ce60c4448b883d14a221845278a4d0e720cdc17b84cf04e616cc3a787690f3206040be83158366055408a4311835e06a40cf8311062a03c40908939127620cc2e589368ce706bc0cf81ab035a22e446e88db1056215446c8311062a172e39c82f7099e09cc3cc85b38fa6130637b86b6810b1b2c2c0838300ea1cbc34087310b120e2c38581a9035616b40428311062a13042d988db024224e22d9c0f10d0206bc0cf81ab0e760bdc26786b90f8e1f3c3e9878514421e642d980ad0b9604842a7854b02fe20ac46788d505a6099430b869f1139172e2f981af035220cc2618265126e183447e45b38be606bc0d4852b024220cc2618439126e182c495452b8be606bc0d5882b098610e446c860b119d13062c4838b0d961c2c0d481ab06f21bec46e4379824214b449d40f1835206ac0d6885902422152056c73b05ee133c2d986b8810b17cc0d781a9033e06ac0d68917107a294445c8861149e1ce429682f7099e1ae43e787d11442130c526860b147e153c21c87b880eb16241c586cb0e1606bc0d4819f0356164c1ca81ad0eee1cdc042852b122e20f452888b910c2154429680f1098209ac139826f04ca1dc4526895500ea3e8c78f85cb0b9a183c5278a33147e133c221808d0f620de43a58155015913060d588b90b120e2c365870b14a214b419b81a9122e15441ae81ad10c206bc41e8737033e164c1ca84c10f321fb43e9871f0d0219cc5268f1f0b5a1b3452785c91466110c26687968d9b16241c586cb0e1629440d68861099e1bdc35d4673833e1e643e281ad10c206bc41e858f0722111426187970b5a133c3638a4e898306a448b855106ba06b443081af107a1cdc2c78391033e0bcc17482f705de255450c8a4f140219a452684450ce61b1c31786810d32291c38f8a4909823a2a339c5ad0b9e091451987c3099a1ee2334c593072a172c78f40f18b120e2c365870b035206ac3bb80850a5622e45288337122e15441ae81af107a1cdc2c983950be618cc52685f704e6111407880748b8b1ec43a580b081e306b443081af107a06a448b819f072a0e0c12c825d011203c450c81dd12aa0bcc0c8c0b10e960642078c10305d21dd40784085835206ac36986cf010914ae0d481ab0d9a01e603c891c88d30e2c1ca822e86130b7c32285db0e423bc4351852b09aa11a478082970006002c06680c503c607842d1824b061217140178f2101ae06bc25b8435007a0ea430c44698c8a0b7c2ed87210a561a8c7a08ef1060a1b9c23486e90642154c0f086730cd2168c1cf83a10a26078c2c4824b005d1b9e39082df0c8a1a8c33281e10ce70b7c32287210d463bc426a86c90bb611a4190852b068e17143db81fb0b4618640178f21073e0e742c9842c88d30b7c32286a309aa0a5414d8eab0dd61bcc00586650ce607842d185c508d114ae18e852b068a0a5236ac2f905c51ad62508ed28d3b11b401846838d063782342c0c50192158c0cc837d06fe0da41b182c505291a0e23e8d048cff032418d82988ce7154c25b44c7898e193c35b465f8e5e08ec399465d8abe0662317c3050cd61b2230ac3af08923cca2f4c3eb088e0fb22f3c2b70c7e19f22e3c39f01961eec285859d08ed16ee064829905f20a6a2dbc5df1f89099e1af81d304ce277a0e0c4470c8e039c32386b5038211d22dac5dd07d9165612c809e8b231c8430c458d856e277a2c3c1af035215fe20e80a08aeb1bdc2f845719efa1e422b7c3370e0514d631f82968a57192418e86ea87c311341f0451186020be40f044f9863600ba274c1470a6a05da11ac03b0082115413f423184620e2411a44cb871e0e1c17c82330395130e1398445048912fe17b84cf022e1dac05844bb897e15ec25d44b581160d64078449f873a0e7c224842c893b0bdc35b419d8aca0672248c4f508c111fe2ce81e303c20a5c14d836104ee0c04159802e88db136426883ae88d7146428b8555095e3cca234c6a90d4612b436444418af216142184229845208ac017443f86d6157434f8732887b013420e83e888773ccc30e861f0bb604ea21ac63718323c7a1ffc1f50026169c62883fb83a209a40f0836705f200b21f9c7090e1a15e429987330de50fc6299870a87c70bf40f043e184f2026406043df8af210021eec6ed0de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b426484c5099a133c4998935124224e40c8826b0eee0a941b9879904de09cc474834f126d0dce2c781a905e60bbc47489050cd60512152c58f072206a43f687df0e361a04362864d0cc6131a135c58f0b020e441c1869504471b1c32f86c4832306a43ff81ab06960d4448484e70eed04360d48085024206bc41987ff065603c403a8391033e06ac1c5810d11d209bc17982230eee064449b873d088a09ac1a5890909ce24e42d882a50f1e02cc06780d10eb2241478587790d761a1c32681b105890a96179826f035206ac1c5839500a601540aa8133023208dc3b281b10ef61a1a135c2f304de0dec152875b04d506460d781a91066067c2c983950c66182c260892b014a23f421c86a7069a2b2c0c8422381e20bcc0d781a9024220cc137832b033e164c1ca873706a20a943cc837b02aa1fb43ad80b30ad2111438e89370be618ca086c1a9010a04840d788330ffe03c403a819f03560e2c2c4810d081e0dcc17482f705de242449c89050cd224dc22284e70eee088c3408699126a152438d87eb0f720de4277c6650e19088e0d481ab02421ffc2738777035e20cc222832b0b1e0e440cf82230d8e3ef41bc893b0dda16b43268c270e061f6c3ee8a210f721c4c26144e78b1e16041c883830d2e1b1c32f8fbc881f0c4c20744c18b260e543068632881f0214090810d035e06a44198075033e06ac1c585930b120e54207826504e623f449b81350c660d3c2f9860f0c1a2484495877707ba110c2a6870b0e3a0de4745440f810a048408681af035220cc19580f100ea163c0cf87990f220dec3ef8f7d0eb60ca449084c1120a103c49c81450c9a19941bc84c78e0624ea207c085024206a4260890501e206bc419819f021a0cac3c88f7d06f61d6c1948921069e24dc3cc87df07161624207870d0ce212a449944c1833e0214090810d06561e447be889b01e112a60698118881f0214195812100ea06a40d5838b072a0de449d87030ca217944828bd102650d3e2c983950b9a3c7a194c44306230464135c155016504360d4873d0e7624dc3348938810b03c40d781a9033e06ac1c58589035a2214415834f010a2374386810d0cca198c45480f911a20c9c17780d509922b3415288910cd22364139826a854b09bc135c571023104362c4838b0356021446e870b0e1a18ec0d48885069e1fe40788593072a236c17b84cf021a3c7c46c826b0db20a9419388a90cde168a152c1ab035e20ac2228273099e0bdc39d864d033e1e643c6837b0fa63d5c3c0875b093a0a940d581af105606a4442818301610a962c083830d021ccc2f981ab035e20ac13981a9110a0c444508211054a0884467808d03650c4625a808b0042091a135c1ab035e20ac1ca8593010a237407888db05ee133c0868f1f11b209cc39d858907161c3432681a9110a0d3c03a819f0eee154418787990fda1f4c38e86250d7504360d588db0e7616241c5870b0e1a19340d48885069e06bc41587f9033e164c1ca85ad0476169435d86330fa62364139879906520c9c44b88a917a2174a04ec58107061b6431c865e810b06a40d58885069e06bc41580f10b261bd4196808511b60bdc267810d0dda02742d6831104d609941398897114223643068fa286231bd437684cf05ee1ce40d581af105606a44428581033e0e0c3cc878d0fa61e943e287810d721a0439985f30a563ba446c860b0c1a233c450854f011a103c0128246813b1bd417b84cf021a1bb439c81ab035e20ac2c0819f0b260e541c18f1f11b209cc222879906f61f4c3ad8f71013a1ae477486810be61cca04ec6f50dda06ac1ca85931e3e23642d788c30fbe1f4c0d7882b088a133c17b87390352221403a819f0bc6027418887030aee193c328818302fe06cc06d81148623133c2c785810b2616241c186ff093a1a0439983f908020f24024841b0b69043639c81ab035e20ac0d4888500ea16040cf8593072a0e0c086872f0eee154418885ad1e3e2364139862516690c460d481ab110a154439c81af1056067c18888d904e611143cc87970fa61bfc35d4311835206ac44285510e7206bc415819f0b260e5431985f30e3a1f9c3f587ed1e161e6435d82650dfe22843dc860f0872233a086c739035606bc41580750352067c2c98681021a16b435c87c70fa61f843cc826b04ca09cc44b88a111b23e8c30685f30e321dda086c68100ea1ce40d581af1056163c0d4819f0b2616241ca8f1f182a236431282730f321fb43e987190d6e131c3bb864d11a2123407fc645019a0a6c34f80fe810b0cb439c86f5035206ac442834f035e20ac07880750b1e0e440cf8593072a02143768777021a3c7c36386c9182a2364340864d0c4a09cc38c87e50fda1f5c3cc870305de1494454866b11a104360d581a9021a23642f185e5013a225c169c1af0b2616240d682d30b9e255c01d42d3835e0e2c1ca81ad008600f410389fe821b06bc0d6810b8cd2172402140858dea163c2c0839107060214399872f0d8a176c31d86f0810b0cb439c81a9035622141a781af105603c403a819f0b260e543408697115a040c1748b5f0e4218cc46c82730f1a1e1416940758b020e0c36580750e5e021434b869502160c5c0d481ad0b120e2c365870b035e067c0d58593072a245c41e8a51117221845248a190e7214b419b810d098a152c17483550dee) (ReplayFast.packedGroup 6 0x24541358776813b06a404287fb00ea06ac1c585930b120e5439e87370e722b6448c8777123a3c7c04e870c824706a404281ab10f21fec01c83770b1e0e4426484c5099a244c48a890d04d61ddc07985b3022a048c36386c90c5e1a643318903120e01e419880d105de0d5c3de412381e616cc0d48919022606bc4178395070616b42e788e705e602cc3ac875b0ef21f0c0f6824503aa17cc2fb825911f104560d481af105e06ac43c85930b12014c02b8401121d03ce2c9839501e5044e0d481af105e164c1ca84450886246448680f38b923c7a04dc039035206ac04288790a4606bc4178377033e164c1ca87b90aee1f743a787690136246478f86690b92239c486826f05e60ca204dc039035206ac04288790a4606bc417837700ea0e2c2c4827301361934386807901a7178c48781a9035e20bc06980f180a602ca069c5930b12100204dc1a9035621e41c585890ade247438686630cca244c48182ef0951021601c8377035e06a40cf81ab071616240d681230a8e20a406987770e6e03c445d8445010a1c2c38683dd0c9a177c04d85cb0cc6199445a88a701f2147426480d50f262cb43d384f30905026e2c4838b010a1c2c06983dd0bbe06ac01c81230b2603cc0d58039024603c445d85470352034c3bb8737035e20a42228377099e01d40cf87b90fd6253c04d40f38a3e0fe4458408581e606bc0d58039024620a407888bb088a09cc0d480d30eee1cdc042854706ee01d40cf80790dda148460f85e50bc6189444988b1182a0b4c2e582f7099e1e5c3dc87010fa21aea079c1af035600e4091882901e222ec22282730352034c3bb8737010a151c1bb80750b1e0e440cf838b0b1217cc38e87e90fd6288412285ad02161c2c03c85210f72133c2e580f30d91042e1c585890bb60f72079c64d0fca1f5c3f5819f0356148438187b906621324453866b116903c60d481ab01a61ddc39b8085035e00e409187f70a8e0ddc03a8593072a06b43198f1f0be616b4086871d00f21f9c3f587ed0a423c2c078810b0b9503c60d781ab1052067c17b84cf0d761ee438084390f3222cc132860f113d034e04281af035600e409188290fee151c03a858f072206a40cf8593072a034c45d86331e3e13043058605021a227c45980a501e201e4132808b08722c8c39c872104762c7c3628b1b0b961abc358874681a706ac01c81230fee0ddc03a858f0b020e441c180d301e6044c2e584e71156040c5af87210445044e0d781ab024620a444f84450e7a151c1bb819f099e044c3a88f57020212d2089c1ab0716162429088bf022a1c2a079c039024606ac0428581070603ca069c0850072048c2c081ab0706034c079c7330e621a0407985cb0226148445f81158db203c2089c03906ee133c17b81af0356048c414844504e61cf40428547033e0e2c2c48395015a1e5c3dc85b10fa2223c35b864d0e1a01e419a833117a2229a079c58107061ccc0d781ab024620a422282730e7a1fdc2a383770722067c1c58589072a139c13588ab116e040c17484c516aa18943d686bd0e1a2d64313807881a706bc0d581231052111439e87f70a8e0ddc0cf86130c2e22cc04680f101a6172c273826b115622dc08184c501e5034e26780d281e306ac3fb838b0b12148428e88bf116a0396168870c81a706bc0d58829088a09cc39e819f0b8902160d781ab0072048c41487f706ee06a41ba835d030205f41ac83550eee227c45584c109ce22ec2e58445097d00e60d481ab010a245c0728a4d00720d741ac87770982274a01cc1ab010a22e40d48917101e164c1ca80e5149a18cc78f810d00720cdc29685f3035a21840698a4f099e0bdc07881af107a01d40cf81130eee154438e87eb0fda1ee43cc843904ca28fc30789d28227164c1ca8633035e20f40d48917033e130430589d3147e09942a784390f2d026e2a8809a821b0e2c2c4812a81cb06b4042886101a6293c26782f701e206ac45c81af107a06a448b819f04e6111408680e502ae056c3c7410d835a21840d7883d0352245c0c0817d097d0396072844504e61e5c1bd815902ba1d6c7b881b302f60452072c273030a060c0bf837b0eb63dc418a40d381e2021440781ad10c206ac45c81af107a06a448b80750b1e0e440cf838b0b12064406982f305d20bbc4aa8a19140219a42738a4d0eee11142a8810d0e1a1b140a280390d0228cc29684cd01c904360d68861035622e40d48917033e19343358665148e00e429384c9077103c6042880f0352245c03a81ab0716164c2c483950e7a1cdc39c8ad9149a1ddc01c86d902263c7a069c085054a064407881ad10c206ac45c81af107a06a448b80750b1e0e440cf838b0b120e541bd8f1b0f221d6c7b881210fae1de451980d312aa0eec523810d0e1a1b2401c85ad0b9207bc52681b1088a1794059899f00a608da069c085054a064407881af107a01d433480d3088a2932152c80f0352245c0d5835d06aa1ddc2738a18832306ac04288b90352245c1c58589065e0cdc50084ef0071034e0d68861035622e40d7883d0352245c2c7819f06f63c6c7b887d7024228cc0a2810d148e149c26480d30f2e05fc08a41219ee21d6c2668328821b193433180390a5a1c0a078c1af107a09bc13989550cd22932042c075035e06a40cf81ab01e20214090832b0ffe20cc08685670ae6)) (q (ReplayFast.packedGroup 6 0x16240d68075007201e40938125109a209c04288870e7a09cc222808f013617cc04e877702160d44385871d11161f943f487e10a420cb43eb8a210ea21c0c12284cf0c9a16b43648888813b026c2f9808f035600e403c8127035e06a40928827010a221c222873d0fea067c1c58589013a02b426187c30f72148428e888b11021c2c38686d905a102b601c8079024e049404e809b011e06ac0d781a9104e0214443844504e61cf40d6884d00ea163c1c8819f071616241ca85ad015a1a04390870b1116148419685e50f261e543dc81330fae3c2c381864d0d92222417b85b102860dec4378875069606f443b82df041502b62d6809d035606bc0d48827088a09cc39e87f5035a21342c7858107220e2c2c483830e5e1b1c2ed888905ee02b405785210a3a222c0728880815f02740d581af0352209c22282730e7a067c3d8874b003602c2056c1ab035e06a441381ad109a067c2c98589022e1d947be874b0f2a02cc28f8053080221f204dc08f035600e403c8127035e06a40928827010a221c22282730e7a1fd40d6884d00ea163c1c8838b0b26162404d870d1116148419680ad0eee1bb41a88c1f0bc617d4312887d10fe305405784c5099a133c441887b11121b142e1869307f20f5c2d140af835206b40d5884d0b1e067c3a887970fc20ba417b871b10ee22243408fbc815b06ac01c8079024e06a4092858907161c344458521011e06bc4138085110e1114139873d0b02067c2c983830e661cc404e86410de21ec42ef874b0bc621f407883fc813b06ac0d487f5035a213426284cf110609ac444409b811e06ac01c8079024e06bc0d48125104e0214443844504e61cf43fa81ad109a01d40cf864d0136222c290832d0e061f743dc84c9098a133c4408883111219ac13588750eee0bbc0a6409b811e06ac01c8079024e06bc0d48125104e0214443844504e61cf43fa81ad109a067c1c585890e1618ec04d86650ce219bc44488810b460bdc267851d0db21ee43bb8351061e0dea04dc58907161c2c04781ab007201e409381af035204944138085110e09cc39e81ad109a01d40cf8593072a0e0c43a832705de026c3bb83dd06a2177c1bd87990eb61fb438e85f710e6097404481b300a60ff4119887d00b204ca04dc1ab035221d42c4838b0e1618ec0d78827088a1fd40d6884d0b02067c1c187330db21a042d182d10cc2220407c88890a3a035405686251665023e01c8079024e06ac0d481250fea16041c58589070615042a284ed09d6150c441877710fe023c39987310d3e1a6c09085df0b461bc4386866f0529023e0d5803900f2049409381a90fea0e2c2c4808f065a0c9c44588750e1a19bc075408f80f200e40938125035206ac2a287770a8621fc30b8873069a17cc0d6884d0fea1504441826b11120bdc0d78827010a221c222827300ea067c77485af10f60ea4091813b17e2078c0128bc0810b00e403c8125024e06a40d58593072a18cc04285450a861ddc305887e810b00e403c8127024a023c04281a903561fd42c983950c663c7c086888b065a148439c81af035a01d40cf87b90aee1f743be87690e06026c04e88890cd2010a04ec64d035206b40d5884d0b1e162417b864f0232062c440409b8c9a023c0d481ab0fea164c1ca86331e3e043444585ad035e209c0d6884d07220e2c079834f111221bc17b865104de1a1c43a81190362033c162408f835206b40d5884d099a133c43d80f31111021603c81a90072049c09281ab0fea164c1ca86331e3e0434445832d0e7217cc0d78827035a213403a819f0ad210e4221887f10f6044c30780f30eee21cc444835104ca0bdc59a4079807201d40d781a9033e06ac1c585930b120e541bb80850ff621e4417809d0136172c17b808f0ad2111421c8919122218cc089860f025a17cc3bb88f900f20d6c13283371669023e01c83770136172c26782f7013a06a40d5808510f2148c0d7882f00ea067c2c98395011e1ddc2a287b90aee1fac05786330be61c741ba80d2815f00e41bb809b0b96133c0cf81a90356021443c8523013a023c3bb85450255023e04e803906ee026c2e584cf035206ac04288790a46067c06885770e9e06bc41781451222055c26088f904ca023c08a80ae82af06a4042809d00720ddc04d85cb099e06ac43c8523033e0344095c57705ee06bc095882e828b027401c83770136172c26781a90356021443c8523033e03442bb82f7035e20bc089812b8b66034e3b4874f0621034601c809b0b9606a40d5808510f2148c3fd837700ea16041c58589072a0e0c2a084ed09d6150c48a89110226246406980d10c2204ac091870b0e5e305403c85e50d3616c409985a311ce06fc11741238e42048a095c1a90752106c48685af17f1048e2c785810979034626781a9035621e43fd8581071616241c187330e621a0434d81210bbe1bc42d1870d0cde19343368903093a244c0688f58824316042c9842b09622fd2069c085035200e42a18911022616cc2a0891506ee026c2e584cf05ee06bc41781ab10f21fec2c0838b0b2616241c185ad01a61ccc39886810d361ae43e88121121a0ea453c85df0c721c3437840d38b5a02142d981a9123200e40d7882f0ff617cc08684c300f21f0c3ad80d28227164c1ca860b0c65026e04e81a9010a1fec01c81ab0226048c04d85410a8a) (ReplayFast.packedGroup 6 0x3e9a1fdcc5103ee0fea276c51100590d961b2873289d7109c129843b068d0b0616081d289cf19f433a830502c5137e0108d7289073dcc2418268899b00846bb417d8bba05f2265cd8f003633d2264c01b198102b62ef80ac898f00846a244c5819234b2261c01d1a951306121886c897f007464c44b5821616aa259c62511a512b60fa8f7303c208e41458f3705d512a610085aa893b16940854425884a10540184495896610947994493803632ba244c55f0141120e10b8ec28903108c79944618a1e0faa222c66f0dd5110e2cb8007031d10e622c8062883f102c300437383ca0dcc0ef440f88063c62085c10b1f2d04f61d8842704a60d1c76c813d006e0eb2137c4ad04dd063e08a818e87ff006c65d40a7800e0ec41298347084e046405343fd8aca06620c7c43d083a063a030c02300c20e460668d5a80c3018401183911ab20d6c2798357036201441bd41798b06162c0bc43c9819a0f221c8c06107460e4406680c9004634ec69c8d2709e60f4c1e8840707ea01ac62041d78c62075c1438285007d0fde17f86c887230e8c011801f00d60e421f9c0c91b5906de09a81b70c5a18da1eec0231ab10f6605a834e848f1e0412342c9859205ca1d2c4f307a60e943ec43d78046352a1e6c5a91b250f260628d0e8777392c2d48dda80c303340308fa88773008c62241618ac60662030c02307720dec0b08c41019203142cb800719f234ac23e81550442118427183eb07de01821dcc02302c20e46620821b004a1e741088e2b1a8d0dee69a85a91ac10de639086f283cf079c3ce437784423a821bac36303310dce11c8f1885030a0478f435d88fa036a0b0c0cd02c23ea20e1c31703850d660118d2e85ef006c6ad4181803e06020bac21d0ed905861ac8597000e0bdc2d385a902c2008c6af8d5d1ac2189423e846109c60fb41f5840307de17f42f5870f0dee05d46b2416185ee16a41ac8597000e007c0118d61193a11f4210816086b70324695435980460d5e0628cf886ab02d403e434d83ea3b6217bc3a3003e01aa098c21d065101ae17b806b0192031409883310af215f40bcc3f902f104c603580c9018a0d342d28130869b01ac06285990d0a0d52098c003000e02d4098809f0ac606641be8381045e05ca098c0b500060d3422383f90b060d2c1e48253049a04c4240803e86ab0d542d540d581aa00fa1aac003000e02d404f834d088e0fe42c1834b0a7e093403e822f070e0474422434d816a000c0038e2103910d2e2bc8585085501ae06480070b2e0d2c16580c5019a01ac1a680c91ad2000c003841f043a008470a80b51d9e0b5416d8199013e0d460ee834f85de00ea1a6c06b019a3ea2084c2a31a9d03660118d8680d70b2c06480070b2e03642d281091c6201ac1a5c3ed016a0cc42ac80a080d7032410e8d57000e100c20f84211c6600847018ecf05b60664035433784f200ba084c0d902120b2a198c00706610cd616f86a4836f165c39083d9026904262d280070b2e04241f483ef036e008c6ae8d5f043a126a0dbc023043a00946a381b703ca3b62084c403084204242d280c90b32165c0118d5d1a56189478c82390bfa1c3c19a8463139a00942718d651a8e1bcc14881e2866b166424c84a11ac61a8435486ab05be16e40f38d468213008c6af40d9866a0b2c0628e351aae342c23e82a308be042406c4335866a16aa035c06b1e310cd60628003004a008c6a380b5040200ec0f082d505dd0cc605a8eaf01420cbe1b68198865b138c028432b87e63f1a14fc47d053d0ca616f8ece862b0b540f14311993a0c3e0108cc4833b06040ce42f799a20bce0118c9c85df047426f803e85d315e42c184b682e701f4040853f02e5082e2aa86b282173e9c10081df03c2042c10542d3888e0fe2152c003078a0102139c36f0d45099e1af826684d71664135426f87860eba135c4ab08da11ca0d3c3ed0bd2069a133c36103c509162bc857b092d08de239823708ed05be10081e081fb031c00a848902de03f2105c3a904160ea42ec844b0c1e18ca11bc52f092d088e25583c1075d083e19d8082841709ec2ec41ed819a07b20f7c0c503db0b7c14b41a5834a332a0e0c0cd052d06ce18b8e8c834b008465341a18a5e14dc1f5419f804232aa0cec17f198d064620d8f32831f0f341f641278a12049c0e083ec831714bc0184185999200846504183892a160c2494181804a06020bac0490b32165c0ba83ea8303008c64d417f8042327a0bec41b075a3ccc1f4827107d905d61fb85b682c32e2c1f6415d89c60fbc1f540e58b5203920adc35f09f1056626b816081c7011c07141578b52099a0a6c2fb099505162ed8ef88263003c09841438b52179a09bc64b1d0504d62ed8590826701342bf412d85fa0472095c2750269049e2ef81a0824b19040d241238c7e063a090c64b0c5102be1b280ae82330da432e4115809a161a089c3710339043610c83fe821713540ba40f9819a083a079c30b026d03c63258eaa81d7192c7db40e58c7e0adc0c78297061a000c53f40d5860e0472069c5390e15034628d85790a3102ce31f867a816309d412b40af8dca155c39840ad8c8e168a04ec643096211da04dc4210b69023e3888690810b06bc0d6803a80f313c41e840758b2616241fc4039807206a40d5814b16d500e62c78391035e06a40cf81ab0716))) (q (q (ReplayFast.packedGroup 6 0xe2c1938f33038b355c00d8cd0805b0dbc3168275005e0d2408a8ac7005a16440e2829505be0774153872d0666165c378464f863a00bc12c862d85aa18b2195c5970655102600184088557162c7834069809a01a20f7c2ab03de0b7c306829b0a96078a31cc0030c6f12c4236c47708e63ccc30a85550a5e11b401846358c8612c411b460586be074c0e882fb012d17fe26d812487ab0df41c48256851b0a241468fc681df006407742418e42176c1ea4149829209040a745898c3a162430c40598b32016423b45d18a1211d2222c5990b2e0a2422241a1826e06840d343fd81920a642dd802c86e30dc41fe45cf850a0bec01745958e42176c30d459386422a1c379458f8aaa10c22c4c36f0e5d16061af8096807300e431745718c7a122c562438d850a17341c644e18a6e113c018420f867a083a185c4e106161b122acc21d0442314a2a5c33906c200ba240cfbb044600c4257848089db165c7cd447f8da2084a232c4650cf911a66a48d5309423532219c4130061109622783ac83cf079c62343fb89e63af21cac6831bb50e2e03085a2870715642af813686f318942ff41fd83f207f401743378c82176c1bc420b88e6082c23b427b873a003c5b885a7040e037c50f8271878a00fa119c5df031d04d622484530269055e14d829704ce0ce401740398072055a114c03909d9087e01c8336843300e42e741af807209ea0d0c039034106b601c8432835700e42a541a980720fea0c5c0390849049e01c812682fb00e42b8415b807205f208ac0390451040601c815a81bb00e4138409b807211fa04bc039043d00b601c802c80eb00e406e40738072025a033c03900e5016e01c8066806300e4018402f807200ba02cc0391e66155430a847304d6062a02bc04d0135015620289dc807300e4119807480732d0410c8115168206bc0d581ad0072020c0d48ae70202015402c805700b6208a02cc1af035606b402a884f00b220820d4c1af0356020c57381a9070501560d581ad10a606bc0d6885b00aa20920d4c1af035206ac1c5887d00aa20c21c5c1af035206ac02d8059104d0e0e0d781a9035623bc4388057105908ce5a08219022b2d0408a8023178d086600d8b0a837f102c56440ed84361db2071c6050ba102161fa82210ae900e62348219007202145d580231679021601c802500422d1a01cc1af03520e2c1ca8383046600e402286350b2900e6071803901da11a404281bf1dca18dc58b408588d20e2c1ca8233002e021201cc581071616241c1803881c70e2c1ca80c90c7208cc234858f0b0206bc0d481ab0b26005c023857300fe038c7408b108c730324234858f0b0206bc0d481ab0716164c1ca801d175e08cc00b804700fe3a040714637803a2ee231ac1af0352109c05040ed87160e5431a80ed0c7100e61928517007118d631b8395070617cc12c81af0352027c31a46398c6a18de00e801b167918d657f8021160d159e2d385668c63191414b462f8c7e3ab2316c1f303c118a615b85a90165135e26b811c8c4f155c09b4611826e069c268855b0979183616f85f68c171c2438684fd0a72069a300c4bd046d058e363816309b611ca2fbc1e104ee078a2fac1f90492077a2f7c24b03be0a1421d45e98e120fc42c3870a8bcf186c211872e8bcb1ccc153855d026d178e18181c089af135c26e847283df19140f745cf89a214e401845cb8bb63ec22e4c31d033515362e48dbb0a9a397a2e4c5c91cd613dc6de45c989e613c46e1433786ce0cda22bc1df05c5030622b80c082af18fc15b81568b8b09f42f74177868605da2c3c4870b0d0aae16b82ab052d170e00585a1052e0a6417d80648b7318fc14c45b58b6a16e427984f51c8916e672784f71c7516d66dc8daf09e236b22d9c5b31b3636642788d968b673c0c27b84f51be110ce34e84328b63000c0e945438a86389c6d084f71c35150e2a184f509e2367a2a1c5431b51069e3258bb2834306840d345058896183c28241cd856e16a40e645af81e21b5407544e59c0e383423e8d06864f139425d4161813e058405142ed864e0bb20e0c64b038116b622b86348b231914324872c85db0bb43c640c1850e03020abc1570531161e31e847484f70d9c13d802e825707dc2d381cd025631420d3c4d1034d15fe1df841107590ed61de8c190ba10b0e2d2888c81df0b0c4ef407780ee03bc1da40f3889203ca056c39f015903a61cf80e88a370e7c28d43cd879a36d2093c5df024d07b632181ec88c3013c2304577801e3e32249c021092515ce1ce8e968ae301240be44eb89d63b6414284348adf09f41a482328adb10041f344518052028a099c02b02650f5609a862108a20f522b4c3c50bad0fee2d383fa8acf081c2b2c01303a10f867d383c5040200441f04551873e3daa0c7c04d031d11862ef84608a9f0b8412781e28a9b13d4733454b856e16340e9820504520c8416e812287c3077c1f0803e8a931574395454789e601ea2a2c4f11dc228922a1c4f31c3d150638a867a8a5b1ccc374452b803635f2293c55d0e61149627a8523862e1b5a290c41d1e65147e00d8d3e8a2b006c6a142a580363542079c5850afa113c28a83e681d3177c77c40df840e0f1406f80f30549037e10380e901be0a9228ec67b0cee1c14247451b8bbe3b32079c0f30bad14662138fa689f3126404744ef883a) (ReplayFast.packedGroup 6 0x3562164c06b005a0574164832d037e356420785ac865b00b400d815c859300b4121815c852300b40ae801d02e700b477a815c80fb00b400e815c80d700b40ae806100bb006c6ab402d80c201ac02e802d1bae16a471a807d019203146d5829f06ad01f61e4802d819201f424e802c814f37a46d9402d8cf600b40628356805b00b4035805d079a03346f483ba805b01ac03e85f5014e0f2c2cc85970c9a12d47b981f5049e0784066862d005a1024148802f042e04541a486eb0b6a05cc0288dae82e701ac0b98de90cd631920b9c76d1cad01f6196807d019a381a03ec32d00fa03246ce407d865a01ac0308de91c05017602e807d065a0334703806b0192367410e876d1c2210e47078495018a0d5c7518ac907da315203ec0c900ba029c03e8db3019a36bc1ad806b026201c46db82c7094a10e40478db880fb01ac06681b100fa04c4726821d021e1db4727407d80d603141ab84f307e6014406280c900ba166400180071ac201ec72c849505be078c7678217043631ac1988099059205cc03e834305290fce03584f302620fcc10e876d0887359403d8e5c87e7032402e80a7043a16642cb8ecf05220b5416d8fc70e0e17d4017432d865a1a7a1f6c40306610dce0108d2a865b0cb4010835a865b01ac0308021015337a46ab406b80d6110c6ac865d00d6110c1968dad0152022471f80c50d2a033471d835706e6031471f86950b32165c312821d00e217b43b682df05221bd47e38e4486e71a1c2d4837307d711f4720432d80d6110c19640a980d6110c054832d823e0fca188c5a91c8102a60358443014e38140108d5880d701842cc8597000e38b402e8dd70b52169c71a8e31019236ac1e480c506ae01ac719832d00ad01ae312805109c613d41f583ed1c720fbc20185eb180e17f202ec06100ba03246d5405d83620184044811f018a01ac1ab8c6102aa06c4044806b00c231846ab8007043600847018ecf00ba084416d80a9047205820aec06119a2001c24d815d0622334c2d6815b0806336411e8f18862301841888cd082bb03141ab80cd19aa057465b85a919b611f424d80c919620184668800706e633640ad86ae82bb033466a80c919620184668815d0d5f37a4669449b818a327434a830e862303240668cb11bd233520aec44302ba033466a415d800e056c2218cd90622031434a8c9d0b2e001c10e8ecf05be337403d815d09350c4622183108d4f006c1c843b3843a3e721b9c45f09320ebc79983b308060dcc7d246a3844219aa34fc02107210f2603083c88d2b1a5433d85a502161a4a34ac67b0b4a169c03086950216375a34ac67b02de19ec00d85a50d291a7624e867a8d2b0a2c08585a50b4e0d5c0308e3500d60a8c0668231030638bc2ac847d13210f260668e2e86af018468583570792343422186948793018468580c919fa37a41e4469b803a324a34ac01b19250b26001800705911a4e0308d568d0f32dc2218dd88d0b006c662436386c6027a33dc67b019a391a33dc0611c6219ec71e80c91e5119ee0308e31088619de66b801b1ab9193e00d8cd48b5b0eb42cb80071e660fb406e83e88913001c7998489065d08f611e85ad198908f611e82431c1518e627d80308c6319dc33e84db0e291746232829a8b270da40cc458185321814318439981960e620e2c2fb038906ae2d481aa81ef030c07b4419802a10622afc6470ba1037e2d380de8a6b0bec2c0452d818a14d21f8c33f07e11386321863889b31364270451d8c7614720d5c0170355135632485930a590ba635486a305d2193c2af84d5006119ce22586208ce31c8416645ad847e336222ac4d308aa00c22c1c23f1a21105e0508429082d128e1108ec6850f0a1c2d6446988d2160c70c84a31c49160e25284a71c2915ee7b2867c882f105c01843658aba0d920f6c1ed05be15ea170c553097a160c28b42d985c20b6401742ad855a0acc017445b801e15ca07fc50d08b62d2c1918f410ce22de4376836b0bb603fc2f2466f8bbe14241f2466d809a056a335c3f5093517ae31285ea8cd300bc08a82030395199602280b502c110660b28f108733142c027839907ce167420c841108ea11dc0a484d10a7600c2197c0a1065e028a331cd5b08fa33e2330c0010079197e0118e028cbb00847024651804232721f8c6df07e101de1a180768c9f15f42c584b68c2f15ec0e0456d809e140c2be85790ad91836281857d0af204dc2ad856c835b106420881ac8b6318bc38a86288b230a5c2bdc0f108cb0ce413385f708c914d615885c881ef059407b4285871e3e642cb84ed050a175a293c04d024d1196288802e886718f436f846488470b7c7a04385884610ca19ac2b90a690cae0628038854f033401c41c585c607c4017402d8c5a0dbc0e2802d049600bc2a5833b05d500b6016836f0b2218b415387310a4e1cb42bd82df066a188c36485a9056e16c431742a7838a0dbc327802d0dc61b6c13b860d03c20a3417541c586de18b40e28591005a0a9c15782b7005e0e1414d82df0e5a0cac134461399ba334c21c8cd48717006c6ac4385851617da153c2950532077420441c586de18b4125802f055e0a9c1b7862d049600bc157861304a6185c1c2829502763ccc0e2438586de18b4125802f0b320e120e2c29900160e2c0e242a78c26094c30b80eb0e4219247b187270016)) (q (ReplayFast.packedGroup 6 0xd3a301c10f1add14e66f48070882b16ac77243bd804a38b21b2c0211af10a1625783bc80eb14647d383c500e90046008804b02ca0e9a03ac4150c8e062c258807509fa161c29c8365050a13b21b2c6e906ca1bc22ffc4a10fb1163e21c8d62816f02dc01d450d804235ea274c02119f511ce32a8bf316090b9e274815081ff0b9c28680ff06460d142304433994a32ac5228ca881c303842b881870b5e0ae421940d589620352092cee50c8e12c40928647096218d42ff8472875712c404e863508e6162c2c783aa8bfb176c39086730b29111622280ea8bef191c2fb44098ab6102219bc7210c82176c19b85cb8dd614cc38645b7873a202a2c4caef05310126016804889270e7c0268f4880ef013c06480768787124c64b4077873e01dc0064073878601ca2b4ccb9026a32fa2aec0511bc112fe01084be89ab03147a442d18aba16da147c01d0ca101262af828f0c8e14242ef809d095e01220adc0ad005a0a3c2578509013a157c2ef839f09aa0b441a2404982b614e437880490dd105fe00e817e8a5f0c7401743738d8a3ef41828296869314bc3764285850a172a035c06b0cc901c61b9834905be01c46c94505808a25621b9c56906e509261248f9486e736ac1b98dad1b6e043c2a28db8821708047d6810b078a3e9c2d285050ba90f7e278807a86e736bc1a481ed1b5e36dc1b98589069236e406684010b221264163808f1b6604f41ef437386e636da2fbc4fd16b917c61c285ee830f0ae424581868b1336ac2b4c0231a55089e100856881373eec2c48223019a1004113809a8b1318f42c44573858e023a1dec031077a062a092c4730cce049206ac64501aa03e200ac0150ae517b630a8a8c88ff11fc1e845eb880a10ba23fc21d08fe17c22dcc35f064a0e1c171435986b236f21d7ccb31d3231220c5c18b075d0dce0878dac86930dcc6ce40939dfe024a150c3491dc509ee32282df081d09c60ef81e104720b1c3018edf011d06d615685b8818307940ef81e104720b1c15040958026081c7d3827b036a09c404a80c08bcf004c01c43f18c9616a415b862f01d60fc431841cd83ee0adc15381cd01d6005c5638c508ba3006415a85d0865b0b6c19645e59ec600ba0c5c18b0759164632585908bc712c420045d7848a1aca2e8c1c10c0a03aa2e7c1c101d60d7c17182fb05fa3e4a185cf930616175a2e4c6430c6d16262d288a489b713f42c340d58e42049426d83f6807b035401e41fb805e07ec1714503817607e401d4501832a028226cc0211ac5062e255818a87db0fb470244558ac21caa229c44b0c35113e71a8d0b0212375a20dc3bf00610fde35083f70d51034e19f80d28483013c285824107cd100632580cd08d90fa66bd8d750d5a35e21f2c5310a6e11c21ccc62518e909f613e8e28865f005c1c84241883a0e620c8c04d065e11541d6415b9f8a0d9454f40498092056a096c12d0bc604720adc4b106c904d602481350cda056c0c8849904820f7e695801b196109064e68cdf003635920adc04f02b508a600e8d5483e70b1414b40dd85360ce414b4049809203720bec5030c7103766ad81f3009304d420d85dd01ba0fa41f280490a0613ec1d6819109a612c40be84530b1103760c8841b075a12bc06e84d9034d07ce336864e82fb00c4200855307c904d609a800702b504d620d817d0bba0eb41f285010a0e064426980310cde04d425c40b1845202c20bec41b1f4e05f41d6819109a6113c0f9855f07be090425c41f3875a113c29b840083e307c40f9802e86a30b541a8409b8b4a18fc04d8fa105aa0b6c01782ad05320cfc33e45af857216e2293c0cd0a4d11162cb8649088a03c22d6c5970c920c8407880eb06d611162228aee87db38442788e0684130fb41044511838a072a233c71106f1035e26d80f88083055c16a802d0b32119c7b981f50026010406b82b5055e087c17740d785d62b1c14c403f877e0eb42268043007e0f3400880d685f30a6414d85af05f20df4162450f80423102233c02d0b36119a020cf7303ea010202cc02d00b1089e25784870061061e016859908ea169414c83f102c5024e156818680830004020803b012609e411340e38b2e038a230c64905361bc437685db087d0a46066837d07120c7414886ed0bb617921a2c0cd0c160d142e44077800600041918b4b08c2143c03b814e896b12844e643db82760f6a24dc597005e17bc12581df0b9e179a1edc3db1e651256158867e80b312c402c42ff801e0e420b1c0cd0c9611cc0e0867905fe1a640b1440f8ba20a5a204c39d1e550fce180854a87db0bec18081c082bb057467043e383fa077a1e6c02d0b320bf41818296879316a47aa4391873e25421bbceb900fd0d5e24585aa86930b7c0abc5f7005a16640ab8511052d0cc61fa8376830f17240c3832d85aa00ba148c64905361bc414c834505f200ba104c209005d05ce18b89e482bb006c6b440a981ae0c1c1f1407d803635b2035c239154100b6066807d005a05ca030c4991da500b6016815d0152018403582f7018a0d5c148832d1abe0d6c20d8d5909e601441bd83310262358a198c439085e3592054c40300c300b40ae801b00c20cc4349406186920d6c03080a886930cb41c84291805a057414886a6859300746a3429185220cb41ad4291852201ac164869c86230c446ec43318b5a) (ReplayFast.packedGroup 6 0x61404dc0cd0c9600fc0f68401081e33ac24c82c70276026c13c8ce5148a33a20f9c03f01c2092c066864b03f207b42078eff04d60b541a8803f01c207e415c824a81c307cc07043ab8036352a0f9c03f03da0cd401f824b03e6192c066840f080204ec04d835784f20b1c24c801b06ad0e1673c8a451cfd0d5e6ba8a451af107ce0f980cd0c9607b42078eff05aa09ac15c835189023e8427e802f068a0a4215cc41504d73b94135864b019a0ae42074335803635ea125c03f04963bdc01f83350309038601f801b0985024e20084ab01c204b40494335807e006c1d98d7685f32a4c61a42a5803a0a92167c02119590b160108d6484bb0074669424b87fe34e20fcccc903b232ea0f9c01b1a7207646a540d58ba2010406a414d8082120a071c0cd1ec6192c2e882b50b5a0a5c071814d038a3c8c22b41af85c607ca06ec5b901b906a6066864b05f1037614b80dd058a0dfc19240f9859e2912059c1370bae03e201fc03f01663272071c2b50032144414b409d89c2033401c80e3013903562e880cd0c960ad40908019052e0d7c1718387079a0c9407b814c81a707442e281d2817f16ac789403f803a00fa059c021007f10c432580cd02961724200840f09561c5401f80b3050a0adc2d880eb14ca1b7406940b3829610042558431019a172401f8187025a0354325840f058e126404980b31ac602fc2658cad0766351205fc08f1abd024e20084af0956033404984db03f200c41df80bf008502ce0a580d50c96033420782c7080212642e4801b19be33740478cd8807f052c32580cd081e0b5416d80b303523d8c0f881df043e120c00983510c96033420782db080212bc255852d0bee07f401f80308353052c06a864b019a103c16384010932172421881a9049610cc0d78a451a860ecc6c641af9b160ecc6a041a9816603342e48431035e043c67740b381aa052c32580cd081e0b6c20084ab079602cc0d485e1114a0d5c09680411ee60cd412e4357856a0484175833b064906a605983cb01aa052c32581a90bc20104452433f948a33cc0478cf681ab052c20084ab0c960334207843101aa09e415cc09309b617c213cc0cd0b92192c207840109561c5416a82db07b609e41c482b3086a03ac19f86310cf2165c243841284f317242f4802f093619d42f78487070903560a5864b019a103c16a82db08620e7406a89b30b56054e7a985e481ab192c0a580cd081e172416a82db080212bc25580b31ea600bc157815305d502ce0a5864b019a103c2e480b3058e100424c80d50296192c066840f058e100424c85c90497006c66e8a4519b50496017824b07c503566b18a451ac102be16a82db1ea6040401782af0531027606a84b101f2033404e864b073a0eac24283f70dc202bc77186590b55035625880f9019a0e742ed89b3024a03545938356830f122c2b884ab0c96061c13c82b90a8107de0a682e2839b30141e741af821e006c6c4405980b2120a060c6ad0e221a2c06084990f5e16f20d4c017145904ae2d3839d03ee088c31181df0352138432581cd0c5a168c1e483b50ba604ac15781ae81c7190c1ce846f09c212c42d380cd0ba200e431a83ab0d820f0407186a081bf005c01c409581be0e740098095001910c6085814a88270e1430c43f1819a0fc21f9c6450b0107ee2bc81fa879314a436143a9826a056a0f7c0c503dd03fe06480fe81c303340704335801e140a161c3a11d690a161d083c884d700b41354279818a0cd2136c27707e505de2558284813703342c882230b921004325809b0a5205da059c0b30295056627b852282971a146a34129980a0f42059c3cb016601c4094865d04be086406685910b920f6c20084ab0c96056404d83730295056627b815884bf330c00d8d448433100c4ee4129816604a433b41fb8a6608640d34129819a17242c883db080212ac325812901360dcc0bbc14b075205dc3078fc282ef0ea40ef81770b82181c452417789da186a0a5c3ad029616fc2e688a50c12077a0a5c43b0c3207742cb85d28253100425783cb07423e9c1d484310882112c23581a7029603342c882db05aa100425585c90c960dcc24b85d903f60ac409480ea8297178416140b3816619747d380cd0b220b6c16a840104be12bc25585c90c960f2c20183a90cd6112c0a582db05aa16920a5c25f06e617640fd831b0cfe0d0c534814a82b332dc1368dde8167175413c8401075203342c882d5095e12ac32583cb01660e1420984ff0c722d740d384d70a7605243778660816710041d484ab019a16442e4871505b60b5412f84af0c961104218844d0cce30ac0ac831b016607f401f41598c96033414c85af02ee135c330814681670b6c16a8289063602cc0fe8159008509e61d680cd0b220b6c16a840104be12bc255864b077e00c427f8b5d034e14ec0a581490636040400083e304f20d42333c5ab0bc222922eacfa7019a164416d82d50802097c25784ab0b92192c1e583a90cd6112c3338fbd0b4b16942ea81fb056619fa335c43100623e8427f8101005e05ac0a54667889617640f281fb01ea19fa32eccbd003634f232accb50c9f006c69945298d8a3ef4294464d819613fc2c34639808e032c2bc816909fe05222c4c6490b1118de01081d91a6918be0128e5e8c2b3a6461b460b9a36005464046059af605146bb44198832)))) (q (q (q (ReplayFast.packedGroup 6 0x12845128dd8820331b40768e5c81f33bdc16540a9843a0272051c10103690126026842104a6028c01481de80870444021803f1bad010e6ed86370be6012405480431bb203e432a842300e206fc65b40f98be6012405480dc8087376406e8dcf0bea0b7c2a78423008601c4682831d027213cc2ae40dd81f23762054c5f3059601241198086811f0e7415040499bb6012469a80211b9d012602483cb059614e402482cb019209ec0708d351bc6032413d84a51bca13c4388842f011e100c0838f33064e02a42a98864809303740248cb71bca13046c940dd8092032413d8d350992129406e840f058e006c0478cc281bb18fc1ca856a80930b2c024811f1bb2107424480dd006f10741d682df006e078208fc27b023237dc6fa80710b66148a08cc551031e148420e859d075a103c08c813280933764015c0c904f60e7417a841d075a00ac02440ff805a146a036c0c900d903e60878de281c7043c6f340dd9bca378c2928d9281ab069c1c98136817f142c23a847709a212f42ad856c816f0cf419240b384423e7204dc0231a89026627886d680eb0fd403c40599f2e05bc34c809a8093012c01f8f3301420654193403f8bc600fa021c2d903fa078201fc059007e192c06680b308da05dc04c8223009202541e280430a3201d470780bf016e143205fc585019a192c1b980dd035203fc18f8209035e17641c78632816f02cc066803f0c9611b40bb8fa7080629a42c34059816600fc32580cd08da05dc5ae84e30132016400a80491f4e0f1402184030b9e0a741e98df502be3212059c03f019a0e7405987cd0092053426c8e0e8167033401f845b009202fc70780b3009200840f38d88816700846a14059807e03341ce87cd01c60352024c059012a02dc08f81d5007e03341ce80590f9a004c0248da5054e154406a80b31c82356471e849901f102ce09b83f10165038e00c80e2816f047c0ea803f019a0e7402c87cd0026369402480d5004235946958c41025233e2024c03f002603341ce87cd01c63d8c153864b08da012425584fd068a04b4230832103ee0a5c154802f040602da08fc059007e033408f839d0f9a053400985511c09047e01f80cd073a01643e6814d002631546d28d9d023e03547088d07025313dc18b8eca823f016401f8da51b3a03341ce87cd18aa038c08f40ff819a012c27f831b02d6053a06ec0cd0c9603740d4405980b233b4066803f08b60334325850f01cf086c04ec7e30425016602c80990139010e1e28fa71f2e033401f845b0c2e08047d683e10312010a04ecfa70806033401f845b021607347024059819a00fc22d839d0462027405f8e05009a107409a852709aa092c073822100b2218c0d440e798ba313c62d8c5f0c4a1c44233821d139208e414380a2817f0334325803f017e0124026841d09f6039c1f3409d819a00fc22d839d079602fc04e84d50796373c62a83f5025201c407f847f1c2102761e580bf019a00fc22d804b00e20274094cc55023f0cc468340bf819a192c01f839d0802185c2fa84eb00920b5416d858503f600bc08f80bf09fa0a4208fc2ad090e058a04ec3cb019a00fc22d864b030e16ac04e804916ba138c094409d819a192c01f88a509d601242fb85e080b3016404e40e18a92115479940ad84063e0204ec63d007e013420e818f0a42165c257819109f6121c1f3853d09cd026e24e8226813313bc01f405981960162049c20104e1016631e864d009311b425784ab009200fa027c11f016a086424440438132010a024c41b031500fe049803f009e0f0c049804f00b200fe01f81350092024c0d28093009200fc09a82a480930124049809b013a32b40d98c9a813b024c187809b8036012404984c10451024e01f80cd01c20cbc0a6405980360074694404f807e04d428582410196013c2e383e5035a11c2027c03f009e032c120850b095612bc0a4853f006210442124049807e0164056803f026a11640244059807e177c59880e0807f038404a803f00b2178c675803f00b2024c0c28059013605f2049c03f00b2061401f805901c20274675812b0802185c6728499058e29140498ce880b3038404a805882a7004c1534059803a054c01f8e0501c200fc02c833482a700fc0ad81531c0a00fc20083570c2d054e01f815b01c2033477285ad075618b40a9415b807e056c1d5817d807e0384200861709320b1c0be8385011e1a3c73b86ad1cf505f62f0828482b700fc3408e0501c203347b1862d0802185c77f802f087e07140ef82750026073c0e582890889038606681f902b603842e48cc081c303840fc815b019a17240cf40e18bc607e40ad8ccd02b607e407080cd05fe0be20adc17d097e07e40be83a301c215a409a8cb50802056c30b84990ae6330a0bec1f90ca203840fc81f304be04d4066864b04f2100425584af0afe00c40be8b5d0b0e325467982ff165630c213cc0cd0c9609e436b84e3026e126404782c71ea20a5a13cc0cd0c960c3414d82c709f2100212fc0cd0c96333c200840f093212ac25782c704be09e40858cf084f304d419f85870afe00c212fc401095615fc0be41f9803a07e432780e103f20ea409a80cd0c9610042078499058e097c28f808f03da1452135c71104860de2125c5490c4e1caa0d0c50b009e06820fcc01b1dee0b220f9c3a901c3092c01f80e103e6) (ReplayFast.packedGroup 6 0x316400c801d085e100c15a81d3042e084c108876d061a08e42398eaf1961038e06c82c481c3009471c40dd80ea03647228e410032007466982b503a6085c2ba876d07de00446d6407581b203740d880e300ea393c1dd808518c901d6016859901b201d46358c6f09e203844f240758b4e165c06c80751ca608841fa86a3079e29ec72b40e3805a1664631843701c30c342fd40dd804a006415a81d3042e036400e82c50ca200846ab80dd0eda34aa067c729019d036600c80d881bb0e747b340d9818a192415a852d0cb20a5c18683210426085c0e582fb040600ba06ac115039d03463208670819f172c37940c18b2a17f414040b799ce128c616409d804a05fa04cc01d059d01660648058812700fc06a408f808a0e9a03dc03f0c210176062862a800f001c01340598646162202bc5dd0341015669d803f1a6d013e341845e809313c40284027804e32dc013801b1a69009e01380438c960334054402b8192068a013c02705e6007c013c02719a2009c01580490612010a024c027005633540248cdf026a15146694049826a184a015c027005633540248059005633540248cd919be024c66e404999be336466b804319ba1c440608cdb0c7e327403d84a509ea1a4465882c70192103a021ccdf05be09ec0f180c9047221b4658402b82621924309821d01fe0272013c05d05ee009c2a2802b026a0e2a013c02b026a0e7401380431526006c6f48c6f00e20d6c0d14043826a14aa015c02b00360ecc6b6402b821600ac32282df03c6078412d81e504ce03d414a402b804e006c6b18d651abe09ac6ae4027804e006c1d98d5e804f009c01b401580560122003c007002a04f40218641009e04c40f78056809f010c0988015000e08cc09e804f013637640618538809f09ec021cef7000e005411980dc802b00540278af7043a0ca473480070086043c72f4043811e010a027c043002a2bdc027802302623612027c08f000e008c0878d72804f00b400589b2802b005409880551c6e015402180c9002a001c04481d5009e009c25280ff00e21f647164027898a35ac5a28b49043a28a453a81bb0626009c0f482ec809f1a0402a8043018a00b4003851b01321294027844e8133180c6b340558086005404c813100a9026606484a1011e01c43ec83dc811f00b428d800680ab008c6b1404f849200b43248055049e0ab404781e105aa013a047c64903ba07fc297829480ab00b432481e308f60b6c145804f805e1c1c2bd4043800e005401bc649015100560038111002a002c01680c5008626cc6f5401584f637b4071839f009a01246f584d50085001e02a8015006e04f40628057000e03240388e4f1c7603b40278c64800f015400a80c9000d015e0218df880ab00dc57b80d902ea005401b80c906b100de02a813d006e015c2f0808e80af005402a8037027a015c03885b5018a110c04d80b7009e026205bce3f0a46390a04dc0431bbd00de02b8055002a001e003841d0a420eb426980f3091200dc25c85790aa6235c1f340578192005202ac01500aa032403882cb02ea04aa02ac01500560b2c064812b00aa38cc6d5831709ea1b5c0988e3680ab05d4011835a8057094c1a38057084217740e3813f045a164a00ac02b02fa026c02a8015027a061405b807104f60384068816f062e03e45498c8902ee322a05bc17d0136061403880d100aa04f46fe8df91be209ec07081771bf5015604d818502fa01c4067802b00aa094c1a38ed903ca0b6c33280b70f3a31ca05bc17d0136061403880cf0056015412983471db2079416d86650f3a0ee202ac0d904f6034402a85050b42103c25d82db0e5a02dc07d8e5e816f0c5c27b80b681f739cc73a8d730e22129c40c4055862e01544c38c7281f3261c63e405581da31f402a8c88819f2bdc04dc17d0056026c00a813d030a01c407c80fb1bd213d413d8015019e0c5c08c86d71526182a07dcde901f503e604d818502fa01c46f4817d013604f40c2811e813705f4015818501a209ec0808253068e3b6403882db0976026c332810702d603e40f2879d18f212940c341078292008c25a80ed188d026e25d807101a216cc04d81071bda2aa40c388170a09040613d817d030a0344080813300e204e427a827b062e056c05b8162827312d413d80231b1a17ac6bd413382fa09ec0c280710266153409c413384f604ca080c1111bda36546f585251bdd026618b81010132261c634411f823e37ca095c12b1c71061e18b84f5149214d42ac89ba82b713d413d831702b6058c0c3898718f1061e076815918ed056e13d815b01da12d42f58c8e82b70c5c25a8987190904e60ad8e70826704cc27985ff02710616249802a82fb05f40154049809215420bec04b1e9216842fa840f092a0cb204dc09b1bdd036606c8e6a81f72a4c64340f99526310a015c0f9027a00ac72480f9005603ec021417789ee0c5c38889dd042a100c2fc8239075a2aec1c681de81f709ec0bb80fb1c9905de22d816f9526323208cca93190900ae77b802a81f703ec138402b81f204f40218e0104f600ac6f9813d1bfe0f7c69f402b805604620b5ce671ce2151c6b841639cc21b5c732415b80f635c20a4c3a5026502de74c8045016a003c407837704ce02da09ccea91d0d04de05a800f069d04ce0118d7c825b02d4007803a8257008c6b241079bc6)) (q (ReplayFast.packedGroup 6 0x12c26a4031806202e420b4021800a0094010805480db005c02c85a9022a0b040794063819602fa02fc36704e5017602380b50852140202cc205057901260228354800b001402485df1bba063c1474051802e0352002c0050b4e040410380950026017404e83d901b100ae14582dd022a074a002c02b000a0adc2d480491a12192403a805d03aa004c080858d03a60074053861302f21b1c28e402b8092001402e8075056e01cc2d48649002606ac080858d03a615bc04b814314ca048c35f86970692123a002c02b00a202dc002402b80a200ac03a80051c7601740d883111a1a09747218ed308fa1bf424c83b11c590146015800500a2017c0248597005a3d8c02c81b1015a01b202fc02b021501663248f410646195c02c4051800a00ac03180130092017400e805f00a210e46894051805a166c0288ab5018231ac74c8cda81833b4c14f86b5093232c41d883ae80bf165c7a0805900be0b1c3878cdd19b61a3466b40638be600ac024807504a23932015c0050056018c05bc02d0b3638fc12e823f1f7e3a64631406380560014031806d805a166c02e858300da3efc30a4063800a00ac07f8063036202b60108d2b053e0dea031c0130b2e01247a0805900be10fc39185ed013900ae0248005005a3d8c3248337064200ac14b82d7005e080c00981cb04ea0302015c2a901a10016002804900560754056801300c6074c10b8ec7099902b6024802b000a02b400981d3042e02dc010858e816f012403a8ec704a23a12056c049005600140ea80638c92004c08081d303a2018c053cf3d04fa0df4171829480c704541158321016d0016031804900560014340801303a6085c76380210c09018e024802b000a051403180731696004c08081d3042e045407e8ec7014d018e015804900e601d400981d302020454002814500ba018c08c40738c920c8416e829480c701245a58013000a051406980e0800b001400583f28057012414e82af055201cc05680f3020a00ac02e850d06ca13a423e865b0ad60fa2015c049055e0aa405680f300560414039804900ea017406780631a25033e024807500c6014205bc5db019d00ae02482a9055e02b4079802b1e8102b607d8073053a017405b80ad020e36b408f8121024e0fac06d412799062f0c63f41219872128c68d411f9cfa128c6424107815a02dc07d8073009210e402e812100a3396402884f31b6d02b600982a9055e012402e8105015903f602e80fd1d8e34041fd8c3c81fb00947638c770662370205bc0fb00e60aa4157804900ba07540648f41064603f4083801d016e012c171836905cd041e024801300ea047c08341219a4a348c3518c3e823f0e7417a801d0c25041e21c802518f239bc3518e6c81fb3d0400982dd015b00bc10180c7015903ee02482af055203447728073053a017408380fb01fa009468b40fd9b5a0094638835d1cc503ee02e843901f6340c1d28d1881f703f455a80fa80e70aa402482af00e603cc082807509be042e085804900ea018a085c0751c99041632482dd020901ce02e810b055e05c4039807501c2046668e84a31875038603a801300ba00840eb8c4501c205546c08d831afe060c33184b280e7042c15482af009219242ed80d100e603cc19080ce80e70124772807500ba01cc031862e80e701cc645402b86d601642cf802a821701d4009801d004a00846b48ca3073a0bd2083c0491e820aa415781d50bb6034402c872905c5041639282cc81fb37341988c9081a30cdc14480d081c3128c6e240998b160472036c05d0d3501260248ddd01c202640248ddd01c2004c0368135003a33640d98cb081c3004c2a882c5026a00846af81b306b501260248013056e16a401c81d3042e0b14010876d06b50126024810501c203f4720805d00ea343402885b5008e03242db4049820a038407e804900ba3454278839d00ba01e401581c319f9012602480211ac1012602482c4820b03f4082805d1a1a3904070839d00ea004c00e805119a60bd42da410581c203f4082805d073a004c00e8c9305ea37a467e4105820a31ac72d839d0026007466d82f5025236d2082c075073a01240098051003a16d417a8cde81c303f41de805d01c2009468540e181c2009471a40e188fa0edc07040fd81fa041403a8e4b1c9e0e740158daf0b6a05ca082c0751c7603f41ce807500ba31946878e4f025236bc009801d05ea3352080c2a9072d03fe03a8c5881fb01d457e40fb853e313203ac02500e903e61b080f281ef069c122809281eb00fc30040f3805e045405640dd863e0a6a039ce751a3e0cc46e340698bbe1074034843d09c6141c0398e9d08c50366009820716e2159c199803b031a0c0c17740c7831a0d3a02fc02d0b363cea000c0011f7e0fd45728239044a017a041c0010006049a02ec05d02420ad40e0835f058e17442d3859701b2031c1d0801903aa020c74c80f301fa0c941c4810504560f540e581e500660e4410783f91f9a111c30e823d03b5020e02e8121061a00fc012843718c101d601f8d208077073c199818d0075017602e8019018a1544147405d80320cac06c801900ea03742cc802d056a0a5c14c835f01e60c94115816d020a072c02e84dd091a00cc29b808281e70ad42cc802d052e0a641af8019092a03dc1e6866881c7006415f822b03a5037606e807501c6) (ReplayFast.packedGroup 6 0x1a600180e680cf000c0514065800602a2030c003015d017e001827a80bb000c1054039800600e202dc00309ad016600187cc80ab000c2a8404f800608da004c00300110126001819a807b000c7b1403780063bfa007c00f00060e4201ac0030bcd00ce001832e803b00740274031800a3812016c003052500ae0018009016d006e0038dd0800700c40108d470cbe00cc01080c5019236746838d470006383c00d80351b9d000e01080031c2200ac62a80c51a0e03246ce802d006d000e064803300423674062802b18aa0334016800301da12446e784e5056e2f9c3b6403781d20cc4702402b8042351c0198021018a03240168d9d1a0e00446e78101012a00d4707826f005603943228021006603146838e0d0d920184352402b805a000c0154035894a3b4c22f8e0d08f2039431482c70d561a3a019c031019a00847034031819a12b4003401b8022381c01f865e8023351c0ba8e110362004401880231c0a380c034801a802300cc706863b015200b40118e0301d20042019c21d0212341c062876d006e3842018ce0f021e384200fc01f0139003606180470019006634786910ca61b4c22e40119bd23812004c0091d310036007800b801a0026007859b074202fc01881b1000a00241bf82e5040a026400c839b00b20e5c096818309ca0c1405888050fe2200440a8263099e07ac3be8f710036045a004c031000a0e8405f839d0b3e0e7c0368049097611a40088cc50012044c1b6800b04c2158c03a400b873a167c1cf88130c420152004c031000a0e8405f8011198a0e740248469097601b46a3800b0b36002400787fd02f600d44098091011a201c3f7807106ce202408187f30066073c03781471b3900d61d080bf006200146a38011198a0e7402484bb08d21ff40bd8009073e003c1558035085a127c05e8447007a01fc0b28d9c806b0e741cf8011055609841d08049097602fc018800508d21ff4662806d0702351c00585a10b3600242cf857d0aaa158440b808100e20d7c403861b1012022c08187ef0fe600d4019811d01de0c2c78f4011816a01b402e801106c2023a008c0b500da0174044839d074202fc0188005009211a425d8009073e014c757809f100e065c03585f300ca00442c5842a809301b40048073016a016c04f81930091016e03980b500da017401885a1073a00241cf825506de017c02d86a9040e0d2c033857680eb114c2164073874202fc0188005029501b62cd8031000a0e8405f800f00da0454079807300ea074c15f83d503061394402880d041a200a047c00b0b420a6a040c6f302a2150a03ac0310b36003c08a80f30102074a02dc0b50b3600c40048eaf0142016c1b680e301e501ce018859b001e045418c80f280e3166c01883a1017e0f5407c406b87420e7425d84690fde202413280ab06a6091c3aa4065873a0e7c13080b50012003c03a405b874202fc00480b51d5e02841b6807304b1004605a83a1017e16841ce80090b3e0e7c757809f0696158c21584b7088e0044024837106ea144c23486f30a86205a02ac0551c26102c70b4055881a101c70e4049874216841ce8009016a199404f805d06e20ba2018c02100620e8405f805a806301541cf803100e20e8405f804907020194332827503920fbc7ae8e0480cb01540248031074202fc1cf8e1b073a38541c0866504ea09340e48e2307de3eca024c00b0b4201ac14b804905fa0bec096404986be003c032802f06760122035c0b500120ce4035854b06c600ba035c303060204b202ac05500d502061a1804880d70e8405f839d1b22385202ac00b0b420a6c01883a1017e351c02a801b016a01ac02ec00900b901561d080bf073e00c40388055073a0e946e8405d86ce0da404f4055873a0e7c1d080bf00a900c61d080bf0062008402dccc5073a013a018c031074202fc004839f001e02d4757809f0806016c097808f07de00841e78e0480b701741c78031001202d404f81931d5e1684005839f001e0a64053816902ca0d3c02d82d30101029e0058009073e003c0a7808f0a620b4a02ec031001202d404f819300161684007805d053216ec01781670682012202ec031001202d404f800f063604bc1178048806302ec1c78387045e168405383a1017e0e3c12b825900ba02d42dd8009001e0204788853f025e00c408d812d04da170a05dc5a1014e0e8405f800f0176095c017831b02ce0ff402440bb801e09dc05d82750831029e1b380a6817f166c24180068037006c18740b98c5a087c0ef409b83ea18b404d81e105d6010416d8114816f043401340ad9f32035c36240978c5a07d404d8269056a025a053c0c901b90276179803f19a1026e0fa8564802b0054013409986060c1c0e8401980320aea04bc34f046a026413f40878a12191c01f84770abe134425e857905a1013e00f804e80eb027c2b1842b0b16112401e405f8b420dfc1b3836d06de017c05082cd0d521afc2044073871e09dc09b405587ae384a027c01b1a9100860ec8ddd00420014043804d073a135409a807280433774010804f00e600146ec8087073a0152039c0050135013e6ee8021000a3764002804f00ea043c039404f800a37640028087073a013c02acde900aa01c2027c005010e0ec424c804e80eb001404383b1093228942634073873a021c2138ed51dca08ec0db8de280ab))) (q (q (ReplayFast.packedGroup 5 0xa7c6d54003808e000a006c02500a6017c00687d90d1238da013c5a9090600960028e02801b36ac0068d0a8037000400d400f804238b40008e03000e003c01480130082025a011c64900c9007e31f8064803b008470c400d801a318200ac00100ea001a000c0870002192c30b801500c2000400a83a1004e3b64129804b05ea114400a800103da009c76c825307420bd400e808b01d60a740f2801f0372044200fc001002a015c013825303da3b641d082f5003a0e0c049808b01d6100c271829d03ca00fc0dc83d31bcd007602588ae802b185c16d800103da192c022801f002a009c76c8253004600940528283003a3eb478f861f02761cbc2ab8e82804b192c02e402380020e844d9801f004e3b6401184a8803f026c30b82db00020b541578124803b16142be85170125000600080f103821194015802500cd0006015804300020074000801f000a381401580711c15007e02a802a8003000400f80eb061a08044be81de803f0b6c16a800103da007c0138249005e00ac088864b053a0acc15880ad01ee01fc31981b903ca17641e3806b0aa6013a015c001011a00fc00f802b1f5a1564761401f821a000601f80870002007c71880370012027201bc03f03da38dc71980890486009c23380371c71000601f808703da007c000809d007631d463b807318f2090c2338c7b0072107c638403b803e000404e803b007e01f201dc00101660272000c087007e192c000806500763c32000c01f007e00047188e3918c2149c3518e2c8003021c00f83a1009a014417a801f007e38b40008c6080a3021c0f6801f007e38dc6d581591c5901360f6864b007e0134031860d00a2138c71b85231b5501460f68092803f007c7c783a10086016401d40438086044201dc62d0c96004c0fa809b008200ec15a805a806f18b403781ed002e00dc1a2803d022a07c402881cb0b2e0a340ab403983da149c041806d0072009a02ec07b00b901560098055003d022e1c181410125019e7c7808a8053004c02a401d807e0e8402c801c8047054c043802704a60c541a3802305b617d40334023811e00a41a680290122008c0028d46812300a4002803f1c06023c1a68028811f00a42d48483007e0072014c03f0052009c00ec01d033901ee01f82e100f501161c18198805300a402280871db2079401f808f1bae1e74630408f804634d43ce8c40810f3e3c04640298052021c046c021011700fc70140879f1e00a61a38ed904a60b0c16d802902c10206004828e80ff15f42c5806a80eb0ad404d4073873231da038c4050399002e683800d18a9000e001800a80df000c06f406d8006021a035c00301e9) (ReplayFast.packedGroup 3 0x1c6e7400b80020044703821d0032000c0058e0500ee38441098065061a191431f8d4f1c1e383414e84a1002e00b200cc0191c0a002e00880650c7e19246a78e0d1c220a8c042800a8033087409a80650b3a08440c7823c802f0b1c00c40118002381c0088d9c8007000c6908017003e006a00bc0010006001c6908e150036008c7088025002e086c706821300d20c34322815f003a0a7401682c708d20062011c0031a42008c00d40258102000400180071c05005e0008003000e315c0ec8c52801f0c340244003800a380c001814c801b0d3c15780b91ef5000e000800300120572001c00f001a009c00b80031c6a)) (q (ReplayFast.packedGroup 2 0x3404d4003802200240188005006631541108211005208f40c0800280130044002800f0012052a007c001000a31541108c0507960bc47038013006a003c68384e503060cc403c89a91b3a38445a5803d055206f4063400f8002001462a8221180a0f2c1e882b50426003c1f64003826a000a008c0010042) (ReplayFast.packedGroup 1 0x210002002c0014001800a000400340058362000e00180150022000c316801303ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29787 : (runProg 6 (evenMask 217) (s29787,get4 s29787 0) p29787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29787 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1025 68),Z5603,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6624,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7563,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z296,Z5066,Z296,Z296⟩,⟨(R u96 Z1242 96),Z5798,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u34 34),Z7012,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2999,Z7819,Z2999,Z2999⟩⟩,⟨⟨(R u3 Z517 3),Z5233,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1450 96),(R Z6108 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,Z7198,Z2329,Z2329⟩,(R u54 Z3176 54)⟩,⟨⟨Z738,Z5416,Z738,Z738⟩,⟨(R u96 Z1645 96),Z6344,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7379 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4733,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5679,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2019,Z6700,Z2019,Z2019⟩,⟨(R Z2839 u115 115),Z7612,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z5110,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1325,Z5837,Z1325,Z1325⟩,⟨Z2203,(R Z7060 u75 75),Z2203,Z2203⟩,(R Z3046 u115 115)⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R u89 Z1505 89),Z6164,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2351 48),Z7279,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3248⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5460,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6400,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z7416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4879,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u21 Z1163 21),Z5728,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2047 48),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R (R Z7745 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z403,Z5147,Z403,Z403⟩,⟨Z1351,Z5868,Z1351,Z1351⟩,⟨(R u48 Z2243 48),Z7093,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3086⟩,⟨⟨Z660,Z5308,Z660,Z660⟩,⟨(R u96 Z1556 96),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z7317 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z924,Z5501,Z924,Z924⟩,⟨Z1852,Z6446,Z1852,Z1852⟩,⟨Z2667,Z7457,Z2667,Z2667⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5007,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1200 u85 85),Z5757,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6992 u34 34) u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2983,Z7772,Z2983,Z2983⟩⟩,⟨⟨Z489,Z5188,Z489,Z489⟩,⟨Z1404,Z6046,Z1404,Z1404⟩,⟨(R u112 Z2287 112),Z7138,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3145⟩,⟨⟨Z695,Z5376,Z695,Z695⟩,⟨(R u96 Z1600 96),(R Z6292 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7359 u34 34) u75 75) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5561,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1912,(R (R Z6564 u34 34) u98 98),Z1912,Z1912⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7528 u34 34) u98 98),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1034 68),Z5624,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1991,Z6640,Z1991,Z1991⟩,⟨Z2817,(R (R Z7591 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨Z300,Z5070,Z300,Z300⟩,⟨(R u89 Z1281 89),Z5811,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2169,Z7018,Z2169,Z2169⟩,Z3018⟩,⟨⟨(R u3 Z521 3),Z5253,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1457 96),Z6120,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2338,Z7221,Z2338,Z2338⟩,(R Z3206 u118 118)⟩,⟨⟨Z742,Z5427,Z742,Z742⟩,⟨(R u96 Z1649 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7386 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4757,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1133,Z5702,Z1133,Z1133⟩,⟨Z2023,Z6712,Z2023,Z2023⟩,⟨(R u54 Z2853 54),Z7620,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z353,Z5122,Z353,Z353⟩,⟨(R u89 Z1335 89),Z5852,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2212,(R Z7065 u75 75),Z2212,Z2212⟩,(R Z3051 u115 115)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5284,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1521 32),Z6176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z7294 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3252⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5474,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,(R (R Z6412 u34 34) u98 98),Z1796,Z1796⟩,⟨(R u113 Z2557 113),Z7422,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4901,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5738,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z6937,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7750 u34 34) u98 98),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5161,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1369,Z5872,Z1369,Z1369⟩,⟨(R u48 Z2255 48),Z7099,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3104⟩,⟨⟨Z666,Z5323,Z666,Z666⟩,⟨(R u96 Z1560 96),(R Z6259 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),(R Z7323 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3333⟩,⟨⟨Z929,Z5505,Z929,Z929⟩,⟨(R Z1865 u98 98),(R (R Z6535 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2671,Z7475,Z2671,Z2671⟩,Z3859⟩⟩,⟨⟨⟨Z281,Z5053,Z281,Z281⟩,⟨(R u32 Z1212 32),Z5765,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2115,(R (R Z6997 u34 34) u98 98),Z2115,Z2115⟩,⟨Z2987,Z7780,Z2987,Z2987⟩⟩,⟨⟨Z497,Z5203,Z497,Z497⟩,⟨(R u32 Z1419 32),(R (R Z6064 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,Z7149,Z2306,Z2306⟩,Z3152⟩,⟨⟨Z706,Z5388,Z706,Z706⟩,⟨(R u96 Z1604 96),(R (R Z6309 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z7363 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3439⟩,⟨⟨Z1002,Z5565,Z1002,Z1002⟩,⟨Z1920,Z6580,Z1920,Z1920⟩,⟨(R u54 Z2754 54),Z7532,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4620,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5647,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2004,Z6664,Z2004,Z2004⟩,⟨Z2827,(R (R Z7596 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨Z320,Z5083,Z320,Z320⟩,⟨(R u89 Z1292 89),Z5815,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2185,Z7034,Z2185,Z2185⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z568,Z5260,Z568,Z568⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨Z2342,(R (R Z7253 u34 34) u98 98),Z2342,Z2342⟩,Z3222⟩,⟨⟨Z749,Z5436,Z749,Z749⟩,⟨(R u96 Z1653 96),Z6372,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z7398,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4775,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5707,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2027,Z6897,Z2027,Z2027⟩,⟨(R Z2888 u118 118),(R (R Z7735 u34 34) u98 98),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z378 u4 4),Z5139,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1339 89),Z5859,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2229,(R (R Z7072 u34 34) u98 98),Z2229,Z2229⟩,Z3056⟩,⟨⟨Z648,Z5291,Z648,Z648⟩,⟨(R u32 Z1532 32),Z6212,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7301 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3261⟩,⟨⟨Z883,Z5479,Z883,Z883⟩,⟨(R (R Z1817 u67 67) u115 115),Z6420,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2646,(R (R Z7447 u34 34) u98 98),Z2646,Z2646⟩,Z3758⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4910,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1192,Z5745,Z1192,Z1192⟩,⟨(R u112 Z2070 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R (R Z7755 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z471,Z5173,Z471,Z471⟩,⟨(R Z1381 u25 25),Z5930,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2269 112),(R (R Z7128 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3115⟩,⟨⟨Z670,Z5362,Z670,Z670⟩,⟨(R u32 Z1576 32),(R Z6270 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7328 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3340⟩,⟨⟨(R Z933 u81 81),Z5534,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6543 u34 34) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2675 u115 115),Z7492,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨Z288,Z5058,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5783,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,Z7001,Z2131,Z2131⟩,⟨Z2991,Z7796,Z2991,Z2991⟩⟩,⟨⟨Z503,Z5214,Z503,Z503⟩,⟨(R u32 Z1426 32),Z6078,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,Z7162,Z2312,Z2312⟩,Z3156⟩,⟨⟨Z718,Z5404,Z718,Z718⟩,⟨(R u96 Z1608 96),Z6313,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2465 48),(R Z7369 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3460⟩,⟨⟨Z1016,Z5580,Z1016,Z1016⟩,⟨(R u54 Z1927 54),Z6598,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7539,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5658,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2014,Z6689,Z2014,Z2014⟩,⟨(R Z2834 u115 115),Z7603,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z336,Z5098,Z336,Z336⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5831,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2189,(R Z7054 u75 75),Z2189,Z2189⟩,Z3035⟩,⟨⟨(R Z591 u4 4),Z5264,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1489 u25 25),Z6156,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2346,Z7263,Z2346,Z2346⟩,Z3233⟩,⟨⟨(R Z773 u75 75),Z5453,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1657 96),Z6389,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2508 113),Z7404,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4809,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1148,Z5721,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6909,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u68 Z386 68),Z5143,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u89 Z1343 89),Z5864,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R Z2238 u75 75),Z7086,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3077⟩,⟨⟨Z653,Z5304,Z653,Z653⟩,⟨(R u96 Z1546 96),(R Z6236 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R Z7312 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5487,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1840 u4 4) u34 34),Z6434,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7452 u34 34) u98 98),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4932,Z263,Z263⟩,⟨(R Z1196 u85 85),Z5749,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2083,Z6964,Z2083,Z2083⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7766 u34 34) u98 98),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5183,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1395,Z5951,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3133⟩,⟨⟨Z678,Z5370,Z678,Z678⟩,⟨(R u32 Z1580 32),(R Z6282 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩,⟨⟨(R u3 Z942 3),Z5541,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1901,(R (R Z6554 u34 34) u98 98),Z1901,Z1901⟩,⟨(R Z2679 u115 115),(R (R Z7523 u34 34) u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3875⟩⟩,⟨⟨⟨Z292,Z5062,Z292,Z292⟩,⟨(R u96 Z1235 96),Z5787,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z7007,Z2136,Z2136⟩,⟨Z2995,Z7807,Z2995,Z2995⟩⟩,⟨⟨Z508,Z5224,Z508,Z508⟩,⟨(R u96 Z1440 96),Z6096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,(R (R (R Z7178 u34 34) u75 75) u98 98),Z2318,Z2318⟩,Z3165⟩,⟨⟨Z724,Z5411,Z724,Z724⟩,⟨(R u32 Z1636 32),Z6324,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),(R Z7374 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨(R u68 Z1021 68),Z5584,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6606,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2797,Z7548,Z2797,Z2797⟩,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1027 68),Z5604,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1977,Z6628,Z1977,Z1977⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7588 u34 34) u98 98),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z297,Z5067,Z297,Z297⟩,⟨(R u96 Z1244 96),Z5803,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z7013,Z2159,Z2159⟩,⟨Z3005,Z7827,Z3005,Z3005⟩⟩,⟨⟨Z518,Z5236,Z518,Z518⟩,⟨(R u96 Z1451 96),Z6112,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,Z7200,Z2332,Z2332⟩,Z3181⟩,⟨⟨Z739,Z5417,Z739,Z739⟩,⟨(R u96 Z1646 96),Z6348,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z7380 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4736,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u54 Z1113 54),Z5692,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2020,Z6704,Z2020,Z2020⟩,⟨Z2840,Z7614,Z2840,Z2840⟩⟩,⟨⟨(R Z349 u67 67),Z5111,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1327,Z5848,Z1327,Z1327⟩,⟨Z2204,(R Z7061 u75 75),Z2204,Z2204⟩,(R Z3047 u115 115)⟩,⟨⟨Z622,Z5280,Z622,Z622⟩,⟨(R u89 Z1511 89),Z6166,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2352 48),Z7281,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3249⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R (R Z6409 u34 34) u98 98),Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7417,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4898,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u21 Z1164 21),Z5730,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2048 48),(R Z6923 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R (R Z7746 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z437 65),Z5152,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z5869,Z1353,Z1353⟩,⟨(R u48 Z2248 48),Z7094,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3099⟩,⟨⟨Z663,Z5309,Z663,Z663⟩,⟨(R u96 Z1557 96),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z7318 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z925,Z5502,Z925,Z925⟩,⟨(R u68 Z1853 68),Z6448,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z7460,Z2668,Z2668⟩,Z3831⟩⟩,⟨⟨⟨Z275,Z5028,Z275,Z275⟩,⟨(R u32 Z1206 32),Z5759,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6993 u34 34) u98 98),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2984,Z7773,Z2984,Z2984⟩⟩,⟨⟨Z491,Z5189,Z491,Z491⟩,⟨(R Z1411 u75 75),Z6048,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2295,Z7139,Z2295,Z2295⟩,Z3146⟩,⟨⟨Z697,Z5380,Z697,Z697⟩,⟨(R u96 Z1601 96),Z6296,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7360 u34 34) u75 75) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5562,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1917,(R (R Z6568 u34 34) u98 98),Z1917,Z1917⟩,⟨(R u54 Z2748 54),(R (R Z7529 u34 34) u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z5628,Z1037,Z1037⟩,⟨Z1993,Z6648,Z1993,Z1993⟩,⟨Z2821,(R (R Z7593 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z308,Z5071,Z308,Z308⟩,⟨(R u89 Z1283 89),Z5812,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2172,Z7020,Z2172,Z2172⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z522,Z5257,Z522,Z522⟩,⟨(R u96 Z1458 96),(R (R Z6130 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2339,(R (R Z7248 u34 34) u98 98),Z2339,Z2339⟩,(R Z3208 u118 118)⟩,⟨⟨Z743,Z5429,Z743,Z743⟩,⟨(R u96 Z1650 96),(R (R Z6363 u34 34) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7392 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4763,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1138,Z5703,Z1138,Z1138⟩,⟨Z2024,(R (R Z6891 u34 34) u98 98),Z2024,Z2024⟩,⟨Z2865,Z7627,Z2865,Z2865⟩⟩,⟨⟨(R Z374 u4 4),Z5127,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u89 Z1336 89),Z5853,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2217,(R Z7066 u75 75),Z2217,Z2217⟩,Z3052⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5287,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1522 32),(R (R Z6196 u34 34) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7297 u34 34) u75 75) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3258⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5476,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u115 115),Z6414,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z7444 u34 34) u98 98),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4903,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1181,Z5739,Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z6940,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7751 u34 34) u98 98),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u65 Z450 65),Z5163,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5883,Z1370,Z1370⟩,⟨(R u48 Z2259 48),Z7103,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3105⟩,⟨⟨Z667,Z5353,Z667,Z667⟩,⟨(R u32 Z1573 32),(R Z6260 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z7324 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3335⟩,⟨⟨(R Z930 u81 81),Z5506,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1871,(R (R Z6536 u34 34) u98 98),Z1871,Z1871⟩,⟨Z2672,Z7476,Z2672,Z2672⟩,Z3860⟩⟩,⟨⟨⟨Z282,Z5054,Z282,Z282⟩,⟨(R u32 Z1215 32),Z5775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,(R (R Z6998 u34 34) u98 98),Z2121,Z2121⟩,⟨Z2988,Z7781,Z2988,Z2988⟩⟩,⟨⟨Z498,Z5208,Z498,Z498⟩,⟨(R u32 Z1420 32),Z6072,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2308,Z7150,Z2308,Z2308⟩,Z3153⟩,⟨⟨Z707,Z5389,Z707,Z707⟩,⟨(R u96 Z1605 96),(R (R Z6310 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2460 48),(R Z7364 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3451⟩,⟨⟨(R Z1010 u4 4),Z5570,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1922,Z6588,Z1922,Z1922⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7535,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4628,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5648,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2009,Z6668,Z2009,Z2009⟩,⟨Z2828,Z7597,Z2828,Z2828⟩⟩,⟨⟨Z329,Z5091,Z329,Z329⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5816,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2186 u98 98),(R (R Z7043 u34 34) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3028⟩,⟨⟨Z569,Z5261,Z569,Z569⟩,⟨(R u21 Z1480 21),Z6144,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2343,(R (R Z7255 u34 34) u98 98),Z2343,Z2343⟩,Z3228⟩,⟨⟨Z764,Z5439,Z764,Z764⟩,⟨(R u96 Z1654 96),Z6376,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7401 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4779,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5712,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2028,Z6898,Z2028,Z2028⟩,⟨(R Z2890 u118 118),(R (R Z7737 u34 34) u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z379 u4 4),Z5140,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u89 Z1340 89),Z5860,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2232,Z7073,Z2232,Z2232⟩,Z3060⟩,⟨⟨Z650,Z5293,Z650,Z650⟩,⟨(R u32 Z1533 32),Z6218,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z7307 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3262⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨Z1818,Z6421,Z1818,Z1818⟩,⟨Z2647,(R (R Z7449 u34 34) u98 98),Z2647,Z2647⟩,Z3759⟩⟩,⟨⟨⟨Z247,Z4912,Z247,Z247⟩,⟨Z1193,Z5746,Z1193,Z1193⟩,⟨(R u112 Z2073 112),Z6950,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R Z7758 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z472,Z5174,Z472,Z472⟩,⟨(R Z1383 u25 25),Z5942,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3121⟩,⟨⟨Z671,Z5363,Z671,Z671⟩,⟨(R u32 Z1577 32),(R Z6272 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),(R Z7330 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3341⟩,⟨⟨(R Z934 u81 81),Z5537,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6544 u34 34) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2676 u115 115),Z7495,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3864⟩⟩,⟨⟨⟨Z289,Z5059,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5784,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,Z7002,Z2133,Z2133⟩,⟨Z2992,Z7799,Z2992,Z2992⟩⟩,⟨⟨Z504,Z5217,Z504,Z504⟩,⟨(R u32 Z1430 32),Z6080,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,Z7167,Z2313,Z2313⟩,Z3157⟩,⟨⟨Z720,Z5405,Z720,Z720⟩,⟨(R u32 Z1628 32),Z6315,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z7370 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3462⟩,⟨⟨Z1017,Z5581,Z1017,Z1017⟩,⟨(R u54 Z1932 54),Z6600,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2787,Z7542,Z2787,Z2787⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4716,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u21 Z1101 21),Z5668,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2015,Z6692,Z2015,Z2015⟩,⟨(R Z2835 u115 115),Z7605,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z341,Z5100,Z341,Z341⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5832,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2192,(R Z7055 u75 75),Z2192,Z2192⟩,Z3037⟩,⟨⟨(R u68 Z611 68),Z5265,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u89 Z1498 89),Z6158,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2347,Z7268,Z2347,Z2347⟩,Z3234⟩,⟨⟨Z774,Z5455,Z774,Z774⟩,⟨(R u96 Z1658 96),Z6392,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2509 113),Z7410,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z4848,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u21 Z1152 21),Z5723,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2041 48),Z6910,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),(R (R Z7741 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u68 Z391 68),Z5144,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1347,Z5865,Z1347,Z1347⟩,⟨(R Z2239 u75 75),Z7087,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3078⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨(R u96 Z1547 96),(R Z6240 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7313 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5494,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1843 u4 4),Z6436,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7453,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3763⟩⟩,⟨⟨⟨Z267,Z4957,Z267,Z267⟩,⟨(R Z1197 u85 85),Z5750,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2084,Z6965,Z2084,Z2084⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7767 u34 34) u98 98),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5184,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1397 89),Z6032,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2280 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3135⟩,⟨⟨Z679,Z5371,Z679,Z679⟩,⟨(R u32 Z1581 32),(R Z6284 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5555,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1905,(R (R Z6556 u34 34) u98 98),Z1905,Z1905⟩,⟨(R u113 Z2718 113),(R (R Z7524 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3877⟩⟩,⟨⟨⟨Z293,Z5063,Z293,Z293⟩,⟨(R u96 Z1236 96),Z5788,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2140,Z7008,Z2140,Z2140⟩,⟨Z2996,Z7812,Z2996,Z2996⟩⟩,⟨⟨Z509,Z5227,Z509,Z509⟩,⟨(R u96 Z1444 96),Z6100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2326,(R Z7180 u75 75),Z2326,Z2326⟩,(R u54 Z3166 54)⟩,⟨⟨Z735,Z5413,Z735,Z735⟩,⟨(R u32 Z1642 32),Z6328,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7375 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩,⟨⟨Z1022,Z5585,Z1022,Z1022⟩,⟨(R (R Z1973 u98 98) u118 118),Z6608,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2807,Z7550,Z2807,Z2807⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4396,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1029 68),Z5618,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1989,Z6632,Z1989,Z1989⟩,⟨Z2815,(R (R Z7589 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z298,Z5068,Z298,Z298⟩,⟨(R u96 Z1245 96),Z5807,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2166,Z7014,Z2166,Z2166⟩,⟨Z3006,Z7828,Z3006,Z3006⟩⟩,⟨⟨Z519,Z5242,Z519,Z519⟩,⟨(R u96 Z1452 96),Z6116,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R (R Z7205 u34 34) u98 98),Z2333,Z2333⟩,Z3190⟩,⟨⟨Z740,Z5422,Z740,Z740⟩,⟨(R u96 Z1647 96),Z6352,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z7381 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4742,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u54 Z1114 54),Z5697,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2021,Z6708,Z2021,Z2021⟩,⟨(R u54 Z2841 54),Z7616,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z351 u67 67),Z5114,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1329 u25 25),Z5849,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2205,(R Z7062 u75 75),Z2205,Z2205⟩,(R Z3049 u115 115)⟩,⟨⟨Z628,Z5281,Z628,Z628⟩,⟨(R Z1516 u85 85),Z6168,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2360 48),Z7288,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3250⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5463,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1783 3),(R (R Z6410 u34 34) u98 98),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2550 113),Z7419,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4899,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5731,Z1167,Z1167⟩,⟨(R u48 Z2050 48),(R Z6925 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7747 u34 34) u98 98),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5158,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨Z1359,Z5870,Z1359,Z1359⟩,⟨(R u48 Z2249 48),(R (R Z7097 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3101⟩,⟨⟨Z664,Z5310,Z664,Z664⟩,⟨(R u96 Z1558 96),(R Z6257 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z7319 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z926,Z5503,Z926,Z926⟩,⟨(R u68 Z1854 68),(R (R Z6533 u34 34) u98 98),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z7470,Z2669,Z2669⟩,Z3832⟩⟩,⟨⟨⟨Z276,Z5050,Z276,Z276⟩,⟨(R u32 Z1209 32),Z5760,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R Z6994 u34 34) u98 98),Z2110,Z2110⟩,⟨Z2985,Z7774,Z2985,Z2985⟩⟩,⟨⟨Z492,Z5192,Z492,Z492⟩,⟨Z1413,Z6052,Z1413,Z1413⟩,⟨Z2300,Z7146,Z2300,Z2300⟩,Z3147⟩,⟨⟨Z702,Z5381,Z702,Z702⟩,⟨(R u96 Z1602 96),Z6297,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3436⟩,⟨⟨Z989,Z5563,Z989,Z989⟩,⟨Z1918,Z6572,Z1918,Z1918⟩,⟨(R u54 Z2749 54),(R (R Z7530 u34 34) u98 98),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4528,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u21 Z1044 21),Z5634,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1996,Z6652,Z1996,Z1996⟩,⟨Z2822,(R (R Z7594 u34 34) u98 98),Z2822,Z2822⟩⟩,⟨⟨Z309,Z5072,Z309,Z309⟩,⟨(R u89 Z1284 89),Z5813,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2183 u98 98),Z7021,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z531,Z5258,Z531,Z531⟩,⟨Z1466,(R (R Z6132 u34 34) u98 98),Z1466,Z1466⟩,⟨Z2340,(R (R Z7249 u34 34) u98 98),Z2340,Z2340⟩,(R Z3210 u118 118)⟩,⟨⟨Z747,Z5430,Z747,Z747⟩,⟨(R u96 Z1651 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7393 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4769,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1142 u85 85),Z5704,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2025,Z6893,Z2025,Z2025⟩,⟨Z2876,(R (R Z7733 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z375 u4 4),Z5133,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u89 Z1337 89),Z5857,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2223,(R Z7067 u75 75),Z2223,Z2223⟩,Z3054⟩,⟨⟨Z645,Z5288,Z645,Z645⟩,⟨(R u32 Z1523 32),Z6202,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z7298 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3259⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5477,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6416,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2628,(R (R Z7445 u34 34) u98 98),Z2628,Z2628⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4904,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5743,Z1184,Z1184⟩,⟨(R u112 Z2065 112),Z6944,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R (R Z7752 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5164,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1378,Z5887,Z1378,Z1378⟩,⟨(R u48 Z2260 48),Z7105,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3108⟩,⟨⟨Z668,Z5359,Z668,Z668⟩,⟨(R u32 Z1574 32),(R Z6264 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R Z7325 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3337⟩,⟨⟨(R Z931 u81 81),Z5508,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1873,(R (R Z6540 u34 34) u98 98),Z1873,Z1873⟩,⟨Z2673,Z7486,Z2673,Z2673⟩,Z3861⟩⟩,⟨⟨⟨Z283,Z5056,Z283,Z283⟩,⟨(R u32 Z1216 32),Z5776,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2122,(R (R Z6999 u34 34) u98 98),Z2122,Z2122⟩,⟨Z2989,Z7785,Z2989,Z2989⟩⟩,⟨⟨Z501,Z5211,Z501,Z501⟩,⟨(R u32 Z1424 32),Z6074,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,Z3154⟩,⟨⟨Z714,Z5393,Z714,Z714⟩,⟨(R u96 Z1606 96),(R (R Z6311 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z7366 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩,⟨⟨(R Z1014 u4 4),Z5577,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1923,Z6592,Z1923,Z1923⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7537,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4664,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5649,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2010,Z6670,Z2010,Z2010⟩,⟨Z2829,Z7598,Z2829,Z2829⟩⟩,⟨⟨Z330,Z5093,Z330,Z330⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5828,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2187 u98 98),Z7049,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3031⟩,⟨⟨Z588,Z5262,Z588,Z588⟩,⟨Z1482,Z6148,Z1482,Z1482⟩,⟨Z2344,(R (R Z7256 u34 34) u98 98),Z2344,Z2344⟩,Z3229⟩,⟨⟨Z765,Z5445,Z765,Z765⟩,⟨(R u96 Z1655 96),Z6380,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z7402,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4802,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5713,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2029,Z6899,Z2029,Z2029⟩,⟨Z2891,(R (R Z7738 u34 34) u98 98),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z380 68),Z5141,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u89 Z1341 89),Z5862,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2236,Z7082,Z2236,Z2236⟩,Z3061⟩,⟨⟨Z651,Z5298,Z651,Z651⟩,⟨(R u32 Z1534 32),Z6224,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3264⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5484,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1824,Z6424,Z1824,Z1824⟩,⟨Z2648,(R (R Z7450 u34 34) u98 98),Z2648,Z2648⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4916,Z261,Z261⟩,⟨Z1194,Z5747,Z1194,Z1194⟩,⟨(R u112 Z2074 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R (R Z7763 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z475,Z5178,Z475,Z475⟩,⟨(R u89 Z1388 89),Z5946,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2274 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z676,Z5368,Z676,Z676⟩,⟨(R u32 Z1578 32),(R Z6278 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R Z7331 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3392⟩,⟨⟨Z936,Z5538,Z936,Z936⟩,⟨Z1899,(R (R Z6546 u34 34) u98 98),Z1899,Z1899⟩,⟨(R Z2677 u115 115),Z7497,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3873⟩⟩,⟨⟨⟨Z290,Z5060,Z290,Z290⟩,⟨(R u96 Z1229 96),Z5785,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,Z7003,Z2134,Z2134⟩,⟨Z2993,Z7801,Z2993,Z2993⟩⟩,⟨⟨Z505,Z5220,Z505,Z505⟩,⟨(R u32 Z1431 32),Z6088,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,Z7169,Z2314,Z2314⟩,Z3158⟩,⟨⟨Z721,Z5408,Z721,Z721⟩,⟨(R u32 Z1629 32),Z6316,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2467 48),(R Z7371 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3465⟩,⟨⟨(R u68 Z1018 68),Z5582,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u54 Z1934 54),Z6602,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2795,Z7544,Z2795,Z2795⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4720,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5669,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2016,Z6696,Z2016,Z2016⟩,⟨(R Z2836 u115 115),Z7608,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z342,Z5103,Z342,Z342⟩,⟨Z1307,Z5833,Z1307,Z1307⟩,⟨Z2193,(R (R (R Z7058 u34 34) u75 75) u98 98),Z2193,Z2193⟩,Z3041⟩,⟨⟨(R Z614 u75 75),Z5266,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u89 Z1499 89),Z6160,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2349 48),Z7274,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3235⟩,⟨⟨(R Z775 u75 75),Z5458,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6396,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4854,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u21 Z1160 21),Z5724,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2044 48),Z6913,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),(R (R Z7742 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u68 Z392 68),Z5145,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1348,Z5866,Z1348,Z1348⟩,⟨(R Z2240 u75 75),Z7089,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3080⟩,⟨⟨Z656,Z5306,Z656,Z656⟩,⟨(R u96 Z1548 96),(R Z6242 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7314 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z920,Z5497,Z920,Z920⟩,⟨Z1850,Z6440,Z1850,Z1850⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7454,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4962,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1198 u85 85),Z5751,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6967,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2978,(R (R Z7768 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z486,Z5185,Z486,Z486⟩,⟨(R u89 Z1399 89),(R Z6040 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2281 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3140⟩,⟨⟨Z680,Z5372,Z680,Z680⟩,⟨(R u32 Z1582 32),(R Z6288 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7356 u34 34) u75 75) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩,⟨⟨Z967,Z5557,Z967,Z967⟩,⟨Z1907,(R (R Z6558 u34 34) u98 98),Z1907,Z1907⟩,⟨(R u113 Z2719 113),(R (R Z7525 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩⟩,⟨⟨⟨Z294,Z5064,Z294,Z294⟩,⟨(R u96 Z1238 96),Z5792,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,Z7009,Z2146,Z2146⟩,⟨Z2997,Z7813,Z2997,Z2997⟩⟩,⟨⟨Z510,Z5230,Z510,Z510⟩,⟨(R u96 Z1445 96),Z6104,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,(R (R Z7192 u34 34) u98 98),Z2327,Z2327⟩,(R u54 Z3167 54)⟩,⟨⟨Z736,Z5414,Z736,Z736⟩,⟨(R u96 Z1643 96),Z6336,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7376 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩,⟨⟨(R u68 Z1023 68),Z5586,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1974 u118 118),Z6616,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7551,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1031 68),Z5621,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1990,Z6637,Z1990,Z1990⟩,⟨Z2816,(R (R Z7590 u34 34) u98 98),Z2816,Z2816⟩⟩,⟨⟨Z299,Z5069,Z299,Z299⟩,⟨(R u96 Z1247 96),Z5809,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,Z7015,Z2168,Z2168⟩,⟨Z3009,Z7851,Z3009,Z3009⟩⟩,⟨⟨(R u3 Z520 3),Z5247,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1456 96),Z6118,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R (R Z7217 u34 34) u98 98),Z2335,Z2335⟩,Z3191⟩,⟨⟨Z741,Z5423,Z741,Z741⟩,⟨(R u96 Z1648 96),(R (R Z6361 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R Z7382 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3589⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u4 4),Z4751,(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R u54 Z1115 54),Z5698,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z2022,Z6710,Z2022,Z2022⟩,⟨(R u54 Z2852 54),Z7617,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R Z352 u67 67),Z5116,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1333,Z5850,Z1333,Z1333⟩,⟨Z2209,(R Z7064 u75 75),Z2209,Z2209⟩,(R Z3050 u115 115)⟩,⟨⟨Z634,Z5283,Z634,Z634⟩,⟨(R u32 Z1520 32),(R Z6172 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z7293 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3251⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5473,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6411 u34 34) u98 98),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2552 113),Z7420,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4900,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1173,Z5733,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R Z6930 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),(R (R Z7748 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z441 65),Z5160,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5871,Z1360,Z1360⟩,⟨(R u48 Z2254 48),Z7098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3103⟩,⟨⟨Z665,Z5312,Z665,Z665⟩,⟨(R u96 Z1559 96),(R Z6258 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3331⟩,⟨⟨Z927,Z5504,Z927,Z927⟩,⟨(R u68 Z1864 68),(R (R Z6534 u34 34) u98 98),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2670,Z7472,Z2670,Z2670⟩,Z3858⟩⟩,⟨⟨⟨Z277,Z5051,Z277,Z277⟩,⟨(R u32 Z1210 32),Z5764,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R (R Z6995 u34 34) u98 98),Z2113,Z2113⟩,⟨Z2986,Z7775,Z2986,Z2986⟩⟩,⟨⟨Z495,Z5197,Z495,Z495⟩,⟨(R u32 Z1414 32),(R (R Z6062 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2305,Z7148,Z2305,Z2305⟩,Z3151⟩,⟨⟨Z705,Z5386,Z705,Z705⟩,⟨(R u96 Z1603 96),Z6300,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R Z7362 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3437⟩,⟨⟨Z993,Z5564,Z993,Z993⟩,⟨Z1919,Z6576,Z1919,Z1919⟩,⟨(R u54 Z2750 54),Z7531,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4536,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5643,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2002,Z6660,Z2002,Z2002⟩,⟨Z2823,(R (R Z7595 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z310,Z5077,Z310,Z310⟩,⟨(R u89 Z1286 89),Z5814,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2184 u98 98),Z7032,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5259,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u21 Z1474 21),Z6136,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2341,(R (R Z7250 u34 34) u98 98),Z2341,Z2341⟩,Z3211⟩,⟨⟨Z748,Z5434,Z748,Z748⟩,⟨(R u96 Z1652 96),Z6368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7394 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4773,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5706,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2026,Z6895,Z2026,Z2026⟩,⟨(R Z2887 u118 118),(R (R Z7734 u34 34) u98 98),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z377,Z5137,Z377,Z377⟩,⟨(R u89 Z1338 89),Z5858,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2226,Z7069,Z2226,Z2226⟩,Z3055⟩,⟨⟨Z647,Z5290,Z647,Z647⟩,⟨(R u32 Z1531 32),Z6208,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z7300 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3260⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6418,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2645,(R (R Z7446 u34 34) u98 98),Z2645,Z2645⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4906,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1191,Z5744,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z6946,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R (R Z7753 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z459,Z5167,Z459,Z459⟩,⟨Z1380,(R (R Z5914 u34 34) u98 98),Z1380,Z1380⟩,⟨(R u48 Z2261 48),Z7106,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3109⟩,⟨⟨Z669,Z5360,Z669,Z669⟩,⟨(R u32 Z1575 32),(R Z6268 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R Z7326 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3339⟩,⟨⟨(R Z932 u81 81),Z5513,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6541 u34 34) u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2674,(R (R Z7491 u34 34) u98 98),Z2674,Z2674⟩,Z3862⟩⟩,⟨⟨⟨Z287,Z5057,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,(R (R Z7000 u34 34) u98 98),Z2130,Z2130⟩,⟨Z2990,Z7792,Z2990,Z2990⟩⟩,⟨⟨Z502,Z5213,Z502,Z502⟩,⟨(R u32 Z1425 32),Z6076,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,Z7161,Z2311,Z2311⟩,Z3155⟩,⟨⟨Z715,Z5394,Z715,Z715⟩,⟨(R u96 Z1607 96),(R (R Z6312 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R Z7368 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456⟩,⟨⟨(R Z1015 u4 4),Z5579,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7538,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5652,Z1095,Z1095⟩,⟨Z2013,Z6672,Z2013,Z2013⟩,⟨Z2833,Z7601,Z2833,Z2833⟩⟩,⟨⟨Z335,Z5097,Z335,Z335⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5830,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2188 u98 98),(R Z7053 u75 75),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3032⟩,⟨⟨(R Z590 u4 4),Z5263,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u21 Z1486 21),Z6154,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2345,Z7257,Z2345,Z2345⟩,Z3232⟩,⟨⟨Z770,Z5450,Z770,Z770⟩,⟨(R u96 Z1656 96),Z6388,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2507 113),Z7403,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4804,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1147 u118 118),Z5720,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2038 48),(R (R Z6907 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u118 118),(R (R Z7739 u34 34) u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u68 Z385 68),Z5142,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1342 89),Z5863,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2237 u75 75),(R (R Z7085 u34 34) u98 98),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3075⟩,⟨⟨Z652,Z5303,Z652,Z652⟩,⟨(R u32 Z1535 32),Z6228,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z7311 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5486,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1839 u34 34),Z6428,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7451 u34 34) u98 98),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4926,Z262,Z262⟩,⟨(R Z1195 u85 85),Z5748,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2076 112),Z6962,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7765 u34 34) u98 98),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z478,Z5179,Z478,Z478⟩,⟨(R u89 Z1390 89),Z5950,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),(R (R Z7131 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z677,Z5369,Z677,Z677⟩,⟨(R u32 Z1579 32),(R Z6280 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩,⟨⟨Z941,Z5540,Z941,Z941⟩,⟨Z1900,(R (R Z6548 u34 34) u98 98),Z1900,Z1900⟩,⟨(R Z2678 u115 115),(R (R Z7522 u34 34) u98 98),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3874⟩⟩,⟨⟨⟨Z291,Z5061,Z291,Z291⟩,⟨(R u96 Z1232 96),Z5786,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,Z7005,Z2135,Z2135⟩,⟨Z2994,Z7804,Z2994,Z2994⟩⟩,⟨⟨Z506,Z5221,Z506,Z506⟩,⟨(R u32 Z1432 32),Z6092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,Z7171,Z2315,Z2315⟩,(R u54 Z3163 54)⟩,⟨⟨Z723,Z5410,Z723,Z723⟩,⟨(R u32 Z1631 32),Z6320,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2471 48),(R Z7373 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩,⟨⟨Z1019,Z5583,Z1019,Z1019⟩,⟨Z1959,Z6604,Z1959,Z1959⟩,⟨Z2796,Z7545,Z2796,Z2796⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4732,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5671,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2018,Z6698,Z2018,Z2018⟩,⟨(R Z2838 u115 115),Z7611,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z5104,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1321,Z5836,Z1321,Z1321⟩,⟨Z2201,(R Z7059 u75 75),Z2201,Z2201⟩,Z3044⟩,⟨⟨Z618,Z5267,Z618,Z618⟩,⟨(R u89 Z1504 89),Z6162,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2350 48),Z7276,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3236⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z7415,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4875,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u21 Z1161 21),Z5727,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2045 48),Z6915,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7744 u34 34) u98 98),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u68 Z398 68),Z5146,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1350,Z5867,Z1350,Z1350⟩,⟨(R Z2241 u75 75),Z7091,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3081⟩,⟨⟨Z657,Z5307,Z657,Z657⟩,⟨(R u96 Z1549 96),(R Z6244 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z7316 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z922,Z5499,Z922,Z922⟩,⟨(R u68 Z1851 68),Z6444,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z7455,Z2666,Z2666⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5001,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1199,Z5752,Z1199,Z1199⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6970,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2979,Z7769,Z2979,Z2979⟩⟩,⟨⟨Z488,Z5186,Z488,Z488⟩,⟨(R u89 Z1401 89),Z6044,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2286 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3141⟩,⟨⟨Z694,Z5374,Z694,Z694⟩,⟨(R u96 Z1599 96),(R Z6290 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7358 u34 34) u75 75) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5558,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1911,(R (R Z6560 u34 34) u98 98),Z1911,Z1911⟩,⟨(R u113 Z2724 113),(R (R Z7527 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3879⟩⟩,⟨⟨⟨Z295,Z5065,Z295,Z295⟩,⟨(R u96 Z1241 96),Z5794,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2155,Z7010,Z2155,Z2155⟩,⟨Z2998,Z7816,Z2998,Z2998⟩⟩,⟨⟨Z511,Z5231,Z511,Z511⟩,⟨(R u96 Z1446 96),(R Z6106 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2328,Z7196,Z2328,Z2328⟩,(R u54 Z3175 54)⟩,⟨⟨Z737,Z5415,Z737,Z737⟩,⟨(R u96 Z1644 96),Z6340,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7377 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3515⟩,⟨⟨Z1024,Z5597,Z1024,Z1024⟩,⟨(R (R Z1975 u98 98) u118 118),Z6620,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7562,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29787 ok29787)
