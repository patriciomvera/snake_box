import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1126007667169984562) (lf 57349) (lf 57349)) (lf 16577454263) (lf 6241869901) (lf 3211625)) (node (node (lf 113811198713999) (lf 1126029657402867794) (lf 113811198713999) (lf 113811198713999)) (lf 1613893) (lf 1941613) (lf 8657993810)) (node (lf 50029859676187) (lf 1053962173398212802) (lf 66528440393833) (lf 882783596854001678)) (node (lf 15637749897) (lf 16174948557) (lf 3375385) (lf 84667898609690))) (node (node (node (lf 1543577607) (lf 129749620506674) (lf 1543577607) (lf 1543577607)) (lf 33539064422427) (lf 14967070927) (lf 3449251)) (node (lf 7674638256168252850312) (lf 47834058006599) (lf 1648379043718479918) (lf 1062924286098227208)) (node (lf 1286173) (lf 112713566560397) (lf 1153060609606779068) (lf 675621315750838292)) (node (lf 103365905588364) (lf 102762974726248130400632852) (lf 3162411) (lf 3355787300))) (node (node (node (lf 110512261243017) (lf 137447141703730) (lf 110512261243017) (lf 110512261243017)) (lf 12685058221) (lf 1712289) (lf 9371783745845017919518)) (node (lf 810733705035423890) (lf 40136939708425) (lf 132507057856689) (lf 1062924286635638792)) (node (lf 7010483411371519295630) (lf 43435743043599) (lf 2105593) (lf 1125981278890770452)) (node (lf 1071961176731410574) (lf 135804116066455) (lf 3195205) (lf 127550328815652))) (node (node (node (lf 80999653353768227677749252) (lf 1107994367904088134) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12819226783) (lf 136904835899561) (lf 10805198898)) (node (lf 963870386419859607) (lf 128106595131529) (lf 8121131093) (lf 1071933684510507020)) (node (lf 1315079681447600132) (lf 122609439662223) (lf 3211529) (lf 82468875419670)) (node (lf 1482805) (lf 16711884953) (lf 3162451) (lf 111056177938474)))) (node (node (node (node (lf 1589394) (lf 1062958370958917682) (lf 1589394) (lf 1589394)) (lf 3825639465) (lf 16980353243) (lf 3178861)) (node (node (lf 113261375783055) (lf 137447141703762) (lf 113261375783055) (lf 113261375783055)) (lf 46734412128261) (lf 1639378441399271468) (lf 630578720125583368)) (node (lf 10404368998033204142090) (lf 51132458688581) (lf 2056315) (lf 1044913185855258638)) (node (lf 1342104577880973322) (lf 5839167571) (lf 3277083) (lf 84667898675226))) (node (node (node (lf 4764917767) (lf 137447141425202) (lf 4764917767) (lf 4764917767)) (lf 67623924949035) (lf 17114587351) (lf 3416479)) (node (lf 84672462880915) (lf 1468220762757857351) (lf 1144046262788374702) (lf 909801896485994504)) (node (lf 103914386186381) (lf 121509793800333) (lf 140204578889967) (lf 81371645378580)) (node (lf 1062952877965025420) (lf 118761551593620) (lf 3326251) (lf 5503336484))) (node (node (node (lf 109962438312073) (lf 1044942872669470788) (lf 109962438312073) (lf 109962438312073)) (lf 16980091037) (lf 1925315) (lf 9150395803058917769260)) (node (lf 1237015) (lf 57729259970569) (lf 9445818464106941382832) (lf 666609718449569804)) (node (lf 8191210140627843072142) (lf 61028197523471) (lf 3227907) (lf 1044916484390404116)) (node (lf 7583703057) (lf 5973401685) (lf 3342661) (lf 107756703334442))) (node (node (node (lf 112711552966797) (lf 1071967769371230282) (lf 112711552966797) (lf 112711552966797)) (lf 1564857) (lf 136904835670185) (lf 130850541649970)) (node (lf 84628054252200188107210772) (lf 1663051) (lf 7852433461) (lf 882782498282045452)) (node (lf 1491112) (lf 8191291231262545068174) (lf 3293453) (lf 82471157121046)) (node (lf 64324987412501) (lf 52232909840411) (lf 3342675) (lf 7785300010)))) (node (node (node (node (lf 4630585349) (lf 111056177938482) (lf 4630585349) (lf 4630585349)) (lf 12416639157) (lf 14832803997) (lf 3211631)) (node (lf 82209907356971112272592904) (lf 1459212463857246212) (lf 9298240007368016167084) (lf 666607514057605128)) (node (lf 102814874558611) (lf 59928551710733) (lf 1144052860663447738) (lf 1125977980355887118)) (node (lf 33538124898341) (lf 1744981) (lf 3195173) (lf 84670180376602))) (node (node (node (lf 40133852209159) (lf 1126027458379579442) (lf 40133852209159) (lf 40133852209159)) (lf 138001394393243) (lf 9371950412022486253726) (lf 3506559)) (node (lf 10182836931263069331460) (lf 118211393167559) (lf 1974385) (lf 74774575726600)) (node (lf 8117288054694580748428) (lf 8117504253868195217548) (lf 9445881521099733975230) (lf 891794094777843732)) (node (lf 61027123585067) (lf 65426781003847) (lf 3359031) (lf 7785037860))) (node (node (node (lf 5033271307) (lf 1107993268392181828) (lf 5033271307) (lf 5033271307)) (lf 8523341855) (lf 15906676933) (lf 9150539918246993887276)) (node (lf 87421443301523) (lf 110514274869385) (lf 958547) (lf 76971317166092)) (node (lf 270353) (lf 131405666967751) (lf 3318163) (lf 1044916485195890708)) (node (lf 16174686383) (lf 14564384969) (lf 3342663) (lf 127550328553514))) (node (node (node (lf 112161730035853) (lf 1062960570519355466) (lf 112161730035853) (lf 112161730035853)) (lf 1548449) (lf 1117020815994978472) (lf 17247928370)) (node (lf 101715094446217) (lf 1486230763086635018) (lf 68727329169461) (lf 1071933684510769164)) (node (lf 57728185999397) (lf 8781650092016033906830) (lf 3440913) (lf 909809593604456470)) (node (lf 12617973941) (lf 67626072629275) (lf 3424599) (lf 891820483057057842)))) (node (node (node (node (lf 2483200005) (lf 111058459639858) (lf 2483200005) (lf 2483200005)) (lf 12416524441) (lf 6376087639) (lf 3457393)) (node (lf 114908697059469) (lf 1026932878649893058) (lf 9298240007367613317292) (lf 74770146426888)) (node (lf 837756402579759250) (lf 114912724082885) (lf 114852675792889672658288700) (lf 1044913185855520782)) (node (lf 59926403964941) (lf 46734814781461) (lf 3326245) (lf 909811792627712026))) (node (node (node (lf 79791760605864921497911300) (lf 1126029657402867762) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685107381) (lf 1827025) (lf 7822194192156302082076)) (node (lf 99516071190675) (lf 1646665) (lf 111225898279995991730552880) (lf 909801897023062024)) (node (lf 1302559) (lf 8707854109071898083468) (lf 1056893) (lf 1062930883168059412)) (node (lf 12819226767) (lf 135804250415303) (lf 3440961) (lf 108857154650148))) (node (node (node (lf 2885902347) (lf 909835981883523142) (lf 2885902347) (lf 2885902347)) (lf 17114325179) (lf 1621361844068098120) (lf 9298276004821570879540)) (node (lf 118209782145171) (lf 128106595147913) (lf 974899) (lf 882782497342373900)) (node (lf 1319057) (lf 113813078204559) (lf 3514795) (lf 82466727870486)) (node (lf 11879653521) (lf 16711885013) (lf 3260747) (lf 135247849472042))) (node (node (node (lf 81605370651179753903570950) (lf 1126027458379579474) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 9445588753034933305504) (lf 15906726091) (lf 129749620506657)) (node (lf 7969822190145161576584) (lf 129207314800843) (lf 139654621749462) (lf 675618012786769934)) (node (lf 11879653513) (lf 14027448521) (lf 3293461) (lf 82471157383190)) (node (lf 11437512784544570728498) (lf 138003676356811) (lf 3440993) (lf 1062957271447273522))))) (node (node (node (node (node (lf 90119) (lf 909835981346619442) (lf 90119) (lf 90119)) (lf 16577388695) (lf 6241820749) (lf 3228009)) (node (node (lf 113811198828687) (lf 130849669234770) (lf 113811198828687) (lf 113811198828687)) (lf 46734412161093) (lf 1639378441600868428) (lf 17247928402)) (node (lf 50031738724379) (lf 1679437) (lf 136905775456473) (lf 891790796242960398)) (node (lf 1044936280432255112) (lf 16174948553) (lf 3408153) (lf 84670180311066))) (node (node (node (lf 4764803079) (lf 130849266352178) (lf 4764803079) (lf 4764803079)) (lf 34638576115755) (lf 17114587355) (lf 3187075)) (node (lf 10134659219) (lf 43435608825863) (lf 1648386740299874350) (lf 74774575661064)) (node (lf 15944730714125) (lf 121509793849485) (lf 1153060608667254972) (lf 693635709831168020)) (node (lf 129754989985965) (lf 119311307415701) (lf 3195179) (lf 107756703334436))) (node (node (node (lf 92369178460297) (lf 1126035154961088562) (lf 92369178460297) (lf 92369178460297)) (lf 12685058205) (lf 9445732885817342951584) (lf 8855364983772758523934)) (node (lf 954848893111279762) (lf 57729796874311) (lf 9445818464107210014928) (lf 1125974681821544456)) (node (lf 8191075032088930599054) (lf 52232104534031) (lf 2105585) (lf 882786896328556564)) (node (lf 3288719401) (lf 999917878962077846) (lf 3227973) (lf 129749620506660))) (node (node (node (lf 81000834017446539126980612) (lf 1126008766682005574) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 17114325151) (lf 128108474212521) (lf 8657715250)) (node (lf 963870386419851410) (lf 128107668906121) (lf 8121131061) (lf 76973598982156)) (node (lf 12282355881) (lf 131405532684431) (lf 3326217) (lf 1044917583901769750)) (node (lf 31339638579237) (lf 1794139) (lf 3195219) (lf 111058459639850)))) (node (node (node (node (lf 872488965) (lf 1071965570347876402) (lf 872488965) (lf 872488965)) (lf 3825639449) (lf 14832853149) (lf 3244397)) (node (node (lf 113261375897743) (lf 1126035154961088594) (lf 113261375897743) (lf 113261375897743)) (lf 1459212463857270853) (lf 139104396091621) (lf 639585916695986184)) (node (lf 10404369013426366930954) (lf 59928551710789) (lf 8523833435) (lf 1071934784022134798)) (node (lf 1417261) (lf 6107603027) (lf 3293467) (lf 1044919782925025306))) (node (node (node (lf 9666409158693288476679) (lf 1071984262045827122) (lf 9666409158693288476679) (lf 9666409158693288476679)) (lf 67623924949019) (lf 14967038111) (lf 3441021)) (node (lf 1220629) (lf 1468216364308684806) (lf 1080995317913600174) (lf 74772294025224)) (node (lf 121506572230797) (lf 130305886822541) (lf 140204578889951) (lf 81367216242708)) (node (lf 1433647) (lf 120960574849172) (lf 3162419) (lf 127550328553508))) (node (node (node (lf 1006739467) (lf 1062957271447388228) (lf 1006739467) (lf 1006739467)) (lf 4228341815) (lf 15705342146) (lf 9297969755648862617644)) (node (lf 10256777031044749778950) (lf 114912455614661) (lf 9445818463007429755056) (lf 675616913275142156)) (node (lf 270367) (lf 114912858300615) (lf 3252619) (lf 1062930883168321556)) (node (lf 11879702701) (lf 8120901717) (lf 3162439) (lf 108856349179946))) (node (node (node (lf 94568470151309) (lf 111058459705418) (lf 94568470151309) (lf 94568470151309)) (lf 1564849) (lf 1117024664621449416) (lf 7785037857)) (node (lf 84628054252200188107194376) (lf 50033081294923) (lf 68727597867093) (lf 882782500563746828)) (node (lf 1491118) (lf 8781587041621250719886) (lf 3211535) (lf 1107967979624480790)) (node (lf 64325524299813) (lf 67626072694859) (lf 3375445) (lf 135247849734186)))) (node (node (node (node (lf 1409392645) (lf 1044946171204288562) (lf 1409392645) (lf 1409392645)) (lf 12416639145) (lf 16980353229) (lf 3285391)) (node (lf 82209907429036952849055752) (lf 125907840344261) (lf 8855504637150434525356) (lf 666607514997129224)) (node (lf 120407060603027) (lf 59928820162629) (lf 1135045110511911098) (lf 882783597793673230)) (node (lf 24741897609229) (lf 48933972369477) (lf 3227941) (lf 1107970178647736346))) (node (node (node (lf 40133315338245) (lf 1071986461069115442) (lf 40133315338245) (lf 40133315338245)) (lf 138001528610971) (lf 106390194915959185433296928) (lf 7822230214356251344912)) (node (lf 10182981059645284720644) (lf 113263121064130) (lf 62129856946281) (lf 1107960283043086344)) (node (lf 8117414157133615939732) (lf 8707800064226900869260) (lf 9445881521099197104318) (lf 909808493555761172)) (node (lf 61026049810447) (lf 47834326425623) (lf 3359035) (lf 135247849472036))) (node (node (node (lf 1812062219) (lf 1126007667170099268) (lf 1812062219) (lf 1812062219)) (lf 12819325111) (lf 129757943210180) (lf 9298113870836938735660)) (node (lf 100615582834835) (lf 114912455614601) (lf 958515) (lf 76973598867468)) (node (lf 1319071) (lf 114912858267791) (lf 3326211) (lf 693636809342795798)) (node (lf 11879686313) (lf 16711885015) (lf 3162443) (lf 129749620244522))) (node (node (node (lf 918828892453732493) (lf 1062977062656868434) (lf 918828892453732493) (lf 918828892453732493)) (lf 1515697) (lf 1117024664621220008) (lf 137449758998578)) (node (lf 119307280490633) (lf 1486237360156401674) (lf 140204444672183) (lf 76973599244300)) (node (lf 57727112224777) (lf 7583965257) (lf 3522833) (lf 1044917583902031894)) (node (lf 12349513876) (lf 104576584825608357357961290) (lf 3359067) (lf 909834881834975282)))) (node (node (node (node (lf 4630683653) (lf 1107996566926999602) (lf 4630683653) (lf 4630683653)) (lf 16711622825) (lf 6376054863) (lf 3482023)) (node (lf 97316510998665) (lf 1026937276696404162) (lf 1957999) (lf 74772293910536)) (node (lf 981871590655615122) (lf 114912724082829) (lf 139105067180253) (lf 1062927584633438222)) (node (lf 59926403915789) (lf 64327135158293) (lf 3408169) (lf 1071941381092163610))) (node (node (node (lf 79791760605869319544422404) (lf 130849669234738) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12685107373) (lf 1810649) (lf 9371783744745506291740)) (node (lf 117108257235091) (lf 44535120453701) (lf 111225898279994892218925104) (lf 1062924286098554888)) (node (lf 17044242358287) (lf 1695823) (lf 1056881) (lf 1071938082557018132)) (node (lf 16040583343) (lf 119311441649815) (lf 3473729) (lf 108859436351524))) (node (node (node (lf 5033385995) (lf 1062958370959016006) (lf 5033385995) (lf 5033385995)) (lf 12819292335) (lf 1621357445551554600) (lf 9371927876426256826426)) (node (lf 118209782210711) (lf 128107132035269) (lf 1007699) (lf 909804095509250060)) (node (lf 1315079681447624741) (lf 122609439694991) (lf 3547567) (lf 882787994900512790)) (node (lf 16174686377) (lf 14564368537) (lf 3293515) (lf 137447141163050))) (node (node (node (lf 81605370723237347941498886) (lf 1071986461069115474) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1614019) (lf 16846282987) (lf 129753177489490)) (node (lf 7969822190145161560200) (lf 981897982156300482) (lf 139654621749430) (lf 7305604285601620901902)) (node (lf 15637815465) (lf 16174948559) (lf 3326229) (lf 1125982378402660374)) (node (lf 12416639127) (lf 138003407790235) (lf 3473761) (lf 1071964470836232242))))) (node (node (node (node (node (lf 141837671120900) (lf 108857154650162) (lf 141837671120900) (lf 141837671120900)) (lf 1107989974287310998) (lf 14832853205) (lf 3309929)) (node (node (lf 95668115996815) (lf 1126030756914511954) (lf 95668115996815) (lf 95668115996815)) (lf 42336097181701) (lf 1639378441600868396) (lf 630578717441228808)) (node (lf 50031738740763) (lf 44535388921925) (lf 1153058410315055288) (lf 909805195020877838)) (node (lf 1342097980676988938) (lf 14027399313) (lf 3522841) (lf 882790193923768346))) (node (node (node (lf 1543626759) (lf 7785300018) (lf 1543626759) (lf 1543626759)) (lf 34638576050203) (lf 14967070879) (lf 3219847)) (node (lf 10403094675) (lf 47833655336967) (lf 132507191861423) (lf 882780298319118344)) (node (lf 85837127663781805736230924) (lf 130305886871693) (lf 2089087) (lf 81367216193556)) (node (lf 129754184654988) (lf 121510330671253) (lf 3244331) (lf 108856349179940))) (node (node (node (lf 109961364504713) (lf 891820483862380612) (lf 109961364504713) (lf 109961364504713)) (lf 12684992669) (lf 1925349) (lf 9371927861033094037534)) (node (lf 954862087250813074) (lf 57729259986953) (lf 9445818464107210014896) (lf 666609714020384780)) (node (lf 8191210140627843104918) (lf 61028197556239) (lf 3162371) (lf 882786898610257940)) (node (lf 7583703085) (lf 1108007568621101206) (lf 3260741) (lf 7785300004))) (node (node (node (lf 81000834017453136196747268) (lf 1044946171204354122) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 96718788214909369626001440) (lf 136905372803241) (lf 17247649842)) (node (lf 1253401) (lf 8560262142083443769540) (lf 8389566549) (lf 1107962482066341900)) (node (lf 12215238824) (lf 131406606491791) (lf 3178765) (lf 1062931982679687190)) (node (lf 29140480991253) (lf 51133398278219) (lf 3227987) (lf 127550328815658)))) (node (node (node (node (lf 1409359877) (lf 108859436351538) (lf 1409359877) (lf 1409359877)) (lf 3825541145) (lf 14832804045) (lf 3309933)) (node (lf 1187857) (lf 1459208065542299652) (lf 139104127590573) (lf 639585917232857096)) (node (lf 10404369013426501148682) (lf 42336231399437) (lf 140204713140443) (lf 78073110609934)) (node (lf 26941055131685) (lf 6107619411) (lf 3391773) (lf 1062934181702942746))) (node (node (node (lf 1122313) (lf 127551134302258) (lf 1122313) (lf 1122313)) (lf 67623924883483) (lf 14966972575) (lf 3383707)) (node (lf 46731190542357) (lf 1468220762355195910) (lf 1144046262788145326) (lf 1044909887320375304)) (node (lf 103914386137229) (lf 130306960629901) (lf 140204578824383) (lf 81369363726356)) (node (lf 26941189349391) (lf 1761367) (lf 3309875) (lf 129749620244516))) (node (node (node (lf 1812045835) (lf 1071964470836346948) (lf 1812045835) (lf 1812045835)) (lf 4228341807) (lf 15906709733) (lf 7822338316140471222316)) (node (lf 10256777044238889312262) (lf 119310502125765) (lf 974965) (lf 693631313932140556)) (node (lf 270365) (lf 131405666967755) (lf 3260675) (lf 1071938082557280276)) (node (lf 11879702697) (lf 5973385241) (lf 3211591) (lf 111055640870954))) (node (node (node (lf 112160656195725) (lf 1107996566927065162) (lf 112160656195725) (lf 112160656195725)) (lf 1548473) (lf 1117024664621449384) (lf 10805477426)) (node (lf 84122774184073) (lf 50033081278475) (lf 68727597867061) (lf 909804096046317580)) (node (lf 1384489) (lf 8781650092566125297806) (lf 3244303) (lf 1125982378402398230)) (node (lf 64324987297813) (lf 50033349713947) (lf 3391829) (lf 137447141425194)))) (node (node (node (node (lf 2483134469) (lf 1062960569982206002) (lf 2483134469) (lf 2483134469)) (lf 12416639129) (lf 14832738461) (lf 3309935)) (node (lf 79724190736521) (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 666607519426314248)) (node (lf 102815008776339) (lf 59928551661581) (lf 1144052309766652090) (lf 7453376396575170412558)) (node (lf 59926403964965) (lf 51132995625029) (lf 3260709) (lf 1125984577425653786))) (node (node (node (lf 40134926016521) (lf 129750157590578) (lf 40134926016521) (lf 40134926016521)) (lf 104466222637210) (lf 1827037) (lf 7822230218754297856024)) (node (lf 10182981059645553156100) (lf 117661167575234) (lf 62129722695729) (lf 1125974681821003784)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 9445881518900173848766) (lf 81369363791892)) (node (lf 11879702671) (lf 52232641372183) (lf 3350935) (lf 137447141163044))) (node (node (node (lf 2885804043) (lf 1062957271984472132) (lf 2885804043) (lf 2885804043)) (lf 12819325103) (lf 1908841) (lf 8855419034664868462636)) (node (lf 118207768879251) (lf 128107668906183) (lf 1007735) (lf 76969169731596)) (node (lf 1319069) (lf 122609439695047) (lf 3350935) (lf 82466727821334)) (node (lf 11879686289) (lf 14564384921) (lf 3195211) (lf 130849266090026))) (node (node (node (lf 1171471) (lf 127551134302290) (lf 1171471) (lf 1171471)) (lf 1515681) (lf 16040960235) (lf 107757643005985)) (node (lf 6789122479188201341064) (lf 1486237360290619402) (lf 136905775308983) (lf 1107962482066604044)) (node (lf 10920724719606218129416) (lf 7583965201) (lf 3178773) (lf 1062931982679949334)) (node (lf 12617949332) (lf 138003542139083) (lf 3318163) (lf 107757643006002)))) (node (node (node (node (lf 4630814725) (lf 1126010965704917042) (lf 4630814725) (lf 4630814725)) (lf 16711622809) (lf 8523603999) (lf 3539313)) (node (lf 114908697043081) (lf 1026937276964839618) (lf 69826572574767) (lf 74774575611912)) (node (lf 981886983818403986) (lf 121509793849541) (lf 139105067180221) (lf 78073110872078)) (node (lf 130304007577741) (lf 48933972254741) (lf 3424553) (lf 84670180638746))) (node (node (node (lf 110511187435657) (lf 1108016358136594482) (lf 110511187435657) (lf 110511187435657)) (lf 12685107357) (lf 1810641) (lf 9371927859933582409756)) (node (lf 99516339626131) (lf 48933166964805) (lf 132507192107241) (lf 74774575988744)) (node (lf 52228882882575) (lf 44535523106831) (lf 2105599) (lf 81371645493268)) (node (lf 16040452239) (lf 135804250415255) (lf 3522881) (lf 111056177938468))) (node (node (node (lf 5033517067) (lf 108859436449862) (lf 5033517067) (lf 5033517067)) (lf 12819292319) (lf 1621361843598065704) (lf 88520081948684)) (node (lf 819742003801809042) (lf 114912455598217) (lf 1007667) (lf 76971317280780)) (node (lf 1315075283132653572) (lf 131405532717199) (lf 3424519) (lf 891795194289471510)) (node (lf 3959857203) (lf 16711885001) (lf 3342667) (lf 107757643005994))) (node (node (node (lf 81605370723245044522893318) (lf 129750157590610) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1630403) (lf 16040943819) (lf 7785300001)) (node (lf 1269787) (lf 1053955576194228418) (lf 136356019486902) (lf 78068681310222)) (node (lf 12416524425) (lf 14027448465) (lf 3211543) (lf 84665751076890)) (node (lf 16577405111) (lf 999920078253801626) (lf 3490145) (lf 107759924707378))))) (node (node (node (node (node (lf 1597587) (lf 1044943972181000242) (lf 1597587) (lf 1597587)) (lf 3825655833) (lf 14832853197) (lf 3342697)) (node (node (lf 113260302041231) (lf 135247850012754) (lf 113260302041231) (lf 113260302041231)) (lf 46734143692805) (lf 1639371844329504812) (lf 630578717978099720)) (node (lf 10404224882845128286218) (lf 59928820162635) (lf 1153058409375531192) (lf 78070828908558)) (node (lf 1342104577746755594) (lf 16174948497) (lf 3244315) (lf 909811792090644506))) (node (node (node (lf 4764852231) (lf 135247849734194) (lf 4764852231) (lf 4764852231)) (lf 32439015923739) (lf 14967038159) (lf 3391869)) (node (lf 10403111059) (lf 47834057990151) (lf 1144046262788374734) (lf 891787497708077064)) (node (lf 86322065875085) (lf 130306155323533) (lf 115457138711704186634616894) (lf 81369363677204)) (node (lf 129754989961356) (lf 120960776315028) (lf 3309867) (lf 111055640870948))) (node (node (node (lf 109962438246537) (lf 909834882371895364) (lf 109962438246537) (lf 109962438246537)) (lf 16980091053) (lf 1876163) (lf 7822230229749414133804)) (node (lf 954862087519273109) (lf 57730333745221) (lf 9445818464107209818288) (lf 666609716167868428)) (node (lf 8191210140627843104910) (lf 52232104501263) (lf 3195139) (lf 909808494092828692)) (node (lf 7583703081) (lf 1777753) (lf 3293509) (lf 135247850012708))) (node (node (node (lf 112710479126669) (lf 1062960569982271562) (lf 112710479126669) (lf 112710479126669)) (lf 1564861) (lf 132506789159081) (lf 130849266090017)) (node (lf 13745439023113) (lf 8560262142083443753096) (lf 8389566517) (lf 1125976880844259340)) (node (lf 1425576) (lf 8781650092566125297862) (lf 3244301) (lf 1071939182068645910)) (node (lf 64324987412517) (lf 51133398212635) (lf 3277139) (lf 129749620506666)))) (node (node (node (node (lf 2483101701) (lf 1107994367903711282) (lf 2483101701) (lf 2483101701)) (lf 8120639529) (lf 16980353237) (lf 3342701)) (node (lf 9346855575561) (lf 1459212463588810756) (lf 9298240007368016167116) (lf 9224011622776840503304)) (node (lf 87421711769747) (lf 59929625469003) (lf 1144052860663447770) (lf 1107963581577969678)) (node (lf 59926672416811) (lf 1522266157846528083) (lf 3178789) (lf 1071941381091901466))) (node (node (node (lf 22541666164743) (lf 1108013059601662002) (lf 22541666164743) (lf 22541666164743)) (lf 94905178124558541550665754) (lf 17114587295) (lf 3473791)) (node (lf 46732801155093) (lf 1468220762757849094) (lf 1144045712696787118) (lf 1071931485487251464)) (node (lf 121506572181645) (lf 8707854109071898132676) (lf 140204310388927) (lf 882786895388885012)) (node (lf 34637770743823) (lf 48934106488855) (lf 3391797) (lf 130849266090020))) (node (node (node (lf 2885787659) (lf 107759924822084) (lf 2885787659) (lf 2885787659)) (lf 8523341871) (lf 15638241477) (lf 8855355984270085161004)) (node (lf 10256777044239291965446) (lf 128106595147973) (lf 1007733) (lf 76969169682444)) (node (lf 270361) (lf 114912858300559) (lf 3293443) (lf 81371645755412)) (node (lf 11879702673) (lf 14564384981) (lf 3293511) (lf 5503336490))) (node (node (node (lf 112161729937549) (lf 1126010965704982602) (lf 112161729937549) (lf 112161729937549)) (lf 1548465) (lf 1080992018976014504) (lf 8657993778)) (node (lf 119307280507017) (lf 1486237360290627659) (lf 66528305913909) (lf 1062926485121810444)) (node (lf 57727649128485) (lf 8781650092566125265038) (lf 3293455) (lf 882787995840184342)) (node (lf 93091568025198314593337364) (lf 67626072694811) (lf 3473749) (lf 135247850012714)))) (node (node (node (node (lf 4630618117) (lf 1071967769371164722) (lf 4630618117) (lf 4630618117)) (lf 16711622839) (lf 16980353181) (lf 3342703)) (node (lf 97316511015053) (lf 954875284611965122) (lf 9298226494919463764140) (lf 675614714251886600)) (node (lf 120407194820755) (lf 100344827939109294114947084) (lf 2072701) (lf 909805197839646734)) (node (lf 59927477723179) (lf 64327135158341) (lf 3309861) (lf 882790194863439898))) (node (node (node (lf 79791760533807327459983364) (lf 1108015258624950322) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8389107771) (lf 1827033) (lf 9371657643955939688476)) (node (lf 86321931657363) (lf 117661570228418) (lf 111225898279995991998988336) (lf 882780299258789896)) (node (lf 8117414157133615890572) (lf 8707854107422429315212) (lf 1056895) (lf 1044916484390141972)) (node (lf 16040468655) (lf 103367511432038939215151126) (lf 3375425) (lf 107757643005988))) (node (node (node (lf 5033287691) (lf 1107993268392460356) (lf 5033287691) (lf 5033287691)) (lf 12819325087) (lf 62129453998121) (lf 9298276000423524368428)) (node (lf 118209782161559) (lf 119310502125705) (lf 974931) (lf 76971317215244)) (node (lf 1319065) (lf 131405532717255) (lf 3482023) (lf 82468875304982)) (node (lf 16174686381) (lf 14564368585) (lf 3244363) (lf 7785037866))) (node (node (node (lf 43433863536647) (lf 1108013059601662034) (lf 43433863536647) (lf 43433863536647)) (lf 1450145) (lf 16846266603) (lf 107760797237316)) (node (lf 7969822190145161576596) (lf 120410416455883) (lf 140204310192311) (lf 666610813532012558)) (node (lf 10920940896786848227336) (lf 14027448525) (lf 3277077) (lf 1071939182068908054)) (node (lf 1499191) (lf 121510733373595) (lf 3408225) (lf 1044942872669356082)))) (node (node (node (node (lf 1006706695) (lf 127550328815666) (lf 1006706695) (lf 1006706695)) (lf 1531963) (lf 14967070935) (lf 3252619)) (node (lf 7674638256168252850316) (lf 1630279) (lf 1648386740367253582) (lf 74770146476040)) (node (lf 981886983952621714) (lf 130305886871749) (lf 1153060609606910140) (lf 675621311321653268)) (node (lf 130304812884109) (lf 64327135043605) (lf 3522857) (lf 1125984577425915930))) (node (node (node (lf 110512261177481) (lf 135247850012722) (lf 110512261177481) (lf 110512261177481)) (lf 16980091067) (lf 1777873) (lf 7600833264370896437278)) (node (lf 117108525670547) (lf 57729259987013) (lf 132507192107185) (lf 1107960283043348488)) (node (lf 87421577519247) (lf 61028197556295) (lf 2105597) (lf 1107966880112853012)) (node (lf 131404458745999) (lf 135804653068487) (lf 3178821) (lf 111058459639844))) (node (node (node (lf 42334217805837) (lf 1062958371496099910) (lf 42334217805837) (lf 42334217805837)) (lf 17114325175) (lf 132506789388457) (lf 5503336481)) (node (lf 963870386017198226) (lf 119310502109321) (lf 679987) (lf 1062926485121548300)) (node (lf 1315079681179164676) (lf 131406606491847) (lf 3178761) (lf 909809593067388950)) (node (lf 1378133375436881971) (lf 14564270233) (lf 3457357) (lf 108859436351530))) (node (node (node (lf 113810124972175) (lf 1108015258624950354) (lf 113810124972175) (lf 113810124972175)) (lf 1663171) (lf 16846250187) (lf 10805477458)) (node (lf 32437673631771) (lf 1053962173263995074) (lf 139654554370230) (lf 78068681359374)) (node (lf 15637881001) (lf 14027432137) (lf 3277079) (lf 84665751126042)) (node (lf 12819292311) (lf 1126021967399051418) (lf 3539297) (lf 1107993268392067122))))))
set_option maxRecDepth 524288 in
private def p17921 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb3c159494583660612445c00f1115250e16782b49283086c1e98504927f09ec49ec44f089524ee2df8004927306540b045f7843e17da49bc5a703090336073800d004203342bf854c882f007c2a74233846208cc13c4249882e092409b4935843e061a14ec329053924ce006854e92630654495492f80520ab2496c37b1259182e30582b2925b076c48048a186160e64450492b82e6003c0ae492983ee05aa493c3ad12230cec15b48ef87c6144a445c0210a9d19060de81668c5b05ac0b481ab02da18b231ec1ab030918b62a581848c530e4414b4625803e023c00585490ace018a310c54f0b2e169c30fc15d0c370614309c16d096f06ac0b344b5893212da0c7c4b5031e121a305c33b05e1180617885ff85720c0c14c45fb8a7a223c1564539804e14e208ec0a5024e04722fac31105e116d61f189108a730d0415745378932154a092c14d02490a6e13d829a815b0f3405645278a6e149a048c1510121024e0a88092897714ec25d40eb829e03aa074c14f01d1146629c8518896f14ec25b45478b6a151a2bdc5b50af5158e2da85628b1717d42c545798bea15e22b4c5f50ad1177e30d85de8057188401545f18c4217c22f9c62d0be5162630985888aef184c2bb45f98c3e182a2b3c61f0acd158631286008abb18942b044338bfe10ca2a9c5fb086515162fc84328057157401540058a8a00122a3c553000914f62a38004884714f421145b982b2190219ac1570669150e13d863c8a8314ec314453f84f623ba050c159014104ce0aa8132853309ec14c409f82b2027a098c155026104d60aa813485fb09fc17e414982a605220a2c153028913262a184c8898f150c26344c58a861312261c54309850a5e13d8296853b09ec14e429584f60a5215ac27d05690ace13e82b2860309fc18040fb82ae03ea07bc15701ed0bee13f82fa85ff09fc17f45238a7e148a283c5410a0d14d629e85348a0b1504282414382a6050a0a3c153028d14ce29e85328a6314f429845218a7e148228fc53f0a3d09960bb82650b721676310859c8bef145c28945bd89620cec25545b784ca10cc2fb85bc8b671054197422f84ca08bc2d985b690870d8c15b44d5812a01ba1b8c37109aa210c26f888a89ab136c26e882686e3135c26c84d510510dae1b8843906d50836029820c82c7058c2364925911e1642455c0271155248e45482f48a9b1534002490b92160aaa490c01d051d15be2fa856e923f009c0298912923b0074148491b911e168a48cc195030d245e1d9802912252456053813f01c5244e15785cd800a173431285468c231894308491186760bd2469c06d021e021212bc05d04ad22f615f828c8adb234c0c3420d8276009403e8005117a15b2056c14d015a0834075465b89420bc42ed86148847108c29a464586fe101c2214641870a027a09bc155026d18f622882988c7711d4257433587aa03da14dc2970536114419a45578aae0a3a31bc32100d9041613e82d105310406168804881ff03fc31e863b020a18da07fc0ff0c82040432d40ff820603fc322490f845a061a2d8c62d0b612416052800881af035c07c4619852215ce482815e8ab7156c2b94557920a057224cc5570c31125624c84450929167e2ad859e921b029c004490b851e24262df85ca8c5307241ba84ba8c4f18a43134907851600742e4859902c124162cb85c78bea171a2c2c55b0b09224e02b82f08c47001401d85450abf188c2af458d83da224a092c58d024917f62fe843291ff055420588fe9207055411e825304f123fe210844291ef09ec1bc842111fe23dc22182f707ae0a72265c5430706132a480c543099523fe2028407053923f625984a091f7137c39148f786f223dc22148f984f60a6a47bc2cd06d117de2ad85fe8b1b10cc2c686290bed23d623e844a8bfb17dc2f6c6290bd915662ac85fd086523ce21b836891e30bdc1fe457d8c4a15f215bc27d056d16be31485ae8b0f187c2c348ef889e0a6a476c47708a2112a475c47711d3113422540f582ae03d2473c477089514b629684a891cb094c11a48e384fa0022470c5130a7e104c291425785e222cc0c340f982ae03e20a0c15304ae050246fc5d70bc9237613d800891b7187c2b648d98a5213fa2d9c62d0b6516ee23d844a8973121429d84b904ca186430d85ba91af14e429d848491ab1684304c6230c11234e45988ba8aff184c2bf45cf8bea173a2d4c8bf05e915262a480048aab15542d445518b4e153e00285510a9d15ae312856a91a3173431285e28baf187c2eb45a5803a05822a5c5a502ba152c2c945998aaa1662467c27f06420a72466c1611197163c2d045e18b7e178244cc005113205822bac6230ae9232602681230215179e30985e6918f028c00448c5857e0aaa461c123002602d22d5c5ab0b1f188c2c745658c461592460c2f3117f00142eb88bd8c3e152245dc05d05e522e600e815c916f176c17a48b591460a32459c5a70bb717d42ed48b186160bca457c05b05e922b619f88ab85ea0abc454c88f0ba9229e17988a58522228e2e985bf8c4616fa450c01b0521227e04a8088913b057c44dc0051133163c3118544912f006402d819b0622048c032489586160a42449c01902c1224602c8188911f18942e646838c3e1692338c33f055d199633284df09a219c2332c68309a61992446c3ad071d) (q (ReplayFast.packedGroup 6 0x29861f682f294bf06040244a5d86ae27fe18089ff05f9086e101852911b205a427d83bd08c2086c2834a5b8b2e269a52cc2d507760ad2206c405081a0bfa52bc05b0a8d295607280c4869b0d3418d82fc91830b6415a43ab87da016c46043a9875610ec1d44a5380b617ea150c2a105e9294617f83031239293e19d81ab095d0c8e1918278949b19141804a3b888e0022300c30305fd14ee05a858d0242062c038423780ae18020f7c23703dd0dd629d83749437004c50d4a0b80ae282a4d5c0551355277e16589de92d7013c4b549b986ee26e2516c0151459052e014814a94330c7c50c4a3387b628ea50bc4791465272e23d8a1681b7097406d442f84c610ba10ec21d1395189e1e9862686571144195498987be2622525c01105920a3a524c009008a02940538a47843203da522c27d089511b625e846c94870afc4da49b9887a10fc1bc89b88b63080c0b54521881214822c0c5b10b0117b652185228b0717b42c14a4391d6148229bc3c105690dd61ba85370a81290623a84bd095123a623a88e8947f11e419282fe947b13dc10245f18aa2266a2a2c15902aa01aa1dbc47f089509de2a285f1076d06a60ac815504e209dc03681a8947702ec07b4a398642156417f84ad11ee0a62115c169009211c410a822a946f25c413c47c789b2134c3e34a2d83260572502ca2d140925ee20f83c28297053c0a583b3019512860a6814b12f510ae0d984a081b7036c2158144946b014c2a34a33863e0bfa518c0590a8d28be10189f4945b0ad41bc82b6919b23340c341cb848e072c0d049ab93560622515c2ff06ee0c024bac05d12e928a62b08590944f0b4415a49ef802227ba512c5dd05e9288e1cc890a94430c8417d4a1f88fe258250ec2cd11f1286e0c988c302c216562bb8594943316bc21082fe81e303c402148d180060abc468838e942f14a42534a1589a219b20a9c15902a6284e1ac8086942305640a9815500da0bdc0434a0f8abe0012506c1f1018d073e1be81ce806315e42e3854f016600c414741a785b20aca0d2c1a504de069a505c02713ef0d04489436984fa09fc1bc8368885f10bc0a4497187ae0f3c15a490184be10a427b85348a6306e4042825d02d512b61ac82fc89570adc25584ad08f614c2264c9f712e21322265c4cb12e22402173c2b3056e0f4417349d983a227644fb82b283ff07fc0b54a098af61722261c37b0985281e10a81688a3f147c2918435081214d428a4a0585ce0ad2381c7031017202c1a283491005202e40b83411015051e131842f028d1c0e3858703067e1c120e7c1cf0102027a501c4a7140312bc0e8890093ff0acc15b8645883e19124fec4b3090d27ee186828c826f105409b49f9811e00e24fbc383099127d60de816a900f201c16087f693e7103413c43378782037a199c337087a0cca4f8c4fb09fe0f4c28345638ac617224f7c2c1051927b610c80dc93d7039c01d49e9857e0a3a4f3c18102cd19161e8864493cb0d1417a49e3842e141a4f0c1fd03e9277e18e82cd04f12776215814893b701542a349d986f612940e884c888b70afc22d82ab13af173c30249d58706130a4e9c42704f1274629484f8925b12a4257892d02cd273e185862e8aaf00742ab4993812a135403682450265189e27a85048a6310a412f84f70a6116be18f899287c30f441ef80de84570f8407b41ef8b5e189c0f7822b0a3127361e082b693970f8428349c981e60b7c022432b86560a620eac07100da07540504903897a124a47fc0250ad615f403e8927019d05fe0bf866583fa05a2119c66504651916332864491ef199447b44438cca23fa19ac665120509e6332844283eb199413c41f383ea09b40f940d581aa0cd24e3c027055527161f1833b0601270e18189c186760bf24dfc58f02b915ce00e8573051d26f604a80449377003c31649b9874e0a5a4dbc019134d26d600e828c9367115422949b1872e0a3a2b6c05d0ad926be02a807a935b06ac04549ab8ade01f2318c05312b1156619082fc88c7010c2318044849f156412786310a4d26a6181894a934f07b40af494b80ba252a4d2c4750895252e4a582f0934704ec03e49a180a6153a45bc8b70b4d18be02e82f08c4b012c312400b8016153a24cc4990c5d267e2cb84e902c1267623c832505f9266e02781849333008c4c3499792120aaa4cac475094d264e23c82fc9323020c4c5498f83a2131a4c6c1c1039a05a24c5c261028d2626020821901f5261e2e682aa930b149424f4929835624a24c1c33f05e1260619f891292ff15440c34933804224ca4bec02512c925ee2a68589021114b623d81bb0a591406280845c92f315440c2497786220c2c36c4975800a16fc44a49738e020b043464601804e18024b8c37b056525be2eb82f292db006c49d88a092d70664031496985720eb415a494b929617724b3c5550c2d25962a489590bae182a4b1c3511291108e289851104be108a4b0c5150a1e08fc2914935926a144a282c2170a0918061a0860092bf0c0c14b46018c020aaa4aec06d039609140d1495b92760a42305c2b90c151b3e0cc86ce92b324ec146495782fe07ec0b44129825204624aac021001a15324a9c37b098d2546259845a929f06dc0bdc17b02cd15be2b785a68a7f0b8429f494d856e0ad419d82b9116a0bc24a5c5550309252616582b2928f) (ReplayFast.packedGroup 6 0x20b442083f513a2140c13c4585923e27140518584956b13443b449c589be134439e491f8766007422280eb05fa0cec14f8461004e001c5478913072e137c029873d120a1e42391c053130d1c7e38f80a70e4523ee11381868e430ecc48f42bb87662712075c29f08c20bdc1818027003a03ac15d8399123a17242a380530b0a029c335c4d109be1e422c2c4d109be1da215dc0eb003a0c0c01382bb00a6151c2e4891d072e137c2ab42bb8576028c05388fa8577001c390890509be1d4a075c01d0606009c2228007076627141cc839707260e542c2890512120b0415d84df0cd619bc0758790921324244da458589be1cf2075c0530276244c2a683470afe10cc06580cf0b0a03aa4e2c8d1138a1782559c08d008924a62b5857d125103ae10380ea909321243be492980fa24a40674aa5877a2742501c44514052a8e3c780a70ecd284639c80a30ec9118617b835d060602f454684d1142226d42e0888f125e29b401182ad075a0ec426f883f08c21da2508c2c1142129b62688a1189be1ac2424c0a70ea910961d882ac8817059c0b5821303050d76231840b088a0bf41ae833b017a2a945518aaf156610940118875109e220c0b982c508a20aac508887c884b111417e835d067629b42288849084a1fd2536c4d30046208c4108a6d103d2ace227884f089e0d6a558c4d30d552aae0148696954b111417e833b088e2abc00e8aa300460b0415585d1154a241455584d30f3a28c43f44aab8f1228c43e74aa58046111417e833b05820aac2e5855f00d20234040803902da059a551c6ab1543134c35e4a9989a61ea253cc4d70ffd29be26b87b288c7102c22282fd06ba0cec05e846305ee137c268883b0d621ff4011844f08a220b441a8a6d858a05cc1558a1193ae2542231c44505fa0cec17f8463003a137c26d84d110821ac41fd802305821e4415585d114621f5a32cc0231541155e39e80a30ed1118e26f86990f62008c1608011072e242a221ca6f090d10960f38173058a008c0078a6c81430bfc17e842107fe10f453c406785fe0bf4034837d01420754137811300cd0cbe101816882670fd413c40b7816e01b2034caab00de01b4122806881e7136c26f8710817b1114043840b012a03cc17f82fd09aa01b405e8a1108420d3c0c580b7025e09e44de804313920ae40b6813310ba134c4024133865e04cc171c4df101904ce17184d30fe103ce04a80a3088e24142228a8d084a118c180815701e62a8a05ec0950146111c482844505fe0bf426a806d06760d3c0c580bd016e110c4de84630086272415c83dd08a605b42468133155e155c3bc879d109e1fa400e88b900b22a622abc35b0aae138427284e90cb10d6e26987f482670bdc26884df0ffa1e443b487d7003a04ca171c3970aad00f605b80bb0c6e00f414b40d187462a92043c44501a2102c04a8aab151a118c0ab808706020d6c18d82e30302011a557c7a9155b134c3e24595803207b41cd859485ef134426f87b0810f0bdc08b808695570bfc089806c881703bc55440d188160344054442585ee10922a2c2df04f106a60d485448817102c554c707154f134c38e4aa585be0a5a205c0a901a203be26884df0e190346222809508162a34231815701a203bc0438aa386b60c6a205c09505fe102c4c947bb8032039c0f6839b02e616560598595136d0cbe26887ba85cb13443df42938a3e10d421c84371326291c14982e5089a0cba523c095148d2a8616082aa8e4313443904a9f87da295c5124a47937a291c0234a9d8766294a4aec09512ba13521b3c435087a0d9a54dc01903da0e7c0598a09123903d607a8042932f0afc4cb8a42953300a444d440b881601b254bc4cf1105109604a851f084a021a2b1c021113624c201dc01d02e6008407382c91496158c01d4a95890e115c0ae4a93896606542434a01888a14a450089ca8bc324742f0838e93d700a400c82c502e627aa099c3b3005204ca548c3b300520aba547c3b3005223420dfc087037e0512546c321064a114a29dc1ed0a752a2e0de889e836306c42db4a5182e600e2468c01d12260abc46885cb07c616fc5284a898502006c1cf8453057e267419d890a950f292c010893a8a3f025444f808704c20512211c51f084525be1f688a100b60c2c4b785c2950b0fb41c78a570bd12a0e1cc82bf00360a3c484c909125d0f7e19d83de925f0ecc49743df86020f8c1c7413380b2244a07bc3b1055d01a6099806901ed019e099806701ef102c17f40f581ea03dc1ef8046950310d421d83c294ff01ac03784150265189e196827883a3069c0c0816702d2189c0e84a7d863609e41a582fc94f70c2c4b24a79825e0752121c3550635090616c80488137026c12081a2818707c412180c294ef065402c889894eb06543164a738052153a538c161091229be2fc859294db057c492c92505550276193809d00dd294e0148a5289ef08040dd816a8647111427b85150a1e08fc472425384a607d218dc31b064529ae0c0816884ab08d4472825494d305ac0e6818293a70c0451589d293db07ec4f6816884ab09540b54a678a52143a253c17d02d1122e22284a70916143a239c42502850dee10a80f6829309840a441d185620744158847306f612942634907832a241a0e8c1d108e529960cf819d03e91186101816908c213f2531c52909f5))) (q (q (ReplayFast.packedGroup 6 0x134c56cc0bd104a18f42b380bd007a1de437980a3014e005402781930e9e079446682270f392b5e0c9804f003a2b5c4668227121324243bc4ad783ca2a563bc80a30e9d18f62b380bd007a00a454a86dd002a013c0c9854f0b2e28b40b6804f0a9e169c31e816695a720d4226882c956f0054027819311312a5626980290ace02f401e86f3002a013c0c98a8f94e62a364e1889893d321f4228884e9387169c4e0c1dd030d266e228882092731d8405387889213029c3ce4567817a159c3e74907819202a2468c42d028919360cd88988c73213c22788748acf134c05e87e889cf21d4226887c88c7139c39a43d9889a207a05ec2f70da602f426f803d09ae13443718015009e064c41f81a90ed10d76294851482630c7450f40bd8262113c05e82bb89be0aa626887fc826302f426f84d1026211443fe413185ee134436980290766137c01e8445106a140c3718015009e153c2a389130b2e18342e8833b125e0bf4181819b152902f626f80bd026202ac2c24131817a029426f82ba817b137c01e86d3017a0d74154844d09a2155c2b382810752069417b8769026620d40c980a702460c5431c864d082a04c2154c4df017a159c1ae80170da6111426b84d10a061da4099883f057e118c14783d901de17042e2888f0c22179c1548a2f0b62080c1d682a7107606ac55b84fe8b3f064c2c6456787320e5c2ab41a9840618b205ec6d309be0ecc01480bd009e005c2b381a911a1159e01483b300360e6446842bb80520aec00b8907089a134441a87b10f220c540cd804d121215242a782b90582159c2cb859f0d61241e00b80290a060afc49785d109a2151c02687908da7137c364c4d10fad187626881328b731e340538764826704cc3b441a9872e1cf205ec03d017a111401484d103521b4a1efc759014e1dfa154c3df0551167e03189c102b90d7626f82bb807a134437141a9951e270c15d4133814e1e42085ca73044e24e2068c0430b72012205ec399072e1b2204dca2d0c26266a043c1770b3e1872033c39713d100f603380d10f52019c04380bd01a2241c07e84450ab2026c19082ff0842113c1ae807508a206a4007810b007a04cc355410b817a0064033873501a3019c556844500ce021c227845106ba01d405e810b01fa156404d832105fe10840d48019001e2b1401e83f504f20344550490789ce1cd400c87a889cf001c48287888217134c3e2879d0032246205ec087089e0d7401384450ab20cec2288067017a042c02a89db0ba2183c41284578a9e165c3d48821103e06540b0815d0556139c22b84848e5320943d488210f120654052858d0e69042e05e80670f9d02f6222808706420bfc1f1844f06ba009c2288067017a01542a785490b4e161c394822702160484038818b030d1ca62a7859709a61f14569887c8e4f134c3f440bd89a6019c3f44087817a021c03387f486bb0a7c546835c817b021c0338ad0810f1ca40338ad70e4e1ca40338007010e241405187cf0f121d840148a310b92019c14f835d017a0c0c4f786aa810f1c9c3948067053e021c1ae87cf104a1ea439a86ab06060c940f6839f0582241c41047278e52019c3938ad7803a1ea2544c4cd104d1c9e3948067000e1c9c48287810f9e1e243d485970b4e0154231881f089a20840ca861e8e4f019c3948825004e11143e789db15ae115454480690e4d2b5e02a854f0b2e207c3d48735089a16340ca882087b301642228a3107b12b561fd82fe8e530a7c394835d064a0c0c05e806709a61f143f486bd10fa007401182c113de25642e480590b322b4e3ce80a1123302943a7472980ce001c39489050146134c48c4781804e0de42a780550f01246601387c50fd21e743bc801d00aa089c1bc813b0a92169c2c3810d07c628fc48c887c8e53019c2698027088a1f143f4874f0e52079402a89db1132065443e844d00d221d2394c01d00361ca22d5c1e502c216ac0ef4ad189a6213a1adc35b109d2b3e2698788959b256c2a68597060615dc29d4acb958e2b2641284cf10512b1e26984dd11112b16269874e95870fec1804a939046208454987ce958300640f2815e957f065402c82271199158e00785629557008c5554abd80462562552c19511991c863f28749103e1c8443949c182da02340234879903e137443c49a1832a165c2d3861b8c3622e249cc5a7030d1c8600c81e500aa065444c4463857e009c2228053123e0f664ac85d1060627041554069857e17442e482ab1386290a033c29f088a01a42ac832105fe118c21080750136019c1b7409b8642026a033c06909a2137c222832105fe136c42083fb0f220fd426b883f05ee0a7c23180750ab2108419d845103520d3413c87210156019c05482df154a0f6414b47218aae1cf439080d1001e1ac2034c4d109be01a43fe4637835616c21bcc027134102fe0ca858c814300640f2893881370de41be89b9052e02fc31b403d86420bfc05083ff007a1034097863700e2026c063413381a204ca55dc16b0426059a55cc1d908152ade29284a2944704ec494491f804e28d2468c44512b6270c489458589a2155a281c4df08c31344416406980d20bda0acc88f152103ae39280a30ea901a614f846100ea111407582fd05fe10842c280ab00d20df41b781590676009c00e8a23057e0e6446883ad0762137c26d84d1107e) (ReplayFast.packedGroup 6 0x6405580fd053e1be426784cd0eda1dac1f38195016e16344668aab0b22165c10f82930c22176c2da8093103e00f4408893901fa1204222824f10460cfc25989850a290f9e0498758861f07b449c805b0032009c1a08379123e001444c85970ba217742ba819b05560bc436e82b9060618a429d41d78282024c0eb80fd07ce02ac00c80a9061e016c26884d7107e1f5c0ca81a888af016c1a0891f144910ce268881887cf05041b5c0930b09098e3af80a30e65075e049861c837f1d7c0538786829f02940518752828305040498133037e053c007801507ce10cc17680fd0192120414f80a90e0e1b74355809513921f3c0ca84cf099a20a4413826310460cfc1b58085113e10b40a283c303ad0dae0d589a912b9098e2278529049e25ec12ec4ff13c613e20ebc25d04c613fa0a0c43302760f9c1a08075012604cc22781bf029e207c007805b05da03f401480c9090200f414f86ab099e1334414882702821f3c0ca845710460dac25986430c7e075c26244578682113c12783e305ea127c2ea83ad111e15ac4e882ab00f2087445e4141888a05020a7c1bf0126198c21983e70266113c0df82ed08e600a402d84cd099e153c2d38a570c1e17442408093088a197c4148827029e208c29487cf032a115c527818488e7024c40f43e787ce06fe2198133089e134407e80c907661204049803d088a206402d83ed093e148c26b84db0e1a0cec19f883f108220ec2948a01139612bc21c8387037d10ce0148093007a05642198463003219d4412443389a20ecc01e809302b200a43c880a50e7a0064239870d0866065402e854f1226165c19f815d107605b432041598bc22062099c09302b204cc2ad809302b204cc3fe43078eb6029c3c2413382660c1c268801d01262b741cf88950b9216642c681950f9d0c1e01e813301261782099c307012604cc2198825032a016c185801d07da22ec2e985dd0b1e155430f443381261f5a099c093026510be3b180a70f15056604981590ab610ca0acc09306ce056400e830b09a200a433a805b14ae153c4ad85dd0c1e133c266899f09ca0bc44c1819509060cec3ea87db085e1f6233ac46303da02dc3e745e189a220422adc4d10fe910ce21980930ff9148e4918a90893f0d04455447380ae27da219c36702b30564176c09310490566185801d0052024c1d983ab0f22029439e8399114225b42f085c105da056220dc787014a1cca1f3c093007a20421b3c093007a2044187c4d1060f00f4049881885870d9c1818992855f137c556414f867e00a452b89130bba0ed41d782f507ce053a127c529088a1454287823f0a4608d4472843b04d2141c531409389a6137c04987c4829f12cc2e88617055623f424f82c3049d042e18184d4817b134442a4093829e024c26f80bc8127134c049810b03ca006426f841b0f3a2afc3f4410b8bfa024e26f8093029e02f626989e88127134c014809303ca006436680bd016f065402e889881271b3405e805d1166158c0ca814f09be1d3c05280b70d7a1e7408588fb002a168c2d386f3111e15ac2ed809306760d0419f871d1516220a049c0a50f3a1af4340867d00ba00a431782af05560c0c1878307076a0ebc15c8297086602ec2ad89bd01261c7205bc0a500ba158c0ca86b70f2e042c47d80150b46169c374888f0ad6176c05b833b06820cfc3898a8b109902de37480a50f2e19dc33a86b700ba00a431782af05560c0c1878307076a0ebc15c84330ab602dc049c13b00fa01e40d68092885f12c44e540b78e26025405b89bc828311cc0a0842f0a2922f615c8ab29167053c3ccc4df0c7117f626f8a948837029c3bc427781562b920a7c4df155a2b6400e85fd03ca00f426f88bd04ee2b8c02e841b044e134c27388cd03160afc07e80ab01522b5c33e86810de6053c26c80270046221c38e86bd0b6228bc26a81ab11060c0c0c488b31305053e02e8005146225642df85d109b20c24182828f073a053a20dc4df117a2ba213bc01d032a02842cb85930b1e171c2ed868311f609dc02e830b139e2b7c00242778f32029c3b8414f85560ab420d8276829b05340a780b091f7016447d48bd8bfa007456c8a1b00ba00a40f288990a8e174400285bf0abe2adc26f8a8f057e27ac45e82ab0606134c1a0818b0de61af426a871c95cb03f405445fd89be17f4562cac50146134c3bc4adf85460a322fec4df003a2b640148a8f057e2b9402e80050a8e256426985bf0ba20c24182828f055a0ed41d785fc821701640854a8f89be2b7c014801d15b2065450d805d151d2ba6269890895cf1e743bc805b14ae294c4ac85c9076a0ebc18483050bfa0a3a572c03d15c7134c4354ae189be2b1256fc4d309cd2b6e01485cd125d2b6626f87268bfb0e84340867d0bf9286e26986cc94130c5448cc8c314120a42464c5690b2d1e0626f86f28d9b00f431ec4df10d5167e26f87c48b17120414089b28a8b134c26f879c817b137c3f440658332019201ec545007a02f43d4454589a615122b3c0530d99151605e803d0f890d3e48c879c807b159c01e80bd0c7a2b6c36e8193009e005456c8445127203f456e859f03da048c2cb8ab7143615a42bc858b0f02008c1cf806500c202c4181808d01ca0bfc17e83e30842232411686610e0e1aac3fa8829069e01141fa854495bb1d84051873495b7)) (q (ReplayFast.packedGroup 6 0xd0c1c983b5003a02b4012848b104a079426c84dd0fd2015455b854f0b2e2b040b9848d10d62b1c37984b587f628fa246c44510ce19ec43f88810dde166c35d448b8502120422943b5814a02b43a74393814a02b443584e70c0e120438c80250e410d0e05682ed80762172171c86b04e3181c38e41c78cc220440e3870682ab1dfc052872a822301743eb40bf88120ff2056c2f709a20444056827109be0b8c0aa801d022202fc22680ad019202a428180ef0f2219b454383ed0d62229c181830d072a1b8a171c61f02aa007408880ad004a137c176879082ab0444056839702aa09c602d805d0f0505561718397072202fc22680ad09be0e2c138834302aa03bc3eb839306060c34371809900421ac41cac09509aa14c40788a648133007414085470c4217740c582f509aa01bc19d8098872702fc1cb84df04e20d0c3eb80ef09ae20fc088879107220554171801d015a0eac01e80210ba61ac42c785bf05ae0a3415c82b306760d4c1b0827906fa1b8c0c98a2d0c26252a1bec095025e0cb403643438222241a138c38b0712137c171839507260e641cb801d022202b4337879104e21f5a088c0ad0222017436941118ae60442095c12b04f1044605f844d015a00ec222834306fa137c26b84db09a2140c07787d70cda20fc420880d150e1ac408a8303061a1b8c04a84d500da123408981110a25045616b84450522229c2e183e30d06175c317833b056e0acc1df82d304f2146c289821f022a26b40c4437d868602fc22680ad05d200ec0038075004a151c2ee85c9051e0ae426f84d709b61344281866d108220fc4068a8705660ad4358833b084e0ee417a83e302ae0db41be8a49008d0d0e1cb839909be092a176c3ed0a8e2a142ee83ad122222ba04cc09905cd09d604a895d0a620214468889e84e30174012813b08e60bb42a4853d12520c3418281910b0e0d0c25a424b814a1cf2103c95d012a234a0fcc3bf06be0ada05fc0bf09be024a056c5730159055e22285290916143c1af83510a3609e2056c553015a16cc30380ee81e305f407840cb8242031a056c5b305ee00942a98445015a0ed426884db09be009422287d70f22210402a83fb0c02256a056c399072e0e4401280bf09be135c1c4838b15a61cf405287910276014c2a4854f0a7a161c2cb857d021a042406780cb0242092c0728207018e07840af8173015a16040fc415582ae09c40aa8275141916ce26f843285c700ec1cb82e28a2b137c56942418b6601aa0bbc1950c3502fe28a830b02ee22842e185d70b9216641cc801b09be1204140803b08a602fc1208975139e008419d84d1034e1ac2120c7a10fae26dc54d816d01ca039c120869e817f1f2c40680bf0f490bbe1778927071d0ed61da80530bd217244ad828f06060ae417f82b507c6223230fc4df00762032145c28b12d20e3a303c44507cd05de2408281136605da191c323056d17860ca81ee8b6b0254036459b85ae090e12183f907ea29f20f7c025036625e20bbc4df0a2a0c2c4e280a505ee00742da805b07da134401e83ab0fae174c2ee8021032a163c2df86090aaa15b40ae8161123a12240c281c304120e540f7859b02ed16d626887908a2b137c28a84df0b6a10ca0e8c1d1118116d626f84d1088a1ec433687d706d6071c3864573803a0bda2adc0250c61154e26f851580761396268880c89c30d8c0de8641098a2ae404444c586c606f43208089007e0aca25ac125021112b62c4810c894306ac47f447380ae25f2121c30104860bfa16bc3b905ae0ad21f3c153038d0f6642181bd13ea0d8c06d808a876b009451a43af832a23ea1b5c19505db00740128055000a15242c786830c350a4e222829285ab0b54153c3b905690a4e2068a36838f12b41ac82b3149a0ada05bc05b07da22c2049c4d1106900f602d8a60807700f401d80930f5100f617b803b816e00ec1498093007a2044410844d104a207c0e38add03da24e402d8019073e0afc14785730b8617240b685d70af6166448f88c3099a1b7429d83031306208c1538707145e209a153c6410df10a4e01d80b70525093e2e185c90b8a175c2f3824e85270a4c049803d003a0dac1cc8433054e0afc14785c30b9217142eb85e70c3a093e1cc805b07da093c2a342a7854e113428142a786d60e64049803d102a1d94053878d00b60fb42688ad3057e0a3c2e185c90b8a175c2a385e7049f0e3c15382f4829f053c38f403b816e093c01d82ec86cf133443f42ed812620840e3c4510fe900ee00e824f06ce00a405b8093038e0ebc15f82ed073e07b401d828f121617241a0857b0b32151c05a858d00ba0144090818b0daa01ac55480950d550ebe049830f87b220820e3c01d0052032404984630cc6016c52b85d10b92181c1878821089a207c15f8a4314a60aac1478309060a0ed41d7833f05d61384250845908ba154c0e384b4861f024c23180fd15a60afc573424f849e02dc149c09309a21ff42288834849f093c1b3801d057e2a0c54e8adb09a20174049873d014a1dfa127c0b70126134456941d7902a1134409414182661ea205bc0b701261ea405b82f6826713443d840b7826605040eb80931272113c01e8add0032204402d8825061e093c1f380b7032a1b2c2c688c9112d093e04987cf032a13340d48826816f024c56e882503da24e401e881100b6) (ReplayFast.packedGroup 6 0xa040158825061e207c1cf81ed090229640f983a914121b7408a824112ae0b8c01880fb0b2e18d401789a6805701bc13b80fd015620940158607028d00ae13b806f0266017c0558825064e1aac0f6839f05020ea40f980fd0076204404c86dd022a1f3c0848305005601d40a3ca8901230f040708203028d00ae554802b012a15c40488632864f07b41cf801d006205cc52d4115873e007408a43238b0a2b72184c61d127104ce03781330f5201be26f806e81030f0427e406f80de017c574406f89a60c9c26984df00362b642cf81e50612089c055805b01fa1364466818b032609dc3798887078227344a6830300de16c410180e10102051e0a384fe83f707ec253430989be0cb426f830901fa02ac303805f088a134c26c87790cfe221c4ff83230b610cb602f8ac481c3080c1e080e10a6d0c9e02f85fc8647080c1e0853706aa262c070c16913120382184c4d30c790b8e0e88452858f134c42f4291899a1c3a13ac4d30fbd095e5018a0108520f12103c12f040d088e46a8486840f025428f85310676081c0d5865a838f04ec11389aa815b02b43f4405f80be071a056c4d30f9d017e02f80ad1531071e056805f0f8906c6269885c8133007404c416f899a1afa0a6c3270c4d04ae0a689a0813307b41cf8098822b153c566410d832a0612084c05b003a1864148816f114e05b42e485a702ce15ec0d580b50206224204cc30d123101c602c81e30c0e1bfa035c9cf1146225202fc05f044602b43e78059015a088c3e786610076201402f80fd019202a414080710e0e181c408809900421aac12b806b01e31b7404dc193061a05bc2cb85a7013501ae04a853101e2081c53281b500d604b40fa4099807620143038811003a14f431089650aba062c0ca81930606208436e84d500de1134355808d103e0b245284071815a088c3e7803b100a017c00e8445004a04ec2a785490a7a04342cb88db0b0e05b445c8a2d03161b7404c881112ca0c0c0378071011a048403c82eb021102663308a5d13fe06c4411405f80be00ec0568223100a11143e7805500ba071a02fc0ad0446118c04c80c900be0094010828104ea00ec4028463073e02ac00e84450f121f3c3308707038e1aac26684cf104e20a409782d7022a0c0c18686dd012a291c03682d3025509d601d880504af114c120c1d10d55017e1cf81ed003a153c002889912b6165c2ba8303016a14ec02f86dc8447134c04c420d8f3602943a64207812a227c04283610289078e02d80590f9906c619d8191836608320c6ca2912a1055e0b98ac0829b0c2c0b7413d80b6222a092c3031369044e0d98188821b05a40b381f70941026605680991049027602d8a7a8133027407e80c9015202ac00e80ad022611541a1813d00b6162c340810d0fd2089c09280990cfe1c740a68303061a1bcc0ab8021072a1af20b8c36106a609e20abc54f0c42169c0c5818909aa01bc0d5809708150536113805b01fa007405680c912ca008426c86bd110e0b5c097814d0566147c15c86f3136a064c2e389c31199053633f833b06a6095c13c819306fa1bca097c3bf06c20ada04cc2270b16016c22a80fd003a02b406486790e3604bc1818309061a0c1437782750d76008444582c902e62a1c31080990b2e169c302815f08ba06440c683e90312078c1e581b0825f089c02d80fd003a02b4064896500421aec26c887f05ae04bc15b82b3077e0ae428f89b50dde170c0c9868311f504be33d833b06c20d4c12b82790316064c3778095025e01aa092c71d07b2220a086c05b003a00942a785a70a9a162409d80ad0d0211cc1818309061a0c143f4822711f60624086810709b2062c0c881b307c60fa41f88121024a01c444483c70cba1bbc37881570de904f61a180ad0b1621ac1718025003a014c2a785a70a9a162409d80ad088a1fa411388fb031204340c981b307c60c041ab86f1147e21ea089c09d003a02b401d84e709022174089886b0616016c4b28021027a074435e413d80b603f43f28227032a136443c856d04ae18b443b83e306760c8a089c03b015a2174303871d015a139c00e802500a6152434183af0fd1043e1ea8a46813b0ed41c9801d015a00ec052848b09ce1d3c42e882509b213740f28889027a1fa402e814d0cfe221c38e810f06060c34379811300421af416b84d5012a02740ce819f0a62278431641138a9e18842cb818b158213540b986bc821f017400e80ad12ca008435e82d702e2027633f818b03261bcc04e84d5012a0cb403582790226043c1df83610a5610c20a6c05d03ca029400e80ad10fe1c6c0a68303061a1bbc1118021040e1aea111c54f0c42165c0c58ac109aa05cc35d414d80ba0ba400e80ad050203244b280210d760b5c0a6817182c2165c0b7c5c70bb6182c4da414d8316064c3778a47012a13541698240827b00ec056885d003a009402b84730a9e151c002853d06120c142e48575058e16b42cb8681007621740f28ac102c205343f4816d02de05c40c8816902ce07dc0d581df11fe088c09e85b6858f0b1c1ce828e89170e4c05688250616029400e80ad09ba123402e81950c5a07dc444874f032a11140f280a10b5629c42cb821f0a2e176c245448d815a1fa2245c8ef11750e4e1c983b5815a1e721c9c0ad06860e4c22a886b09ce181c38e836b0fd10e4e1a180ad05c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1134236424f88f2286211dc47d069908d604a8046834f049c08c413980fa0f8c10f8139023d02fe05f8510824b076c2654111847608d2075c2b90249036e164817313f102de0d382d903020a32038c27f0011000626f80010c3a137c12784d707d2036c05b80ab00360e64038881b0f4e016407e819505cd02de12783e909be000413180b70bba036c14580ea81b704441f4824f09be000406d87cd00360e22088c3e9049e137c000836b022225bc401424f89be00041b8802b04ca0ea414482870036093a143c509000e0c6c225424f849e0e641f68059051e0a1c51882a3054a0b9446f838e8513001c4738a10850f17a42ee82a1071d0a1615f850284cb137c1b8802b000e239c3e9422580b60cfc54f41118eba028c398400189be044400d800107b1044600084df07d20ea41d9802906e20cb423d8111083605540a2805d130104461d48371065a11dc23d802907660fa426884df10320444489896d067e20ca110c47f15a9052e23f8ac280030dc4196847f029600041d483b309be134440c8285050e0a2449788a90079052e1d48371065a11fc268822102961efa110c02907660eac54282831539052e26883a900520dc4196847708fe0ab402c8a310a9a00142a48adb0c1e15fc2c78683057e0b040a58871032a29dc0c3818511ae22e411082250386082413242ad86e211fc3f1428587da0e3c2f185e5111e175c156828500790ea626884df06d620321cec201037205aa1cac47103b6131a1c9c93b14950dc626d84df06e10e2612788a0870f07dc0b68164870b0164487437f80b60fb419f852286fb136c1b8c4d110810dae015809d09b6001c22584d106d611dc420436b807e027441a431b863611dc23c881c863720e423f881485cb0fb4457428d82ce073c02342778e6e02943c54153897a11ba08bc4e1097a090a04ec02b013a0264079c4df158d027626f803f09a621f204cc00711cd00c605180a70061022e26f8098807f0b940158007089611fc1b882e50056001c225847f04ee00fc21487ce807f027400e82e50056001c225847f04ee065401f80fd00b2045c079822d030e169c2a780250b42182444584db019211f424082810e0e1aac1ac812f0116147c1be86dd062a2a4a079c09d003a0b940158007089611fc13b8195007e03f402c8117019220a4145836b13421724079888b06b204bc35a82b30a3e0ae437383150519045e0a984db022e2b720a9c431022f02ac173403f84ee0b940158007089611fc23e809d05020dfc064831b09b6118c0a980ab06d617243838117045600fa18dc02b05ca09dc1bf809d06d6001c225847f079620a433987950e220e6408b8359025e17142e382b3056e179c4d083d1075a0e3c02783e30dce0c6c17d437f800e112c23f8455072509de26f827705c90bbe221815c85cf08ac31642e585ce0b9404e881102561f3a173c2e508660b94268809d02561f5a172c4df09a621ac26f84d3013a04ac3f4428b8aaa166402c81768457080c0544175800e16ea0a9c7cf09021664394411782a60d6409782b3056e0ae41e889b506060bec1fb811704f20e14509416380ba0f7a06dc75901461caa045c359007e0acc15b84f501b605d4045898f02c504ae02e812a841f014c012813b095a1532103c73f01461daa0c7c793014e1daa0a2c73b014a1e3a01fc16b02d20d6409781b9056605142998a1309f600fc234818e813b0e5404e4197882207520c7c2b305ce10f421c844106fe27fc17d847f07fd05d621e843906fe0ffc17d409d878e2abc04e83c5013a2abc00d8399040e01c41d4409d955e02741da8aaf09a2137c103830b073222842e185d70b8a179c17783e507d617e42e08561003602ac064802b0f420e74035802106761a64159822b05721eac259818f12a2121c2418459032e1464107862b0b3a05d2103c2e5155d027607e80c9155e00ac26f84d70f4e0c2c1f6805b016e02742ea85d30bb216fc30485e705160e24103805b0dfa0d142394207893612043d087b30d320e1c3d584b3040e1b3c2434473804a288a22ac4db0eda029c3ca44318eda028c3a0442989b61f6a1f4c02b000e137c26884db089611fc42043d989a2092e125879087971d040528794878f2abc01582af0f5e001c26d844b08f61ed21e2c4df01d50ed626f877d014a1c921d4c4df10910e7626f839900361e9c4ba87a0872b2abc26f84db0056001c1db87b4813b004404e438785b206040b3846f008e0e1c4c743939272001c26e844b08fe1e7c053877a86fb0edc43c436195c62042115c2d9030208aa04ec02101390d5e209833884870d8c0de84ab13e9043e08789bc81c311fc121403181c216c401889cd085a262a1a1c47d14b90cb60158327800e112a0f9c09103e50c8e3f584cd0fd10c3e54b8884860b1fb426787e884ef00ac003844b048311fc56341f3904e1334412414790da133443541339036133440c4115903a133c40c4109868a0642048c4d909a6221a037c3c1015100ae01d806f005601d6272880480bf00ec02f407187da016c18588a680df00ec015805f89be06c2015c06f00be0c8c037805f061201bc015805300e100ae015827701fa02ac037810900ea024404c4109805603bc0158277015601bc018809989ae134441f4031939a038404185b0805f135c40d402b84ee02ac099801d00de) (ReplayFast.packedGroup 6 0x2a942698a750b22164c10f85610d0617e40c284df0356059c0b68883088a12cc4a884850572145c15a89010a2203ca2cdc4d3058d162e26980550b16137c138c03b04e221722c5c05d0c7909d628c844f15c209d4270834315b2162c269859b00ba015438b459b803214642278451088a06ec1638195014229d42c98683030a137c0d5892d15761e7405382050a5203ca2c5c4d303ca006455f82c78056137c4f4427595c200ec13a82c709ba00ec2698862858f1464228803b058e079400c844f08a211140508abf0b261a0c2c584d309b221822c5c529125a06ac0de810d0a761c5409886fa8b1322642a486831381160e0b682348b03134442b457789b221420e3c025038d14662bb85190056213a2bec1fb03e9149629289f08af7087c05f451989a614622bbc4df0a3115d60ca83cc8ae70d141e6457185521fd2199c7f9034a0ccc25989770c9d146601587fd09a200ac3fa40bf888a02fa1d5c19b075511ae26f8ad0882325542bb80b2817f07e429480bf06b90c061598445056e0c0420882fc872b0e5423544fd8406038a170ca2705a2116417082b288b326e44a4441782e6003c0af4409809e11621eec4090bd90a9613d82a481b7007c06d41ef80aa07ba00dc02100350f3602a8416815f0f3405743d387ba0f4a241c01109f911c6238848289970b4428c410d80ba04321e3c0550995014602883c6888f00c4471441d84fe23d21afc44706bd094620e82508adb01544a244f5889e13d20bec00702f90fde22883f68aa701740c2455180ba0bd21b1c3630565147e0ca89ba849b004454341df844e077a117c9d902cd006e00d80e70a3d070e00e81950b2e169c45c8161030e061410481c303ce07ac126822e8a97137c3e443cb844e0f2a1c0c05d070114be297883a8a87149c1cd839f0fe912ee26b882488d3147428841e98682261a074c0e903d1101e02b80550f99024626f809086e7101c21088f0838b07141b984ba869710841fa834b0429020629b8203065e11a404041fd840207f40fa454180460b0419f89868a7f025404240b1801a02c2005c023001514ee02a810c81db0b3c076450b8a16128a10dc21b0b75105e0d9894512ce23f2130c00f082d082e13089dc81d305cc22040af815e082c1d0858301d114ce11885108a5f134441145278e6a1cf41cb872e84a309442934439887210fc1e1431986320852295c34b1291148e18e831906aa1034153821485b70b2c10a414987da115a076c44f056a0acc16d844f05c1020e21680830291037607680dc8a3f283c01b435f807600221a8c35f06a1146651382730565144e297820113e1143653686aa84bf1434268825e837306e40ff425f8a1a004455841bb837624b412f816a8a1b004453686bc877b0afc21240fb81ba0ef407d4507887e23ca146c2b712920a32282c93f043913fe02b89e4825307d4119812889fb0b0455e42118472084227cc50d09f10b86213828a81a709ec170853f01a60022089c055022513ee01f88e289eb250c4a382cf04e7109c1394137823e046c11e8136899725141a4891b138d0f861628925125509ce14c88f906ee0cc2062c3e11409030e06180c483e309bc13981f081bf0f0410180df043a13f2098c3fb044214a4098421383b6084c0fa44a98a5211ec2544087810e15021e9c43f07a60ad41b744c784ce09bc0e044ad868a015c01285a88397123c0e58492848b1354122806c895700540cd831109660bba250c4b312a2121c2fc8602893f12f44ca44918b5e114450b8279074512364a0846e851b233c1468a20831b05cc0c6893082a711340a9448b899a1aca241c6a5057e1a9a239c80708e30b1416487f088db134c3f7435186a2085222cc193002a17c222ac4d10e69112600e8894888713443e74441888207940f6882c88831d440f3873687330e64412417d8076112a0bcc17902fa07d20f4c4310d321a740f48690886310c435881ed0d2510c60f381e50d290d7623d835c85b70ddc16d829887cf152c0c3438f88fe0f9a145c38f05150cc61c78330869b0e3c1a64143871e050a146c38f051908461c78210829b0e3c0a64171871e05c2149c38f052503861c780e086870e3c1a14429871e299220fc38f147110461c78644881b0e3c4ef4233871e08ca13cc38f11ed08561c7827883eb0e3c0fa40d394d6297c069821514650e26013838887ff0d0444943f7863e11e424740b181ce25542bb80b087d3079c1d543e5832618921ecc16d14590f460d983cb8aa206221e3c19303090f16013854e876b177431743ab802a22621d4c0510be900e65078038874b00740af438f871e285433043a3863e150a1c7c4d309be19fa1c4c5cd138d0e0645b818486eb007c44d892a86d7017445f862e869b0cc414e8a1d04f10cc61d183a504f10cb61ee8504839b05a40e6816a85cf05e40da8166855b11444d242a384fe1124223827b0922125c20a83810661068612281a084a710441d340d7842a035a108c21104a5088e0dd81fe826b088c0c240c181820314208813481af0f5406b4143881a0a8a042c08511a2022203fc42d00fe050a059c0e7001a02ca152c9d10b76236410b844f0a0d0a8e1e789d2854311ec533428f858a2662146c405079e107c13c428b91f20a641e789f285130c8414c428780ae127a0a8c15106e9099613f83b684c7)) (q (ReplayFast.packedGroup 6 0x62602e818884e314ec465893081c70f04071424787060e8a122c45108f20fdc50b8493048e148211fc02b053106660cc86ef03261f0a0ccc19903b21b42024c04900e108e621e843f074e08e20e7c195039d08e6165829506ee252210ec2cf089e0e52108c2dd0429081618e8318840317742e482f3071622520ffc983115219c20f4c3b3050d0496233812483b3066c0ca86d6839f05cc1f341bf803e10220ddc36710f9069600f8622832f065c53c87f4832f137c2bb41718326013c2cc85550c35056e04a824482ab00542d385a10ad2171c2c78063136a00d40ae4143876214e2099c4cd09ae213a091c51b08a5043e012810282030404371810109a21b72082c4e308b9040e02b854e8203134c3c040ff804e015c0f440cf82760ecc06740b18582261a00dc0210606007444c84110162062c1418121003601ce046807280a3165c2d38a2d0c260142073c51509cd035613e83c2818f09ec16f80b991f202d60158008816711d42268902810b05e40b3407f888a258203bc44f140210fc1524065856609cc15a405f89960b82009c3110246004c032404980560c84467828900920bec082897105960d641aa819704290126015841f05f20a32015c04900560502024c02b055d00ee1ec8166805700ec015807500561464228826b0056146422782cd009200ac02f820480df15bc4d7405f80be0f340ca804900561464055801900de24e406488250b1a165c2ed86ab0f120b44159833b099a133c413882904ea056402e83a90a9e1b74012810f0e0d01be00c80ab00be0f340ca802b0a32134435882d1144e01dc0ae859700de164a03bc519144e05b4080821901a901be2ed82b30676146422286830bf201bc181829712e20e9c202840f0286206426d805d126a2102037c62f13fa20641a1883a80bf01240158519089e017c3eb87d102aa0f7c0b980e70b2a1f3a02fc00f009200ac28c844f00be053c13b89310b2e01bc20d805d0ac5017e0ca80490056146422780ab00be20b4217881f088216341cd85970af202ca02fc00f009200ac0b989310b2e01bc03b805d102206fc02f881880ef0124015888b061101be303824b003e01542a74049805614642278077079a0124037807f032a02141a186070a560c041aa82930e161c2437b868d031a12cc0b980190572257c1774085809200ac2868077005602d40428706816b01bc11c40858056204400783cd00fe0654024805901fa00ac28c844f08a2111440f817312620f9c2c9821f045a1a0c08681ab010a20a453a8031081613840ff826f0845021628c844f14ea059c205813d04020764042407f805609c2037c02b0a321144135802b0a32113c166802b079a016402480ab00de01fc26886aa80ff01642b184d115b901be2ab85630d61012603b802b04960f34015851905a201bc13881950566289c21380fd089e1144303836306a614bc2428331052e0dcc05a8171082a104c19481a50092087405c807f105a206441284b307da195203fc07f018e19442788656818f13bc276865280ff192c32484eb0c8d012607e8519052e0dcc18181950146016402480c7008a05b40ec81e1039e01fc0ad816b0b26084448086830bf203fc0c2849d090d02d621d83d5137a0a6a037c519144e03f4015845100de02d441a84cd106d02d607e8519144e01bc03b802b016a0a4438640b581fa1464513806f0056181c099851901fa289c037802b016a12ec41f40b58a320b44159833b079a00ac22a819500b200640f6858d0b2e164c2bc85db0d060bd4178818702060c0c31480b480ef00ac1a5802b0a3211441be882106fa0bb428c81bb0032014c0158195047e07b42c68a770b2e164c00f85790bb61a0c29d818700ee0bd43178103060602d41c8829705a21aaa11fc23f06fb06ec055823981fa00ac05484d109ae00c441f41bb805609c41e682ed00a600ac28c844f08a211140ca823915ba207c06485630ae6208c35582d1144e0acc19d837d035606ec496816b157628f211cc02b058e0f340ca82ed09b600ac28c844f09a220b4420857309ae20ec11c883e879b00ac1a5c4430fad0bb601582ed088600ac176834b0a32113c1e68811103e0d0c180833b0aea208a1e6c4d105d90df629d856f00a600944d1434b89a2266c28c42ed805614642278451105a20d440c87d706860c040ca883b06760f32166c461103d0b1e22a873c8563003c00a8686854f0b34153410f8a320b440878a268433086450342718a321144135c0931041095612a882907e2204212ac3ed07de2072125c0ef0e0d08fe0158824847b0df4564420584961344231405f81ce1652015c05f0156134c01584df069d00ae269802b09be0bb209ec16b1576102c13582048177131c205402b847e017c05184d300560b1c28c84df012203cc3bc88830fd208f40ca83af00b221ac2d385a10ac615cc30486bd13fa0b441818311027a02ec14b423f80be024411c80f2847b1464222852b06020d54291833105fe0a5c166834a838f06cc0e3413d8de61c7413889bd10d604f435e42398a32258c0fc8331068602942278451088a02fc5008255047208f411f80c7054214141b989d105620a5a02fc05f15b1130e1348182890b275426182b280bf162c02f42758a46088202fc05f04ea00ae01584d30f3109d657081e5003209d42cd81950142) (ReplayFast.packedGroup 6 0x80c0624079836606fa032c4df0035016e213823906d9006e556805b0e4e019400d808b00f2006a04ec0a511b901e6269805d01fa09f446e890501da01e444589088037134c26e805d013a024400d81010136213a00dc27d120a111c3bc874f1116165c0108481001e09f40f2815701ce239c00d8852813b003c04e80a90136212c0e4819700ba111c445876e81531ba409586ee813b003c02e827d120a02740f280a9025607240cb8933088e1dba054c00f0376212c22387750042006a04ec74302561d2a03cc00f0b2e07243a5815710e501ce02e84ff068a06cc09c811280cb0744550405b89a61f1404e872701162374076802b0566089c26c84d30502016c0e886bd001e01cc03c80e30152019416580b711f60f9c2d3817311161dca05bc19503321c6c097834c81170abc0794079801e21fc0e7887680e7003c26984dd00b609f4130801f03920cc44f488810b7621ea028c30300b615242c388db0276083c08382eb024201cc03c4041822e049200bc1d102b202d407881d1017e0acc4718001060e01443e48017098a010200bc00103a202fc18380510db21e8c3e48193002e1fec05b82e70fee132426d880101320cca028c0010f4602943978019014e00ac3e48051098a1c0408781c907361fe2028c0010f461fec0288701012a02dc17385310fee29e416b812f073e291c136814d02b60ae407a87f9060605b40ca84a080a300043fd872f003212b41e583eb0ff2026440040418f461b643808015032e0104028875a802f01740e8808b008208f4080801704221bf200bc017061a017404d897d0ea9026e02e809a847b1e8c36c87010ff61d6c0c9801503dd03c60e887f503a21ea411e87070f9e0174078423d817e074413e8009127209cc17a87a9003a015c01285470f9e239c414823d134a208a11ec1b30729074605a81d08083029c29b832f0406010419b4051821e014205fc2d9017e10cc11e42d989be08f215dc4dd0b7621ba11ec0bf06c108d602885db075107e601588dc817f02fc05ac27d016902fe0fc8351017d084604d8100817f07443e781d10f5207e405f805b01e307cc16b812f05ce04ac1ce8821073e03c40a6c14d02b502de16c8181046a02da0fcc57103a3137c04e4191802e27ea04ecad1013a238a05fc0bf047a03cc05fc0bf02470bdc55740bf83e603f407182bb04fa007409184df07da06442dd80bf043e2ad410780ee83230fb426884df003a03bc3b484ad1075048e15d801d03e6074407e80e305ae09f40c885bb03f2084405f8123043e0a841f1835b09a61c1c107876086b70f6c38e4191803a03f4071835b0e0e1d84411834503221f3a1adc01d01fa038c269871d11061de41a281910fd10aee15d835a83a309f447581d087b7083c3bc41f3811607ca1cfc1fd02f205a20f6c39f03d90f6626c846c8037006c4b243d79116072207cc21901f10ade15a82b706aa1032116c22d02250d5e23c835687ab1f2420486d88663089c19841cd839a05a4261898c801b0034349800f0e49003600c800c80230f5400e80110d310f563d1800f0d490f4e40084cf0ff90e561a285dd0c2e142c27f431f832a15ca05dc26f017502160fa81b7010907260ca85970b4e0574309810c810f0724043428b85020e5212cc34304b10916015828a809b0c7c1224013809a004a06fc08101bd036e00b80da87a310dc1e943cd80460f820d3c0a5034d037605180dc813300ac04c426984d2144a1e5c0550bc10efe02c83ca876300442a043a7874e1a340128696874f007c01086f8874722d4317435386a62522006c00d0d310226046808882eb00ac0ba439b84fa26921ccc5cf0bb60be619f898305f20aaa0b1c05b02c500fe40a803f0fe50e56293854307310e2e26f8aa0824f049c2da40ad8da602b2099c13310a105be0b786bc81cb015c3f040cb83c20394065438389ae20ba1bec27b1219070e1cb81c286ef2294317437389a220ea128c49904a10b9626f8aa683e30cfc17240c184de07c4060407784f616ec152850700ed0d9e23d893e86c7135c26f881a86b30d041724357889a291213cc27905110c7626b87d884b308840a58355081a0c7418f83fb08fe00ac052828b04b2287a1a8c00111c50cc602a83d080d328c4034417d82fa01c2196c47f127d0c6626b88368613000403840b5816a017a14cc3210ab20bfc22782790531099e3638a2d0e59096629a826704b22382180c47f04fe0bd422542fb867e244c1c685a885f30c0c15c823e85eb00ac51d42f3832a2a32176c27b0435038e2d8820300622734071842d132107b60f68410848706ac0864201861608020bdc1b502f504961b18243024a1902111c22312ae10a2001ca430b86175c19f89830006265a170c88f0cb10b7e22f84a885bb01744d0410582e6165c3028105082d0b4e0078173003e2272168c01914e50ace33582b2859b06ac29f41c38892171c0e142b3959e1e72156c27b05590abe13d88ec81d7054c07580b2838701740e1429b84fa23aa14bc153065a098a145c2b508b20efc1454295884a275c280429385822482148c20314d501de2288076842308541a882d3056502e613d83f907ea02e416f8210851b0bfc5158356808b0f6c1eb8044850f0afc07f428389ba1a3a13bc19503261b7a13ac371105109ce000803f013a208207bc02701ed))) (q (q (ReplayFast.packedGroup 6 0xc0c355815b0371010e001814d02ea002c0018123036207cc393814d0056099400388e709a621ac441887d00ba0cfc0fd884f00860d3c3a783af0146169c0838778808721f443580190086049c484404383ca006405580fd044e2afc115886702d205ac0b681ab02be232c0c4400b800605340ba84df0d92137c00584e4807b07242b4805d032a0c4411a813512d60cec0d580888017000c00580990299002e26f800300020aa400184df0246002c05380fd03c6135c06180c9005203341ce80d5102e20cc10281950342003c357809505ce14fc02181ab02b60614181803d0b4d035601483b3022610ca066c81b06fe20f2061c0c30b0a03f40558019045618b40ca80928187135c07e883d040e206c41b80ab00320cfc1f681f1040a065408b83810ba6008c0d586090d66074444f82c313f9029e15980a5014e030c1d98029019a1ccc0a2873900ba0cfc0ff8117046a0c0c00681290d89033600c80cd102e049c41940cd803200a4268881900ba045a061c02b0ebe2a8c2dc8163029e0cfc0ca84d70032063c0878aab05ce072411a862d0bb61b2c0fe80f90c5d002e0a6847f00560c9a001c14d00e2002c00181bd0c8211ec0b680c30f9e1ea440881f300d603ec3fa81051041030e0058727029a000c23d81bd001601c406e80c310b207cc294806b01f612bc422885b067607ea061c0dd000627d40fb81bd1576053423d8641001601c40f98a2f095214a403584af06760d94571805d01f624b407489e708ca27441d680d701aa0f3c061810b03f61dd435d80cd0e95042e085876e81f7000c03880fb0299042e425892d024e279c00786b6820b00740ca81fb061616f417740dd800619040b6814d08f606f400580710f721ef402e87c7145e12a42948757096212bc014833b00d61edc22d87c11482279c3e181db0d3501ae156820a8007002c038814d024607cc00187cf10462014408806b067e017415787f5003a05c436e8183104a042c18180dd09aa207c355847102720412085c01d00ba0cfc4c183770746174c27482b90582163c1d285830d55000e00581b100161c9c0f9800b024601c446e813f02fe0174269884f1106007419f81710de6060c001877900520ec41b5810b0d79000e19f801d00ba05340ce887500060c0c26a83b10d79067606e829106061af416083a282e305c418683b48307062c0ce819f03fa18b20bfc07100162b8a09fc4d310d604fc19f884f03f621f209fc05d10f621340ca801d0c5a049c101877682531354173815b0345049e02e8a730391046600e8195134218b453982030ee101ae3e78823100a2044410833f11ba07ec3fa400b80e20534035800b03e603ee32089f5037a11dc1ce8a2f095214a408c84bd042618ec28e83650a1e0ff421d8a8104b9002e26f800b09c903761ce847702f611340bf81f50852147424b400b89be04a4091806b04221b240a681f300160acc1b9833f03e21754268837f111e18443fe87690cb216c41018a6d0356129c53585250945002e1b9805d067e002c00e891709a20bec3b4802301ba29b2005c05d024e04fc06e80fb0306069c005421180d6070e157814c824f1fec19f875b076600a448b81ff002a006400883030db2049c397412989be01c4219406b89be01c40a68129037a19040b6843300d61f2c3d2880909ae065440788dd09521fc4258801d06160bba035c4330d9219040de806b01260174320816d08f606f446e81c3145e14a4496818100222aac0d0420b88f614a449f892c80d711ec3d68a6f0f6214a449684af06ce060419d87a304be0e5c03541c380ba135c0ca87ff117200742cc82008253137c038843302461394364814d03860acc46e837303e217742ed84d103e60dfc2aa81291069070e28480fd11ba070c19f84d10ffa07ec41a41c38cd2199c3fd8833038620ea094c2dd02520432102c20510661b8400a8311007a0722102c27709ae0fb419f837f03e20e042ed81ab040a20dc2d88764840b08142d881c9002a1b2a102c6e5002a07220fdc9cf0bb60b720d0c54f039104a631b875a807b176c01e4119837a2aec32089f508ee0e742548529097e084c119846881bb0b9c0fd80dd027e04a400481190342092415141fb846208cc0fe84a683730b9c0dc857c83d31474299412985ce04fc0fd81b90251069e0bd813f12ae08cc0d341db8616120a074c47b05be112a01dc15d01d20582005c6d90d4a008c00584090b2e06ac01d41d1905e034c35941cf8f9e006c3f0415782ae1ea20dac1cf0ecd00863d1875b0d4a00841ea40dd827e080c06e404382f2010a0c1c5b1065e27b40da8182839f1d943b184ab0d9506fe1d887f4829b0dc4565411f9582099a08dc11f066a046a021c043043207d209ec22f03b6132209bc14b04b20fec110804906aa0adc2918137029a082c09e40fb827e080c27e89ed01f5055e00d87bc829b0adc1dd82048277238c01588f9143a0a7409782da8273173c32c41258b5e093c026824706dd044e1f688ac818b009c062403383660d2419882270226168c447856b006504861f681e880670aac01989ae822f151c2e885dd05f1043e02e836b0bfe261a083c029073103e6181815a81eb080c48a40f1869203da073c349085503161a48722817f0ae412240b78062080c19b40a981f208641018a69065d022e01885370782) (ReplayFast.packedGroup 6 0x134448f85dd06b22062026c93b13610126018834a808716bc02684bf097a1294205403b8076247c2e4403b85160a4a009c2c5002500e640f82990db900c601782e5000200c401c8281004b134c26f802501fe21aa01cc00100620acc013829f15b20cc426984df0052213a009c173002500c6018854480670e5c14940318002009c029853d0aba0de42d685a7146a17242e8803105d20e2c26f87270662134c11383af00720b0414984830cb217ec2018347067a0f2401981e5074217ac2f785f30bbe0c5c04784dd006e0fcc10780ae806700cc0d583be8073169c1d789e9083a2132018c001071600c42a2403383be0e1c44e40318062009c26f84d315b203cc04883bf110606ac0354031804e00cc56c402f801e0e2a014c4df09a603cc0488883055a01da012c6bd0582213a010c4df0d79007e1af844a8037009c067401788fa010200ac229032a25fa008c04b002a00c2000c0011596136c000801104e9004e00f804b0071004607980018002006c0a040018002006c03a40018036092c01082e9015a006c00088250022004c0958821002e0a6c40f401785d2004c04d86dd0256208400b86ab003e003c02e827d05921334413802911ce060c3b081ed0e6a2414159855b021201442bd882280230ba4008805b103d004617480170d5607cc1578821032a09c42b981ab0416208a000c02105d2005c13e801b015a07cc012801100520e9c0818001039223ac049400185d2005c008805d09a2140c53687fd02e60b4c1648095000207840d2839114aa0a2a012c02105d2016c0f98021015a006c1748017054e02a405b82af00ba13442818a6d106a158c3b44021803602b40108707102207cc132802b01be1d8401787f5003a00ec1a18357027a1c1c0128823036607bc204818b0dba03844ce8a3f064a0f441dc84f9092900ee3fa82650686208c410845305c60b5435580e100be1b72017c34310461c1c05a804900ca1aaa010c27d003602b40108343002e1c1440c86a900aa007c01d8815005e0abc473821b0fe6075c3af8397049900be1a1802e80770d0c00b86a908f609f401d87f309ae206c10d893f0ebe158c409403b802e1aa4007800a804303bc00d8021086602640384021815a015400d8021002e205c35480891029008600d80ad00aa07cc132802b01be00ec22982e305aa00441d380e104ee010c010405f862a0202021c0550156002c2d3856d106500863fd81b3004100ee132802b01be02d4024832d00860a9c05d80a90562017c1d3827703fa0014060858f007502ae26882610d61029e0c0829714d501de294847b04f60d9c176807708962a0421c807f1402141c4bd40a58a5a0442051c52904d2025c042c1790cca021204bc47703d1025600f83928117079c44c401b89be006c0d84039811e00e2044c2610366065449b405b86ce016a040c055032605542b6406d89820702032c0790201006e26f801b06022b8a02fc1cd02d5016e27a844f1286016c4a3404f8606072a021c32d013a04da020c02b0ab20c8413c82fe807f012c36b403d8096159a018c01f141e036a014c081011500362a782f28017153c4d0400380060534005809911c5002e006814d00060e3c0148003029a0e3c005800d09f6004e423801b0fe90036005800d0062000405e400d801600c4000854b029a000c1c7800b001a004c0918031007a0174000801709be00443ad83d70d4900f626f803e8063238c001401381c60f0407a400d829a000c1c78013001a00a6433806510410036009814d00060e3c0e7800d0026002c0a68003071e051c0958132801b0034009c0290006004c03283188053000c0098065063a000c091800b0026135c095858080270534001838f06c5002e0a68003071e002c018803d0036004c00b81cf10421aac02e800f0a3e0724101888b0ec1004e0058323000601040058029007a006c0188821000602d446e816f00ba006c00781c90ad2222c56e8939103e02ac07e801312621b742c98683021a06ac0b3840b04de074c04b8a7e807b00c4005814d00060e3c02087e110ce21a40ca80170d72003c0218865096606340b982ef05720c0c11f88dc8063002c006c14d00060e3c0ab400b80060d4c020812311ba00ac076805f009e00c4097800b00ca00343e887d50fa61a7c3ac817309561b541a6872b0f761f5a006c00300160194049800b00ba000c09188dd01da013c0208065006200ac02f800d0562072403680890d5e1a1c259803c811301742b18173036901b6356888b0ec500360ca800306a60a9c097821500be04ec1a6832904a6003401d806d0b26025c34182430815002e001804f025e053446e80310056017c076812306a601041c784df0f9a205440b86a91026002c0c6834d017d013e001804111ba03b4015805f029a048c1c7836300ca0c74032831900ba019426b883d105e1acc0c685630a3e0ae43b580d90569002e3e688150db61aa4409800b0ebd010e076800280530d4c0bd82cf1286251c10e844f12a61232005c04f0ac5001e0ca84888007053400181750016010c40287a90f9e000c0158007029a208c0f9839d11ce09944108811032a017419f81fb046a1fd436e80890e6a2b7405280a30052043c1cc800f0b4e1aac16681848113017400c81c901120b443b04089867e08d436e805d0392176c2a789830046)) (q (ReplayFast.packedGroup 6 0x137c003827f00aa0c1423f801e800f137426f83c5005e00c4003830513422202003c3c50c1a134c26f802708fe08841fd830315b2001c43e4031878a169c26984df0061003626f83d9001a06ea017c5a70b2e09fc42587dd075e02843cb89050e8500961ff830b10f9006e02a80e4801f212c0e487dc8013003c12581c300110056228801191ce0532004c00500020a7c004801100350026007800500020a7c0128703004a009c069827b001200ac00a84070a8d00562e885dd046e0052012c27b06be00861db814c80370a7c00bc0210299004620e801101a605340f9820b005e14a40db843b087e027c03f8045017100564098815102e15d43e6400f85ca00040078057004e151c2e885dd03f208da007c2e5000a09ec000800f002a002401584df002e004415d401789be009c069801710ca21a41a4801b06560ae44c380550fc1006e43488670aea1f8200bc27b001200ac01383210512088415c830f0692261c02a8304802b003c000801509220cac15982b9018a137c1568868802b003c00084df002a0044159886706f2169c1d787e0802b000400784df003601c412080408023005c038400f806600940008027000a003c26f8015006a00442c487e0802300d41be8071013a00441e2816d0b2e047a008c16902ce06dc068821906f628cc063400f804a000401384df001e219c376809d0021003e26f800f006b015401f400f89be0014012809d00e2000407e8027078a151c29e85970ba215ac08f801502da058400781e506920832012c0250067137c2488ae2806321f43f483af0f3900be13d82ed0b760a9421c83c3084e095a012c00109be00f41e285970b4e00540b081e703ba061c3f4401b804e0acc43483310fc100560ec81990fcd00463a381e50035003e01389c70572011c04684b700f50016002800f0a1a00bc002c015000a1c1c077800580220004002834100ae009c00a80b10a19004600880150ae1001600a80110a1a15c40ac8001000a0534160814b04420cec18189b505c21702011c7c9032a06a448b875a80270cec0a5880a802300445658371002309ec476801105d2005400986ab104200ec3e74013802a000400882e9053e004c010c07703e5004e02b802709a20bec41d4011802a000414f8011055e00c40ac401180222b2c1b88011802a00140008011002600840118825102204c454440238046135c23d827b127a204c098882e8047009c16281730046205441a8131052a20da011c055032a0dd2010c7cf0fa61f340a5822102620cec18183210fb21b5407b804b011e066c2e5856500c5004e35886a90262122a008c015000a0004286834b0026004440b832d10550046008826a802705640a5822106760c840094007832a001c2fb897e802b0b940008015004a134c56c8001002a001414f863d0052009c02a853d0ad60f142d389db0bba045c039401585ca03cc269800504420c0c00a800115b201540118021096a215424186c08043015401083e509061baa011c001000a005456c82210606052c1fd8023032a015401389db113225fc2e481e5043e04743a289ef0861008e240847f14560a7c1468339086a0dbc1508090802b0b9456c8001000a005426f80f300aa008c140827f08fe0fec0a58221142e0cec1908199079a022c31c844a8037012c3264015853e006c01980310506015401384d30d860054360403380360b941fd8a1704420c84013805509be1af40cc83e90d11006e00d80f28063010c092401b87f6088450b83210d461a2c350868503ce009c02583aa800b00c4002800f0a1900161598031049600c401b8005009200040138059123e17442ee85c90a1a00e401a80330682019422b805b05e20a3c02e83e30606006c25e80b304aa02941ae40339032204401987f2806f00140248031006e000201dc82500020a7c2408011099a208c03b8826806f00dc12a845702b100de13d803911da00d640a81491041006e4098149103d004e13b83cc802306542b683c700de168401a89be800b012402c80310002006c002868d0e1a1c1c4b9870100460132002c0310036012400080110fea1aac01d82c1104a197c013827f00b2247c1bc8959018a172430785970b4e0c0c411829308fa0e440098821000a1b7451f823b00d2075440f812d097a11341ee848e800b00142b2855f011e064c55b8061019600da009c19514ee24c429d831302ba08240f584f1035a06bc25c4011804e09fc02c891f0b9229b4035803900ea01e4008899d064a0cec147891708c22ad411180b280230164013806b00ea23a4013829f08e6004402686d900261fda008c82d0ffa004437140798ff200cc41a407590761fec160804c8073009c02c854f0b4e165c0ca853b0c26057200dc03104960124018801b00721aaa037c027069206cc037856c807300041bc85970072208c23e80750922208203ac931127e207a01cc3790b4e0ba402c8349036608b403c828f0a760c6c01c401b800229b400d806b012611441b982650085006e035802700b215342bf854f0b4e165c0ca853b126205741c281ab02da07cc2d8816503ee006c3b3876d06ce1d8a035c02700b214f42b5891f0ba2153c30a85a7069206cc062822d0ada039c078828f0a76128c03e8251038901961a0865900bf1fd40a187fe80bb02c43fd405b80a6009c11281be80a3) (ReplayFast.packedGroup 5 0x6048c000824b05ca0006003801d001215c400280d304f60024003801900020a7c00582e9058e2414159814d118e0abc00b800d103e1f3c410831f1045003626881210ed1002e004815904f601c401580208013001c004801d08d500260058001053e002424d80288013001413d800b000e000400a80d304f6006414f84df09a600241a0800d120a231c159802915b2071c3bc400d8e5a1d2c3a685750e9100263f0886710d20024432400b829a00340004009869215d2003c00704960b94003c00b000a001c23a801b0002009c004800f0fea1f3c02a89db002617442e4881f057e290c15580ff06060cec17e8810801f002c00280110036001c00080270012008c20385470ba2172400f8013001e136c08a82871061003e0078529012e13dc042401f804e101c2a385dd0ba21fcc02f87c9068215441f588010132007c0514023861215c2008c00b0036001c0008009000a008c1598053004e151c2e8801100a220441a08013118a207a009c5470b9211d40c08a6b13ce113425e815304c603ac12d82b9042e2564214804e802317743f983590fe9003e1c18067077a20fa005c01b0002002c0038009000a003c14f8703080e00bc1c4818114d6279c22682b904b601b4237400f804e1fcc3fa87fb00ae0bea005c0250036001c0048005005a0004007827f0902009c14f8571029a004c25a828b0022242c005844d0509009600d80010012001401182b300a60a7c38180270a7a15ac012802f0302279c0d5807b011a0e2415c8046805f009c1c482bf1026207c17d882a804b1fcc3fa82250ff5002e41187cf00161b7200fca6b0302098c10b8153129e279c05388e9065e13cc24f808306d2108408d401b8046001c00480050002007c26f84d308d6006c01383c50a8e169c2e4886b01fe0afc43a818114d6279c0a9826301d6085c0d5825b0572062c21481910aa61b5a00fc023000e12040008027003e137c269801b078a151c29e86150bba15ac43583410b520ffc50580ff0802106415e82bf15b2220c0d980e702a201ea011c00708f205f4000401f801211aa007c27f1209002e0c9856d00de0f1c2d185a1057e18442c780e70b4a22e41048086800f002400080070016003c3fa88210f9e20441a081fa801f001c00080090016003c2038027078a151c2cb85a7003e20541a085a9071a282a00fc20102ee1f32007c0070002002400584070fe6065c3fc83410045002e00787f510421f3c02a80270015003e18483d3001b11fc0be40078002002426f80070036134c26f8027078a151c00685dd001e00943f0811910cd003e0078846800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17921 : (runProg 6 (evenMask 217) (s17921,get4 s17921 0) p17921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s17921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7696 u89 89),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u83 Z1404 83),(R u48 Z2350 48),Z3794⟩,⟨⟨Z336,(R Z7826 u105 105),Z336,Z336⟩,Z1712,Z2734,(R (R Z6643 u105 105) u122 122)⟩,⟨Z622,(R Z1923 u69 69),Z3054,(R Z7118 u89 89)⟩,⟨(R u83 Z1025 83),(R u112 Z2070 112),Z3432,(R (R Z7427 u85 85) u105 105)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7713 u89 89) u105 105),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1474,(R u112 Z2429 112),Z3861⟩,⟨Z404,Z1770,(R (R Z2810 u51 51) u53 53),(R Z6824 u85 85)⟩,⟨Z671,Z1957,(R Z3207 u122 122),(R Z7185 u122 122)⟩,⟨(R (R Z1142 u82 82) u85 85),Z2159,Z3517,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩⟩,⟨⟨⟨Z187,(R (R Z7731 u89 89) u122 122),Z187,Z187⟩,(R u96 Z1556 96),(R u112 Z2485 112),Z5267⟩,⟨(R Z506 u66 66),Z1822,Z2879,(R Z6875 u122 122)⟩,⟨Z771,Z1990,(R u112 (R u96 Z3309 96) 112),(R Z7247 u89 89)⟩,⟨(R Z1198 u85 85),Z2235,Z3633,(R (R Z7546 u82 82) u105 105)⟩⟩,⟨⟨⟨Z268,(R Z7794 u122 122),Z268,Z268⟩,(R u96 Z1606 96),Z2669,(R (R Z6506 u89 89) u105 105)⟩,⟨(R Z563 u67 67),Z1860,(R u57 Z2949 57),(R Z6988 u89 89)⟩,⟨(R (R Z908 u17 17) u50 50),Z2021,Z3352,(R (R Z7346 u89 89) u105 105)⟩,⟨Z1307,(R u112 Z2287 112),Z3697,(R (R Z7660 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z7700 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,(R u32 Z1424 32),(R u112 Z2377 112),Z3810⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7831 u105 105) u122 122),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1730,(R (R Z2759 u50 50) u53 53),(R Z6724 u105 105)⟩,⟨(R Z640 u9 9),Z1929,Z3105,(R Z7122 u89 89)⟩,⟨(R (R Z1068 u17 17) u53 53),(R u57 Z2086 57),Z3446,(R (R Z7437 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7717 u89 89) u105 105),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1484,(R u112 Z2433 112),Z3875⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1786 u33 33) u51 51),(R Z2835 u115 115),(R Z6831 u89 89)⟩,⟨Z705,Z1968,Z3248,(R (R Z7212 u82 82) u122 122)⟩,⟨(R Z1147 u82 82),(R (R Z2186 u105 105) u122 122),Z3525,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7748 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1561 96),(R u113 Z2516 113),Z5440⟩,⟨Z512,Z1834,Z2891,(R Z6914 u122 122)⟩,⟨Z775,Z1996,Z3321,(R Z7272 u105 105)⟩,⟨(R u32 Z1221 32),(R u48 Z2243 48),Z3641,(R (R Z7633 u85 85) u89 89)⟩⟩,⟨⟨⟨Z293,(R Z7799 u105 105),Z293,Z293⟩,(R u96 Z1644 96),Z2674,(R Z6519 u89 89)⟩,⟨Z588,Z1871,(R u57 Z2956 57),(R Z6994 u105 105)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z2025,Z3378,(R (R Z7350 u89 89) u122 122)⟩,⟨Z1317,Z2310,Z3706,(R (R (R Z7670 u85 85) u105 105) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7705 u89 89) u105 105),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1440 96),(R u112 Z2387 112),Z3820⟩,⟨Z375,(R (R Z1737 u33 33) u50 50),Z2782,(R Z6750 u82 82)⟩,⟨Z650,Z1934,(R Z3153 u121 121),(R Z7127 u89 89)⟩,⟨Z1100,Z2136,Z3489,(R (R Z7441 u89 89) u122 122)⟩⟩,⟨⟨⟨Z150,(R Z7722 u89 89),Z150,Z150⟩,Z1502,Z2453,Z3885⟩,⟨(R Z480 u9 9),Z1796,Z2840,(R (R Z6836 u89 89) u122 122)⟩,⟨Z719,Z1972,Z3260,(R Z7239 u89 89)⟩,⟨Z1163,Z2203,Z3572,(R (R (R Z7519 u82 82) u89 89) u122 122)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7752 u105 105),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1582 32),(R u113 Z2554 113),Z5491⟩,⟨Z539,Z1848,(R u57 (R u49 Z2901 49) 57),(R (R Z6952 u82 82) u105 105)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2009,Z3326,(R Z7280 u122 122)⟩,⟨(R u96 Z1236 96),(R u112 Z2273 112),Z3651,(R (R Z7637 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7809 u122 122),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1650 96),(R Z2678 u115 115),(R (R Z6524 u89 89) u122 122)⟩,⟨Z605,(R (R Z1894 u33 33) u53 53),Z2965,(R Z7018 u105 105)⟩,⟨Z1004,Z2029,Z3394,(R Z7370 u105 105)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z2315,Z3719,(R Z7688 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7709 u89 89) u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1456 96),(R u48 Z2402 48),Z3829⟩,⟨Z383,(R Z1761 u66 66),Z2786,(R (R Z6795 u82 82) u89 89)⟩,⟨(R Z665 u69 69),Z1951,Z3181,(R Z7152 u105 105)⟩,⟨Z1105,Z2145,Z3496,(R Z7461 u105 105)⟩⟩,⟨⟨⟨Z164,(R Z7726 u89 89),Z164,Z164⟩,(R u96 Z1546 96),(R u112 Z2474 112),Z5095⟩,⟨Z488,Z1818,Z2865,(R Z6856 u105 105)⟩,⟨Z724,Z1976,(R u48 (R u32 Z3280 32) 48),(R Z7243 u89 89)⟩,⟨(R u83 Z1191 83),Z2223,Z3616,(R (R Z7532 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7769 u105 105),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1602 96),(R (R Z2649 u50 50) u51 51),Z5650⟩,⟨Z554,Z1854,(R u57 (R u49 Z2908 49) 57),(R Z6982 u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2016,Z3337,(R (R Z7332 u85 85) u89 89)⟩,⟨(R u96 Z1244 96),(R u112 Z2280 112),Z3666,(R (R Z7641 u85 85) u89 89)⟩⟩,⟨⟨⟨Z322,(R Z7822 u105 105),Z322,Z322⟩,(R u96 Z1658 96),(R u113 Z2713 113),(R Z6633 u105 105)⟩,⟨Z616,Z1911,(R (R Z3046 u115 115) u121 121),(R Z7057 u89 89)⟩,⟨(R u83 Z1021 83),(R u112 Z2061 112),Z3418,(R (R Z7380 u105 105) u122 122)⟩,⟨(R Z1382 u19 19),Z2335,Z3760,(R Z7692 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7697 u89 89),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u83 Z1406 83),(R u48 Z2359 48),Z3795⟩,⟨⟨Z346,(R (R Z7827 u105 105) u122 122),Z346,Z346⟩,Z1723,(R (R Z2755 u50 50) u53 53),(R (R Z6644 u105 105) u122 122)⟩,⟨Z628,Z1924,Z3086,(R Z7119 u89 89)⟩,⟨(R Z1041 u82 82),(R u112 Z2073 112),Z3433,(R (R Z7431 u85 85) u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7714 u89 89) u105 105),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1477,(R u112 Z2430 112),Z3866⟩,⟨(R u65 Z434 65),Z1772,(R (R Z2813 u51 51) u53 53),(R (R Z6826 u85 85) u122 122)⟩,⟨Z676,Z1959,(R Z3210 u122 122),(R Z7191 u89 89)⟩,⟨(R (R Z1143 u82 82) u85 85),Z2177,Z3519,(R (R Z7512 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7732 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1557 96),(R u112 Z2487 112),Z5288⟩,⟨(R Z507 u66 66),Z1824,Z2887,(R Z6882 u122 122)⟩,⟨Z772,Z1992,(R u112 (R u96 Z3310 96) 112),(R Z7250 u105 105)⟩,⟨(R u32 Z1206 32),(R Z2237 u105 105),Z3635,(R (R Z7547 u82 82) u105 105)⟩⟩,⟨⟨⟨Z270,(R Z7795 u122 122),Z270,Z270⟩,(R u96 Z1608 96),Z2670,(R (R Z6507 u89 89) u105 105)⟩,⟨(R Z564 u67 67),Z1864,(R u57 Z2950 57),(R (R Z6989 u89 89) u122 122)⟩,⟨(R u83 Z967 83),Z2022,Z3359,(R Z7347 u89 89)⟩,⟨Z1309,Z2295,Z3699,(R (R Z7664 u85 85) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7701 u89 89),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1425 32),(R u112 Z2378 112),Z3813⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z7832 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R Z1733 u33 33) u50 50),Z2771,(R Z6736 u85 85)⟩,⟨(R Z643 u9 9),Z1930,(R u57 Z3117 57),(R Z7124 u89 89)⟩,⟨Z1095,(R u57 Z2089 57),Z3447,(R Z7438 u89 89)⟩⟩,⟨⟨⟨(R Z113 u19 19),(R Z7719 u89 89),(R Z113 u19 19),(R Z113 u19 19)⟩,Z1485,(R u112 Z2434 112),Z3876⟩,⟨Z459,(R (R Z1788 u33 33) u51 51),(R Z2836 u115 115),(R (R Z6832 u89 89) u105 105)⟩,⟨Z706,Z1969,Z3249,(R (R Z7227 u85 85) u89 89)⟩,⟨Z1148,(R (R Z2187 u105 105) u122 122),Z3553,(R (R Z7516 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7749 u105 105),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1573 32),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z5441⟩,⟨(R Z534 u9 9),Z1845,Z2892,(R Z6921 u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2004,Z3322,(R Z7273 u105 105)⟩,⟨(R u96 Z1229 96),(R u48 Z2254 48),Z3642,(R (R Z7634 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7800 u105 105) u122 122),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1645 96),(R Z2675 u115 115),(R (R Z6521 u89 89) u122 122)⟩,⟨Z591,Z1873,Z2958,(R Z6998 u122 122)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z2026,Z3384,(R Z7351 u89 89)⟩,⟨Z1325,Z2312,Z3707,(R (R Z7671 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7706 u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1444 96),(R u112 Z2388 112),Z3823⟩,⟨Z379,Z1750,Z2783,(R Z6753 u89 89)⟩,⟨Z651,Z1936,(R Z3156 u121 121),(R Z7130 u105 105)⟩,⟨Z1101,Z2138,Z3491,(R Z7442 u89 89)⟩⟩,⟨⟨⟨Z154,(R Z7723 u89 89),Z154,Z154⟩,Z1508,(R u48 Z2471 48),Z4831⟩,⟨(R Z483 u9 9),(R (R Z1814 u67 67) u115 115),Z2841,(R Z6837 u89 89)⟩,⟨Z720,Z1973,Z3261,(R Z7240 u89 89)⟩,⟨Z1164,Z2204,Z3589,(R (R Z7520 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7753 u105 105),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1599 96),(R (R Z2574 u82 82) u122 122),Z5492⟩,⟨Z541,Z1851,(R u57 (R u49 Z2902 49) 57),(R (R Z6956 u82 82) u122 122)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2010,Z3327,(R Z7296 u89 89)⟩,⟨(R u96 Z1238 96),(R u112 Z2274 112),Z3661,(R (R Z7638 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7818 u105 105),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1652 96),(R Z2679 u115 115),(R Z6530 u89 89)⟩,⟨Z606,(R (R Z1896 u33 33) u53 53),Z3032,(R (R Z7019 u105 105) u122 122)⟩,⟨Z1005,(R u48 Z2047 48),Z3399,(R Z7377 u105 105)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z2316,Z3733,(R Z7689 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7710 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1457 96),(R u48 Z2406 48),Z3830⟩,⟨Z391,(R Z1762 u66 66),Z2787,(R (R Z6799 u82 82) u105 105)⟩,⟨(R Z666 u69 69),Z1954,Z3192,(R Z7153 u105 105)⟩,⟨Z1114,Z2146,Z3509,(R Z7470 u105 105)⟩⟩,⟨⟨⟨Z165,(R (R Z7727 u89 89) u122 122),Z165,Z165⟩,(R u96 Z1547 96),(R u112 Z2477 112),Z5147⟩,⟨Z489,Z1819,Z2866,(R Z6864 u105 105)⟩,⟨Z735,Z1977,(R u48 (R u32 Z3284 32) 48),(R Z7244 u89 89)⟩,⟨(R u83 Z1192 83),Z2224,Z3617,(R (R Z7536 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7777 u105 105),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1603 96),(R (R Z2651 u50 50) u51 51),Z5746⟩,⟨Z557,Z1856,(R u57 (R u49 Z2910 49) 57),(R Z6984 u89 89)⟩,⟨(R (R Z905 u17 17) u50 50),Z2018,Z3339,(R Z7343 u89 89)⟩,⟨(R u96 Z1245 96),(R u112 Z2281 112),Z3668,(R (R Z7642 u85 85) u89 89)⟩⟩,⟨⟨⟨Z323,(R Z7823 u105 105),Z323,Z323⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2718 113),(R Z6634 u105 105)⟩,⟨Z617,(R Z1919 u69 69),(R (R Z3047 u115 115) u121 121),Z7073⟩,⟨(R u83 Z1022 83),(R u112 Z2064 112),Z3420,(R Z7382 u105 105)⟩,⟨(R u83 Z1394 83),Z2341,Z3761,(R Z7693 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z7698 u89 89) u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z1409 u89 89),(R u112 Z2375 112),Z3799⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z7829 u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1725,(R (R Z2756 u50 50) u53 53),(R Z6719 u85 85)⟩,⟨Z634,Z1925,(R Z3101 u122 122),(R Z7120 u89 89)⟩,⟨(R (R Z1065 u17 17) u53 53),(R u112 Z2074 112),Z3439,(R Z7434 u89 89)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z7715 u89 89) u105 105) u122 122),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1480,(R u112 Z2431 112),Z3868⟩,⟨(R u65 Z437 65),Z1774,Z2823,(R Z6829 u89 89)⟩,⟨Z697,Z1960,Z3211,(R (R Z7204 u82 82) u89 89)⟩,⟨(R (R Z1144 u82 82) u85 85),Z2180,Z3521,(R (R Z7513 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7734 u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1559 96),(R u113 Z2507 113),Z5306⟩,⟨(R Z509 u66 66),Z1828,Z2888,(R Z6906 u89 89)⟩,⟨Z773,Z1993,Z3317,(R Z7254 u122 122)⟩,⟨(R u32 Z1216 32),(R Z2238 u105 105),Z3637,(R (R (R Z7549 u82 82) u105 105) u122 122)⟩⟩,⟨⟨⟨Z272,(R Z7797 u105 105),Z272,Z272⟩,(R u32 Z1642 32),Z2672,(R (R Z6508 u89 89) u105 105)⟩,⟨Z565,Z1865,(R u57 Z2952 57),(R Z6990 u89 89)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z2023,Z3372,(R Z7348 u89 89)⟩,⟨Z1315,Z2300,Z3701,(R (R Z7667 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7702 u89 89) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1430 32),(R u112 Z2385 112),Z3816⟩,⟨Z353,(R (R Z1735 u33 33) u50 50),Z2778,(R Z6737 u89 89)⟩,⟨(R Z644 u9 9),Z1931,Z3134,(R (R Z7125 u89 89) u122 122)⟩,⟨Z1096,(R u57 Z2095 57),Z3452,(R Z7439 u89 89)⟩⟩,⟨⟨⟨Z141,(R (R Z7720 u89 89) u122 122),Z141,Z141⟩,Z1486,(R u112 Z2436 112),Z3881⟩,⟨Z472,(R (R Z1789 u33 33) u51 51),(R Z2838 u115 115),(R Z6833 u89 89)⟩,⟨Z714,Z1970,Z3252,(R (R Z7231 u85 85) u105 105)⟩,⟨Z1151,Z2189,Z3560,(R (R Z7517 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7750 u105 105),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1574 32),(R u113 Z2549 113),Z5474⟩,⟨(R Z536 u9 9),Z1846,(R u57 (R u49 Z2895 49) 57),(R Z6939 u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2006,Z3323,(R Z7274 u105 105)⟩,⟨(R u96 Z1232 96),(R u48 Z2255 48),Z3644,(R (R Z7635 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7801 u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1648 96),(R Z2676 u115 115),(R (R Z6522 u89 89) u122 122)⟩,⟨Z593,Z1886,Z2959,(R Z7009 u105 105)⟩,⟨Z989,Z2027,Z3385,(R Z7352 u89 89)⟩,⟨Z1327,Z2313,Z3708,(R (R Z7672 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7707 u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1445 96),(R u112 Z2389 112),Z3824⟩,⟨Z380,Z1759,Z2784,(R Z6761 u122 122)⟩,⟨Z656,Z1943,(R Z3157 u121 121),Z7137⟩,⟨Z1102,Z2141,Z3493,(R Z7443 u89 89)⟩⟩,⟨⟨⟨Z160,(R (R Z7724 u89 89) u122 122),Z160,Z160⟩,(R (R Z1513 u85 85) u89 89),(R u112 Z2472 112),Z4984⟩,⟨(R Z484 u9 9),(R (R Z1815 u67 67) u115 115),Z2853,(R Z6838 u89 89)⟩,⟨Z721,Z1974,Z3262,(R (R Z7241 u89 89) u105 105)⟩,⟨(R u83 Z1180 83),Z2207,Z3613,(R (R Z7521 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7760 u122 122),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1600 96),Z2628,Z5499⟩,⟨Z542,Z1852,(R u57 (R u49 Z2904 49) 57),(R (R Z6971 u85 85) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2014,Z3328,(R (R Z7309 u82 82) u89 89)⟩,⟨(R u96 Z1241 96),(R u112 Z2275 112),Z3663,(R (R Z7639 u85 85) u89 89)⟩⟩,⟨⟨⟨Z300,(R (R Z7820 u105 105) u122 122),Z300,Z300⟩,(R u96 Z1653 96),(R u113 Z2708 113),(R Z6541 u105 105)⟩,⟨Z612,(R (R Z1897 u33 33) u53 53),Z3035,(R Z7020 u105 105)⟩,⟨(R Z1010 u19 19),(R u48 Z2050 48),Z3412,(R Z7378 u105 105)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z2329,Z3756,(R (R Z7690 u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7711 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1458 96),(R u48 Z2411 48),Z3832⟩,⟨Z392,(R Z1763 u66 66),Z2796,(R (R Z6803 u82 82) u122 122)⟩,⟨(R Z669 u69 69),Z1955,Z3193,(R (R Z7155 u105 105) u122 122)⟩,⟨Z1137,Z2151,Z3510,(R (R Z7471 u105 105) u122 122)⟩⟩,⟨⟨⟨Z185,(R Z7728 u89 89),Z185,Z185⟩,(R u96 Z1548 96),(R u112 Z2478 112),Z5186⟩,⟨Z491,Z1820,Z2867,(R (R Z6866 u105 105) u122 122)⟩,⟨Z742,Z1984,(R u112 (R u96 Z3300 96) 112),(R (R Z7245 u89 89) u122 122)⟩,⟨(R u83 Z1193 83),Z2225,Z3619,(R (R Z7539 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7779 u105 105) u122 122),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1604 96),(R (R Z2652 u50 50) u51 51),(R Z6074 u105 105)⟩,⟨(R Z559 u67 67),Z1857,(R u57 (R u49 Z2911 49) 57),(R (R Z6985 u89 89) u105 105)⟩,⟨(R (R Z906 u17 17) u50 50),Z2019,Z3343,(R Z7344 u89 89)⟩,⟨(R u57 Z1261 57),(R u112 Z2285 112),Z3670,(R (R Z7645 u85 85) u105 105)⟩⟩,⟨⟨⟨Z326,(R (R Z7824 u105 105) u122 122),Z326,Z326⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2719 113),(R (R Z6641 u105 105) u122 122)⟩,⟨Z618,(R Z1920 u69 69),(R (R Z3049 u115 115) u121 121),(R (R Z7084 u82 82) u89 89)⟩,⟨(R u83 Z1023 83),(R u112 Z2065 112),Z3424,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u83 Z1395 83),(R Z2343 u105 105),Z3762,(R (R Z7694 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7699 u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1419 32),(R u112 Z2376 112),Z3800⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7830 u105 105) u122 122),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1727,(R (R Z2757 u50 50) u53 53),(R Z6720 u89 89)⟩,⟨(R Z639 u9 9),Z1927,(R Z3104 u122 122),(R (R Z7121 u89 89) u105 105)⟩,⟨(R (R Z1067 u17 17) u53 53),(R u112 Z2076 112),Z3445,(R Z7436 u89 89)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7716 u89 89) u105 105),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1483,(R u112 Z2432 112),Z3874⟩,⟨(R u65 Z443 65),Z1783,(R Z2834 u115 115),(R Z6830 u89 89)⟩,⟨Z702,Z1966,Z3234,(R (R Z7208 u82 82) u105 105)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z2185 u105 105) u122 122),Z3524,(R (R Z7514 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7741 u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1560 96),(R u113 Z2509 113),Z5436⟩,⟨(R Z511 u66 66),Z1832,Z2890,(R Z6910 u105 105)⟩,⟨Z774,Z1995,Z3319,(R Z7265 u105 105)⟩,⟨(R u32 Z1219 32),Z2242,Z3639,(R (R Z7564 u82 82) u122 122)⟩⟩,⟨⟨⟨Z288,(R Z7798 u105 105),Z288,Z288⟩,(R u96 Z1643 96),Z2673,(R Z6517 u89 89)⟩,⟨Z567,Z1870,(R u57 Z2953 57),(R Z6991 u89 89)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z2024,Z3375,(R Z7349 u89 89)⟩,⟨Z1316,Z2304,Z3703,(R (R Z7668 u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7703 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1431 32),(R u112 Z2386 112),Z3817⟩,⟨Z354,(R (R Z1736 u33 33) u50 50),Z2781,Z6747⟩,⟨Z645,Z1932,(R Z3152 u121 121),(R Z7126 u89 89)⟩,⟨Z1099,(R (R Z2105 u9 9) u33 33),Z3488,(R Z7440 u89 89)⟩⟩,⟨⟨⟨Z149,(R Z7721 u89 89),Z149,Z149⟩,Z1489,(R u112 Z2437 112),Z3884⟩,⟨Z475,(R (R Z1791 u33 33) u51 51),(R Z2839 u115 115),(R Z6835 u89 89)⟩,⟨Z715,Z1971,Z3255,(R Z7238 u89 89)⟩,⟨Z1162,Z2198,Z3564,(R (R Z7518 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7751 u105 105) u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 Z1581 32),(R u113 Z2551 113),Z5477⟩,⟨(R Z538 u9 9),Z1847,(R u57 (R u49 Z2898 49) 57),(R (R Z6948 u82 82) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2007,Z3325,(R (R Z7275 u105 105) u122 122)⟩,⟨(R u96 Z1235 96),(R u112 Z2269 112),Z3649,(R (R (R Z7636 u85 85) u89 89) u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7802 u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1649 96),(R Z2677 u115 115),(R (R Z6523 u89 89) u122 122)⟩,⟨Z600,(R (R Z1892 u33 33) u53 53),Z2962,(R Z7017 u105 105)⟩,⟨Z1002,Z2028,Z3388,(R Z7355 u105 105)⟩,⟨Z1330,Z2314,Z3712,(R (R Z7685 u85 85) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7708 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1446 96),(R u112 Z2390 112),Z3825⟩,⟨Z382,(R Z1760 u66 66),Z2785,(R Z6768 u89 89)⟩,⟨Z657,Z1948,Z3158,(R Z7149 u122 122)⟩,⟨Z1104,Z2144,Z3495,(R Z7446 u105 105)⟩⟩,⟨⟨⟨Z163,(R Z7725 u89 89),Z163,Z163⟩,(R u32 Z1523 32),(R u112 Z2473 112),Z5072⟩,⟨Z486,(R (R Z1817 u67 67) u115 115),Z2864,(R Z6841 u105 105)⟩,⟨Z723,Z1975,(R u48 (R u32 Z3274 32) 48),(R Z7242 u89 89)⟩,⟨(R u83 Z1181 83),Z2212,Z3614,(R (R Z7524 u82 82) u105 105)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7766 u122 122),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1601 96),Z2647,Z5506⟩,⟨Z548,Z1853,(R u57 (R u49 Z2907 49) 57),(R (R Z6975 u85 85) u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2015,Z3335,(R (R Z7313 u82 82) u105 105)⟩,⟨(R u96 Z1242 96),(R u112 Z2279 112),Z3665,(R (R (R Z7640 u85 85) u89 89) u122 122)⟩⟩,⟨⟨⟨Z319,(R Z7821 u105 105),Z319,Z319⟩,(R u96 Z1655 96),(R u113 Z2712 113),(R Z6543 u105 105)⟩,⟨Z614,Z1899,Z3044,(R Z7042 u89 89)⟩,⟨(R Z1014 u19 19),(R u112 Z2058 112),Z3417,(R Z7379 u105 105)⟩,⟨Z1360,Z2330,Z3759,(R Z7691 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7712 u89 89) u105 105),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1466,(R u112 Z2428 112),Z3854⟩,⟨Z403,Z1765,(R (R Z2808 u51 51) u53 53),(R (R Z6818 u85 85) u89 89)⟩,⟨(R Z670 u69 69),Z1956,(R Z3206 u122 122),(R Z7177 u89 89)⟩,⟨Z1141,Z2156,Z3515,(R Z7473 u105 105)⟩⟩,⟨⟨⟨Z186,(R (R Z7730 u89 89) u122 122),Z186,Z186⟩,(R u96 Z1549 96),(R u112 Z2481 112),Z5214⟩,⟨Z492,Z1821,Z2870,(R Z6867 u105 105)⟩,⟨Z761,Z1989,(R u112 (R u96 Z3306 96) 112),(R Z7246 u89 89)⟩,⟨Z1194,Z2232,Z3632,(R (R Z7543 u82 82) u122 122)⟩⟩,⟨⟨⟨Z267,(R Z7788 u122 122),Z267,Z267⟩,(R u96 Z1605 96),Z2667,(R (R Z6505 u89 89) u105 105)⟩,⟨(R Z562 u67 67),Z1859,(R u57 (R u49 Z2913 49) 57),(R Z6987 u89 89)⟩,⟨(R (R Z907 u17 17) u50 50),Z2020,Z3351,(R Z7345 u89 89)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2286 112),Z3675,(R (R Z7657 u85 85) u122 122)⟩⟩,⟨⟨⟨Z335,(R Z7825 u105 105),Z335,Z335⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2724 113),(R (R Z6642 u105 105) u122 122)⟩,⟨Z621,(R Z1922 u69 69),(R (R Z3051 u115 115) u121 121),(R (R Z7107 u85 85) u89 89)⟩,⟨(R u83 Z1024 83),(R u112 Z2067 112),Z3427,(R (R Z7423 u85 85) u89 89)⟩,⟨(R u83 Z1403 83),(R Z2344 u105 105),Z3764,(R Z7695 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17921 ok17921)
