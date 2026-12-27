import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 9224254833649393369126) (lf 90117)) (node (lf 3288702993) (lf 8043618172535514284062) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989720716) (lf 17248600134) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 128108474212521) (lf 115462009143366) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394321764486) (lf 3514795) (lf 9224263857341322543172) (lf 927828394321764486)) (node (lf 3825655861) (lf 9298239969427482083368) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 1157533966220705818) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 9224119711366920847372) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 119859250954395) (lf 981902379597906006) (lf 9224471026222716846154) (lf 119859250954395)) (node (lf 8523341879) (lf 9371873831031705026614) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 108860309078086) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 747675610717143054) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96218610196615) (lf 8043492070646436053020) (lf 96218610196615) (lf 96218610196615)) (node (lf 179225630408775) (lf 9371909871923351961676) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038111) (lf 108861181181966) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 8560181047596826542106) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1171591) (lf 3309875) (lf 1071947978162143270) (lf 1171591)) (node (lf 1378133375436881971) (lf 8043735266125826129950) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 17249026170) (lf 131406606491851) (lf 131406606491851)) (node (lf 1007691) (lf 130855977467986) (lf 1007691) (lf 1007691))) (node (node (lf 14295474329) (lf 3539313) (lf 1107993268392394820) (lf 14295474329)) (node (lf 12416524441) (lf 9372062976718496792620) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 1157555957124677668) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 9002893890470824935436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870927) (lf 8855148803294062952464) (lf 1108013059601694824) (lf 34636696870927)) (node (lf 516153) (lf 7896107285733515526202) (lf 516153) (lf 516153)) (node (lf 138003542139035) (lf 1157560357721391178) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979483) (lf 8781532962685419290638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101716168335525) (lf 9371765730346996776988) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 127553684439066) (lf 1810649) (lf 1810649)) (node (lf 3219847) (lf 6567788577942053109796) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42333143965709) (lf 3260741) (lf 891810590002561074) (lf 42333143965709)) (node (lf 64325255864357) (lf 7379517376979811090472) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 1157560353560641548) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 135256305746036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429659271) (lf 3187075) (lf 9224317901636362715206) (lf 14429659271)) (node (lf 16845889723) (lf 9150512897748741242926) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 1125991177113255974) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618382004) (lf 8560235083095773691916) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270361) (lf 7896107262643771342864) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9150566947541339553850) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 134151224066156) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663316666) (lf 9002920913168100835342) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1523886) (lf 8043708243428550230044) (lf 1523886) (lf 1523886)) (node (lf 1663051) (lf 9372062999808240975958) (lf 1663051) (lf 1663051)) (node (lf 133056343867586) (lf 137449960325156) (lf 133056343867586) (lf 133056343867586)) (node (lf 3211535) (lf 9076680879959936892964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7527046286980976582788) (lf 3490125) (lf 8781695112063214223410) (lf 7527046286980976582788)) (node (lf 34638307680295) (lf 9150485872852442087464) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1044923633766301710) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341934) (lf 6567734521552385032204) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14564139161) (lf 900827138327379996) (lf 9002956974950468698186) (lf 14564139161)) (node (lf 12685107381) (lf 9150666023434607001652) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 1157562555134066738) (lf 5973385289) (lf 5973385289)) (node (lf 136905775308983) (lf 7305604285601620901902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229469349) (lf 9371765728147973521432) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 8043744296414825070664) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 91268860657676) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606975676) (lf 9076536759274302636058) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11142328850567662002190) (lf 8043564129339985739806) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 42336231399437) (lf 17248124940) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 127555295051826) (lf 16577781927) (lf 16577781927)) (node (lf 3293467) (lf 8781695104366632828964) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 909818391442309158) (lf 1597575)) (node (lf 7583703057) (lf 9371783745845017919518) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 17248698450) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 134153707094086) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 3309929) (lf 8781560013969997512772) (lf 26939175854093)) (node (lf 3825639449) (lf 9372080988917983051816) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045651) (lf 1157552657918656538) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 7748434228663000907788) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020867438799962124) (lf 5829873768000938803216) (lf 9003056058540317540434) (lf 10478020867438799962124)) (node (lf 12819325111) (lf 9150548930943806783542) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905947) (lf 1157560357452955718) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775554777) (lf 7305712371992677990414) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100617059360903) (lf 9371657643955939688476) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 9372026965513663807564) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 9530343438) (lf 778329) (lf 778329)) (node (lf 2105473) (lf 9076689881661633511450) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1630343) (lf 3359031) (lf 9224443984833743274022) (lf 1630343)) (node (lf 102816619602099) (lf 9298140884738121613342) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439662223) (lf 747686058225090572) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194605) (lf 15570141288) (lf 7584194605) (lf 7584194605))) (node (node (lf 12147990661) (lf 3211639) (lf 9224444001326417690692) (lf 12147990661)) (node (lf 33539064487963) (lf 7600878309163263246382) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832804037) (lf 1157522971909570598) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576213) (lf 7748524300655548481548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613844549646) (lf 7379472327789397770256) (lf 9224444021117626990696) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 8043699252721969889338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 141301337915474) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727731871803) (lf 7453376396575170412558) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128105521160357) (lf 7896044218846057807900) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 9372081009808703979598) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 135250265948186) (lf 1777873) (lf 1777873)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 86321394720901) (lf 3211591) (lf 9224263847445717893170) (lf 86321394720901)) (node (lf 12148170917) (lf 8855256902879259574312) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 1157509776159227918) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 6051171644292049518604) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429905055) (lf 3473789) (lf 9076843028238220197958) (lf 14429905055)) (node (lf 138001260109979) (lf 8855401021365870575662) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967038163) (lf 891810591411847218) (lf 14967038163) (lf 14967038163)) (node (lf 2023543) (lf 1044912086612508684) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 9150512881256066826256) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9298276008120105762874) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 141304022384748) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084845) (lf 8781596013080202592270) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11068532865974057410572) (lf 9150566931048665137180) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5167996939) (lf 9298276025712291807322) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 111061815083046) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 891802893421166628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863553039) (lf 3227987) (lf 1098976173398786098) (lf 43433863553039)) (node (lf 135802102669491) (lf 8043708250025619996712) (lf 135802102669491) (lf 135802102669491)) (node (lf 185823237144659) (lf 1157555955648282638) (lf 185823237144659) (lf 185823237144659)) (node (lf 1974385) (lf 9224065668171392303116) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 981891931754414110) (lf 8781695125257353756746) (lf 50031738724379)) (node (lf 12685058221) (lf 9372080995515052818484) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 107762944933956) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 9224065669270903930894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810742502202318980) (lf 9371864807339775852568) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907571875973) (lf 9371909869724328706120) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054863) (lf 111060070252556) (lf 6376054863) (lf 6376054863)) (node (lf 69827243729007) (lf 7748380193164053757978) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97318524477583) (lf 9371729702649489375262) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 17248141326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 135251876560946) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1071946878650515492) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 4630618117) (lf 3457325) (lf 9224281855247157641254) (lf 4630618117)) (node (lf 16174686383) (lf 8043681222930297585694) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 2105452) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150634525732254580904) (lf 127556905664586) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389090458612408332) (lf 3285391) (lf 945863681135755332) (lf 10035389090458612408332)) (node (lf 8120639513) (lf 7600977387255553949740) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 1157559254988521498) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361549) (lf 6198817656675055681552) (lf 1108000964973789266) (lf 10537361549)) (node (lf 12819292335) (lf 9298140897932261146678) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 1157540566511796298) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 801718806245687310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035927981531660455) (lf 6715398554930970476572) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 8855401038958056620110) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056857) (lf 137448483930126) (lf 1056857) (lf 1056857)) (node (lf 1056881) (lf 1044919783193903130) (lf 1056881) (lf 1056881)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 7453367409167124955186) (lf 5033271307)) (node (lf 1089973376620331187) (lf 7379481348182792060968) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8191291231262545068174) (lf 891801246301208588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 137454523727976) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 98966516727940) (lf 3342711) (lf 8781560015069509140550) (lf 98966516727940)) (node (lf 11585104751533025091610) (lf 7600896323561772761134) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106587207) (lf 1157533967026012198) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 9002902897670079692812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122606218076303) (lf 9150368766067990708240) (lf 1099009158747635820) (lf 122606218076303)) (node (lf 1564833) (lf 9298086856935755857978) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 1157562557281550418) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 8781541969884674048014) (lf 8255135803) (lf 8255135803))) (node (node (lf 1044936279962468516) (lf 9297996768450533867548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035269) (lf 9372081013107238862932) (lf 128107132035269) (lf 128107132035269)) (node (lf 1712289) (lf 107763145932836) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 7305712384087305895972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552868493) (lf 3342663) (lf 8781560004074392862770) (lf 112711552868493)) (node (lf 134702591025317) (lf 7600896320263237877800) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1157532865903755278) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 7305550241306580729868) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959279768) (lf 3383707) (lf 1126008766681940038) (lf 117659959279768)) (node (lf 4094124077) (lf 9298239972726016966702) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 1157536166854606898) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 1107962482066817036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1315079681447624741) (lf 9372062961325334003728) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 8855355999663247949896) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 1157562559160598638) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 9224416950041839468558) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11611185293) (lf 9372062967922403770396) (lf 11611185293) (lf 11611185293)) (node (lf 12175256455500821782538) (lf 9372063014101892137072) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 8560199067492894195748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9076870038840868192306) (lf 9961593105864873598986)) (node (lf 12819292339) (lf 9371873823335123632168) (lf 12819292339) (lf 12819292339)) (node (lf 133605092925651) (lf 1107963582316724238) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 8781388846397831544844) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10404369013426366930954) (lf 1144021519950659638) (lf 1071967769371443274) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 7896107283534492270646) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 1157559257807093828) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968232630) (lf 738668411462385678) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026919682631049348) (lf 6420178592157042720796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167502018) (lf 9150666034429723279432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 130851279847436) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634616894) (lf 7231925402294775332890) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819226767) (lf 8043600158137004769310) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 17248321572) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098120) (lf 115461874925636) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490079) (lf 9076870031144286797860) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221601413) (lf 3162419) (lf 1044926380263669798) (lf 13221601413)) (node (lf 11879653521) (lf 7896134291938117009438) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 17248977012) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007725) (lf 135253487173706) (lf 1007725) (lf 1007725))) (node (node (lf 936845490254913678) (lf 3441009) (lf 9224317900536851087428) (lf 936845490254913678)) (node (lf 16711622839) (lf 8043708252224643252268) (lf 16711622839) (lf 16711622839)) (node (lf 14832804051) (lf 1157532867380150308) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 7748515293456293724172) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 6862900443329807499280) (lf 9076897078030818508882) (lf 12684861581)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 141300801044554) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 7305793436785970806798) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1384489) (lf 6863008536317934354460) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 8855419053356566134862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827033) (lf 107762474844186) (lf 1827033) (lf 1827033)) (node (lf 2105585) (lf 1107970178648211482) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3522881) (lf 8781532982476628590642) (lf 1155085)) (node (lf 1482805) (lf 8855220874082240544808) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 88520082161676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 16778215532) (lf 1957999) (lf 1957999))) (node (node (lf 116560313417860) (lf 3449251) (lf 8560235114981610897478) (lf 116560313417860)) (node (lf 16845873339) (lf 9150485876150976970798) (lf 16845873339) (lf 16845873339)) (node (lf 65426781003847) (lf 141298385125414) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 909804097791148044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843104910) (lf 9371765723749927010320) (lf 1126035154961088620) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9150548933142830039098) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 1157560359734657128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578660539) (lf 7748542316153569624078) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12483674284) (lf 8043681221830785957916) (lf 12483674284) (lf 12483674284)) (node (lf 1044949476249747652) (lf 9371927891819419615318) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1876163) (lf 127554355527716) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918820095555379332) (lf 3195211) (lf 8560235103986494619698) (lf 918820095555379332)) (node (lf 16443154597) (lf 7527172394363048755240) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 909815644944941070) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452463) (lf 639588120148426764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056277933719577) (lf 3506559) (lf 9224480031222948347974) (lf 1261056277933719577)) (node (lf 4094074909) (lf 9371765743541136310324) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 141299190431794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537855774774) (lf 9076897039547911536652) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299652) (lf 8855365006862502707272) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832803997) (lf 1157562559697469558) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 1125977980356362254) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1433647) (lf 8043555122140730982430) (lf 1433647) (lf 1433647)) (node (lf 119860459299010) (lf 17247862817) (lf 119860459299010) (lf 119860459299010)) (node (lf 16577847527) (lf 107764085456946) (lf 16577847527) (lf 16577847527)) (node (lf 3490073) (lf 9076707901557701165092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113810124955783) (lf 3408225) (lf 891820485607211076) (lf 113810124955783)) (node (lf 12819292327) (lf 8855419032465845207080) (lf 12819292327) (lf 12819292327)) (node (lf 981902380739748034) (lf 1157516374034399258) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507191877809) (lf 8560036924712169029644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073901723) (lf 981894683016511560) (lf 9003083075740035301450) (lf 120409073901723)) (node (lf 4228341791) (lf 9371864823832450269238) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1157562556342026308) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 7231871352502177021966) (lf 2039929) (lf 2039929))) (node (node (lf 161631296618535) (lf 7379409283991684235292) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670172895966150788) (lf 9372081006510169096264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 84671925010446) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889919) (lf 801725403315453978) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8781505959783715618958) (lf 7527109338470707314718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 17248436274) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 134153572876356) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 7453367402570055188518) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 17314168836) (lf 3309863) (lf 7748524314949199642662) (lf 17314168836)) (node (lf 7583703085) (lf 8855274911780210950174) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 13557309514) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 127556637229126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190414786694) (lf 3539297) (lf 7748542345840383574084) (lf 927837190414786694)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 909815645750247450) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 7231925394598193938444) (lf 16577896691) (lf 16577896691))) (node (node (lf 119859250970779) (lf 1144034165206794330) (lf 9224480033421971603530) (lf 119859250970779)) (node (lf 4228243487) (lf 9150539923744552026166) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 141300532609094) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445145505848) (lf 9076545759876487626766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 127005338443943) (lf 8855148809891132719132) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167279687) (lf 8855419052257054507084) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099733975230) (lf 891797395863027738) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 1098969576329019430) (lf 11208351879)) (node (lf 168228903354419) (lf 8043744273325080887326) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439694991) (lf 725157614727577612) (lf 122609439694991) (lf 122609439694991)) (node (lf 1630370142700273738) (lf 134154512400466) (lf 1630370142700273738) (lf 1630370142700273738))) (node (node (lf 12147957893) (lf 3178869) (lf 1126007667170312260) (lf 12147957893)) (node (lf 16711622825) (lf 9372080991117006307372) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1157560355171254308) (lf 14564368581) (lf 14564368581)) (node (lf 1675407239156768852) (lf 9076680866765797359628) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 52228882915343) (lf 9150296708473952649232) (lf 1126027458379612264) (lf 52228882915343)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 122610245066955) (lf 1126010968322555978) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979451) (lf 9002893891570336563214) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128104447402149) (lf 7379535384781250838556) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593321030) (lf 9298239990318203011150) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810641) (lf 10335649818) (lf 1810641) (lf 1810641)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217707533) (lf 3293509) (lf 8781541989675883348018) (lf 42334217707533)) (node (lf 64325524299813) (lf 7600878305864728363048) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 1125988426924900364) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 137455329034356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429905049) (lf 3219847) (lf 1044943972449714246) (lf 14429905049)) (node (lf 138001528610971) (lf 9298086850338686091310) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384967) (lf 1157562554328760358) (lf 14564384967) (lf 14564384967)) (node (lf 9150688575524852891828) (lf 945832894810177548) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270353) (lf 9150485859658302554128) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9298140900131284402234) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 141303619682412) (lf 6241820749) (lf 6241820749)) (node (lf 1135045111048782010) (lf 9076707889463073259534) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9150666044325327929434) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 97867675353126) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 9224254832549881741348) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171471) (lf 3539277) (lf 9003056040948131495986) (lf 1171471)) (node (lf 65424633258023) (lf 9371846801737359360040) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 1157552657113350158) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317645164718) (lf 7231817308207136849932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 981891931620196380) (lf 9076743951245441122378) (lf 1269787)) (node (lf 12685107373) (lf 9298239976024551850036) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1157533969039278148) (lf 8120901717) (lf 8120901717)) (node (lf 140204310421719) (lf 7748326143371455447054) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905424130181) (lf 8043618169236979400728) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713432342661) (lf 8855401035659521736776) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 97865930522636) (lf 6376087631) (lf 6376087631)) (node (lf 1153060609606779068) (lf 9224110711864247484442) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11879702695) (lf 8855220868584682405918) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 9529729038) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 11946262578) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13020217476) (lf 3457321) (lf 8781559997477323096102) (lf 13020217476)) (node (lf 11879702701) (lf 7527172388865490616350) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 15570575464) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063176) (lf 135253218738246) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 3342697) (lf 9002920942854914785348) (lf 44531361898509)) (node (lf 8120639541) (lf 9371765739143089799212) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 88521021685786) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 8560090967907697573900) (lf 16846348531) (lf 16846348531))) (node (node (lf 10478164998020239958042) (lf 6862891436130552741904) (lf 9076843034835289964626) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 9298122883533751631926) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 1126008769299300422) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775554745) (lf 7453286324582622838798) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127005875364007) (lf 8043537106642709839900) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986823) (lf 9372062994310682837068) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 130851414065166) (lf 778321) (lf 778321)) (node (lf 1056895) (lf 8560235090792355086362) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 9076897053841562697766) (lf 13356032135)) (node (lf 133602945179827) (lf 9371927861033094037534) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 1157516373094875148) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 130857453863016) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295474309) (lf 3252619) (lf 7748542346939895201862) (lf 14295474309)) (node (lf 67624059232283) (lf 7896026214343152943150) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443416773) (lf 882796797234806822) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576181) (lf 8560181039900245147660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671579279) (lf 7379481334988652527632) (lf 9076897090125446414440) (lf 10671579279)) (node (lf 1564861) (lf 7896134307331279798330) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 1157555960211685458) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833435) (lf 7748524301755060109326) (lf 8523833435) (lf 8523833435))) (node (node (lf 828759099802173604) (lf 8043618171436002656284) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128106595147973) (lf 9298239993616737894484) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 137449289236506) (lf 2105561) (lf 2105561)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 95117487743109) (lf 3227975) (lf 7748542335944778924082) (lf 95117487743109)) (node (lf 134702322573477) (lf 9150404808059149271080) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 1157516373229092878) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 6124958620587021942796) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429905031) (lf 3506557) (lf 1071965570348187718) (lf 14429905031)) (node (lf 16845856923) (lf 9150548926545760272430) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 1157533967831318578) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 9076842996352382992396) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319057) (lf 9371873810140984098832) (lf 1319057) (lf 1319057)) (node (lf 1614019) (lf 9372062984415078187066) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084829) (lf 1044913186124136462) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11879686309) (lf 9298140883638609985564) (lf 11879686309) (lf 11879686309)) (node (lf 6107553867) (lf 9372063002007264231514) (lf 6107553867) (lf 6107553867)) (node (lf 16443547813) (lf 115459861659686) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 8781541981979301953572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43433863667727) (lf 3277139) (lf 1107983372787744818) (lf 43433863667727)) (node (lf 12416639143) (lf 8855364989270316662824) (lf 12416639143) (lf 12416639143)) (node (lf 185823505580115) (lf 1098966829294845966) (lf 185823505580115) (lf 185823505580115)) (node (lf 62129856946281) (lf 7231862344203410636812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738740763) (lf 900827139132686376) (lf 9003056054142271029322) (lf 50031738740763)) (node (lf 12685058205) (lf 8043618185729653817398) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 107760797450308) (lf 8120901657) (lf 8120901657)) (node (lf 135805189939383) (lf 7231862345302922264590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682631073957) (lf 9372026936926361485336) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 8855419050058031251528) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 115458116829196) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 8560036932408750424090) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12819226791) (lf 6862999530218191224862) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947084) (lf 10805788698) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 137450899849266) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 1107975676206350372) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 4630814725) (lf 3522861) (lf 8560235097389424853030) (lf 4630814725)) (node (lf 11879686313) (lf 9150485867354883948574) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 15973228654) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579047833768) (lf 13556875338) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015053) (lf 3309935) (lf 8781596042767016542276) (lf 97316511015053)) (node (lf 12416639157) (lf 8043699245025388494892) (lf 12416639157) (lf 12416639157)) (node (lf 14564368595) (lf 1157560354500165658) (lf 14564368595) (lf 14564368595)) (node (lf 16846315699) (lf 9076599801972504543244) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684861595) (lf 6420178585559972954128) (lf 1126015363751706706) (lf 12684861595)) (node (lf 12819292319) (lf 9371927874227233570870) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 1044946171204288545) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641107641) (lf 8781451897892126474254) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035923583082487942) (lf 6862972507520915324956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173319) (lf 9150548944137946316878) (lf 127007486173319) (lf 127007486173319)) (node (lf 729121) (lf 90170288537626) (lf 729121) (lf 729121)) (node (lf 2105599) (lf 8781695098869074690074) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1812062219) (lf 3440961) (lf 7748515314347014651954) (lf 1812062219)) (node (lf 133053122248883) (lf 7600842277067709333544) (lf 133053122248883) (lf 133053122248883)) (node (lf 8781587041621250719886) (lf 909804095509110796) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727060930605) (lf 15972810860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116558702772356) (lf 3375481) (lf 9002920943954426413126) (lf 116558702772356)) (node (lf 12685107379) (lf 8043618181331607306286) (lf 12685107379) (lf 12685107379)) (node (lf 65426915254355) (lf 1157536166049300518) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641205941) (lf 9076689873965052117004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 122608365592731) (lf 9297942718657935556624) (lf 1108016358136594540) (lf 122608365592731)) (node (lf 2105535) (lf 9371873833230728282170) (lf 2105535) (lf 2105535)) (node (lf 138003407790235) (lf 141302814310504) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204713140443) (lf 9002902898769591320590) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1044936280432255142) (lf 9371783744745506291740) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107668906181) (lf 8855419057754612645974) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 108862657576996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3416479) (lf 7453286336677250744356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552835717) (lf 3424585) (lf 9002920932959310135346) (lf 112711552835717)) (node (lf 16443187381) (lf 8043618178033072422952) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 891801246435426318) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735727) (lf 7453124193896525578252) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959230598) (lf 3408255) (lf 9003083073541012045894) (lf 117659959230598)) (node (lf 4094124061) (lf 9372026949020989390894) (lf 4094124061) (lf 4094124061)) (node (lf 14967038151) (lf 1157540564901183538) (lf 14967038151) (lf 14967038151)) (node (lf 1684415537923154006) (lf 1125976880844734476) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1315075283132653572) (lf 9372080975723843518480) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 1157560360539963508) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 1071934784022609934) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684992653) (lf 6862945487022662680606) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 9372081028500401651824) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 134151559610406) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 909817291930681380) (lf 3408153) (lf 3408153)))) (node (node (node (lf 96216999387271) (lf 3391835) (lf 9224480020227832070194) (lf 96216999387271)) (node (lf 12282388647) (lf 8855401018067335692328) (lf 12282388647) (lf 12282388647)) (node (lf 133605361361107) (lf 1157560353694859278) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 9076536751577721241612) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10404369013426501148682) (lf 918841538850160698) (lf 1098989367538319434) (lf 10404369013426501148682)) (node (lf 16980091037) (lf 8855337975369133785142) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1107993271278157892) (lf 14564384921) (lf 14564384921)) (node (lf 9150697582724241866934) (lf 8781388847497343172622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9298239987019668127816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523603999) (lf 134149814779916) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 7305712378589747757082) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 16040583343) (lf 9150404802561591132190) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 11141390374) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098088) (lf 127556503011396) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3178789) (lf 9076897052742051069988) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1351813) (lf 3195187) (lf 9003056034351061729318) (lf 1351813)) (node (lf 16174686377) (lf 8043708244528061857822) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 16510099574) (lf 122609439695047) (lf 122609439695047)) (node (lf 893003) (lf 137452510462026) (lf 893003) (lf 893003))) (node (node (lf 936845490254913676) (lf 3457393) (lf 1044942872938086468) (lf 936845490254913676)) (node (lf 12416622761) (lf 9150548925446248644652) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1157533966891794468) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 8560172032700990390284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832345229) (lf 7379409277394614468624) (lf 9224471030620763357266) (lf 14832345229)) (node (lf 17114325151) (lf 9298276005921082507318) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439131) (lf 1157555959674814538) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854496202495295672) (lf 7453367389375915655182) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 26940786663461) (lf 7896026204447548293148) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 9150566958536455831630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827025) (lf 108861986488346) (lf 1827025) (lf 1827025)) (node (lf 3162371) (lf 9003083049351756234778) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42334217674763) (lf 3547567) (lf 9224254840246463135794) (lf 42334217674763)) (node (lf 31339638579237) (lf 9150368779262130241576) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 141296640294924) (lf 5436465229) (lf 5436465229)) (node (lf 8523751535) (lf 134156391448686) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282224793) (lf 3473785) (lf 945864780647383110) (lf 12282224793)) (node (lf 138001394393243) (lf 7896134300734210031662) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748167) (lf 1157555957258895398) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 8781559983183671934988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1318945) (lf 8043618164838932889616) (lf 9076897093423981297774) (lf 1318945)) (node (lf 2105533) (lf 9298122885732774887482) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029609626) (lf 1126027460996972648) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 138005018534075) (lf 8560199055398266290190) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12483674284) (lf 9371846795140289593372) (lf 12483674284) (lf 12483674284)) (node (lf 1044953874296258756) (lf 9150666042126304673878) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990887) (lf 11006738468) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 7453367401470543560740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828891648401540) (lf 3342667) (lf 945853785531105330) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 7600959370658021179432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 1157536164438687758) (lf 14027432081) (lf 14027432081)) (node (lf 131407143362735) (lf 8781289767206029213708) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1261056277933719577) (lf 3539327) (lf 8560235117180634153034) (lf 1261056277933719577)) (node (lf 8389107765) (lf 8043618184630142189620) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 1157555958064201778) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538391) (lf 6125012664882062114830) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95119098552453) (lf 6862900447727854010392) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463588810756) (lf 9150512912042392404040) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353229) (lf 78074720927756) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792886373586534460) (lf 9003083042754686468110) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26941189316623) (lf 6862972508620426952734) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860593516738) (lf 141303216980001) (lf 119860593516738) (lf 119860593516738)) (node (lf 16040911047) (lf 108863597101106) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 9224281854147646013476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113811198697607) (lf 3440993) (lf 8781541999571487998020) (lf 113811198697607)) (node (lf 16577454263) (lf 9150566937645734903848) (lf 16577454263) (lf 16577454263)) (node (lf 1089988771796639938) (lf 1157522971104264218) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153054011731804336) (lf 747674511205515276) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 102265185861787) (lf 1144026468625399884) (lf 9076870052035007725642) (lf 102265185861787)) (node (lf 8523341883) (lf 7896134305132256542774) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 1157536168196784198) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 7453232281387094294542) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 161631833489447) (lf 7600770212876601507868) (lf 161631833489447) (lf 161631833489447)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 91268994875406) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 8781451904489196240922) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288719405) (lf 7600896314765679738910) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 13154656324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835915945) (lf 135253084520516) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 7748515307749944885286) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 7748542329347709157414) (lf 1106053)) (node (lf 3288670225) (lf 9150422816960100646942) (lf 3288670225) (lf 3288670225)) (node (lf 44535523106831) (lf 17248632906) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803241) (lf 13288439878) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354318991) (lf 3178857) (lf 8560199085085080240196) (lf 927837191354318991)) (node (lf 8120639543) (lf 9298275998224501112872) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610195) (lf 1157536165243994138) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 7305712370893166362636) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 1144046259834699888) (lf 1044950569519480914) (lf 1286173)) (node (lf 8523341871) (lf 9371900852629469298742) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978075) (lf 1157555959406379078) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955257345633878072) (lf 9224119712466432475150) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005875314855) (lf 9150296715071022415900) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167328839) (lf 9298140910026889052236) (lf 179226167328839) (lf 179226167328839)) (node (lf 14966972575) (lf 115458251046926) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099197104318) (lf 8781541976481743814682) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 1107976775717978150) (lf 13355835527)) (node (lf 168229171789875) (lf 8855419026968287068190) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405532717199) (lf 725164211797442572) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 135254024044626) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295441541) (lf 3277173) (lf 9003083072441500418116) (lf 14295441541)) (node (lf 16711622809) (lf 7600869301964008489006) (lf 16711622809) (lf 16711622809)) (node (lf 16443449557) (lf 1125990077601628196) (lf 16443449557) (lf 16443449557)) (node (lf 1675405039931916340) (lf 9224254819355742208012) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10551960982613844549658) (lf 9297870661063897497616) (lf 9003083092232709718120) (lf 10551960982613844549658)) (node (lf 1056831) (lf 8855337977568157040698) (lf 1056831) (lf 1056831)) (node (lf 138003676356819) (lf 1157562556744679498) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615707) (lf 9076680867865308987406) (lf 8389615707) (lf 8389615707))) (node (node (lf 128105521160359) (lf 7600896313666168111132) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098593321028) (lf 9372026966613175435342) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105565) (lf 130852219371546) (lf 2105565) (lf 2105565)) (node (lf 3252619) (lf 7748380198661611896868) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 9002902918560800620594) (lf 42334217805837)) (node (lf 11363716799950966136868) (lf 7896026211044618059816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 1157562552583929868) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 137455463252086) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282224775) (lf 3391869) (lf 8781695123058330501190) (lf 12282224775)) (node (lf 12550824091) (lf 9371873826633658515502) (lf 12550824091) (lf 12550824091)) (node (lf 16577667287) (lf 1157532868319674418) (lf 16577667287) (lf 16577667287)) (node (lf 9298262528114529304756) (lf 8781596011980690964492) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319071) (lf 9371864802941729341456) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9371927876426256826426) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 141303753916524) (lf 8389369941) (lf 8389369941)) (node (lf 1144052310303523002) (lf 9224281842053018107918) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 26941055082509) (lf 8043744272225569259548) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435877294091) (lf 9298239996915272777818) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241477) (lf 107763280150566) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 7453376408669798318116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 25840603766799) (lf 3162451) (lf 9224416969833048768562) (lf 25840603766799)) (node (lf 11437512784544570728498) (lf 9371864816135868874792) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1522266157846528083) (lf 88520216379406) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788145326) (lf 7305604284502109274124) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 32437673631771) (lf 878304192522305566) (lf 9224317903835385970762) (lf 32437673631771)) (node (lf 12685107357) (lf 9372026952319524274228) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1157540566109143108) (lf 5973385241) (lf 5973385241)) (node (lf 140204310323415) (lf 8781343811501069385742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413499013) (lf 7527172385566955733016) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 9150548940839411433544) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 107761535320076) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609204125884) (lf 6567788572444494970906) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11879702671) (lf 9150368773764572102686) (lf 11879702671) (lf 11879702671)) (node (lf 59928551661581) (lf 10805690382) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 130853829984306) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 9076843009546522525732) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 9002920926362240368678) (lf 1089541)) (node (lf 11879702697) (lf 7600959365160463040542) (lf 11879702697) (lf 11879702697)) (node (lf 52232104501263) (lf 17248878696) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 137452242026566) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072140) (lf 3457387) (lf 9076707919149887209540) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 8043618180232095678508) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230546) (lf 141297579819034) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 801717706734059532) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 7379400270195359711248) (lf 1071972167417954386) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 8855419040162426601526) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694859) (lf 1157562556476244038) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456473) (lf 7748434229762512535566) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127005338427527) (lf 7379472334386467536924) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 9372081008709192351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 761945) (lf 134149948997646) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 9002956948562189631514) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 9224480013630762303526) (lf 1006739467)) (node (lf 133603213631667) (lf 9372026940224896368670) (lf 133603213631667) (lf 133603213631667)) (node (lf 131406606491791) (lf 801729253753634828) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389500973) (lf 134155988795496) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295670941) (lf 3277175) (lf 8560199086184591867974) (lf 14295670941)) (node (lf 67624193450011) (lf 9150404811357684154414) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834406084) (lf 1157532867514368038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 891789699281633292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12819095707) (lf 7895990169053459496976) (lf 9224471042715391262824) (lf 12819095707)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 1157559258746617938) (lf 138003407855819) (lf 138003407855819)) (node (lf 8523833403) (lf 8560181040999756775438) (lf 8523833403) (lf 8523833403))) (node (node (lf 8560118009301034123428) (lf 8855274910680699322396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 9372026969911710318676) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777825) (lf 91270471270436) (lf 1777825) (lf 1777825)) (node (lf 3318163) (lf 9224119724561060380708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293082253) (lf 3260743) (lf 8560199075189475590194) (lf 95118293082253)) (node (lf 16443154611) (lf 9371765736944066543656) (lf 16443154611) (lf 16443154611)) (node (lf 7583965201) (lf 801729253887852558) (lf 7583965201) (lf 7583965201)) (node (lf 13503584177088541343790) (lf 6567680478356856487948) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 100066162573446) (lf 3539325) (lf 1098987168515063878) (lf 100066162573446)) (node (lf 9224227824150620029082) (lf 9371909855430677545006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134471) (lf 909824986230177825) (lf 14430134471) (lf 14430134471)) (node (lf 69827109511223) (lf 1071933684510982156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 8043744265628499492880) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9372080998813587701818) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084797) (lf 8781695092272004923406) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11879686285) (lf 9371927859933582409756) (lf 11879686285) (lf 11879686285)) (node (lf 5302214667) (lf 9372081016405773746266) (lf 5302214667) (lf 5302214667)) (node (lf 15369543845) (lf 127554489745446) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 9002902910864219226148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9961593097067841052682) (lf 3293523) (lf 1125997771565662258) (lf 9961593097067841052682)) (node (lf 135802102669479) (lf 9150512894450206359592) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823505596499) (lf 1157559254183215118) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129722695761) (lf 7305649320498383061004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 50031738707979) (lf 918841538447507508) (lf 9076843030437243453514) (lf 50031738707979)) (node (lf 16980091061) (lf 9150422830154240180278) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 141300398391364) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957968363734) (lf 7305649321597894688782) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026915284316102788) (lf 6198817663272125448220) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747289221) (lf 9150566955237920948296) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 127552744914956) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747998) (lf 8781397861293667696666) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419407) (lf 8043591150937750011934) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 17248239642) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 108864805060676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 1125990074984267812) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1155205) (lf 3359023) (lf 945847188461338662) (lf 1155205)) (node (lf 11879686289) (lf 8043699237328807100446) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 17248927854) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052578913616040) (lf 130855440597066) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 792721505079378060) (lf 3342703) (lf 9002956971651933814852) (lf 792721505079378060)) (node (lf 12416639145) (lf 9371864818334892130348) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 1157562553523453978) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 7305793435686459179020) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832345243) (lf 6641539514444890226704) (lf 9003083080138081812562) (lf 14832345243)) (node (lf 17114325175) (lf 9150666024534118629430) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 1157552661139882058) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360920) (lf 9002812826777043746830) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1035927981128999046) (lf 8043564128240474112028) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 9298122896727891165262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194915959185433296928) (lf 91269800181786) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105597) (lf 9224416956638909235226) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033287691) (lf 3473729) (lf 8560172053591711318066) (lf 5033287691)) (node (lf 133053390684339) (lf 7895990182247599030312) (lf 133053390684339) (lf 133053390684339)) (node (lf 8781650092566125297806) (lf 909804099200434188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 16375513196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116560313417880) (lf 3408249) (lf 9076707920249398837318) (lf 116560313417880)) (node (lf 103916399648923) (lf 7600959373956556062766) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641470535) (lf 1157540564095877158) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641074869) (lf 7748542315054057996300) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12819095695) (lf 9371729694952907980816) (lf 1126030756914511980) (lf 12819095695)) (node (lf 1548473) (lf 8043735281518988918842) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 1157555961688080488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204713140411) (lf 9076689875064563744782) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1044936280432255140) (lf 7527172387765978988572) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8560262142083443769540) (lf 9150566962934502342742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892581) (lf 111061680865316) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 8560090981101837107236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 3457353) (lf 9076707909254282559538) (lf 112711552966797)) (node (lf 12685058213) (lf 8855274917277769089064) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 891790800202547214) (lf 14027448465) (lf 14027448465)) (node (lf 132507191861423) (lf 7748272099076415275020) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117659959279750) (lf 3441023) (lf 9076870049835984470086) (lf 117659959279750)) (node (lf 8389107771) (lf 9372062977818008420398) (lf 8389107771) (lf 8389107771)) (node (lf 16577716439) (lf 1044932980890206258) (lf 16577716439) (lf 16577716439)) (node (lf 1684415537923153974) (lf 9003083041655174840332) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1315079681179164676) (lf 5829873772398985314328) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 46734412161093) (lf 9371864833728054919240) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1157562559563251828) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419804) (lf 1098956382189486094) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103915460010125) (lf 8043537107742221467678) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 9372081032898448162936) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638257863) (lf 135251071254566) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 8781559996377811468324) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113809185431687) (lf 3318163) (lf 7453376426261984362564) (lf 113809185431687)) (node (lf 135801968418983) (lf 9150548923247225389096) (lf 135801968418983) (lf 135801968418983)) (node (lf 133605361377491) (lf 1125988427059118094) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 7453232280287582666764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120407194837147) (lf 981891933633462330) (lf 1107996566927278154) (lf 120407194837147)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1157560357318737988) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957162926262) (lf 9076536752677232869390) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724216359) (lf 6715326497336932417564) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9372026963314640552008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 135249326424076) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889967) (lf 7748434236359582302234) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 16040452239) (lf 9371765731446508404766) (lf 16040452239) (lf 16040452239)) (node (lf 121509793849485) (lf 17248337958) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621357445551554600) (lf 13154222148) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195173) (lf 9224471005331995918372) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1613957) (lf 3227955) (lf 9076843010646034153510) (lf 1613957)) (node (lf 1466419) (lf 9150512888952648220702) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 17248993398) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007727) (lf 127557442535506) (lf 1007727) (lf 1007727))) (node (node (lf 10537345157) (lf 3482023) (lf 1071964470836559940) (lf 10537345157)) (node (lf 12416622745) (lf 9150666019036560490540) (lf 12416622745) (lf 12416622745)) (node (lf 14295916741) (lf 1157540563961659428) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867061) (lf 882782500026875916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615939724) (lf 7895918111459421437968) (lf 1071984262045859944) (lf 8117414157133615939724)) (node (lf 9371806279240076607646) (lf 9372062982216054931510) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139083) (lf 1098989367538040865) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 8560172033800502018062) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 8043600157037493141532) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 9298140911126400680014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105567) (lf 111061009776666) (lf 2105567) (lf 2105567)) (node (lf 3187075) (lf 9076870025646728658970) (lf 3187075) (lf 3187075)))) (node (node (node (lf 15944059559941) (lf 3178821) (lf 7453376416366379712562) (lf 15944059559941)) (node (lf 33538661834789) (lf 9297942731852075089960) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 1157555955514064908) (lf 5436465225) (lf 5436465225)) (node (lf 7584211023) (lf 135255903092846) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429708441) (lf 3506553) (lf 8781596043866528170054) (lf 14429708441)) (node (lf 12819325107) (lf 8043708253324154880046) (lf 12819325107) (lf 12819325107)) (node (lf 135804250415315) (lf 1157559255793827878) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513108) (lf 9002920912068589207564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270367) (lf 7527172381168909221904) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9371909862027747311674) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 1157562558757945448) (lf 6241869909) (lf 6241869909)) (node (lf 1144052860663513306) (lf 909805197302775822) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1425580) (lf 8043699236229295472668) (lf 1425580) (lf 1425580)) (node (lf 1044953874766045382) (lf 9372026971011221946454) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892547) (lf 130852890460196) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 7748515306650433257508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828892453732493) (lf 3391821) (lf 8781596032871411892274) (lf 918828892453732493)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 945844441963970574) (lf 16174948553) (lf 16174948553)) (node (lf 140203773255855) (lf 9002650696090946486284) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1515673) (lf 878288799225069596) (lf 945866979670638666) (lf 1515673)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 1157559256599134258) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672215) (lf 6567734522651896659982) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125905692598437) (lf 8043492068447412797464) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857246212) (lf 9298086864632337252424) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832738461) (lf 84671790792716) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 9076870019049658892302) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34637770711055) (lf 7379481342685233922078) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 137449759055994) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 111062620389426) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 945846088949710884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 113811198828687) (lf 3473761) (lf 9002902928456405270596) (lf 113811198828687)) (node (lf 16577388711) (lf 9371927866530652176424) (lf 16577388711) (lf 16577388711)) (node (lf 1089990970819895490) (lf 882794047985975322) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1153054011731607728) (lf 9002758782482003574796) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 119857371906203) (lf 963883583041880142) (lf 9224444004624952574026) (lf 119857371906203)) (node (lf 4228309039) (lf 8855364996966898057270) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 1157540566243360838) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393817) (lf 7748380186566983991310) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 161631833538599) (lf 7822131141761518780444) (lf 161631833538599) (lf 161631833538599)) (node (lf 47834058006599) (lf 9298086866831360507980) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 97866064740366) (lf 14967038159) (lf 14967038159)) (node (lf 140204578693311) (lf 9002812833374113513498) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3288719377) (lf 7822257243650597011486) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769868) (lf 17248583748) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 128108608430249) (lf 137452107808836) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 882796793678037030) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1597573) (lf 3375401) (lf 8560199068592405823526) (lf 1597573)) (node (lf 7583703081) (lf 9297996769550045495326) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 14094180434) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789159081) (lf 130855172161606) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354310790) (lf 3211625) (lf 909834884116725828) (lf 927837191354310790)) (node (lf 3825639465) (lf 9372062974519473537064) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 1157540563290570778) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 7453286323483111211020) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 8781695129655400267858) (lf 33537051025421)) (node (lf 8523341855) (lf 8855401025763917086774) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905995) (lf 1157559257941311558) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775554793) (lf 7231925395697705566222) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127004935774343) (lf 9297870667660967264284) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 9150666036628746534988) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 127552879132686) (lf 17114587295) (lf 17114587295)) (node (lf 9445881518900173848766) (lf 9002902905366661087258) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1125991174495895590) (lf 1368199)) (node (lf 168229171806259) (lf 9150566932148176764958) (lf 168229171806259) (lf 168229171806259)) (node (lf 131406606491847) (lf 1157515273583230988) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194637) (lf 137453047332946) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295670937) (lf 3309941) (lf 9076870048736472842308) (lf 14295670937)) (node (lf 1531963) (lf 7379517380278345973806) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 1157562554194542628) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407238955171892) (lf 7453376395475658784780) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 86441664369572614550798350) (lf 9371657637358869921808) (lf 9076870068527682142312) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9150485882748046737466) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 1157552661676752978) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389615675) (lf 9224254820455253835790) (lf 8389615675) (lf 8389615675))) (node (node (lf 128104984289445) (lf 7822257242551085383708) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 9372062995410194464846) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 134150754304026) (lf 1810593) (lf 1810593)) (node (lf 3260675) (lf 747687705345048612) (lf 3260675) (lf 3260675)))) (node (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 9076689894855773044786) (lf 81000834017453136196747268)) (node (lf 12416622771) (lf 8043600163634562908200) (lf 12416622771) (lf 12416622771)) (node (lf 5436448785) (lf 725164211931660302) (lf 5436448785) (lf 5436448785)) (node (lf 8523735119) (lf 5682236762817187397644) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429708423) (lf 3416479) (lf 9003056051943247773766) (lf 14429708423)) (node (lf 16845856947) (lf 8043744282121173909550) (lf 16845856947) (lf 16845856947)) (node (lf 122609976631495) (lf 891810593559330866) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040562678857908) (lf 9002956940865608237068) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319069) (lf 7896134284241535614992) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9150666026733141884986) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 137449758998636) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 945833994321805326) (lf 2072701) (lf 2072701))) (node (node (lf 59926403915789) (lf 8855419025868775440412) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107537483) (lf 9372026973210245202010) (lf 6107537483) (lf 6107537483)) (node (lf 15638241445) (lf 108862791794726) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 7748524313849688014884) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43432789811215) (lf 3195219) (lf 1071954575231909938) (lf 43432789811215)) (node (lf 12416639155) (lf 7896134297435675148328) (lf 12416639155) (lf 12416639155)) (node (lf 1522266157846528083) (lf 141296774512654) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144045712428351662) (lf 7748326142271943819276) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 50029859676187) (lf 900827138461597726) (lf 1044946171472969802) (lf 50029859676187)) (node (lf 16980091067) (lf 9372062981116543303732) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1157552660737228868) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323383) (lf 9002704740385986658318) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 9298122893429356281928) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 108861046964236) (lf 6376087583) (lf 6376087583)) (node (lf 2089087) (lf 7231871359099246788634) (lf 2089087) (lf 2089087))) (node (node (lf 16040468655) (lf 9297942726354516951070) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114947140) (lf 9530515470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 134152364916786) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 9224416962136467374116) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 2483134469) (lf 3522857) (lf 9076707902657212792870) (lf 2483134469)) (node (lf 11879702673) (lf 7896107270340352737310) (lf 11879702673) (lf 11879702673)) (node (lf 61028197523471) (lf 1319020) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 115462277578826) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090458612408334) (lf 3506539) (lf 9224281871739832057924) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 7527172396562072010796) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 1157555956453589018) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577880243) (lf 8781451896792614846476) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020239958028) (lf 8043483056850111528976) (lf 1098993765584830546) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 9150566945342316298294) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 945866983227408458) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 8560090969007209201678) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 819750800968704134) (lf 8043555121041219354652) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007083520135) (lf 8043744299713359953998) (lf 127007083520135) (lf 127007083520135)) (node (lf 761937) (lf 135249460641806) (lf 761937) (lf 761937)) (node (lf 1056889) (lf 9076743924857162055706) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1812045835) (lf 3375425) (lf 7305793456577180106802) (lf 1812045835)) (node (lf 102266796671155) (lf 9372062969021915398174) (lf 102266796671155) (lf 102266796671155)) (node (lf 8781650092566125297862) (lf 1157522970164740108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 135255500439656) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295670917) (lf 3309943) (lf 909835983628353606) (lf 14295670917)) (node (lf 67623924949019) (lf 9371765740242601426990) (lf 67623924949019) (lf 67623924949019)) (node (lf 1761367) (lf 891803996489564198) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 8781541968785162420236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14966579355) (lf 8855220860888101011472) (lf 9224480049914646020200) (lf 14966579355)) (node (lf 1564849) (lf 9150512904345811009594) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 1157560358258262098) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243499579) (lf 891790798793261070) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1044931881915957412) (lf 9150422815860589019164) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906183) (lf 9372062998708729348180) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105553) (lf 97867541135396) (lf 2105553) (lf 2105553)) (node (lf 3326211) (lf 7231925407792333471780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 112710479126669) (lf 3293511) (lf 909824988512075826) (lf 112710479126669)) (node (lf 12416622757) (lf 7379535391378320605224) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 1157522970298957838) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 7231763265011608305676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117658348617862) (lf 3359103) (lf 1107994367904022598) (lf 117658348617862)) (node (lf 4094124085) (lf 9150666020136072118318) (lf 4094124085) (lf 4094124085)) (node (lf 16577650899) (lf 909824989921361970) (lf 16577650899) (lf 16577650899)) (node (lf 66528440148023) (lf 1098955282677858316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139809902597) (lf 9372026932528314974224) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663171) (lf 7600977402648716738632) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 1126030759531855982) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019293) (lf 9076842997451894620174) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12684992677) (lf 9372026939125384740892) (lf 12684992677) (lf 12684992677)) (node (lf 6107521035) (lf 9298276037806919712880) (lf 6107521035) (lf 6107521035)) (node (lf 1099005867796758692) (lf 11140956198) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490065) (lf 9076689887159191650340) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9961593105863934074890) (lf 3342675) (lf 9003083062545895768114) (lf 9961593105863934074890)) (node (lf 16577405111) (lf 9298086847040151207976) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 1107974028549603342) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 7748371178268217606156) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10404368998033204142090) (lf 918841538581725238) (lf 9224416983027188301898) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 9297996782744185028662) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1157555959272161348) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363702) (lf 7453223274187839537166) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026919682362613892) (lf 6346391615862070296604) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840311429) (lf 9371927884122838220872) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604047) (lf 9396125708) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747966) (lf 9076545766473557393434) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 16040452263) (lf 7379517371482252951582) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 11007172644) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 111063828348996) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440927) (lf 9003083054849314373668) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 11074117765) (lf 3457327) (lf 9224317884044176670758) (lf 11074117765)) (node (lf 16174686381) (lf 9371864810638310735902) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 16375881844) (lf 131405666967751) (lf 131405666967751)) (node (lf 909421) (lf 134153975529546) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 9076743947946906239044) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 7896134299634698403884) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 1157522971775352868) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 7453367388276404027404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121508719730843) (lf 6715326490739862650896) (lf 9076870056433054236754) (lf 121508719730843)) (node (lf 12819226783) (lf 9298239977124063477814) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 111061479817290) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 9076599803072016171022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1035927981531652230) (lf 8043591149838238384156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 9371909873022863589454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827037) (lf 97866870046746) (lf 1827037) (lf 1827037)) (node (lf 2105593) (lf 1098962979259252762) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033385995) (lf 3506497) (lf 882803390747803698) (lf 5033385995)) (node (lf 133053390700723) (lf 8043564134837543878696) (lf 133053390700723) (lf 133053390700723)) (node (lf 8781650092566125265038) (lf 1157552656979132428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 16509747308) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116560313385092) (lf 3424633) (lf 9224281872839343685702) (lf 116560313385092)) (node (lf 12685107355) (lf 8855337970971087274030) (lf 12685107355) (lf 12685107355)) (node (lf 65427317907539) (lf 1157552658723962918) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664461525) (lf 8560199054298754662412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14966579343) (lf 7379517363785671557136) (lf 1108019656671527020) (lf 14966579343)) (node (lf 1548465) (lf 8043744288718243676218) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 1157559260223012968) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067032763) (lf 9224263827654508593166) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12550791341) (lf 7896107269240841109532) (lf 12550791341) (lf 12550791341)) (node (lf 972891882211819716) (lf 9298140915524447191126) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 115459727441956) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 8781451909986754379812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 774704907479523460) (lf 3539273) (lf 9224281861844227407922) (lf 774704907479523460)) (node (lf 16443220149) (lf 9150422822457658785832) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 1157533965415399438) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452495) (lf 8559928838321111941132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056277933719577) (lf 3473791) (lf 9076897071433748742214) (lf 1261056277933719577)) (node (lf 4094074925) (lf 9372080992216517935150) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 1157552659529269298) (lf 16577650887) (lf 16577650887)) (node (lf 1684412239320891446) (lf 9224443970540092112908) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1315079681447600132) (lf 6862891440528599253016) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463857270853) (lf 7896134315027861192776) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 1126035157578367094) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1107963581578444814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846773498580074636) (lf 6862963501421172195358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113263389532354) (lf 88520216551438) (lf 113263389532354) (lf 113263389532354)) (node (lf 15638257831) (lf 137450094542886) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 9002920925262728740900) (lf 3473689) (lf 3473689)))) (node (node (node (lf 113811198713999) (lf 3375457) (lf 7748524331441874059332) (lf 113811198713999)) (node (lf 16577388723) (lf 9371909852132142661672) (lf 16577388723) (lf 16577388723)) (node (lf 8929206034056162730178) (lf 1157562552718147598) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192074417) (lf 7748380185467472363532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073885339) (lf 918844288233209928) (lf 1126010965705195594) (lf 120409073885339)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 1126007669787672644) (lf 16711885013) (lf 16711885013)) (node (lf 9372058511608756486326) (lf 6567788565847425204238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1324087980348211239) (lf 6862900449926877265948) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670170696942895236) (lf 9372062992111659581512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 137448349712396) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889951) (lf 8560090975604278968346) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 131403384938639) (lf 7379535385880762466334) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989769924) (lf 11946696754) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1621361843598065704) (lf 130855037943876) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260709) (lf 9224480012531250675748) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 13221798021) (lf 3277107) (lf 9224416963235979001894) (lf 13221798021)) (node (lf 32439284441139) (lf 9371873817837565493278) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 16778535034) (lf 113813078204559) (lf 113813078204559)) (node (lf 909387) (lf 14093746258) (lf 909387) (lf 909387))) (node (node (lf 12147990681) (lf 3506545) (lf 1098986069003436100) (lf 12147990681)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 16443416787) (lf 141298250907684) (lf 16443416787) (lf 16443416787)) (node (lf 66528305913909) (lf 8781532961585907662860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 1099005860212736104) (lf 1302559)) (node (lf 516157) (lf 9372080996614564446262) (lf 516157) (lf 516157)) (node (lf 121510733373595) (lf 1107996569813041226) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523849851) (lf 882783599538503694) (lf 8523849851) (lf 8523849851))) (node (node (lf 10920940896786848227364) (lf 9150404801462079504412) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1646665) (lf 9371927887421373104206) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 115459056353306) (lf 1826977) (lf 1826977)) (node (lf 3195139) (lf 9076897047244492931098) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 8560181060790966075442) (lf 24740957921293)) (node (lf 64324987412517) (lf 9371729708147047514152) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 1107974028415385612) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 137454926381166) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282175623) (lf 3539321) (lf 9002956972751445442630) (lf 12282175623)) (node (lf 12819325083) (lf 8855364992568851546158) (lf 12819325083) (lf 12819325083)) (node (lf 14564384979) (lf 1157560355305472038) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040563618513076) (lf 9076707888363561631756) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270365) (lf 7600959357463881646096) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 8855419042361449857082) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 141303216980076) (lf 8389369947) (lf 8389369947)) (node (lf 1144052860663513274) (lf 8781559984283183562766) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1523884) (lf 9371864809538799108124) (lf 1523884) (lf 1523884)) (node (lf 1044953874766045380) (lf 9298276023513268551766) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990851) (lf 135250937036836) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 918828892453707908) (lf 3457357) (lf 1044932977333436466) (lf 918828892453707908)) (node (lf 31339772796967) (lf 8043681228427855724584) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 1157540562485264398) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788341966) (lf 6125012663782550487052) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1777817) (lf 878304192388087836) (lf 8781596046065551425610) (lf 1777817)) (node (lf 8389107741) (lf 9298122882434240004148) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 1157560356110778418) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672183) (lf 7231817309306648477710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517145063557) (lf 7600842268271616311320) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 9371873840927309676616) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 90169349013516) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 9224443971639603740686) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 61026049777679) (lf 7895990176750040891422) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 10805673996) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 115460666966066) (lf 16577781959) (lf 16577781959)) (node (lf 3277083) (lf 9002956954059747770404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 783713206245908614) (lf 3490145) (lf 9076689904751377694788) (lf 783713206245908614)) (node (lf 9076653869361651925158) (lf 9150666016837537234984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089990970954113218) (lf 891801247240732698) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445818464106941382832) (lf 9076545758776975998988) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952629915) (lf 981897981551394894) (lf 9076897073632771997770) (lf 981886983952629915)) (node (lf 4228309023) (lf 9150512902146787754038) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 1157552660871446598) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 8560036925811680657422) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 9371900864724097204300) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 107761669537806) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 9076599809669085937690) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288703017) (lf 7896044219945569435678) (lf 3288703017) (lf 3288703017)) (node (lf 990904631520952460) (lf 13288874054) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899593) (lf 111063962566726) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 9076680881059448520742) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c1d584d8960716741a38333095e12e4682841f0052466a574cd2b1a961e5c3c985ab0b4a12b46778ae3891611a458186cb16091fee3d887fa82ef16942ce91870a6e45fc1a7817715d217043498ae2a2ff05dc3ca87930b6e1cfc1638ae2a2db1a4c8a5c2c70e7d2ba63ca87930b761cfc1638ae897630d3c00c83f306f12e8e8aa886495d305dc571ccdb0f53185c66c466d83861216001914b02ad05de2d2859d230e14dc1a785010e3a1e5c3ca87930f5216d42dd873f054e1214336876d1a5a1af435f817704ba098c69785df0ba61bc467e8d27095e2ba457188030f5a213c1c183a109563392574c1df18be2b9e01080af815e002a571cae702f105de2da85bb0f2a1e5c35f82390d7a08740b987990b5616741a083330442206440d879d0f4220f43ff884911522ba413f8d2f15c6466425784d91a4e1b6436b8391071a2bf40bb85eb0bde2bca57ec64b0c862bf2574c5b50b761e543cb86bf0ba6349c0bd8ae7833a096464e4ae3a32e317c240834f02e60d04199827f23321794012841f07ae0e5c1ee839f06be0d5c672476d8b7616d43cb87950eda11ac24086bd18311ef63cb879304ba098c3788d528edb16ec2da87970f2a21b43d68821044a08e435f8c188cdb1e5c3ca8d2b1a961af435f863f890208e456a44858b4a167429b85010c7e1214647462984c6122625c91a0890b2f6c1a782a7181216d43c486290eda2b8c24084850912122c69f8cef003a0de41bb83f3073e30f40178ae7044e468440c881d0ad61e743d288850fba03cc1838773119e1ef443b85950cda34d42e985d51a9a12e4682466d8cda17c2573c5af0b56098c6a685df0ba60ef2571c5b508d62194436879d0f5a221445188210d4a1a8c11391691a7e08e41318ca10c4a353400d85d302de34d40cc85f28edb16d40b9834506822b843b6846b10ca21b43ce87ad11462084353822722d208e41318ca11a9a006c2e98aa1836605ba3b6cbdb0b7616d41a787970f261e24240848b0d3e33bc112801d10362074410837906ee1e843d287ad07e60e7c42487dd10da30f4236802f095e15ac36580f31a9a1db418385df0de22364682825d0f720e043f8917f00d604a2314c2a718121a6410e81730f321e543c9834106760ccc5508ae117a62b8c34f8d3f15d218a412d8aa3036e056456b8a8902ea17ac58f8d350ba609fa571c7930f321e545e985ab0b4a11ac5d8886d095a1eb44108d3f044e189c1318b8d1a9a0d7c2e98b790bd234d2570c69d0d362b56112919f08d52b4643a886c95431e643cb87950f262f445ea86251a7d25461a9848b095a2eba31fc5a50b3a14dc1a7821d06760ccc60486990b6a14040b987990f2e1e543c9834506822b4441087ad10da11ac245861715c22b8c5e88bd50c7a18fc3508ba715aa2b9c1e981b703f201dc12d8b8b22da2a844a8804318752b8e570861709021a641a787990f2a1e4c1a0833b0d3e1a6c5748bd304b618f400d8ba907a646ba570c61709021a641a787990f2a0d0419d863b0c8e2b8434f869b15c62e8c12d83d3235946be1bc8cec95c3120434c834f0f321e5c3ca834106762f3c5d086a107a62b8412d91ad99da007c1bc4ad1854e08948b48ad0975722444354ad184721e5c3c9861715a22eac31f91af235a2b528d7c2390d321e543c985ab0b4a1a7c34e8bb123622b5a5d5c7990f2e1e543c98bd10d3a2f4a568c61704721a643cc87950b56169431d8649235e1a7c34e8bab15a246c625681b7003a05c464f51af84721e643cb8acf235b06dc64f91ab803605c28ccc5b50f321e5c3c985d519fa05ec0be81990c2a0e7c1c086450c962c623d4d18723321a14345873b0f5230228d4c1f9038146963cc87970f262c7458a864115fd46361d5860a8f531ea440fcd430c2e352a3d4d1a502e60874199834104fe140440f87a9100207040ec817c903f1e5c3ca881f10d6088c8c6846aa34b098c8d251a7803a002a8ccd1870b4a167429b85010f2e1e543c9873f054e466412e82630dde46966a691a38c2e35128d0c46d044e467e4368875104146663cb8793044e20843d6886d233e11b48cc84af0dd9467e695919d8c2e34a28ccc173043a0ccc1a0827f044e20843d6886d10361e843ff834f0b3a0d1c23684af2332353425c8d0500520e7420f919b827203528ccc4af069e185c6a284b91a0600a41ce841f18ce465e0ef817ca32b230c40d5193833a05ea8c8c0190015463e3cb8793099e1bb28c6c69f0d422c6a8c5c7ff0f42206c1135189803602e28c3c52d230b459c8b8c61722e1460e2da87990f2e16bc2d585d5076e18528c0c01b001545fe110917d82fa45ee8a0881aa2f3088c8bbc81b22eb1e843ff817aa2e7098c11351718c3e34628b7c8190fe723043f9516d868a0ccc00b81d100b606f40fc916b80e6002a8b4c23f04491efe46087bea2cf346c30d8d3ea2cb1e5c3ca849f0d79458e448881ea2c3174c6a6515f8da22b528aec6cf174d456e3cb879504961afa673cc99033a339a8acc7a10ffe05e28abc025001521668a48858a2ab230441e51538f2e1e4c26586eca2a30084005514f849a1afa8a6c00322971fcc460879aa293230c4245147991e346c2878d2a954b1e5c3ca8aa515821a745615145973e190c5cc5143899a11fa8a0c8c30ffd44fe3cc879303de198289ec3a119dd) (ReplayFast.packedGroup 6 0x2582903c5af068e0d14903525da3061832903c0510135123624692071169496e3fc925990ea210a92bc35f07691f6e3dd87daa4ab05640d6525384b21afa928c54b021d493e19d833300f20b3291ec69124790b2634982c9046d49362db8236a49734342038d50a493172c8adc68922b5491e236886b800621ac44887a6a48b176432f52438f321e543c9865f0b761cfa920c5db246548fe09580fca47b1e543c9873d0a6201e23d0c8050f420e0a91dc4cd246548e60149232a46f1e4c2c185b2a46b084c0ac81aaa4670d341ce522588ae4892901c1b30362084c901520f8b3a1e4c90752318666167409c522f8b8a0de2916c5950ee2233c43b522b904a091290cd2190a6d48a62e6816ea44f171c0b7522586be0eda908c34b08a215dc90f92110b660f4c27a83788d031e6422e8680a44706040d552218f321a0290fc54d0a9e0de290ec3d30861486e4188328a423114490885b2a43311e423d86910a752836506806900ce2772506ca0d00ca2ad290bc1ab036a175c0cb521586960dda900d2010651484e0ac81b4a4230ea4218520f8cc210da378c6f10b761bd2906c7bb1105482e3da88b6a413051c2ae80550239481e463887090ff1ee443f8594a40b166421852038b9605c2430c88110c12046408889d1191480641788cf91a2233a8f0c02b23c147fe45587dca3fb16841df51fb8b8a0dda8fcc1eb038147de255825aa3eb1a4c11b51f38c121c6a653c309038132966528ca7069147c608782450fca22e441351ef8d1617028f6c6850b8147ae0ac82e904b547a617482130691479e1af83bea3cb156c3b251e3849e06840b751c9869647228f0c5e3032d477e1248234a3bb092405851db8d2617020bbc1770ffd212e3e1884aa3b317642e047c391561f0a8ebc1d9239d47561a783daa3a7092411951d18eea176437b51cf858e07028e6c8c70fc5472e3c886710652226c44e8834a393127423e439586960eac1ca51c783a2015a8e2c5cb0b81470e12c8170979b14448bf4b4d868a0cec00f801903ad295e2d78347068a014404b4a558f2a1e4c5a687270e5a1cc45e64a4f8f321e5c52b8a4f0bd229528c7c68d231d2d363ca879323862d14392c7251699470e39591c18e3e2d0a03cc7950f2645b403c51bfa35a0e028dec875109d1e8e3d18002a377097406a47b1900a11b43d8886ea3731fcc3fe51b7893a11ea8c3c7990f2e461a8dac0030f571eb43d551998f6220123d2c805070a1e863d8885080f301e43cc87970f2a1e4c2d2859d0f4a1a2c2ec873d0e7e463c32f86ed0dde14041538537080612bc12e841d2332089c8d0881b19fa1e844248384a333334c5748cca8f4b01e40b987990f2a1e4c2d2859d068e0d04199827f0f4a16d42db865f0cc21cf439f81d9054e07d409c8c1d22fa46648d985368f83230c3e051b38b5e16742968431232b133401480d48f4b01e43cc87950f262fe43d2865f0cca16ec0ec873f054e20741318c1ca317120405c481da31605f23d2cbf902e60ccc1a0827f00f21e643ca879308061e943a0873d054e16ec348866103b220748be8d091a8a107430d8d20a2fb098c8be9172903b30741319173232a20728d8c7990f2e182c306839f03320e048d7c179235b213c43a88028f4b100c5fc817306660d0413f80790f4a0d3c296841d07a6300460e87990f2e1e543c98263103a1e8440d8227054e1cfc2dd866103b205f440187ad109e0e141c084b9073e182c69383a119ca00741ba481d8f321e5c3ff884902f60e141c0819909720e7c8cd86151a4d1e962018bf902e60ccc1a0827f00f21e543c985af0b4a167429b83510d221cfc15385c10bb6174421887a519f6186c68147a597da140460e917304c6206c40e87a10f4a1ffc42487dd02f60e141c084af2336345401b802101e6047c06a519b8f321e5c2f685ef1629466620185010a5a1074669917f1995461e2f685ef177545fe25c8ae9870a2b8e23687a9909205de461886680f31e543c981770e821cf415385b70b7616fc342868b0d221a4c574807915c61ea258bc02f16270d74580c83d0f3a1e6e3cd800295c716942d584ad066605cc1a0827f054e46745808ae323452c0e0e8817095c71e5c3c9917304c620843d6886d0c2e2b8c6764aaf8026055a03cc2a715d246741538ae900f221b43d688210c2e35148b98cd880f30a9c57480790b5e16743d48263155e34841ed801d001600a40108436955f186c6a24079854e2ba41998173068209fc8d1807908d22c0455787a89603185c6a14aaf8f321e54113881b0f4222a436c86d70d3618ec58b4079867605cc2d28347155e0f641ed83f3023a2c0403c861719192c063cb8793161e1b2c58940798f321e5c1a2833308c601e43658b15133e190c0738aad13e601f40fc40798f2616741a3833313422c14073836d13ea04e403c800a955f1e643ca8793160646943658b1316322c0458f8645155e06dc54586331a32143c6464b03895e16bc2ce842f086a00941cd83ab1606187c6424b0398321e643cb879316062c5431d8b1c96071e4c37d86cb1a2a143c5894ae982e60ccc1a0827f0f2e336c6958d4b1a9a098c113881b10421e843d688a910da2ba48bf84af09723414014839d07362c0c1d591471a6a1bec587517f9a5635343cc87970f2a16ac2ce86d708d21bec34d8d351616)) (q (ReplayFast.packedGroup 6 0x9140ac8a950c6609646a142458f321e4c5c4844d0412050c0308039029a1e5c5c58795171a1e2456e82db051625844b48245104a209c3d987b50f9220c43f2808d0652285c92889be942f018c3cb87950f260d1c08880a124621b0450b8121192125863cb8793171613ac1458795171a0b6c0a1814d048a20943d987d301ad01863cb879317161e645c489610bd629940308ad902b605743cb879317161e645c485eb14ca17a45aa88fb15f12c1627580da95f3179c2d785ab068a0d041df83bd03660de42f184ab1a8619ac89f8d4a95b301843c9879917121e545c68a950c66350c49cc5cb04b246aa030c7930f2e2e2c3cc8b8912c217ac5328a8b128a1e545c6869d0d362b745bf815902be2a540308938951716bc1a38345013525863cb879317161e545c6879917122a2c56e8b0512c2056457c8a95137e18cc6a180ad0d362dfa4b0c96115ee1e4c5458add0b8e1e5c3ca8b8d0f322e2430685bb0ba62b641a08333049209fc2248b1f0c4a32e41318d4497fb1e543c98263163a356258fc7950f263364654874919c22c7639f8b19859601e256cc9610f32171c3cb860d0f262c145458add15b2092466e4b058f262a2c12c8adc95f31e4c5458add0f2a2e343cc8b890b5e0d1c1a2815902be2a5404d806112892bde2e387990f2e175c0d1860c951725842e387970f262e2c3ca8b8d0f320d0419982390d3a2bdc6a192490d7e33642dd86830c1a35140d18a8b19712bde3c98795171a1e643128b8895b308741a083330bae174c65e8d53151709fc4fac2630891268634e8adc92c31e4c3cc8b890f2a2e343128d32927302b44df48f18f2e1e4c5c58795171a1a7434d8add16fe02b405389bf12d204fc2a582df021e13ac14880db0fc6231c3e9489b8f6e226a45bc0230131225e275926280c304140e18633007e018461d46158c2a16d4309485598022ff41d08c0c8d8f227442a46c18d8e16dc3604857802e002a407c3450eb70d040d944498f261e6458c920715ee11243cb8b1d0bd21e5458f875b151618cc3c482030ce622643da87d5112e2584148814109ce035a3adc7930eb62be43c9879916321e549348b1e8eb71e4c3cb8b1d112e25841488141240e2bdc273879916321d6c0288939041249ac933475b8f261e5c58e8795163e1d6c34e8ad9112e258414887991632481c57b85e909ce11242d785a5068a0cec20081d706a605340ac83a5149a215c103819f0f76203a3adc7930f2e2c7444b896105221d6c3cc8b19240e2bdc2f484e708921e5458f87890b5e16946a187050c6222ec57c87b710aa0e9445b83530801225e47887930f322c643cb8b1d240e2bdc2f484e70f2a2c7c3c4834506762c1444b80a701422b644d082db05161c144fa88b503ae1ecc0a6922a912f23c43c98797163a1e5444b8b1e960b1d6c47887930f322c643cb8b1d0f2a2c7c54586331a86225e34e8d368eb723c43c9879916321e5c58e920715ee17a42248795163e1e2434c8b050b86182c2dd86bf24be2a2c101863305ba19cc44b87b3118a1d6c2a580ad1341497e58285c30f2e1e543cc92070c1616ec35f86150d3223c43c98345067605640eb925f116f00e43c9879916321e5c58e920715ee17a427384490f120a4438288b70f6a27d40a087cb1342013449c8209012127d601c87930f322c643cb8b1d240e2bdc2f484e70f2a2c7c3c4926313ea18c449c805115f12c1634c88f10f261e6458c8797163a481c57b85e909ce1e5458f85af0b4a34cc319863115162be458284010072014402a8939134227d4148828b12c234de0538ad8960b12ac478c7930f322c643cb8b1d240e2bdc2f48795163e23c4582869b24e600741bb91fb0b9234da939c7950f262c7c3cb8b1d160a1a6c3cc8b19240e2bdc2f488f10b5e16941a0927f15f2100401c92852506350c3198a8b00a2014c02a8939134249cc147828b149a2b64005802724694a162d285af0f261e5458f87991632481c57b927f15f2100401c8797163a17a41a283411a6618cc545805100aa24e44d09273051e0a2c526921315b14a0e3cc87970f2a170c35e92818b76182a93fc63106aa33b293ec5c924f700741bc5279802a49de014800aa4eb005400549f58f2a1e4c58f82df0a961e6458c844d0412050c3cb8b1d0f120d1c4fa52738f2a1e4c58f82df0a961e6458c844d0412050c3cb8b1d0f120d1c34d84e313eb1c1445a88b70f661ed43f187cb10f60434046859501c6048c031923113e9481e3c98797163a1e6458c8795163e16bc2d583450682481c2f385eb149a30441df81b50c6618c42e68a8b15f205641af8ad90d8e1a7460c5271812249ae3e587b50faa036a903c7930f322c643ca8b1f0b5e169460886330c622a2c57c9271240e49ac200803900a2015449c89a1028608242a582df24ce1f243d987e3021d49c63c9879916321e5458f863315161e5c58e88f106820a3c148828b149a258456c9235014649be013800aa40f1e4c3cb8b1d160a138c3ca8b1f0d361e6458c8c110c622be43198a8b0f120d1419d8705116e1ed43e58c0d240e306449c85c304121b1c35e92670b76075c0ac860ca4cf00e402889390286499a936d155108d49ae3c9879916321e5458f835f15f249a63188c10a4cf113404852658a263442931c2df0a961c143ad88b524c3231c462525f814e) (q (ReplayFast.packedGroup 6 0x253c1008b89828249c23e5c7d511721f2a5c0cbad015a2b92569c513178d1ed63c987970f322f445bf896b052213ac0a080390f2a2f4c3c485af0b5616741a383450682009c010802901ae02643e987d5129e1ecc3da87e310ba20cc43d8827139e04449188a2d170216542b385710ada2f1c5d28bbd086210dc1e980cb0782018422483e905fe0d4c19483b703fa2dd44b48ad310aa06ac32d85c70c152e063c987990b5e0d141a38099129e16ac2ce84410896111c5d28b7500c210c41f983b696ff1e4c3cc879717a22dfc05f80c108921bc45de86cf18392dfe00a87990f262de6482800a96ab1e543c9879917a61e5c5e8869b0d3a2eb40538ae4905323444144b1f917a1f6644087d895f30e8467a84b919c92b762a5859495b333fc68a84071a692a8e011800a937f09f4377482785be043a3dcc7b90282209a4ddc7990f2626ec2f489be93771e643c989bb16e92a561a2834124252a26454887692c31f5445c887a8f6f1edc3e648f1880e2e9a454c8d10fd5215e00e922e8f93230c45447a78f4e000a16dc2db0c6f0d2c47842db80c20b6c3e488550b5616bc1db8637182120966818d29097235123e4c5ab0b5e0edc3cc87970f2a170c30a860b11f616ec92946378f321e543c98b790c622dd216dc2db00c21e643cb879506820ccc1a687c90b861754306860b03320e7c41288570c6e2a2435f868319ea258457b827f13ea32b24b0c96119d92a2603082db0f92170c2ea87990f2e1834305839f069a18dc676825912c1299635f80af0d7918de16d80610c6e09646088961a4ea0d1419d81d712c2225a3d6c00b037e00540eb463783320b6c3cb87950d82120460880610f321e543c983e514ca004c1ad88430f5a1fe431b815294cb49d48c08c2690af209416d806119b233141f28a65185e215c64b48258f2e1e544124a6585b601843cc87970f2a1e4c0098a6509020d6c42187ad0ff205540a982390d7e1a2466c86378c6a18dc5e94a658f2e1e54360824d19b20f9493a8c2e8f930b6c3e48060942f028c00549bf8bde2a0a4d0c5cb02dd1f261a6834506821f248c081b48f9316bc2d583bf0f2e1e543c98969182218c45ea879d93422de216dc0610b5e16ac1a28341001223c43ce87c905b60efc4df802b036649a44b449bf801223c416d879d0f9201841a28341137e009c0d949bf8b5e16ac1df879312d2285c31888551a6626ee2f58a6281431e5c3ca80a1013e1b0216dc00911e21e742d785ab05b600a41db47c980521e543c985af0b560edc16d885516f11e763e4800911e200143cc87970f2a16bc2d5834506821e7412c85cb0d7e05bc01480270b7606cc1db860a8f3b0014030879d00b2225a3cec7950f261e5c5ea879917a616bc2d58347068a1e7404c8a89004a01cc03a85eb076e2b5c3328ba90c2a191469a48978f2a1e4c3cc8bd30b5e0d1c1a2833b0136075c4a98aa3008618d461d47c9801223c4002869900c21e643cb87930b5e16ac1a283410f9202cc05c802704b206ac01480c1017e0edc224928313762f445bb927f175d1f2600488f1000a018444b87c9016125863cc879312c11f2601380050f321e5c3ca85af0b5600a406080bf076e11244df85c30f9126fe2d585af076e1a643cb87930682480c4df89bb8b5616bc1db828510aa1e643c9878916ea298c4dd8b690c6217ac26e9262912f0024478869900c2096435d80a7004e225a50bc7990f2e16ac2d783b70c2a1e4c4dfc85516ed225e3cc87970b5e16ac1a283410356225c92e83be912f0d041a281ab0f321e5c3c9861512d218c444b8b77150e259e2f68c0c912f0d041a281ab12d21e643cb86150f261e244d08a631376259c14785eb112d26862f48c0c92d31e643cb86150f262f445418b750bde30324b0c6310c6e2a7a16dc5c30f321e5c3ca92830c1602b416d48fb8f321e5c2d785ab068a0d040d583b70bae182a478c4ab24f922de16681c0904f1f6406b479d8b5e0d1c1a28341116e06aa122c27d0de101863c98795171a1e645c4862500c21e5c3c98b8b0f2a2e341a0833b104e091412d89a11a8509163ce8199048a1e643cb87930b5616742e1860d0b7617542e991651a0613646a28d2909722e023cec061193e09143c988fb0f2e2e2c3ca8b8d0f3a2dfc34d8d430d8249f4941823919da0e7c00988f106b11e764138cd900c2327c12287930f2e2e2c3ca8b8d09022584676801306ba251441e82390d3a1e746a1881910ca170c35f849f0d061a146948d451a9211a423586cf0e52089a4b0c82700c21e5c3c98b8b0f2a2e344b08add0d3a12ac6a1496186820cec8fb494586ba23c692d8154904f1f4401c82450f2e1e544788d430b862096344914e8fa301843cc879317121e545c6833b068a1f423f2c1ed03251f460eb8a950c6630423ddc7bb0fa109163cb879317161e645c4824514ca17ac606424580c20d141a081b480c31e4c3cb8b8b0f2a2e343cc8b8900c2005c1228a650bd61f9454a816d0c66171c69947e583a201823e4c60b05b716ec35f424580c2005c3c9879717161e545c682450d3a1a6c56e8b7f02b202b402f424580c2005c01c814d0f2e1e4c5c58795171a09144a282db137e017c2a582df02b22b74145813f23e10b6e03080170f261e545c687991712013454a86331a86172c8e142458f261e545c687991712) (ReplayFast.packedGroup 6 0x192c322804c9527323c2898d509523019c03489e0945b0f8c5164a8984924622541cb85170618cc5494a2d80c21e643ca8b7b0c822a443198b7c94572ad45af864316b124fe506893e81b704fc14680da8d531aa435b85c0941315e43c343bb955a457c56543b9877216a41dd49cf889e48724e6c4570a9e16ca4d9c7910ce126263ca829f0d621c5a4b5c68f08fd1d6616f875892d3165c2cd83fc92c313bc2be84510b65254e010807e920f16545448128920b006c91348c5827e1e3456e47e78d0e0d4424f847c81af16544b080d687170e2c01087930f2a231448289070fce002a462c7950f26241c00a88c4929f1a2c39f4905803a1e543c98907118b231400547a18f4205ea462c021071522d60f681c08f6b0eac3da479d8bbe1e7244bcc6d18c61bec63948718d2a17023e6c68d0f991fae147819e8f3b1a348a9438b8f3a0e2c00e87e7803616bc3ca87930b4a100444b8b8c8f8f0fcc02c438b87161e543c9890724e91e763e3838b80521e743c987950b5e0d141a3809912a60e2c3cc87970b3a0ccc30a8327086e1f9c0c081f88fcf1e543c98ba9009a2b5c32288708f3b1e4c3ca804d0f2e2f541c5879c864f1e643cb83270c290e2e3cc85af0b561fac201838b0fce0ef42e8920f106307643cc87970b5e16ac1de83b70b8a18340c08c0123622fd23f5c7930f2a20c44a987990b5e16ac1a2833317521fac0148027077a21c40fc85d10cbd21c63ca879317521e6456b866500d231a23e7c8810f9d20c61a385af068a02623f5c7950f2601341a283330c72191456b802703f11f9e2d7859d071610da3e6c7970f26174c37647c78f2a1e4c483800a863f1a0c2e181278ba61702084c5fd0b8102360a180670ae202343e387cd11a222743f587e7024e0c7c08447e9869a49d41a682db234e1fa23f6c4cd019d1fa62d785a508011f8e2e48b788fa7050414884eb01ae2c7c38247d191021fa21cec34d0b5e16ac1ce83970f6717541df45458b921702086c10d139a26cc0758988821b043450480e7168913763ca87930d0a1cfa247c34d083e0f6a1f4c34d0d0e450a086c0e901ca28aa050c175196d022665b8d3904c6335a026c4dd07d201342d287950f2e16bc0448baf0d8102263c987990112273c3e8890524ee1e643c9804d0b4a02244e780ad175a15143e8879717a202844b5829109d60fa408689050f1216bc2d5840106a61724247837710e20ef43d985e7116a1c123e8c7970f2a02a405586c089bb043460c43e9821a0b6c60c410d8f261e6404489cf0f2a2f4c3cb8bd10d361a745c0409780364542044c0890f661f8c1f487930f32013419d8345021a075c54f85af068e00fc04b44478b9a0dda142c2770de1043604487b30fc61e543c9879917a6152c09f804d0f2e2f442d78347068a026c4a784470d3a2b94413803f153e05644b4804d0f261e642d78345068e026c4a7879517a6152c09f80890f661f8c41380410fa20a145d685ab021a479a223c7990f2602243d98285175a23143f1879517a60b7c2a587890eae1c743c987990b5e0d141a3804d0136253c3ca8bd305be152c09f85a50b3a209c085804101c61f4420084ab093a14e46968511178d0a163c987990b5e0d141a3804d0136253c43887e30f2a2f4c2a5813f0f2e2f442d2869b09c6209c247804106a60a121f4c7930f321e545e982df021f152c087410d95ee1e4c3cc85af068a0d1c026809b129e02243d9885d0fc61e545e982df0a9604fc2d2859d09ba0d4c1af80610082111c0868c2b07d2038c03c83c1188a14ec56944dd8f261e642d78345068e013404d894f01121ecc3f1879517a60b7c2a585a5021e0104142c4010fa1043e09f810e81131e4c3cc813f0f2e2f443e9808912d613ac14880d6811301343c987990b5e0d1c1a28089012f026c4a740898f261e5c3cc8bd1012e2ef426e88790fda1e545e9854b027e01343c4808906420a1422480bb145a15b42ca812901162f82044c8b50f261e640448ae50f2e2f4404b8bbd09ba24143c48b5501461c043678449017b02fc00540978f261e640448ae5116a20c43ca8bd305be04fc026879717a21e242d78347068a02f40618a2d08920a1417f832916aa029c04d8bad129e138c10282010e0a2a0c54f85e71529022641887ed0fa61e543c9879917a60b7c09f804d0f2e2f443c485af068e0d141458b0512d62e942c484dd177a02f40618a2d08920bfc194812900c6025c4a78b8b0f321e4c1918089025202f45164ba58f261e5c3cc8bd105161e545e9869d0f1222d43828ba517152ebe2558400974b179c3c987970f322f4411c8105009a24142d78347068a0d0404d894f00821f445d289bb036606d40139180974b16bc2d583bf003a0d7c05c4b8b809a2f82582c28b027e2c12405c89d10152dfe00a81d102d915163ca87930f322f4c2a58545139e02b45d64b798f2e1e5424d86870d791f5645c87d4906720cc194404d8f261e6400a804d16f11ed62e2860a8b1f07440de43278f321e5c3c983450682174430585c724461982027c7990f260d1419981810cbe07e2026c7930f2e1e645e88b7f12d60a4427580390f2a2f4c19d804f064e0b7c16e89cf153e0444904804d00c2253c2238b88809f1e4c3cb879917a22dfc4b5829109d600e43ca8bd30f6a163c2a58549139e018402a804f153e)))) (q (q (ReplayFast.packedGroup 6 0x18cc54c4a37801a16f40de8165244647541ec805308061e5c9178c37150228dc51e8a38986f32249158c36950326ec5208643150229e465a851118f148be6478c3d245700bc57a52238b5e16741a2833b085e020c8dfc04b03ad2ee63cb879305092ece3d2817c958f1e643c98b771912349c2888ac71772190c5d94a2b8f321e4c5154b8f8f2a1e4c5ca8b970e422e3a59ec7950f262da45b0872116cd2cee8df817c966f1e543c98b3715ca2cf43908b3aa2cb143c5c74b55858a2d12541ca8303ea4592549c01d08012a0e54181c1058a2d54549517d8f2645f465d52179a562f346474b738f321e4c6a68d211a5e101c2868b72952b2a549258d2496ab1e643c9866508061094911921d1529297e0ce8a5e8a271e5c5aa84b91a4e321c4dd85130d96454e53c8b6d0bda29ea573ccb5179a31e254acd591a623254692850f22fd2a0e2de85bb0b4a1674541847b08fe2a548a98ae7058a14ec2f280210b7a002c05292270b7a002c92880cf00fa0f5a573c5bd0b762a0c23d8ae70469460e8a0883ea2a716f42dd8a8308fe2a54549c5e500422a4a54ac7990f2616942ce81f50cca070421282c50a752a0e2de80210016485c2f29227150634146868d090ed20e2c0268a951a052a0e01092170bca489c2de800b095e48ac9178a83197e32ec3b4838b009a32e454ad2510c620182549d22723052a0e1628021244e16f40059183036e49448a983d70c3a16942ce853b0f321e5469f8d1b15262a54541515383b216f4010800b08060e144278875100605e40cc9152a4a31e643cb85af0b4a0d141a0840106c6007c924c1ab0c29460e2de800b037a0d1419d8b4d03ae056c8c1522f8042489c2de800b0b760d1419d81bf046a05940eb522ba42e453a913c5bd00160d141a09191002e06ac8c15213a496484a90bc5bd0042002c25787990f2607d433281c1080610941629217244734343108cfaa42f485c90ec6211809485e0068c951a4a484e01b8af4a40f17bc5d04b73a28a2af259bc7950f262dcc59b51f1814e0342530c6cb14c11f8e3f191f10bb2480e30e91f69517005454551f78c3234fa8f8c5d9229d2dae20191d494f31e643cb8b6b178617bc53c514fa29e354251cc7990f2e28e2593c2af19111eae00187ab10052bce2f58b268fc71f8c5799164a3cf00845e851c386660d0413f87951aa232ec6a68cdb1a56098c25c844916161c8c8d5c721234145f665a8c790ed212e42888bb88edb2b843b651658bca16f41a283410042002c8a9915fa30206aa8a9c01d2305453e30b8d489a6f0ccc1a0827f1a0a34346848cb113ea332a696cd59197e337c64b8c9299eb354465d8d4d19b6323c672c263192f0abc40e4af386661f8c19d81f503820b342de83470b5e0d14010812b00162bcc03f47e398ee1f8c2ec861d18d12f863cc8be09923190c5d04aab8f321e4c5558aba97c3207457e84488fc731dc6278c5718961e542d5859d06820ccc13f8c7317a6098c2248c910fc6136462f84b90e3e2c2a3f1c5d10fc6188462d47e398c6315c2de85bb0b5e16ac5f0852f095e0f6423e87e302f6066492b8a408fc7201441688b1100621d44278c6318e60e0c36b83a10fc6225a648cc77189e0cec19982cd189207041578c6d83b22072628c7970f2601345e085e916d130ee57d86cd172530be3cc879717761b345834b77937628d43218a738f3229ca51fc5bd147d02be13980af04652d1e36691a09663335c67f8d39011212246934b2593762df2543c9bb0f321e5c5438723149e2d1c2f78b24950f1e643cb879516612a063cc879502ea190c540872114f129ce539918716c526ee3cb8793009a26ec54385ed16ed309e3cb8d051a6a35346958a41097229dc3668a75230e2d9251fc00b0b7608cc1a28341031e057c90b4a358f321e5c51a4a3d8bd617b455c4a378f2a1e4c51f8a3d0e4228da51ccacf147217bc55b4c0d8e422ba25f0c5bd0b762f56297847e97a70ccc1a0827f18d2312c6398c4f13eb1da44fa4bd18256035253bc7970f2601345e085eb14ed02760958021001603ec04e80ce946b2b2c51a85eb15912f1e2dd8236977b002c0068af5870a000c42488c30f3d1cb6393872d07152bce00a809a94831e643cb8a4123362bcc2f58af4976f35646708d3104c612e45d7c7b102f92eb66ac917d19c12ea665b8089174b207466b47e38fc63142520c7990f2e292452585e914812e362ed85d1163d2e2e2ee85d1101d29ae5358ab48147028c0664a45960e29142f58b0897071c8c5854a6b9706190c5358ba10bde2d6252dca6b14da17a452d4a878f2e1e4c4dd8a86970b027406643bb8f2e1e4c1dd4ab58f321e5c5608abf0bd22ad25c1c7970f2626ec5d34aab972e190c5c843bb87762e0c36686cb15552e0e3c98797077611243678acc97030084095808696fb0d04199827f011211225bdc5e914e92de61318cd296e72edc3918bb8968b16f42dd8b4496ab16f42dd84af097211fc6884b45846a0084095800b015203ea599c4af07092cc65e78a810bde2dca58fc5af0b560ef2582ccb91a8a098c66c4aef8f2a1124575872115dd2b96397872907152b76095810295af2ab45cf872317392b4e2de85b500320dd2556c7950f262cb45998721166124be320892f00ce278a54fc5af0b3a17742f1842e952b30f41f18d3e8c8b) (ReplayFast.packedGroup 6 0x297c2898cb119fe343464d89bb176a06743658a7a94bf2cdc5398d3c817f0d141a081ad014602fc2898cb119fe343464d8bb514bd144e2898a9f897234c205fcb3716ae34342048d24814316ac2ce84d90146018c3cc87970b5e16941a28341037a07048e782c50a72028412e8229017e174421b91d515722a7c1cf9248957316742d78063086e35446828d1b06ce10245c74a9f8b3a169429c85af0146018c21b91d50b761e542da87970d7e2a7c6588cfb1a0e077c2058aa4953f16742d285390b561364051840f229e45f40ef8b3a86cf341425c8d2a817f028c031859d0b4a14e42de87990f2616bc1a2833b0bca199421883d924120d9c05f4a738f2e29cc8c38b7a817f16f400580bf01612a2e5098ab900ca250a050c59d0b4a473c0e082c50a7216ac26c80a30776028431c81df196245f466140a18b3a16948e781c1058a14e40de80a300c616bc05085d1086e354468291d5242e29f62048d1a814316ac2ce84d90776028c03185a50a7216f43cc87930b5e0d1419d85e50cca100c21883d901420d9e02981d6814316f42ce85a50a720f641b3833b2412028c0318a57068a0d040d68a7d01422904531ccff1a7a32245e68d26814321543cb8793017626ec0508a6294fb0d1419d87c703ad0d9e2d785ab076a0d7c53e40bb8d9a1b445b240a38b761e543c980a30bba0d9c39e80bb18d22a2c296861f18b52a2e1b387930b761e5439f82c70176313c16580a30bc231cc2f18c57068e48c439e8501054e16ac2ce84d918be12e48d0825d14cb009c06a40bb8f2616ec3ca83670e7a028c2f185dd0b7a0d1c2d7834503da008c0de800b017614b454f92230106074404d40bb8b7a028c011800b00362d741a080a306ce1e4c2dd87950e7e0b1c0f680230b7a002c2d58a8b01760b2c2da8797068e169419d8a65003a005412d84ad023a02d2244cd4d1a0a336c2448d2a96bb028c2de8023001607b40de85d716ab0d141a08a83031d29f62da834506762ec40eb436786ce0cec19980a314fa07b40e082cd0b7a2d16011800b02562a2e545807e9507056c0da4a7d814617842ee85d714f90d9e05185e10bba175c1b38a7d98ee31a46318c730ed22f4c0264a3f94e62d942f58a5c8fc707040c5823686cf028c0f6802304e628fa051c5bb0f2a1e4c05185db06ce1cfc165836d80f21f8a1b3c0a30bbe176c2de85bb0b4a16741a0833306da09fc5888025001629f4266847b08fe0d9c1cb841f23ce14ea1b3c38906ce0e7253ec5bd004a002c2d2859d14fa107c1ed853902562a0a53ec5bd004a002c2ea880f0bbe0ccc1a0827f14fa479c095839115072a2c0404a798ed232ec66d8d2b1a36098c53c4a7d8b4a167429a85df0baa1e5c19d8333059a29f46ac8d3919be324c5da88ab055e2d042f58a5294fb0cec19982cd0b4a167429a85df068209fc2ea8a7d198634f464a8d311a4a33842878263148d29f62ef8333068209fc2ea8bb5150602245ae8a7c86db028c2ea85bd0b7616bc2d585a50b3a2db45b78b450a762f145aa836d18ed2f165b685a50b3a028c5a2853b16de177c2ea85bd0b7616bc2d58c7306db009420f800b07ae133423d839706da0efa5aacb5516da16942ce80a3168a14ec5b785d50ed201345e28c2b98c62f4e3358c66978b16f42dd8025083e2f140054b458bb60d141998b4496ab028c5b68b6f0bb616f42dd85a50b3a31a4012800b16aa14ec20f8bc587ae133423d836d07392dbe2ed85a50b3a0d141998539168b0b140e08b4503f12db605185bd0b76450c05185db0bbe2f142ea87970f262db48ea8389083e31dc6348c6318e6317c62487690a2201345e585e916dd2db65b68bd317d3187c6924bd38c3a2db25e2c34506662f0e16281c115ba07e25dacb9d24ca321a5cec5110a1a32125b6c0a30bb63544586c6211a35291e3cc8797161e2c342f58a4694fb1e5c3c9804d179617ac53e4b5d8f321e5c36886cd176a2f0c53d838d0bda2db2588cbd318ed2bbe5778ae515071e542248aef0e462c4253cc4490f2e1e542868b11161e1c8c36591a091571e643ca804d178a1c8c59f47dd992a34c42878d24814716ec3ca879301461cfc165807918961f742ec87e39976185c65c47dd8f2616ec3ca873f058e0b2c03c8c7919621cf428082a70b5616741a0833304fe32fc3f185d114de14b426c8cb5097211b443488ab004203543ee9227023e30ac01780f294df32ec51bc61f19651f8e65f8333068209fc65885bd0f321e4c2f28cb7101e2c7c0fa8665164a290420184250da232cc01080371779028e3f18be91506028c1628277178d0a1653785ed16b9028e3f18be901462a0c2678bb881472a0c2e985d90b4a167429c80a31a0a343467f8cfd190214444078b1f14f219ac68140a38b3a169429c8a830ba61e5c3c9880f146e330c64a80a3095e0a12051c5d91aa2174c69e8b1f0b7a16ec5ce86eb04660084005800d242634948ea83d908062bd40178c4500a6028c0de4b9d93761e5c3c986f114e6097456cc6430c822eca51bc5d3163e16f440785d90b762ee425786eb178e08cc010800b001a28dc0db80a3173a2b644dd8c37080e19046888c850a2229e261bcd2b191e451c68d846d006e21aa051c5bd0042002c8ea807d01452e762d7859d085e18745404a998cd62e62540c7990f2a451c69f8b9d1732)) (q (ReplayFast.packedGroup 6 0xa3c5168d208c8716f4013800b0bae1e643cb81bd150206144dd8a310c8a190c515920714712a5e1b38d4c9503009c5aa4a618fc60cec19982cd0b56167405085e109b216bc05180630bba10dc2de8a61031606340db8a7b051e0f6c07c80d494fb16bc2d58363076929ee3cb8793172e2e4c57d8a850d9a3512530c7e306760ccc16682a70b56167405085e109b216bc05180630bba10dc2de81bd14b60a3c1eb83db14ae03e4496891d80d201ac48e4a5b8f2e1e543c98b9717262e545558d4d19b634ac6a886cd23551f8e05085bb0fc610fc2d5859d0142178426c85af0146018c2ee84370bae1e642d282c50a7247541478a5b14f606dc5408a6114d2291c4128bb5153129865308a851a9129ee2d5859d09b21e543c9876d158a2b0c55e8721148d296e2ce85a50a7216ac26c87990f2e1e4c0ec876d148e2ed45cd8b99173e1b2c3218d4c8edb2aac5308d5082eb1bc412e881c81431e4c3cb876d02ea12bc378825d0146018c19983450bb207e40e082a70142174c58f880f14b628c45d28cb694b71db42e9880f163e028c2ec8a5b03be30520bac0a300c60ccc1a2876d0bb207e40e080a10b761e543c981750e7a0b2c280924f196232d44ef8ae882eb028c0318333068a1db42ec81f9038216742d784370142174c3ca879306760b3458f880f02ea28c467f8d351a7a349c2078ac5181a2b0a518c797146105d6051806306660d142ec81f9038206f42e98a5b03be05d469a86eb147d296e0318333068a07e42ce85af086e1e643cb8cbb196e277c51589bb147228f6321920682eb16742d780a300c6176421b85d30b7a077c69a8a4102ea28e4147806900d60f5c1ed8a5701f2244251cc7990f2e296a3b6c0a300c60ccc1a28a3903f216742d7843701420d0413f85ab09b21e5c3ca879303820a9c51e8d3714be470c51d8a47081e077c1dd8ac515822b0c66f8d2f0e421db251ec0a300c60ccc1a28a3903f2070405082cb147a493c4ef4a5f80c60ccc1a281f90b3a16bc21b85ab09b234dc8e1840f155529163cc879714892946299873c949f1e5c5798a4e850b2a1c3cb8795050a1c8c52885eb165d291e6868a9f1ab128ee52f8cbe9473174451c8a6901420ccc1a0827f163e203c5238b24947316ac2ce84d901420ccc1a0827f14fa29ec32d85d11476490c3ca8b1f101e2c9451f8a391a7a02245c14a7397fa338251dc5ab0b3a136405085bb0f2a1e4c1a2834114761cf41658501249e32c465b8cb508da219c461884907060e7c0d98a72950b1e643ca8b91172a18cc54b4a7b8ba21e643c983bb0cca342465f8d39080629ea53ec5d101420ccc1a0827f0f321e4c0ec86650382100c51e8a3b163e203c5928a4714d333fc69c84b91a4d291e52086d1183928f605085bb0f2a1e4c39e82cb0a02493c65887dd197d28ee15380a1163e203c51cc333068209fc2d5859d09b21e545928a3f1a7a022459887211615277e658840f197524b603183470b5e0d1455d89df00ce026449640a18146018c1998345014217640fc859d0b5e10dc2e985a5087e0704162853923aa0a3c51e86eb101e28e451d4a3d97720282147c28f14fa341251dc59d0b4a14e43cc8797157e2b0455e8a33176a17ac69e4a398b3a169429c85af00c610dc3cc8793147232c465d8cb51986103c5ce9144947316742d78063086e077c6828d35228e346c523840902ea29a2518ca39147a28ec2f48a3094f71e643cb8ac915960e142f591ae8143028460e4a6d858a08da530c7950f2616942ce8b97172a2e3c3918539058a2caa52fccb1097232d251fc79714e628fa3eed17f196902fe2f58d32814316ac2ce84d90146018c2da85af0b4a0d1419980a122b610fc05f843703f20704162853923aa2ae41478aab104a028c2d5859d09b2169429c85af00c610dc8ea8ab9229e30643b485138e920e2a147c40b081e33ea05fc0a10b76174414780bf23be16d41a28341036e08a40d9816a887f16ec3ca879322950a3e2e880a10146018c2de85b50f321e4c2d785a50b3a0d141a081bd0382473c33281d1058a10c429c83d90802007c147822915410a3e05080bf8b76474a054c7491a0d02862d5859d09b2028c03185bb0b6a1e5c3ca85a5068a0d0419980a103b207e42e8865b035a02a40df82c7058a14e48ea828f04ba08a45c686bf017e144c6588cff1a1a326c6838bb5033a1bec53d40bf814610fc5398cff196e02fc68a443f8b3a169429c8b3d0fba2d82147c3470146018c918859d0b4a14e41a283410ba206b42d584d90b7a16ec2da80d101aa2e341198005014e0ddc42a80bb0a26209430d8cfa81771e5c3c98af101762da205fc409176502a61a283410146018c19980a103f217440d6865b0c7207642d5859d09b216f42dd87970f2a16940db9243178e09745c682350152140429a83d714ae02fc147843f196233fc6868c9b137606743658a4f0e462a1221fc345068206b43cb837d097234c46938cb5193a2a1c0ce85e914d90a3e1a28341035a29cc65b8baf1a4d02fe1a28341035a1e5c05f843f097232c467f828f193510fe1a28341035a1e5c6938cb5193a0a3e4dd819d14c102fe3cc87970f2a1e4c5ab8b6916c62d9c5b28a5d1642250421f85eb051e081c17d82d50286472a054c5bd23aa02fc0808103018a02a400540bf868a0d040d68797017e) (q (ReplayFast.packedGroup 6 0x28c031891106660d140fc81c1058a48c40de843f0b3a16bc21b80890b7a1e5c3c985a50676257c29d83d714ae482449682291292252c3658a990c85252e50f80651295252650e80651291257e48880a300c60ccc1a281f9037a02240c585bd0b760d0423f892d0196251e005815b035524b6051806312220ccc1a281f9037a062c2dd8341246a08ca488cb8b031506363cb8793031a4574224418d8d961b4457f40a18b3a16bc0518063086e1e5c5608789150229ec050818d157608a40618aa50fa6257a0c6c7950f262b145618ab101421c8c6618bb31a19062e04480a300c616f42d7859d15e2175c2ee85e3086e244467f892d128e062c0c68a17153e250c69a4a178b7a002c00680a300c60d1c9188c8900662bd44b3c4af01a9251e57885d70bc616742d780a300c6177421b89471222178469c892d15f634d43c981c11456285c1658d3d0ed201344b38a70942f175c2ee8d3506760ccc1668a3d1287187c68a491195e2178c2ce85af0146018c2ee84370bc224446848d4d081e2bec51c491195e224440c6818b128e178c2ce85af0146018c2ee8437011216f43cb834706760ccc50b89bb1472290414786cd07ae28f454f82cd246206fc0058a57169a250c5188d050ed23432518c40f2279285e57d8af092232bc457d8910928f10fc57885dd0bae285c4a38d34942f2bc40448afb0bc616742d780a300c6177421b85bd0b760d1c51c828f153e48c4488818b031a08cc50b80cc92230d1c05180630b7a022457885e30b3a16bc2ee843714720a3c54f923107ae1e640de8a3114ae01a40358921123617b44884afb8bc6175c58f4af195e22fd2579cb27175129ae5358bb295e3022491e8aca959b1bec36b4acb982218646104a139a4a186468c49439426019c4a14a398f3228e456585ef0bd62d62565c7990f2e2e842f68b5a871b0e3451f4ac98c762a8255ec4af04ba1bc2554c5d3154218746ac4aa18ba2458254fc52f07b52a66061846f01692a065548a7b8f2e1e4c56286cd158129de30e8cc2946f0cec19982cd147a28da535c6cb15fd29862d785a5148b07442004a3d811216ec51ac7950f2628ce296873c94330e1436b884d115b2244456491d9986186465c439d8c3234ca1c7c00b014a033a1c6c6d114810e263cc879714662b042f58abe81431e5c3c98ac50d962b02044c0a10bc60d142ea8341036602841c6838f0712022425785bd001600741ce43898146018c05085e306660d142ed81f9037a17542de834107120e4c1c681ad02b6002a1c6c0a300c602842f18333068a176c0fc8089095e177c2ea8341071a24740ef8a311a720eec13f843f128f187469e491d86820ccc65b8cbf13761b443b48a411986473c13f438d8146018c05085e306660d142ed81f9038202242ef85d50f2e0d046a68d2b1a6a26ec36586d1148209fc21f82c514323544647851122a50a162998078811302842f183450baa0d040d982850806028c03180a10bc60ccc1a285db03f2070415385df0baa16f448e838d128e19142058a311a2a349c1ed85011432335c04491a0943302842f1843f16dd251e050838d0bbe178c2ea85db06820ccc6a68cbb1a6a251c13f8cdb04c629024a3c0a10bb6178c2ce80a300c60ccc1a281f90382169421f82c51aa214e48ea8b0c923b0a1405180630142178c19983450bb607e43cc8793123a191456486411599247614280a300c602842f18333068a176c0fc85df0baa0d046a68cbb1a6a28d4035891d04fe336c1318a44923b02842ed8d2b0146018c2f18333068a07e40e083470b4a167421f82c51aa214e49188c8f0a22288a142c0a10bc60d142ea83410366028c03180a10bc60ccc1a285db03f207042ef85d50f260a1448e838d1432251c65b8d3903be2b143b48b191a79251e51587990f2e251c4dd4a198bb6305248ec7990f2e299c5c88b93155617ac69a42858146018c2f18333068a176c0fc85df0baa1e4c1a08389072228fc65b8d351a72077c1dd8acd04fe1da421f8d3c814316ac2ce80a10bc2136405180630b761e543c98347050a1cfc1659231004e24740c580d4923b02842ee85e10b56167426c87930b761e54142873f0596169439e8537068e028c0319231123a2a5c2de85af086e0f5c3cc81bd14ae2864322892f126a019c4f44a198b3a028c03180a10bba1e4c2dd8795050a1cfc16585a50e7a14dc2f085ab09b20d1c918891d004e2a5c2eb8a691432061406a4a198b3a16bc05180630bba10dc2eb87990f2e2c7c5354947947228f455a491d8b7a16742d780a300c6177421b83d70bc2175c2da85ab123a062c0c181b714f624b451f8a4514ee0ed453e83f302da251c2078641185e34224a3c7971a9a34fc61e8ca10d9a071c54d492d99fe103c69a491d8146018c0de892d14ae2474321ca1900ca251a142c59d0b5e028c03180a10bba10dc2f085d70c8607040c18a6114d2291c54b8b1f150e26ec320828494c3028432181c10306062c2d5859d0bc213642d780a300c6177421b85d7145a2c7c51f8c27081e33fa516c7990f2e1e543c98b2b17222e5c5c98b9514ce17ac3918d3c8fc730ec5cb46438fc616ac2ce80a10bc213642d780a300c6177421b85d70b7a169419d8333059a29845348027163e002c54b86430316060c0db80d5148226ec07c80150da220948ea83fd1882) (ReplayFast.packedGroup 6 0x1a0c3ee84af0de209740be8b3b10061ffc43a88c310da1fd44218d3d19ae325c6444843873e493c0df81c3069e16742d280790a720f641d0884314c232646628cf119ce215611f815090870d3c5a68377090230245f68c21107b144423547dd8f2602243cc865f0806190c8c783851092230c433807918122fb407c8c208eb702243cb87930dde1bb412e84af1765190e0af85af0f2602243cc865f0b3a19840fa8431080644fc3cb87950b560d04199827f0c8632c465f8cb70eb61f74348868509b232d451d8cbd22fe1bec2808bbb16122efc3a081b7153618cc58247dd98f232a43cb87950f260cec19982cd19860abc5e68cb50d0e32f437d8b4b15da2d243688721167211d45a0475b99621e543c9891d0e7a140429687dc8c87057c04487930f3219840ec80790c861aee6848d0d199633946404643983a190c044913f0f261e6433081d902be01e433885af0cbe16740fa8431249e06fc199834104fe0d1c91885ab0b4a0d1419d8613095e20f408e81d10eb606b435d483da49e01e43cb87950f8a11243658aed13e62c6c4cf872301ca32523e2d24f0f2e1e4c13186d10d9e31ec4e88b4b01ca28ba3adc5b7069e16942ce83f317620f6423985388c87022489f87930f3219840ec815f00f2190c6ac8d2d0bfb022489f85fc8c8702242d787930f32197c2ce866103ea10c41a785c1227e07640af80790ce2493c0df8333068209fc2d58613095e190c2e6815d0d75190e2d785ab068a0d040d686430d770ed41c646719a7a2bcc66b4643869e16942ce83450676075c1f983d9236e14e2309c0890f261e6433081d90cbe100c89f8bb304c633842fec61916090d8641687c482bf057c34a85af0f2602243cc865f0b3a19840fa8431069e17041b085c5227e171c273c0890f321e5c2d785ab068a0d040d5843f876e184a202c345068206ac19343618112062c89f836112390d96543872d149d0d862d7879301121e6432f859d0cc207d4218834f02be1a542e0836106ca101435d82490b9d10160c5836b01121e4c3cc866103b2057c34a823304ba05f44018875109e197c1b2840310aa0e021b2c15f093a0d8604487930f3219840fa85af0cbe1674218834f227e07640af86950b820d8423d84af06ca1014124824d0b9d101604487930f32198432f818b03b2100c119825d17660dae68686191a050d9600e85af0b560ef41b943618d2a16bc2ce8431069e100c1ee89cf08fe11f4257848106d60d846588cb7195a0e141d0884722aa0d5a1b0c481095e0d84119825d019605f45d9800b1006338c006887510860d721b0c4810472092442a836106fe33fc64d8ce3033a004c4a24361908e213c4608875107a200c1ab8ce702f105861a2834102c206b2115c5af0b560d941da415f81121e5c3c9815f030f1a3c13b86ee82bf16bc3c980890f32197c2ce866103ea10c41a785a5031614e41ec8347246244fc3cb85ab068a0d0419d84d902be061c19381ab0b8e182c2e083b7244a08ac1f9811d23110c9e04487990f2e16bc2d586130c1a17141db418781121e643cb83470b5e16ac2d2834506820cec06a8327076e48941b083f30c1a047454481aa82bf022489f87930f32197c201866103ea062c2d7859d08620d3c2d2853907b230742d5859d09b210140af81871961057e12e859d0b4a14e40ec8089068a0d040be8a63100621d4427886d02be291c27385c1036610fa273c22d14a910fe3cb8795014626ec38f872b0d962f22202c5af0b560d141a081b3077a298c1c6c38d1375062e3ca879322d9061e5738cc282bf0e1467e8d0d190203e6288846c814716bc2d583610769022604483410bc6062c1a28404811302240c58183030e175c2de8345068206f4050ca830015022605080890146018c2de85af0b3a0d14199815f086e07e40e080f9051e277c54f924e81f3028c0318333068a057c0fc81c1037a16742d784370142062c04485bd0b760d0432185d3087e0b2c69b8aa909ce03e423f80c7128d139e051833301420d042e9827f00c60d140fc818b03321e643cb8793068e16bc540818d070a213c43a88030132252c4a486cd15fa05ec65d443f866602840518063068a057c0fc81c1249e28dc65d415f8ba2190a050c18b0b7a16ec1a283410142175c0c38185001608cc0af81b48143062c1a28341014210162ea81b2814324442ce85af0146018c21b8333068a07e42de8347067610fc0de81c1058a48c420280a1051e0f5c52b920909ce190c2e98aa1081e3422273c0a300c60ccc1a281f903161e643ca87930d9217942f385fd09ce019c49a8933125e1c7c6a844e78f2e1d6c3cc87950f261e2448989e913c6279c4ee8971089a08242b7892f09ce2314338889b10f91d6e4f280671261028620280a300c62444199834503f216742d784370f321e4c5628abf01422b24321c3450eb6062a050c405087e028c031891106660d140fc86c90142179c2f24405868e028c031891106660d140fc81c1058a48c40de859d0b5e10dc0c585bd0b6a1e643cb87950f260d0419d8643051e277c034806b0c8a0f5c0ee81db17b6341452b9209080a24944848921124e248c16f8917154206b48ad81591a961a7448a49178d921b342f289170bce08a48e5828b1229190e0518911068a062c1a08643125a174c0d9492d997e077c6a64643868e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc2d5859d09b202243cc85af23ce483a1ddc1730b56167426c8d3723860ccc1a0827f0b5e10bc1dd8ce11ab2098c5f043bb8b4a167429a817323860ccc1a0827f16e629e41dd84490c8a119452d43638112170405d87970f2616942ce818b058a1a2429c83630bfb34146848cff1a1a320467e8d070ed21bec2888bca86c716742d2818b058a14e404485c1045a16ac26c80bb0b5e0d8c2fe83db037a10dc03d807d01a917f60c582c50176480c54a4363858a02242e0822d036e16742d2818b0a7216ac26c80bb02e6203c1b18d511a7a291c58f8b7686c702ec0b983630c3a2a5a1b1c80f0b56167426c80bb0b5e0ef45638c268177022489f80bb17e9057e1b183b681771e4c04487990cbe198420181d901760e740af8831180117b61a78912873b02248c7415f82be022489f8bf482eb452440d415f82be30020b5c2c50d1e09dc11b415f8b5e1e4c04487990cbe167433081f50862057c1bb8c210f2602243cc865f080619840ec80bb0bda230c433881b0eb61a3c0b585fd017602243c987970c321cb452a85011a52089c236825d095e1bd20b5c08901761e4c3cc865f080619840ec875b0d1e17b4461881b0b6e1e5c15381b70bfa0e740b58179100621d44278385095e05d20b5c199033a2fc40b58239044917f630c8cd88bdb1e5c3c988490ffe0e1455e817c86cb0b2c3a040bb811244fc05d8bf482c332fc65887950f2616ac2ce84d9196a28ec1c288491186206c433846d08d214040b08225054e2b943a08cc282c312043cb879504721b0465e86fb0d422efa05dc15f0b5e1e4c04487990cbe167433081f508620764201913f01760ddc0b083650a27022427391b082c316bc3c980890f32197c2ce866103ea10c40af8377017607640b083659a123434665826302fa1ffc461881b0e5a45ca0b0c5af0f2602243cc865f0b3a19840fa843102be0ddc05d834f02c216dc28984af17aa0d92289c0890f261e6433081d90cbe100c5d985fd14e50d9660e81610b5e1e4c04487990cbe167433081f50862057c1bb913f06660d0405d827f03b2100c1a2861314d2119459d839f15f229042e681ac82c316bc3c980890f32197c2ce866103ea10c41a7815f06ee0d9429785c10d0e44fc1998341017609fc0ec840302c233846ac8d3d1aaa098c37d8b3b233617b20b0c089227e058460e8333068209fc3cb87950a2611243658b0f0e422c6a2f6c797068a0d040d98a4a8a272c1413186d10a2633721bbc7950f260b2c142874086cb0d941bb446589722de21bbc0bb1ab2291c309436581760d940b0c0890f261e6433081d90cbe100c2fe8bb2817702243c987990cc207d40af85af0cbe1674218834f03b2100c89f87970b56062c16281bf0176139c30685c12362066434486951a1234346838cfd09b205e440188050ffe21d441688c310da22c43fa8161045e09741b28795166e1b5c28084650d3e1a6c56f41618332070c11c815902a2326a05dc5af0f2602243cc865f0b3a19840fa843102be0b140df818b03b2100c89f87970f2a058434486950176342467f8d0d1a0e1bec1bb825d02fa201441688b10daa1cb438f8b4886ef33fc68485ab0b3a13641a28341045e2c7c92a838c8177022489f87930f32197c201866103b216bc2ce81f50862057c0c582c5037e058434a80bb04ba2ecc52383658c32209205dc5ab0b3a022489f87930f32197c201866103b216bc0fa843102be062c16281bf02c21a5426c85b7045e2c7c1bb836519f2356469e8a47074202ea1b2c79301121e6432f866103ea16bc2ce843102be0b140df913f080607640c581610b6e1a541178b1f06ee17b45348af90702213c43a880302f206641b243778b5e1674218834f169a0ddc1ba89cf015a04022f6c5ab0b3a022489f87930f32197c201866103b216bc0fa843102be062c16281bf02c21a5426c8385109e21d440185ed033205e22f6c5af0b560e741de8a3e82c3070c1a780890b8208dc11a825d047205840b385ed19fe326c0ce817d237205422f6c23502ce08e411b825d069e2ecc0be8b3b095e1ffc46187f517aa0e7c0e18a69148e2a1c2f6815117e1057e2d7879301121e6432f859d0cc207d4218834f03b2100c89f87970f2a169419d833302be190c35d918f063e24446548c79196a32f4489868b059a330c29c88c4922702243ee49118f2e1e542d2859d00f2493c29c88311a1a332c6408d0719fa2316157851110872d045708b42906302248d885b70eb51aee32180890f261e6433081f50b5e197c2ce8431069e100c89f87970d76312c6588c790066139c305839f07022124461879f00060034005808910611aee321815f01121e4c3cc866103b2197c20186bb236216dc42146bb80f21aea421c089227e190c2d787930f32197c2ce866103ea10c41a787dd8b82139e2e385c509cd190e0af85af0f2602243cc865f0b3a19840fa8431227e1e5c3ca8643231e1f746548cb510861a2c37786ed0e7a1cfc12e84af0a020a9c8d048438112463c6548cb518f232dc1a787970f2a16bc2d585a50b3a0cec19982cd198614e4157851107b222ac5a08b430bd22b845918cbd076a028c1af86830d791f760af80890c86463c2d2859d00f2493c29c87dd14aa34323eec07901121e4c3cc866103ea057c321918f0b5e197c2ce843103b2100c3cb875b0b6e) (ReplayFast.packedGroup 6 0xcec19988f1059905861b3822b196e05846544367817e0d3c338822b0112062c6618925045619c40c58cc3017635442d7859d122210dc1b2cc77081e16fa05fc671045602ec04485af0b3a10bc3f1836506ce02fc1a8875b122e2fa434885c1123a250c01380890b8216bc2d5800b124205fc51c8369076924860138089032602242e0834506822484005491d804e02241a2834112451db60c687990f2e28e448e817f15562ad43658c9088ff0d4423f475b86a2022419d83331156240c166869102ba170205fc365045619c43f185af0176167421787950f2616ac26c804b122e16fc05f82cb0e820704280876d031a1d6a3b6c5ab0b3a13642d7817f0eda29a41de8a388edb1e643cb8b931722299c2f58ae91a4d02fe1b280bf0eb7187c69040bf8ce216bc05d859d085e08ac3f183650096245c2df87930f2a169429b87410b5613640c680bf0972187c68840bf8f321e5c5c98aab172205fc0db8a67150a02fa2dfc5ab0b3a13643cc87971ab234f4523818d17262aac5c885eb02fe299a025c5af0176167421787950f260d1c2d2834503da008c04188ab0a6e122439e81bd0b7e012a244c5af0b3a10bc692924b09110d9e11587e303161d6c338818b1ab20d9411587e30b5e02ec2ce842f0b5613641b38917148e1db4244818d02fe0b1451644898b3a169429b85ab09b234946988a4722ca32521b3c5ab0b3a13642d780bb085e07b48e78d25148e492c3b643658176459a0aec089068a0d040f68023037a064c0ae81b4851f02ec6a6818b0f2a1e4c1b38d2b091231a41478ae90a020d948a344898b5e02ec2ce842f011207b41c688ab038209748a382a709111f8e05d8a6e831b06343cb87930fc511ce1a880890b5e16ac1a2833b07e62d340eb85cd0b820ef42398446924b0d141a086950b82009c139892380160654490c163036924763cb8793009a2e9c2f48b5e8eb71a543ad4917851e101c62d491586a202ec2d7859d153e23c421b4911811209cc1c6475b815e1d6a481c3470b5e0d140f68023010606e4025c00b0096026a057c69506a216942ce82c50a7611f401380ae91ff1e4c0268b97081e30aa478c1ed168922ae0f68b8090db16942ce871d0a6a16ac26c8a3b1966101c5c7475b84e608da38fc05300150e360f68023032d0e261a785c086c70b1429c422b8f2a1e4c1b185b70ce208ac58e8d0c845708ac338871f0eb508ae33883630b6e05cc05d8341066621b413f8389247a35646a88a7308920eec11584af0c8e19245d9422b8ce20d8c91e8d3d0b7216dc0b98345068211fc23d852f0456493c1c681bf02ba06b21ddc4491aa21e643cb85af0b3a10bc6928afd249629aa1c4c3bb071217f61bb8078871302ec43685ab0b3a13640b98333068209fc33883630b7222ac8f383890bf90eee2d5859d09b205cc199834110da09fc33880bb10e20eec8f388ab118b0b2c0e048ab948e297c588487180f22a52436c67103163082427c1f90379212605d880f8c3a2c321c4d24f01760eec1c4480581762a5c6348c370fff0084322c00d00150d8e1b18645069e19c404485c10d161d6e05d914e8e5b02ec60a471f80f21aee16586f48c8b19c405d83630c8a1aec37ac7950f26253a322c6710c8a02ec92782cb0d77349430f8d508ce318743384465955a2b942324671817647da322c363030f02243cb8793030d190e1a885c088cb1e543c98ad686c70d8c232835102e602ec04485af0b3a0d0419985c10d2a09fc3218a9f0a5e10dc010812b00162e1407e464382e60ccc1a0836301120d442e0869504fe1a1c91e80bb0f2e16bc2ce842f0c8634946708d591a7a355492582630df62bfa321c5af01761674217817306c648f404483510b821a5469b86870c8630740b98333068209fc3cb87930ed22df4224826319ba334437d88f08c8702ec586446588ca493c0b980bb00f20ccc1a0827f06c60d4404487990f2e170434381c103b219c467a861d19c235646aa82630df6112431d8b1488cb0d8c1a8808910e10d8e05d81730b5e16ac1b1834b076a190c23283bb0b5616bc1a583b502e6190c1c481c0877705cc199834104fe16ac2ce84d9068a0eea232c07908c9190e1a780bb0b4a16741a28333031614d45e184658b4a16741a785350f2611946828d091a1a1da45da890288cb16942ce834f0a6a16bc21785ab09b22a545da88f911fe0df448043638b56167426c80bb02e60d141a0833306c6119413f85fd0c270eec0e045fd82e60ccc1a0827f0b56167426c80bb0b4a0cec03c85391a6e07040ec81bf0bfa338454a8c951ab22eb45238bb707b2098c0749209133517f62ce85a500f2184a232c0890b8202ec3cb87930b4a16740c586890c8614e423285fc8c870d8c2d5859d09b205cc05d83450666070404e81f888cb05cc05d8333068a0d8c0c581c103f207642ce85a50a7216ac26c846507b6100c03d807d0c86291c8dd8bb28c870d8c0c5859d0b4a184e29c8a5488cb16742d285390b56136405d8a95176a2cdc4558a9714d219ac41243638b56167426c817301760d141a0833306c609fc92783890777479c0fc438982e602ec92782cb0b56167426c8d3723860ccc1a0827f054e0eec23291d50a022cc41c4840f23ce2c421c4c1731a6e16ac2ce84d9238611941a0834517022c440ef81b3071111960b983330682)) (q (ReplayFast.packedGroup 6 0x56c202418d86660d0404e827f02be012c1a880a101120d1419d818d0a5e0b340e081bf00f601f400580d5002a11d42e085c703ad06360af804b06a2028404487990f2e11920afc0bb013a203c199834104fe0eea05fc8d11029027602583510142022434a87dc8097028404487970f2a1e4c2d2859d013a012c34586f50e7a1bbc165853704fa17b2025c0bf0e5a08ac025809d069e16742d780bb031a10dc1ed85010142057c396818b0b56136414783470c2e34a4412825d01121e643cb87950f26468455582a702fe1cfc2db860c868f337c8bf8cd2851f06342ce8333068e012c04e834f0b5e02ec21b83db0a6604e40af85ab09b229920c6c72d009602740c580a102be02240f68023071a22d40c981bd04ba0a9c0c685012346467425c91a117f106361a78af70f2a1e4c1a2833b0e7a0f642db88fb030f0fcc0eb404b8142057c57b85ab0b3a136404e818b0e3a02ec04487990f2e1e543c985af0b4a10bc0258187122e0a3c29b82cb0e7e13740e081bf0b6e070c305860d073e06640bf818d19be354c651885507020d9e8a487f4851f02ec0af809d0e3a012c0c389170b5e167421780a10b56136404487990f2e1e543c9834706661d0439e82cb0b6e04e4306802701aa05fc555861f06cd061e0af828f0139057e2d5859d09b202740c580bb0b5e0d04199827f02be34146658d091962098c03c844906ee10bc0c691a50c821b2c617415f813a062c199834104fe16ac2ce84d9017616bc0af834f030e10dc1ed8285197632fc625840f0319061e04e818b06660d0413f85ab0b3a136405d91e706d9057e04e818b06660d0413f85ab0b3a136438e80bb068a1f8c43882cb0c25028e0448368813b0dac05080bb01121e643cb87930b5e167404e8187014610dc0c4834f07ae09f401386ef001616dc0af860a86cb075c0de418990923082051c0890145061e04e8187014206241a7831f017616bc2d2859d068a0d041998365086e07e41eb83db038206f429c80f7064e47ac050832701121e643cb85ab068a0d042f685b70c1606ac912918886cb06241a780a101121e643cb83450682008448985b722be18320c4c09d014202ec0c488491aa2330c63b891703be20c21b1c25d044d06262d780bb0b3a10bc04e818701420cec199884919863494925883103b207045c082cc813b02ec2d7859d013a10dc1b18189069e0f5c05080890f321e5c2d785a5004e002c0af860b0b8a005420041898b3a16bc05d84370b5613641b28917109235645238d2518ee063455588fd006a06245de43658b4a167429a85ab09b2353455c8c6886c7167405d809d0b561364050836323862c4452f840f1476077c2894363813a02ec199834503f216742d784370b4a0d941a783db06c607021b2c09d01760ccc1a281f90b3a16bc21b85ab09b20d946a88a47122e2aaa1b2c5a50b3a14d404e80bb06660d140fc85af086e16ac26c861d16e62ae41b2409d81120e741a7809d06d30e341398368813b16ac2ce84d901761e641a08333013a470c13f8473198633846ac8a4704c6112456c8b0688e70ccc1a0809d04fe16ac2ce84d9073a0d3c05085a5067600845e88539059a0f640e081bf166e482451d91d503b22bbc59b802117a202243cb8795080601f43e291b11a5e337c64985b70b86144415788430f7902761ce834f0b56167426c80a101121e643cb85a508e60d3c162809c88e714e4232c3d90042002c0af84e70c15057e2d785ab02bd0e7605d80890b5e167419d8333085e0e741c688b504e622ac166439d8b4a167429a85af017610bc2d584d906820ccc1ce91c304fe11941ddccc319c2356413183ba88cb0ccc1a0827f10da11942038d2113ea3342232c5ab0b3a136423291e7249d0e762d2859d0a6a02ec03183650c3a12241628adc86cf348425c8d1086cb16942ce85350b56136405d8d511a562a5c68d8b370a1a0b144808804848b0a9c0e181be8457191c31e804c8143028405fc0bb1a0a185c68140a1817e0e74050416183da008c043415d858a070205fc0a1045602243cb87950f26061c05f868b0dea1cf437786ed054e140412e84af04fa32a48d08cb4817f057412280bf095e16742d780bb086e18746988c77081e2ba4280861f23aa349205fc0bf02c20282122c0bb23ee35420b0c7970f2609120aec0a10112028c05fc22b017629dc65d40a384fa0e32050c7950f2602fc05080a30d2228ca051c0a106ce02fc1a78671045602ec2d785ab0b3a0d141a0833b066635646a88d3d1986245464a82cd038206fc0f6843718ee0f6c1eb840f006611cc1da8cf914c21db465284af00262bd2050c0bf069e02ec05083db0a02057460a80a31a72349c631840f22fd028e05d80bf069e02841eb815d0ce205841b28c150b56167426c80890f321e5c2df840f18be31cc25c88ff0c822eec44b80a323d916fe05d80bf0142058460a859d0b5613648d1834f07ae1db453e926e86cb0d946a841618ce208ac0b08cc282bb02fc1a780a107b60d9c338822b011216fc0b0890302ba1cec2e04161817e0d3c05083d70b56167426c822b017602243cc87970f2632ec65b8cbf1476058405185c10d0a32f437d8bbb0c762f02051c0a30c8e31422dfc3691985028605f834f0b3a16bc05d8437080605840f68089037a008c0c98345068202821b4c1ed0382) (q (ReplayFast.packedGroup 6 0x20440e44a898c72480a528c5b70f2a1e4c5284a878a5e0f62542c401022203f2519c0891466144c0254a8387e60f5a519ca33099a012a540c49f087128ce2dc85b708fe29f400583d30a5e10e42ce834506760e3c00d801514660d9253ec02900951d4e3a9815a94f700ac1cd4a798d22170253bc34d0b8129ce014839894e3004c1ae4a6f803a45423cec19d02f11aee025879d0b4a167429a86bb0a6d29ae2018bb294d3466444549438332250a533c8710709220e44191d494cb1bec3694a358d2228d2531c0890f321e4c20e865e94c30d141998025005607e252fc1df02f1296e01991b494af12b405a4a55a4c21c52527c01302a5292e8ba87f48f731ee41944a47802229061d08359147f49b41c04a3d8cba0dda51dc29906d928e608e82eb016d28de2a6853a94670f5c03e8a1e9463454409c4a2f8d26477a516c01f06e928ae1088448943f0c5c09c4a1d8d2214c41ed45f38df617ca50bc39f0c1d282600d816c93eb021c040820f01351b5e37c86d693e712e41c249e982ea088a4f3c75724c2486a4f2c25d0329278e30486c293bf098c0bd49dd890210e24e8c5d10b81101625784810809273e29888c6937709740be499f88a648824cdc351001525ae174820b0691257e2ed839892271d1439f85511225253e37d85f69297122c353494984c6088a4a3c4592441251610b8448928708e40b748b784c605ec0cc88b702dd24c62eb8930926b12e41c1493388a60e62498c1a3032524be900876e925b1204280846a924f11a41cf84af0735249613f80cc924717541cc49218a02231a47dc4cd0a260e6c22888fa923b0f7c1ae48fb8736231c1d788fa922f45340a946478e861cfc18a8646922b1d1439e82e70775244e17683ba92230a641b54903895e0e0a480c49907b523fe151836a91fb0e94363871891f7146429285b291e31d0c1dd832b06ed234624d8438918f1a4423f48c390de209a049c09300ad22e62eb88b891832c041ac48b9834a09ac0ca48b78472088a455c6850b861702452c48108d5228e1d38398913b17541d58398912f113c1ba48878baa221a3e2c7c50651224645687e0911f098c0be488d803a0dd2443c3ab07352216278836a910714042364881869617142e0487d8026371243dc23f044521e61cf8481242917be36b85ef02f521de1d0838290eb1bec3524873870621c63d484688587208411142bb85760b0a436c25103422682409c5cd1025217e22d809885870b0c1a4485d89fe02da42bc25502e1214e11c86c29093114c10d9220908707dc0c9483b85e20eea41cc469233e088a41bc23f106b088c418d16f02ad20be0078152905b0d2c2a2c6850a89209e2458468904b21fc46c48238b9a0de240bc11100bd20562e6801f06f1204e00f8170901f11a45d1835c90131a148e24805869a49da3f8c50f08d91f8e20483848fc31b6423687670a021d12046c4410119036e27280da8fbf30bc02647d38f1e1f4a3acc78d0eb11f7609f88268f9b0a6c8f447738f2e47ca382c78f0e091c0e3c78702821704fc08547718f161dc23b7c78b0ee51c063c5876e8ce71e3c3804091828602420a0c7910ce503660a080d88eaf1e343ab47558f1a1d52337c7910cdd1f1e41d88128f8b22043f84003905a000a3dec82d10451ebe43a87e08e37227438d479f913a217a3c3c89d102d1e1645c88528f07231c439476d918e21723b2c89111491d8e44887de8ec3230c443475b9182228a396c8c11109188e44786228e37223431145959106165238cc87d0b291c5e43d85948e2b21e42ca46f590ee1652194c837065119fe41a832880071ebc001467d8f3e000a33dc34b2321049609e8124811f050c0474129827a04a2338c577139d191e3c98a088c2700643e345ed86a225aa223c01f088d16fe1a5927a8a2700a491d450d8696215a273c34b243d137627a922489130a6c91a447d802e471a23dc34b23f511e63ca91e488ef0a6c8f544738036478a04dc14b013502560a580948133052c04c437586960dd208ec14702390f5e1a783d688cb1e6433f44498f3219f221fc7990cf50dce1a5837286f30d2c1bc443986a211ea219c35108f110161a8847686e30d2c1b8439b869a0e6a1cbc34d072d0e661a6839887b70d4423e43d5869e0f521ecc34f07b10eee3ca8764873b1e5c38d43778f261e1a1b6c7970e310dae3cb871686d31e5c38a4139828a04e21a3c7930f090c9e3c9878285df1e543b1428f8f2a1d820c6c2ef241106262ee913e82bf22e4404415b8652165490688388177044408040a9905e0ca2051c329107620e2050c5db085602760129232809f10e42cd843280970284025804f099e1f32027c04f00961a443c987950e7a14b405d9184809f028404e818900960d442ce85af0176028c21b83d7068a2bdc19d80a906662a7c16681bf03ae0fcc02981c10112056c027800a82b7028404487990f2e16bc2d5843e81530284044804b0d2a0d442e085c50b4a16bc054859d0176028c21b83d708020274057c01524dd02a6025809d015e09cc92640a3813a012c1a880a2813b012c1a880a10176022404e8d051a1a342469b87690d2a0e2c2e085c30152340a04ec04b06a202ec2d7859d068a0cec199815f013a056c21b81f9153e22da0adc09d02be012c1a880a106760ccc0c68a9f059a06fc01083270016) (ReplayFast.packedGroup 6 0x2be457e817094ab29543ab4b09800a2bfe0df81bd02da05c457d82e115fd2bf61708afc960f0b2c0804b05837e06f457fc30b15fb08340304afb82e20a6c0b64af983a2005c5bf829b02e12636015898c95ef13ec1ce4af3804617740fb819695e3155403c4aef89ae034a42fc02b2465017e02b885f00bd0ffe17381be87f70ffc2d183fa95db1bbc37b84f107392b9e2c1834695cb160c51e4ae18542033256fc6fb139b27342fb4ad987420d6a55ec1ed0046177455e88b495af175c4554acf8a5a231a565c1c105c606f2564c1ef03792b1e15b811301f52b1627785ae958707bc4624ac1857206fa55fc3f1075201e255ac5e300562ad255ec193157706f41848ab9852a2aaa55ac193052a07041848aad955a0702558c04f0056161402784350bc61144064839a92df07bc2ee896f061a06f40138197032609ac5554aad837a2aae10982e300c12aa614a8060954b329c0c74aa1839606f254ac02315291e7e0a281490f3d2a760a28147058a03ea54dc14b028a2a5254cc01b028e05248ee4a9794fe0d7254ac1ed00fd1f362ef87cc95271204544c015016529fe5d1846a94fb00740594a61828e05240594a358d2a10e2232c4530caa084423249e7874217d41c089cda37a22224c6c5e3073125be0f781c092d713b44b0c57d00f125462ec87750dd9212633086671092064a494c6930469243610a91be8d9f45048a483830d9e05ea1c5c013071523ee349823290eb026c10781bc90d313c41b648558ba222aa2c9c58d0b22164c39182fb13cd1dce267868d08711a76151877285170a2c34e8672903f15fc18a86e9064d010e17882ee8083010c02080451251010e4c680431219180627784fd01a5042630081088bf3488417785f9102322ac1dd47e9802a02c23e6c02909ae48ca3cac4ff07391aae35585c08f2714b41ec473b8d164762366c1bd061606fa352c54f0aaa0f6a2fec05f00b2085404c404b809625aa2d9c04b11f50aee02582ba8b5f012c4e645a5809625821a4c04b2421022602587cc80f3012c2d9406180960d22026c4b906fd012e03c8acb146a3024565808900c201e41a785c10d163074565808900c201e41a785c10d0a012c3f4881f009a29f45fc404d80961fa460a85af054e0134240848b0c2e012c3f481c114c2018467685a50b7d01363ca8acb0f2616bc15387410a02012c3f48079038229840df81c3011217f4235886510de1fcc3ad87bd009a185c65c896f044621d412e8d33032a2bdc0cc8855193d01363ca8acb0f2616bc15387410a02012c3f481c114c234fc544846b10de1ef4432875b0446204435286250d9a01322d7cacb0112018403c834f0b82012c434873b07b200a42d2c079069e16bc2d2800b002a2a4a434cacb00f2012c3f487950f2607043a08a610a0229fc4a883d3151221a456a4a8980961fa403c834f047e4604650495180961fa403c834f038229840df83d712a2002a53fc79515961e4c3a0850100961fa40e08a61011229fc91984af08da21bc3de82250c2e25ba53fc61700f21e5456587930e820f4c02585010fd2070453081bf00c225bc56a8481091633b45a6837892df01e41a7896f001529f603c8acb069e018404491da94c714045b54a5187ba28ce20183d6942b0d3c93b4a13854e07024ecc34f2301275e1998a28937f039c4d849bd805a46d24b7c23f0036327a4a8cb4d0b5e1694029840090d30184240848b0b7e33ba408c6a708d62b4445347e994c601e23e8c19902dd01e603c861b18091eb62b9830724591e66467876e8f1326f450a80e516510d1629880fc867725bc4ec80e913ad062616581be82171f440854079980a1e240c48799243a3524025834d14fa0d1419d8cb900f20b2c3d647df833217da3ccc04b069a29f48c0476d95a211aa35dd25906b5167626b827e86672d0c07289ca83171a242e0406180c20ccc3c987950b6e062c39f8a128317062c030833314250d06266847e86671e4c2db87950fbe1cfc0c5c2cb0b4a1e4c3ca85b70e7a01842ce85370f3202243b686610cbe0d04199818903ea062c35d813904fe46ca3efc6210c3635223cfc27301991e5e287846a8f13186c8b88d3e8edb01848c2475580260d62365d20b0e2d192600985ab89160d6a2a4c02b03290b768b1822280c30b740308c14896f16e400544b3802a0f9e2dc927687170d6c92d8a4e85bb298c02540618c2e018216dc1d903790a1600a8111017108ae24086c083ff009c0c940618b6e02243cb87950f262a246a4873d050a32e44df8a331a522a246a48a51191a1e4c3ca85b70e7a0a1465c80270e7e0a9c2808bd907821e5c3c485ab0b4a3514115818b19b207fc026838b05ba0f4c03084450a920b6c25984b710fe1c54465876d0eaa0f9c34c8ae112a10b6e1c58d2908da219c3e486d315c20b6c6a142dd8716012c1538a331a521e5c3c98ba715c21fa46a141ff9a92062c66c804b04560a9c28080890f321e5c31d864903fe48cc5d084af168d07fe6a4818b19b2012c1428cb9054e14041e080890f321e5c3ca83d3083e319c01981ff08da4684434825d0d9a47fc3ef8197170e2f3c0788387036e15243ac8b71153a232422180450f3e0faa0ffcd490316336415387990f2e1e5436886cb044e2c545678b87179e20840bf81b70a921ebc53f8a9d01e207fc16e80450eb2)))) (q (q (ReplayFast.packedGroup 6 0x110443f47c58b620d0c30292208e4305140a38721021904a645481288e47023c3db867e8e43169c19c871d05de1c8c39091c08e5f0a0c3e281288e4705140a3872f0e46275a390c145028e1c844dfc9bf140d308e0a5814706720d0c0eb801900b10f8e6418c2507c6322a610c3f300322a0c1ec8b5f06920dd260ec00310a20e0260ccb6300f1298e41f884122922eac1c08a6308d5305618c865903f217841bb4c118416075a34dc2b3037d102e5f6840a89c7138c34d8672981b03d42a9c55302393026193885506ed301626d85690b29300614f86b50739085610a809a97fb00cc0014bf98942129c03c4bf583ea07025f8d241158a257a5f6c39b08a248ca316c62d0d4d2fa61ec844f23a92f862a783fc95530b1400d8249045e08d42db815d037e05bc1058311039e2aa25edc2c5037d2f662a7844708ae2c5254fc34f153d2f560f881e500c12f4e11a8293046d1ece2cc859b24661ecc1cb4bc782ae09141124ab9861205c455c89a0974f0ea490a496b889e1a443528691118e25ac1ed4b9986b20f0c1c04b95892612fc21944478696111a5c8c5d311011ea619582c1164e2c7a309c5d507561714307407b80f6169c2cf8b9108c214dc29a8147028a0b2c07d407b9722052c0a281470292140430983d300f62e642408b950f5200b45d38bc717862a7462680b1047203ec1538ad4974f184c2808b91028e052c1e98b95000a2f1c5d347a98902100c3d48145029212bc25c80d1187e097413e8277185230b4235886710de45045dac7bd17812e9e0a2814702922f0c54e80fb174e0a9c5da482f838e20ba5cccbc717312f460ab8bcfa37205f25e3c07b0c26100c5c88145029214045e48005178d2e6630983d30296051c5ca8b98979705140a48005019d1ea61c287a908cd26ee8a089ba97930d3c8a84bc797722ba25ccc61300f6100c5c88501028a05245cc825d01a22ea62578ae897332f0c0a3814501f60a9c54e8ba70292468425780cf000a02ca03dcb9100f62e645e28bc3153a2e9c5d4802b028a051c0a4850101f60a9c5e380b5090211ac43787bd1702089a5e3cbc3028e051407d82a7153a2e9c0a48239044a20845688bb908d92f160a5814515292e6630983d3173101ee03d861307a62d7c5cc8bc3153a167203dc61307a62e646578613029605140a38ba9186200bc63f8a9d198e03ec1538953028a05240ec807b170220722cec33f028a0cc40a48029019a16740674bc3978600b40198c249787308c0178c468c272e4c3094a938eea4912544c24b1341184e0a581471512184c5498c2318ca00bc62385330c3231d25e0c17d044e2ef60ec8a1295272a240a581470c2600b40198c39184a14cc30c8c4295132f940198a89177a33a2544c3d70b4e16c420083dd028e05240008a8915260d72544c84117562e44280846b0902051c0a48a88977f0a9c1124bbd98fa14cc30c8cf6977717740f78662977312bc0674bb7819a034401484d8976b0334067825d095e46823d8c7b102f12ebe12d80b4975b05140a4802704fa03325d4cc31005a314a5d3cc2d005a31325d0c39f033218425c9c14b028a2e4a5cec5b10b4e22042004b9197422f7c0178b9d17212e960a581451747009420f80809737051c0a48b9a9743301c5d08b91174600cc5f24ba38a5e2faa5d0cb91029605145cc83d317252e7e8dc8152973b2fac2978c06973708e40584b9780022e5a5ccc14b028e2e525cbc83104492e5600a805897232e440a28147172e343c62c803319060d145ca8d22972f05140a38037006a311c62e83450c4231d25cac6191a2d2e4e01080809723052c0a28021010201fc2cf85b103ea10bc60387ed828a05243f64b8f80122e362ec868d0b812e2e00a8bde970f0b7c3ab4b858e0e18425c1c68904652e0612e80cc96ff0e845ff4b7d852e06525bdc29b0526065242bc1cf10ad2de62048af496ef103c1d0838096e7082422689b28f970a4427580d90f96023a5b8c351069a0d3c2be84310b5213625b7c065060604a25b6c34b069e156c1fb4b69852a08340bf81b296cf0a44339457b8d2a2d9c11b830d027213242bd4b678d2a0c4c06481390af715ec23f4ad387e62b4a5b2c34f24e92d8e27a84ed07352d8692c888896bf107c1eb498d8bc600ac4c6923309de0efa421c0230bba210a5aec42507ad09e60138279032d2d6e08880fa96b307440df4b5588e60182205c3bf0735101e2038b550816103c81e4b55a0a210248214b4d8636161c09c4b4b8aa20bba5a4c45723fa10025a3c24f02d121262ee8848968b047405a4931839624c259ec1bf0382073c0e581eb00c1101e7898f09080e3c2a498c1cf0bae068c2e381b712620644002830902de0a4c0304afd83a22bf2232c45308c92ce614c8060966f171c598c5d323dd11962328aa124412bf60de81bf0d9a2bf22c1c55b0b052cbe1d083589657165c2004b298af21ce41934b2786320c3c0e04b258622329a590c31915c92c7e3a08b1d8e8a1a141dd4aff803e173457f458380860ffc17743158b060c54193482390460f5a58dc65f1633199c108c21124412c562ba807909de13b42234b11869e002a587c5a50afa111c27680789047007c2e6882307b228b427a85770a9a114403c4b0d87ae47541cc9233158b15d45624b0b87c20d622c0c581143d2bf600b81d116fe) (q (ReplayFast.packedGroup 6 0x2e241468205028a051c19c8343007200fc19d80d903ae1f5c0a6880b0fd5048e14681228643052c0a2891f027616c41a184490ca20b4450d808513c2110454882f717ae1c8a0c1c95d051a052c0a280e5123e0b4c09d878b05f6048a0bfc145017e03940a5891f11d22574132813b028e0ce42d3818302fe0c841418291051227c451389ed0f8a2894226824b021a138c36486e1144615ac3b888d910fe30942b7c6b10775138e0a2814701ca23a4125810d0296247c22682d30b5a0cfc09d898906da24446128a290e82179c34c8d570eae2324465889b10fe1dac5b9424b8b5a167c19f83310dbe0db4604891082ff02fc072814511d209940a3824b05ee0bd417d89e113e204340bf82d1144a138c51482f90ade167c19f8331064e09fc34987428adf1dd43128d4685f3167c19882f889c705fc2cf833f0672169c1a1833105de0eec1558703035a0ddc373880885f30ddc337834685a316c41a186530891092e05f80e50306052c0a2891f04ca04ec0a383390b62169c1a1824b03fa08244f08a250892080431c86550ca6284450d810d163e112c2b782ef0ede309441242a98eae28a2125c13b017e03940c182d310661f5406c895c840316c41a186072441060e0a287910f1e28943e28a26817f051c19c85a7029208044e583bb017e1ac435780b4824708143dc40bf8b4e0ce40a3820113960bbc1dd86850d3205144c082f90296243c471895d0b620d0c4e4829109d6138c91089c70412113438080bf05a20b3c154898f132e1ae42e08123131617ac3828cd51176092c3db81d700720242091c33f068605640d68183038102fe0a3814b121e113410484eb05221e3c34c81451302167c09d8331014602a419488bf017e1f3c3828b670bd61b244c5837702461c840328067132a2b944e047218c7205140a3898111c604ec39781e1133a1c0c4ca4123828e052c48781451302048c0474703867e0d0c32c817f101206b2380c1470402272c2d383390d972c7417745ed8d0a1d12271c1470b4e0ce417783bb0d0a238c3a282ab8b3e0cc418f8c08840305140a3898105f2052c487895d0b621d1c16a82ab13920a4427584e30e8217b42f386cb040207f4104898f132a271c32989448d971d1c3a084eb05221e340a3814b121e05144c0859f02760cc405180a9117e228405f87030d920ddc31c874f2396271c32886531382265403381e08bdb0a443c681470296243c09d85b1068648844e3820906521f642f6466f8d161d0a2f6c4eb0a170a4406c44e38f1a051c0a5890f028a2604132859f027616c41a183311a8e138c193810d0ae6142c2f39221138e0824335892e8a1705140a389810ae61e340a5890f0276142c4e38209089a028c0ad88bf0ea21c12285c145028e26042b9878d0296243c09d85b10686112431c876f11aa236446d920b01461c140fe8751132a21fc32a84411381138e3c681470296243c1328145027616c436484e30bce1c0c45988bf119e028c10081fd0412263c4ca89c7128a194c31c87010219138e36482651a8e1e340a3814b121e16b40a2813b0b62169c1a192211a76271c33582090bd217ac3188633014626e44c58789131e236c45f87010ce6138c145810d0d32270c4cb847706be12b434782370dd217b2155c747055614163a08265183d0aae3a385ad0b3e0cfc19882ab064e0dac3428742855705140a482aa84cb167c0a2833102921c74390832704ca0aae36f86dd01a1099639085a706721c741778145028e099415580eb01d21ca44c342ab8e3a167c19883270d920d1c0a5814710520aac282866f01ce242c2268441135a19444d24505864a13ac14885a706721c74177874b0f1a142c282814b0276051c2d883430d9621fc2f388bd244219cc3a6815b0e92039c485820913591d260a581451232082450142ab8b4e0ce438e82ef0e960c942cf8331068e18e419386c90e920aaa414c145028e281407389ae8e9705140a389be8e93052c0a3866f01ce0c0c4858993089a194c4d6466f8296051448c844d0882280c32889fa864b05140a3814912ae039c4ad42ab86460c84192850b0a0a051409d81470b620d0c27586cb10fe179c45e889f244219cc3a4866f1406039c4d642658e3a167c1988721068e18e419386c90b4e0ce4177814b0b620d0c0a4826524422564155893b1686258c5a08b3f052213ac104844d0e960ab63ed80d88557052c0a2813b05560ab44ae80e5144e28a448f8829144925660a5813b028e05244d589cb1392243c4ac89c705560ab4414c78d052213ac104844d01461d2e45f88a10ce61d2433742658e3a167c1988721064e1b241a385a706720bbc0a281470bce275c15782ab055a1d2c13289c901ca289a132c95d0d92052c09d81470f1e0a442758703116622ec45f88291136028c61386cb185203942b8856d121e27044e2826503fa19743748990985318e40a58145123e2dcc0fe8a250ca62782613c639029605143a780e5123e2dcc2208a250ca2286a3a7c6390296051c4878b730882271c32889c08e97169c19c871d05de05140a38c2511c6272c3a5874f063e3502612c0e50a9628a24aec145028e05244ae80e512b11b2e3c7829109d61b2c38149d78c72052c0a2813b028e0524500893b168626ac4b18b410f1a152c14884eb0e0622ec45e889b16e62cfc3288b2d0ae2) (ReplayFast.packedGroup 6 0x1d02083c1450292051c285895481b305140a4814712aa13a4275897901b2261205fc085028a024407580e9028e23742d8834308924884091898705aa1e3431c814b121205244aa82650276162c220844b12f625e4083865501b204344b8898505f607f4148892e810b0244132814b028a04ec0a383390b62169c1a18325010a23944bb8919024202fc4148291021e162c22684410896280c4fd89f70892041c32a85f90c7204344ed874b060a07f416f892e821f024419280bf105213ac09d8145028e02144bb85410242043c086856502fd043e0908091064a02fc41484eb028a051c04289770a8204ec087817f8b2a0a44156410f812202fc4148145028e02144bb8541064a1584284856313fe27ec087865d0381043e275814511ca167c19c85a706620ddc1a386c90dca1b8c3a185c107761a6435b8b67091a27f2083c5b10686194422440bf8242051404288e50122051c083810f017e15842b289ff03060432090c145010a23940a383390b62169c1a187910f161e34501810d140e488415583ba821f05140428091064a099426f89ff028a23940c183390b4e2c7c60f40d98b620d0c06c4107828a052c48c85b1068611342258a0313ee03663019220817f02440a28147010a25dc2a08325027621fc38a8595119620348e687db017e280c3e289d3051a036205fc091028a051c04289770a82052c48c832504ca16b419f83390b4e19a410481070d320eec1ce836b0e96179c2e987590c6218cc4fc833b024227f405f8145028e25dc16f817f0072043a0bfc3390b62169c1a181d70802171c0ac835f0c1d04860a2814712ee0ce41a186a10fba27ac01c81d7029a05644e9828d033d041e0a2814712ee0ce42d38b87140e0eec35880bf93d60a2406c4085810a169c19c86cb010a1412047c3390b4e2c7a042c0bf0296051c04880e71216237c2b382650b5a0cfc0a2813b0b620d0c04789ad08924884168864f0ca2048c4c989a5010a041c3a581fd00ca11046328c750f1a1dd442a8c6f06d631ac41486fd0dfe1d4a047c1470122039c46f81450292023c0bf8201024220a2100c14b028e039c485899300ca11343c88567064a04ec275820104961bd2100c14711be16b40a58145067216c42d3853f0a7a140c4d889a70776048c08385db0cae02146308c5d0bd2126c1da89a282ff02440738147011e264c0a5890b0ace0c942cf83390b4e0cc41bb834702fe1b24345882909d6080429f89b107761a645b388b3049722a45b7408f817e02442b380e7064a167c0a383390b4e0d0c198808f06ee0d1c364868b02fe20a427582010a7e26c41dd8699020e2d9c60a88b300c604a2100c091064a13ac148814b028e039c485844d0f22159c09d83390b4e21fc45e86730d320eec3a1417f828e039c46f814502920486125818301a1023e0a5814701ce242c226879111be159c192813b0cb219744d28067020e023c41481831352137c483408f89d6023a083c14711be0ce42d3853f0a7a26c44d380db8d520eea047c14b028e242c22682090f2204ec2ca87bb011d02fe0a581470122039c48588df064a0514191830702420c0c17f810d13262664168824b135a20a422687ca812305140a380bf1402041c59f8091060e0c0c08682d1156502460a380bf1356051450088f50b620d0c0838b3f08924884091833305be152c31c814912c602445a084eb0522036c0a5893b04ca04ec0bf810d0ae61dbc46c88db10fe028c22081fd165a1954559417f8b620d0c224814b12760514500813b05a219445598b2d03fa15c4220815a82470ce42d382ef10aa0eea083c149017e258c0488b4109d60a4406d81471356052c49d813b041211340bf8123020e2e220bfc14912c6052c49d8145140204843e5412384121ee2048c0db017e23d40a48963028e26ac0a5893b028a280413285ad067e04ec19c85a705a6024414682830512294c5758adb0f8a092c59f810d089a15cc09183bb06d61a7419986c91646152c27487ac824705244b1814713560514500813b0d321ad43588b350666151c2728a5481b702fc47a8145140209940a383390b62169c1a187910f161e345ee8b3f021a0ccc22492210c9e2042048c0bf05b20b4c091814912c6051c4d5814b1276051450082650b5a0cfc09d83390b4e0d0c194921b10661f3c3ec820124c2057c59182a914a6036c59a817f07760e7419985e70c06152c3ac819f167e0534226863301222a3401c81d6855302fc16c82d30246099415442d991ea05145008147060e0bfc086824b15d50b4e0a380bf1356051450083390b4e0b6416f8adb0ade0cca154c14912c6051c4d58145140216b409d832924361f64930820116461a740bf8b3509ca0362100c7d909d203620bfc6990d5e0ccc2a587568247052c49d82050412294c3e28b3e817f09940a581450276051c4ae80bf01ca0b4c474891f024616242c8858d09ca137c27484eb1442288c5088a2702fe060c08682a90642028c102820913aa080451243218b5a0514146828913aa27b435a869c855316b419f814511b623343b886c906d61a6435782a8830716b42cf833f06621b741b68c0906d505fe0a288e9028e0bd417d89f104960432091c145017e03940a5891f11d20b4c4ae813b028e05fc4ea8205051a060c0868321144a1e44226812305ea27c41258a270bd6))) (q (ReplayFast.packedGroup 6 0x15342aa83d88e073ce430d8f468e033ca437fc61b1e5d1bf611f89488deb12fc24984388dcb14041ec469d8d3a119a371c41d23aa0f5c0148bf08dbf005405b46dd8a5a0f6a36dc41307de0f5a365d1bd15a21ade1c2840311051ac61ad926d12691abe51f835a8d570b1c13a46a1a4da0e0a34ec86522aa29c2339c61b1ead19be0e182da84cb0e8413246578a5a1e4c4b591d48ca3153403c464f8df20b62319c7f3103245a2318c2df0a962ce416c462f9b0618b630d8d888c4b0b1411a460f89ae1836014839a8bf30b2c3a245e9a3060d6a2c8c5910b670d7442288410ff61d9431681568b2318bc31581570b221a9a2cac2a704ba08821e3c3c70792138a2c9c0130c5e18ac0ab894b0b231d943fb458d83b21e722c5c58b0c42186479e458b9e8a186c7ac45899e6e18647974573977a05f22b8cbbf037d15be24087728acf06fc2b2c6cd0599158e06e80b68a1716dc28583d88ac3364430c8d888aa3298c1ad454b83a62b022a3c3f500f1150629c80688a7f2b148ea450b87ea2452282c86f1079140e28083dd07b113a624584e889d707340f381bc89d311a44338865229245541ae8a51070913962a8883a89c721ac23544df806a2de2246c34f146111de2ea85b2889b10f4602444186962f621f1c5cb15710e9e1a58b1486770d2c5874333874e2afa194c68711a10c960f58aa48647085443a4321956a4782183c1e31541023e2e9808e860b008c3f243038b920074255921483631a5423f41af83620cf40d742ff802a205a17ccabd15e50bd60a2896e85bf1a2c8e842d98d16254216ac69523bd0b4e18c8a3c82ff009c0bf42d189ee3002156c0290fd90aae2f1885e8553178c53d4291854a1e52146c30f1651010e2ad804285171a5411b42898b9a28b2141c027117109d634a823484cb122c125c935097221c2104c5a908010806178855705dd07f61d087548307103c0ef8bb282ff178413e819682b31a3c13b8232827716d41f68375024711441eb41218b3e0cc42e985d106ed043e1a38327021b1a0c8ec410b8bc21702083c7430e821a2c57240eb8ba22202074c7310e561c9206dc68d099611fa06cc42523a9035e3b486d8817f1a241268234812316c42d3834f06960fda047c5c30e0e1832034c145028e03fc0348bea80bb320c645814b028e0f741f183df00ba11f46118c7c810b042c19440698b5a0cfc0a581450276051c19c85a702920994048808501d603a44aa8909017e260c3c88209089a0364083863900d2043404782fb05de1dbc4c388d311ae233c29f82d524c2226c37a8757136613ac34c85e7073a2612034c1070c7203640a38091010a03ac0a5814501d2242405f8983089a1e4446e813b0672169c087806901ae2dcc44f80db10fd035e048808501d603a4087810701b2051c0a58145121202fc4c1844d04121e440a4895504ca16b419f813b0672169c1a185e701ae1b243ba82ef1a8e261c29f82d50c661c5438b887f0676498490587570d320e744c282910bd60a2c194896d12e60bd40ac847712ea09d40d640d78bce01a40a3814511ba05244aa85ad067e0ce42d3836d130a0a4406b80db8a7e14f44c380db12f9035e087814702960514484844d0f2205244aa813b01ad01a60a3814b028a24242268209029225542d6833f0ba2176432c865706da25c44bd898500d21f2a083c1450292167c198810702420ddc37286e701a104860908699020e03640a38091010a03ac0a5814501d2242405f8983089a08243c8814912aa099409d83390b4e043458f82fb05de351c6a789870cd614fc16a87571a76232c46685d70baa21fc0518cc11a16137c274828d05061e82090c1070b7603640a38091010a03ac0a5814501d2242405f8983089a08243c8814912aa09942d6833f0672169c1dd8121130e1d0c086853f05aa351c6a782fb0cd6048c69d84eb0ba60dac4c2410781b2051c048808501d6052c0a280e9121202fc4c1844d04121e4446e814912aa09942d6833f0672169c08383bb130e14fc16a8121021a1d0417d8d471a9e19ac69d812309be13a4275897f12f226141b585ff0db61702091c1450292051c4aa85ad02761bd40ad88cf05060a443b88975130a1b2448841218b4e0ce41dd82f8821f051c0a288dd0292255426f84eb12fe060c4c2410781b2051c048808501d6052c0a280e9121202fc4c1844d04121e4446e814912aa099409d8699020e261c29f82d50eae232c43f84e509be13ac4be897f130a1ad40c18973021a0a242c94107828e024404280eb028a03a446e83390b4e0bbc34281070d721702083c091010a03ac0748147028a23740a486a901690366048808501d6051c0a280e911ba05242cf83390b4e0cc42b0856512fe043406c8377068e1b8c37285c10e860eec35b86b9016903660a38091010a03a407581450ac625ec2b2810d11ba0ce42d3865701b20b54167898712e60eec35c86aa81b3021404880eb01d205140a38565021a158c4bd865d12e20bdc0a4895511ba15844bf8183130a0a442c4814b121202fc4c182090f2204ec3dc40bf8122021407480eb028a051c2d88343089202fc2b28563021a19444bd40bf8122021407580e901b202fc0a2814711ba16c41a184492442048c4c382d50a7e1e3413285ad067e04ec43f859511961f6c3ab8699020e26141b58c1f0eea) (q (ReplayFast.packedGroup 6 0x28fe081831703f126ce4d985cb1ba528f61a6915693b705c44ed816c946707bc2ee8192946310848ea446588ca1982516c1e700c1107620e895e9453006c6d949c1833a2702108ca930cce11641084a27883a49024c9c017132521ae011886a944b070c0dcc2a703712646015899094430d3c56b41a58046175c0d249598b8e1702464c48b11911d2e0158013091608fc3a5895894371c1c16c450390de211428148c98026232204ec41f0139256e012895a942f00ac8c04a03926a098c5014a118ba2476a125c3a10495281e426885122c622de8cc88b68f6f12e43db49e1a29245041c089e102f12816245887281db03b423641a5953607b445a8305037a0b040d28aaa917b0e8445991bd24b222f2487c4b904c6243c4414a03921e2142500ceaf13ff185c75647d1a19e185c86a47b78f6e11a4433886f22821ef44a48239043e1f423dbc4b90f6e45ca224c4ed0de5086e308821b089127f625c846893f73d7c30f8f448d770e8435d88b293f3185c76b49f786aa0df41e849f1806e27b6287924691d30044474410b8d06042a454d199115117e62fc88c4856f0adc0df49eb83322e1222fc45f077d27960e1895d92ba06fa4f0c199142d276e11c819922f115ce2b9917293af0c6c1bb49d58f56465a4e9c85716a9272e1319196939300dc0198f38938f271c310861f2269271e87b861d21e125be2ef896e938b3ba430e8ee4938736ac30e8da4924f122c493485f847e217c3cb474f8a221d3a2a0c3310b4e0ce416685409383292c0a949078386076448348a9833a22a21a3c57f068d26fe30b90fc86c712bc1b1470f875e1c3c30549b982fa087c0ab4835847220d24d8cd1f1361236e00888da90a71be4429436180e20d8443749b397e62bf46b0497d89ae25f24d8cafd1d7d26be0db806893571a0c4d549ad805e00cc72d49ab8e0e1b0a29fcba5083e14fc5af49a983a224e24d3c19922b123d600888f4934b1c1c37649a38e0e05c44cfc6c30403080435f499d80c22f5415f81b88fa31f440bd499996f6012a4cbc30f06ed26562ad840093272bf40e8874c93232a6c0f68320931f1b1435e829f10d1262e36b86c29313070c0dc476989021da24c3c1c30311261626b80a0930706744b949818b6e16d426b86f292ff0c6432e8ae692fb2d3437b497b8292169c19c8147067e16b42568bae92f33fa42e591308b2b06640e185948ec31d842fa497783a225745ac4975802239ba48fc61b123d25ce3d58a5e92e310a420c807889a31344214923284af095c36047af8f5e089a4b7c4d1084e48ca4abc53307b119be0ce879d0cde293a3b3c7670c9917e659085330bf123264ab88c892db00bc729496b900605ea4b1c3e5005a2c4a3eac25d0b651eee3dd85290a3a1f524b0c0331e1125760de82a718d91eee8ea87bb07b1140e281835c92b7107c5d28b0c92b321bc4228927924e0d6a4abd25915a2140c53844c189820e6a4aac2990739254629b892e922f067448b494b8cce251610b899e92770b040e0492f8b6e24521e5c3cb08d9247e30b900a9233185c87c479789161e5a487d1991769242e2018b3292133e442e18f96920f06745cf879c91eb0f9458b48e9805e000a408c5cb0b6e14cc0c482cb07b2073c40848e5900620845e048e3842e488246fc3e5165d23762458ad891b700bc8da48d9827203423d7c0f30f5e208246bc82104490d8e1b180d091ab06cc0b448c9847e232243ac70d10e9234e29991d491a316dc2da87090dd92336525815491970f74519838091931fe44108bc6917f0e844288845117b0e0452881fc917710945fa81f523aa1ce433346cb8972098c365817a9173185c30c90a8916706743fc88031153054c337879c8d971b2c40148a1832e0a540c9485f90ca21bc3f9885e913f1dd4330489b8332277a441c85110de1ada43fc2630f4121d626282d890e316d458d486b953616d40f6838d060a2aec45a485f8f7a2f1a2c9c48b047e164a420c48b0fc920f60f6817e9067064c0cb8295036920a633589e68e9f122c3a7482584fa06522cac1bf0b2a065240cc2c7037d138e287803709c5205e1d08a3f03f9204623c8742901b186430e90ca9017170c3f6c5b50eea2c6454947eb83ea06f23f2d1d507ae14041ee8a968b1b16348e7469b83de065a0e9c1d30d351f760e681be8fb715dc51b47d9899a0e6a3ebc11101651f561f7807908220f5a3e7c6191b211f2e2db82bd046e0c440e047c5a3aa0f5c2ba854f0a711eee20d83ee85d7096c17580b28f730a7c1ce474d828e052c02b465385260b8412d46158ca61852174c2e905c206fa2c8c0130b2116ce2db85b50e99164e00985930b651ede8cf84688f5b0c44025479590a20e0a3c8c0150232074c02b4547861201821f7c3ef0a8d1e3e20d84c70f651e362db85b509762d8c21c40c3804e03740618195032e08340da4789a3aa2fa44b0476f804e09ac57081948ed71dd439e4769908a0d6a3b2c149028e02c23acc20f01310b760aa82dd0fed1d5e18c83468ea719d422b86148e971fec3de874a8ea307bc190474f94fe0d6a281c50308d51d363ba86ee8e9705540cc89e504451d2638284ac8a171dd4285474783de064a397c72f0c2e18747ac472f9ebe18647a9472982fa1c960ec88c48e4714741ec472180520ebc261839a8e2f12b427c80b08e0b) (ReplayFast.packedGroup 6 0x16b42cf8145029206ac02e8145028e03ec1658145028e017407380fd0a0203ec1538021001200145d682d306f6167c2d885a7068614d418f85450b6a17242e5891b24420fdc1b185eb0cc60f5c0db874d080117ae0a5814706720d0c338865d00b20d921b1c5b105a621c42018381109a458c603814502920d8c5744545867e0d0c004831f036616b41bd85b1077a001434183310b8204341c981f9083a0f5c0de891b180e061e0c392150c7e2c62073c05d175a1a0c169837b028a052406680cf0dd61b840738389127d039e34c85ad067e16c41a185b90b92172c2e183b501cd10761a183310bd5017610e805d035a10741a585410ba6151220ec2d30b620dec02e85ad077a0c0a0d6c21d05a60dec2d6859f028a05240d5405d843a0b4c1bd85ad0b3e05140a4805d035710745db405d843a1504169837b0b5a167c2d88343066206ac1da805d000a00240138021123606b439d84370bd707e42cec8e717c906b610e854106f616c41a185cb244206b42d885cb06f6246c1fb880b08060e0442388510fe646645fd8bef181619bc5f94497828e16c42d38343080219c44d7805e87ef0dec2cf85b106860cc45fd843703f20f5c02981bc835b15042cf814b028e0ce42d885a706860cc41fb843100b22a4c0eb884e80bb16c42d682d306f606ac1da8699067e05141a18149019a033c13e86e100ba16e42e580e7835a488448d800b029605240a383390b62169c1a18b8b007210040eb804116a625945a88a590bd61f4a02ec145029208742a080cd019e1bac5318145029208742a080cd019e1ba437585b10b5a0b4c1bd81ab076a1a142cf81470b4e14dc8f6873d000e2db448d849711ee238447c80e700b906ae10e814502921674066827d0e0e174c2e182d306f616b419f85b106860edc308892b035516762e985c30a8200248f6441d8b5a167c19f81450662052426c827f004e033a169cb55180e08742d68145028e16c40a48bff069a00a42ce80cd019e178c59c825d095e0b4c24084ab08d221bc3de8227054e03ec5a0854114421a141df86a9083a191a169c5e3069a24ac10e859f028a051c2d88343029202cc05a801d0472088c4108ad108da140407e854123da1a142e186b9131a20cc169873c96ab301c10e8147029225ec00e80b30eca120411c8839169f00a45ff4839828a052406680cf04ba12bc41c4b4d875611ea4bdc5ad0b4e12b40a381490166006c4bd45418b3e15023cac0030f292d0e60d84cf180d2d062cf8145028e169c03480fb0a6d2cd60a2814916692cfe0a38149156d282e0a58145127a282c0338b4e967300ac0a2814909ae033a59ac2770199246e48d8bfa94d707645354b33828a051c07e4b2d88120e02577c0cf156f11bc059493f8b3e05140a385a701fa03ec1658534830f0ce41a1818680a70d4c2d885a7148a0ce41a1805303ad1b9e2cf8331058e473c8ed86930e7e08dc32c86e680a72bbc49f83530b62169c522805300f6070c5f78013156d2bbe1a985b10b4e0fda49fc145028e03f41a985b10b4e29140e1834f127e014c005802117de2f945f5801300662ade5cd8484941b098c41b49e784b61d923b5c68b0ed525ae1638c1e927f0d4c2d885a7148a0ce41a181d68727167c2d883930bb210da373c6e706ed24ae00d82590ec9239e0a5814511cd1076015841c92372dfc605464b956e192c5ba48e7941a239c495806b1235239e0a58145127d218e06f84a50165217625184a900f1205e0148aee8f8f006c07080b68f730a8c3c1c21303651c5627b885c830b16ec0c282328d0313e4068463586da21a427b843889e713cc27c8438843313c43dc41a38346241204dc2190135157e228838707791456301868086270c4c06943a38e2a1e0c28a437d86fa0e8a24bc8e7001511162af83ba8793143c0774203937a25aa0e4c497158900ee0ce80130742205c4f3863507021abc42385430fe6055416b8c1d00760f24222820307d6218c3e381c88c6b205c31a89e68a8f0a4c2a347ad852620643d691ce8bdf1f248a091490972098c2f7893484d309a41238232965302c405b8559023921fe25c887e956317542e0427595ca09d40b7817104ce09c45554a2d83e628b2517c2c7145d013e0278ab10b0a287c8f04b23983210da58ec2bd23f12c6600f922895771a541ed4a2b8e0a2aea32ac4530caa28aa58bc1bd02d208cc2e38b68962b153c1e9853a961f1dcc267827723e2056257ec29f04652bc652283d695d7099c123822e859f199c33285d124410a1e167828695cb1a541194ae18046063a56dc55f02390a1e14380a895b3009c139818e95af1a3c8ec4ac58d0e0f6a2fec05908aa01d42fe4abf85b21cec16f82990b8a0e7255ec5bb07b20f6c23f8555157713b43c44ab98a9a13b42ba807895372a6c90a4ab590ba1b0a559c54d093e14e2552cbe9246e4752550cac507e216948ea4a9b86f22b141ed4a91a42a0dd42768af092670e845cc43ad875a24cc3054a8d805a275251fc20b147d062e2e1818a94ff122c28145f98bf2234a53dc259134129e65f4855d08011f9621287e491bf004446f4477805211da531c34f23dd29561a791da8e1f175438744418882205242bc01b10ad294e1a88a7889a30094268469b8bba1a6a390c5d50e41183e2ef860e85f32f1417c479f804e1e7a525c34f22ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1854489406780f600e401e82c723ea09744948239001a20648e781c302ca07645e88bee807300f454e859f0b4e00e45e58c1f00ce14e403f876480cf05240a2803d019e00845f2802917fe306c54e8beb029606c46038511179a12e45118067129900e601e85ad0b3e00e4002802901961364572807f847200f40a38149153202cc0d5824d17de12040b18bfa80bb47546014039895e306c01c803d0b5a051c2d3814917be005493a876501660d2c1a8824d095900e60a28149019a01fc609803904ba01ec01e8339068601740be81d915320d9202ec03900f600fc01e8a9d100646f45688beb183e03e46038695055a06ac5ff891b00ba0e142e88be5080610245ce83d7180501fe0a28149019a097403f8801115a035c60f407f828a0524066825d00f6052c8cb817d03b201fc5f2407b807a1e7c5f94065806a061a02ec1450292017202cc03301c900fe032803f002a016201fc06517fe0194046803d153a05140a482ad0052033c257807b007e2f0c04840e58a22491a048c03d153a2fac60392470a0214444b58068807f05140a4803d0052033406782ad069a052c2d885a71726254c1c3839117162e945a0822d036e00fc2e0836f07f101ee0a48145007a00a406682ad153a167c2d38b110a6e01ec034408d801a023402c8bdf001e2fba02cc14b028e01640488b4f0015023654c803c80cb00f42d6859f028a0524046806504ba2edc07280e715322fba073c0130241039607281450292019412e80d1095e039a072c1450292019412e80cd00422f92032c0e506f600f43cf85ad028a16c40a48c0706a21a54114815501a212bc5f9838303062144609919902fa076403283bd01d60eda114c03d0f3e05140a48be517e601760108bb900b9055601e8155095e2f2c51a8481153206ac3b2849f17de2fec11c8163982e16446074155807a1e7c1c18851233205540028bf302fa076403d81c082ab1914073412183562fea073c38310a22ff401e8a9d17d501760a2814900422e0402e40e5807a2a745f58149028a00f42d6859f011a11845db825d0f3e2fcc60d84b9126a21344288bab233203e40be91d7183d023601e8a9d028a052436482770d1e034411b84af058e02344268bab17d62d0c07c8c1e811b00f40a282770292240c068403d807a2fda040c7ab02f101ee114876480cb052c0a28937154e01944f7405d8042052c0a2895314d60202029c01302a901061ee88c0807b01741568bff05a60174156812100820b0c0108053123605140a4803d095e034412e807b10362e6c111407ba2920e04601840917c900f62d885ad05a601741568121076a014c2cf82c3004210c4013833f068606cc48d80e700f6052c0a2814702920e0c3ca884d22c6058c26780d114ba25045ab89b7141e0974102803d011a039411341638586009c02e804101ce087419f8145028e0cc40a4816280a701741988339043a039c296852f059a0b4c0df836300a633dc30c8ce886c705240a2804106fe03440a5814706c50dfe02e8041167e039a1b1c05900ba087419f82c3004e0cc413f877309020974090804117920ab4169891b01ce14b42d885ad076a167c19c83d7080610dc1c08b8f108e21343ad9163093e1d9460b823904b61a9c11081670e4e00fc62142c380ba01040738145028e0524577404180ba0b0c073403f8296051c02089b5127a00fc547412180ba039c09082c3828a052400280cd179611bc12e800d00f6051c05a8239032746d4161412181ce01740a2814702922bbc073805d028a051c0a48121004e017410e833f066209fc3b985d30d1a0d4410e833f0672127c3b2895904b5058e13f8121956e0342073c05d06a2087419c833100d22ccc166869102c6064c073836302421cf419c85a707ed0d8e19f83390b8222ac1b1419380ba231c267869106a2167c19c85a706860cc401385d70b8222ac2e3892f24ea0ddc0eb8ac882c70ce4034821d06622ccc02e82cd118e133c20e84af054e0b4c156859f0b620d0c48d839323aa0f64201843706fe21348b1816301ce064c24b81bc8327014c67991731955058e3488351004e17740f78b110b82064c0b188328727017415682d3123616c42d683b5067201a410e833116660b3446384cf083a0d442cf84310a82009c1c9814b028e16c42d381b700162e2c01c804107f2282c5f2454180ba0cc419c821d00d22ccc1668691118e133c20e82ad0b3e16c421882d312360f6c24084af028e0d0c0738383108e21448aa9199072607640db805f0a820d6c0088bde8a8333cc4478caa883b087419f814b028a0cc40a48021152a24921fbc7e707750e4e48d85b10b5a0ed42ce43638b8e279a169c05d0357051c0a4849d14f9061e20487e310b20f42073c05d043a0cfc0a28331029200145e580cd099e09fa02ecc0700ba08740d58005030e039a0d6d14d02a9061e19f83390eca25ec2e6825a81cf06ac0108027000a06b402e82d306f605140a3818701f603f4153850101cd061e0048005043a15041b1873b0ba60e4c1fb91d50a020f5c19f8343036616b42d883bd066207e40de81c1054e10740c3891a87ef16b42d883630ba60ef419f814b028e0ce42d3876512f6096c446847d07f90d8e8f785408357017410e81ab003a25ea0d5ca6109021d9411c883881cf29842408b9b15a90176169837b043a) (ReplayFast.packedGroup 6 0x17c6b78ac904f10fe60088d6f02fe07bc13cc6171ae109b62f081a104da06420d1c01100be00342e5893904b225ec436897f10ae068c0cc81eb030235b41d0835306f60ee46b783070bba26dc6b8843f0cd6192c414418183d609e202fc58f03a2003418381eb03da0fe402f85b90232002c0308181168d282e1d0893493eb1a441a889d0933b16a490249678d262672323c11f12cd091e123864693df00144f3c5df0996277623f89d3887248cc5f685770a9a2d8c03c42e585ca03dc56d49b783962c9c030420d841a0cf419783388b3f15f42cf49b5869a2ac24d7c30902e205bc14a8330889313dc22449a58ba62692269c4d308360e5a0f4c1e9031d227e2ec889e933b0b1c11bc23504fe08da034c48100d12276443889d075615f44ac44bd8d1a0f6c21c8517097a01e24ccc0050d1312748e485b707b21a2490a498d8b0a2a7a344c35f088210ca188c6890696007405b80bd046501de03b875884ff0a4c18881c084b70a4c13f832b04b509c613882bd045d25fe00d885702de05c4109806092f7006c53d42118eea08424b8c2a1036525ae57d89658b4a06f2483c189120e23124acc01d06ea4854227859c929b02dc14982ea9283168449fc0df111d24f6014860d019e0efe06f83be926f18042054931847e164204dc9530136021a497cd9b07423682175c2eb016d24ae2db85b5099e1bca492c7731c15246e25789dd06b5240e063810291f3287429882cb01560402473c337067a096a470c2cb17e9014e0ce805291bf14cc58348d18c32387a440c005110122262db852f111211fa0b1c4cd02c522960f18060912f127450e488f947202ca444c5b70a5e151c1ed46a187421a8446f4881822217f20b1c5b708fe00a40b148718dbe2d12338c577000a19c41b9837908a216dc21884390a2e060a42ec00905b213dc55f48598362151c55d46d1845e02240df4625846a2f4c02542c98d260b2424486248ad715ac368455f89de157a1ffc57708690a3e1ff828e909f0c641934839892a16fc2db890090470dc42db83da8fbf17145a6918d0c2600141518885110d1f6e2ed8a768fb313bc03c47d386120cc238bc3510696001c38b80b88f7700440188b1285c70b8c3d9c2c100c11eb63438a808f4b0ecc23d43ff85e20ffa214c3b708521eca3cfc02124e91e362aa845700f1014622d80508ee313fc152836a8da31b443b842e185c20c2c030478983960ccc0b446bb80261aea3b2c8d3118a14cc16581068eb70f5c0b283d88ea30fcc114474d800a124427e84f30b6e485204dc45501351c9e0088d5e8dd7125c5f484cd005211bc20f841b08661c1420e46e98bb6144a373c4fb08a201e2371c12b01991b566de8de5047e38ea35ccdd90742376a356c1d9095e17ca20bc41700f10c4e18981388d5340dc1f0904e8b5b007424e85ac8d4f29b431282c502ba091c188c1bf0622012a337c5770f65195e2f182ab17da15dc03c43e38aee153424883e300f2059444b465180521f62323c2c50382012c5ed45498baa00a42898341099a085439085770c762fb428d807886ef09f426b85488637161c18d883d05f20dda2a4c5df05560aa401581970a92191c205860900ce25fc37846478b3213ec03386f10cba1d5a31fc44f07620dd231dc4390fb611fa318c33505362ca230ac61b1fb916b62d684388be71e940bc45f188a2117454945eb91ee17022d8c0070b8116be36d851d00f109d63ba82d911a21ab403c851d0ed500e601c82748b5b00e454d45a7807226622d2c0391459167e01c8a908b3b00e442e4547807228aa2a2c0391549150601c8788892f00e455e448980721eb223bc0390a8d11be01c86e2888300e4550441d80722c8a1fcc03913a50fde01c875087df00e44ce43e3807225c21dac0390f750e9e01c8656872b00e41f74393807218c21c8c03917f10dfe01c8c2086cb00e4554436380722cf21a4c03917a90d0e01c8440867f00e41f1433b807224c219cc03915590cce01c8b04866300e4555432180720e9a169c03916110b0e01c833a857700e457f42ad80720cca145c039161908b601c8320845300e4411404b8072012a10ac03908ed06ae01c82ba830f00e42d74183807216920b2c0390691022601c808880f300e403c4061807201820b1c0390b6a48cc2bb8bed08721e3432841518bc622bc44486fb02a218ec2f985f103320e7c2a482a904ba12bc56641518df600ac2f188af1112299436a84af04ba0e6c2a4839f0fbd051e01c815502a2051a0aac3ed07ad054655c91d480a3014410a4131826227d20a5c7750bb2199a0a4c34b0b92042a0a3c5d5072905162ea8880824322941b940e78696469a072c3a11181035e34a849f049a1b12048c0111625023612686aa80f7003c2424069873e111a033c68b0de5017634982c7046d00fe163828a807b186c4e34039807a2a742cf81450b4e052401c8277161e2cd4347881701a208dc603802117fe12bc5f582c717ca14e460f851115d2100c204805c807301ec01e8a9d00720b1c03491f504ba019c04691cf007e07645e7408d8b3e169c1a783510a6d00fe01e879f058e24a440c84890386473c11c807b0672169c1a18331001600840fc803f181601fc5f7816715120eec373407f833a054201fc03d0f3e0b1c49488190912473c349803f073e16b419f885506d6)) (q (ReplayFast.packedGroup 6 0x1acc41143d582aa1acc1ea4885804e06ba412c01916210cc634a8331046d0cce247882517450cc654482b3057a0cc4199467980c2169433c8662840f1d0c103873c853f0a7c44248f1922a081c478453f96be14fc2694aef8056039a573c3a71c010c6618c81c0899711bc2654a3d802a28f256dcc1103812b562ed882c959b10041eb4abf8baa22aa466c3f111992af61eb870f07b12aee1eb83d908221aca480c6910a322402265c4cb040d048e091837095732d7c2a7848e89a700a420f84d307da0e5c2618078956f0d0426685bb247122964628ac7114911762f1843908ba11fa1d7c5d517da0ebc1cd4ab58bc2036c265845d08712ac629784968a3f147c8ea4aad9bd618646f14aab8022356a4bac01312e91ace29186b29553004432b4aa79aca003c6d843af875e01e2340c4ed0d012a96342875f0d7d2a8614d82a101692a765fe8882938f12e43f146538ca609fa2ffc5ff15ed26fe30b861b1d7500f601e89c70c3226fa54dc62512ce14e2170c70509ea01e20f8c1e503e2012c17081be953300cc7254a91806e00d47234299893e0a6253ec1e30566018222ec02b08b927be53e866093cb18747664981806a46d2465c9e51381205e01a840918390a4640b829113010a662db83db0b8608d44f7829886230934188481f86720af445a4315903e0c54919413f8972220a09ec21107ad03be09e813f01dd118e23183d08dc338d42e18e288c4b16dc3e5862485331a5421c8ae50d820a64370863486af46f492c88cb06ad209622d8824810f00840434a8f85e23042545c29d00952a2614a829b15c92a062db8297053a08ca440c88124e929f60de8acb042e238c36d81d694f717242e287ed0b5228aa10cc77505be1cec10c86ee94ef098c4724a6d8e0a13d4535c42300f115ce131857294cf0fcc5ae4a65884201e2530c00f1ac5246648c90f294bb185c30c912889830ea4260460b85422df2272c02f0c1511163a284e50e7d0b6e8a082db0f390bce179844494b3098c3c64a3b8c36427251cc61720f122a630d90788ff71fec4544a2d84c606743c6d17710f5182e0e3807a8437086c305433d867a0cd40eb85668d67145c03c465787ca00b446046118d7e1b1427b8a3a89bb07042a5834888531e341af84dd004a10a222ec54d16c6195a047c7070b86174c047861108ba0eda10cc6b30431026e010809a812b0cbc04a44298b3610a2087c34f021d28ae1a58abe944f129455a42118bb208424dbc1cf136d1e2619e87888263166c098439389d60e4a26cc59b09b10e1601b8384862312ac18846578056195a2d7c5290b5d26961a7810c8f8f093c3e346898a5e1a2202bc01500ad1c9e34189a483d3008c0f444d38052134a36ec6910db915ae009872686030c042b5463f8b8a18fa511c34f15ad00f61e0803c943315dc58a49ab8b8626aa3e9c2950fa51f7e21587de93df0b9c50c49d78d1a27ba3c6c4f50f19161e2c389d689a3177c26843998baa0e62107c20f0d9a07e22bfc5db0c1915f62be857f0ccd265e3ba8aec89b316a413d84d892bf0eec4af436786ce054a1bec4db06f9257e18c830b0e7d081e2bf89968283081c0a049598e8615e439f48318a524752226c57509b1028e051844c904b153c2ba80788f9b36c46f9819d1b891c3e2bb851d082201e2244c23f038e45a400788308643149c03c40e580220392161c22907da0fc419082c323a900fe01f84890d551896162815d0c4a06fa28dc02917d9126628d849908650ad608982b501f505fe30787cd09ae1754014827d02fe209406a8609062e1bc432e870e911b496456889268b7f1a3423f44518b7e2234228859c80a307d40de805101051f7e012895e86db166c1b6422f858a08ba02bc11100ad1c3e3e684d70bbe019c57386f08e1b17541d585c50c161c3c38684f70fbd1e6620d8411003a16744ac82ad06f11e2e0df87410ab620ea1ccc3ab073113fe1a88b8c820b1efc8aa804706ba04148c5436d88422c6a152c4ff054a0db217dcdd1033a38aa143c78b05f61e641434a198e6e2d2a0c3c1870a5225a2466c3ed00f11ee60ce88cc883b00b457a43e38f9a135c2ef868d13de1dcc0b1834107c61072379c49d08651a2600e868882ab10440aa434784b224e44bd87b90d850c3e37986ef061e0d1a50bc5c50b591fa608887e8892b131c24a8078941f00742e68249135e08ca4f5c52d0fcd27a62da85bb0d85246e00889628f1f0e8448d88768b3f10541eb43998b8a0e6c1cc863f0b8a167a20ec02916c6102c5f685130a920d04513809d0f1e145c20e489d8056171444e486d8d2216b2425d215079316dc21c4385827e04f41e4414387da1672036c143027a01b442583849053008433d4417884e105a38ac01d095202da34fc55500f119ae014918080ef115403b464b8ba6170c4f544ad8ab212b223bc24d170511ce25c8a19070a299c34f89e8887f0d3c1a68dfe87f3187c6de405f804e004c02f800d162209e66da81a38c3636ea04ac2e1062e03ea02fc01100be02546b3834d142d025621f80950b8e0cec2398362812b004402f81a3087e0fe46b781cf06f60c1c1a9800d1ada0ee41d0864b04f235cc6ba8d6d0df607bc2ee82f905ea07040c88d5b012a11dc545871506d1192e008805f087e35bc0e783070342185c0308d710b1f17740c0443f8022) (q (ReplayFast.packedGroup 6 0x2e4426988bb21a6410c464907a89a7382426988c9047e41e42728e9489a740bc2699040941b03644b389ff069e22ac52488bb1d5e434c86a90432196071c5064a4994922b4c5218ddb047e13945678eb289a7134c464848b12c63c22521d0d7159e41124ffc34f01b222ac199896713fe1a2c5c88a39148623247044a438c2e41024ffc9671486167e01789fe89a73ac44648e8481b3134c06c800f1acd0a362e985d121a9036653684d30b3e2b9c57f85d917ea07d421280d905720a340de81d7042e199257fc4d314da167c75790c5219600bc48bc1c7122d2b9e5248ae70bb22d2c79690c911e2259c81f4ae7a18a2de4798459f94da174470343b38b3e0f6439183750a520ecc03c4a6d89a629b40178d6694db259c5368a4295a7433c82088f11e5d29b62e98a4d9696185c8614a49805e00cc7284a43a36a185c8208a77219d134e4b384d292fb067447dd1b5035a200c11c817b0c7f097447d413b82760dfe2da8ad300320dfa269c34f0c7e0034009915109a504ee2da8ad317622a0c09d8a6c89a7134c6f6463f8eb618fc320ce0316f23602028c02116ba1094028463f8ba21904006801312fa25bc2da8ad317622a0c31f8a6c92fb134c4b7ca3920f5134e2da84d291e300cc56746418ba60d3c3cf86408eb70d3c3cf46419b0200cc6ed8acf1c15134e569837f87e61d6a199c8f1074e2b9c4b385d50bb6177c1bf8b7d06662d7c26986411705134e82c905d16fe3c32199c3331d8a25bc8834333970e25f45c18b790c820ccc55c8a43055a134a521c96f1d310cce0b981af066519065bc896f1ca90cce1a9819d170a2d2420f8ab915fe10042d484590666161c064864104c63892320ca49148619045264b87883620c25c2c6171e8d2e0e760910b170300bc567497da0b225f47444a4b801a2c421bfc5db0baa16d41bf8a4a96ff00cc4c14a4b9496004c5bdd0910c2e424a525ce1d16f2361400a8a4a961f00cc4ea4acfa36a29da52ac03316251eae12e87ab02f523c61d388f11c02295439083b494ab0d3c45589671bbe35ac265ce231c3e131e11f84e481b71b7456786910a5a036c26384ca91e32dec1d38e0112b623c46c28a6314aa0d3c2e086850066077c587879d1006185c5bf837f236a004c8484b7f806646d45bec00f1ad52c3e88590592212098c4e5917b10f523c64ad88f11b0925f6007896f805e2d2a478c4b303be16dc478879d100625bc6b548f18066256c0718ec1001e259c82c89d504ba098c014910b0aaf25f458744cb91e2155c3a184cb0e792dee57383a708de38825bcc03316950b9e1738f9d0bba3dba5bacb750bbe17647c24b759f3a176c7c44b73801e2d2e8da88b295fb008c07348919ed617747c942e78bc217647b640d78b762eac44840bf81ae1f9c05f82e7169524461b5891115f92dbe122848496db259c6cb4b678972491a5b0c23f035924ce00188510f3645544994305871a07b418288b50fa606f25abd169062b46d44104299862a1982126c24d05312d562c78338930b0d2c2e4810c92df003c4de490ba28245243ba817b02f209740ec82df1216199a4a5c5ff0e751af61c886bc91ff009407348d78042039a386d1b511ad0c4e01484d7130a1c345f6896f01be0c4c49e41d389d6074c3e580608f6b06f44a5889e8e1b135c014840a8bff135c307829105b209bc2ff46a38df21a8a2d1c25d0a9f133c16f438384ba0e0a286c4ab0a1914ee1bc834b099a153c28944c98e1a1a5400e849d239228d425f84c90a76168c35283bd06e51c3634a8379093a47243528a35098e14ea309c6130f6a1c3447f47c984ba017236bc7c90dad0fa626683e896a708e43dc4b5187c200c40724b4f8916004c5a24b4789162d1236bc6d707052d161e38b13079e2a5a2c0cd9d0c36368a048c3e101210336066858101a52b7e2e6868304b212ac4d58346940f2b7c49a4069803e1734503806896870924138897e9343007c25580b680d3007c2e687b700d224d21ccc0290731226e1318193236a08e4401889b13412d062d58b61129d274e1a691808cd70d3433541278d1a171c0934039803600e24a6c01d12990e0e8a4914107062e840bd46438b861a1c3214039849200e21f4c6870052274c1f44b3f8d2a2776266802913b92ad63468ab4936b170c4da4b3d869e0c7a28cc3a11551072628c81c889ef17643ba82d909ee1bb22f4c3d917d2265224dc17b074217a2248c69108020ff424d84910a8a245234fc44f0d3d2ce626684328fb315d43ec4b35944e01e2599c8e30cc1255611c81048b7f1a341ed85470b7d1bb637689550ded109e213924096470bc45a583d8962b38740ce8db6961f135c06a4b0d866e07e2535c4fd14cb0c4c06744bd8d1a12f429183da8653104c53241838b92126c194818306e10f2620a8a6a86f3133400e849d07920de2584c69508b92c1e0b18a5290731d6c1ba45178a2e20e2425c3d707b2104c359435f8b76198a190cb0508ae0d7c1d4832108651bce00e849d1095153e379849d0a9e15dc90c4af78b7627a457b86bc960b153c2aa843295ff00941cb475988b61d62409c029072d0bbe24886b285db010c17782ed10252bde17682ee951313f4447482381be02ca25dc005110d125627e80ce821f2c9c08743d58b7616b21c3c4bb098e23341ea84c7097623342088387092a) (ReplayFast.packedGroup 6 0xc7c5988df50c2e142c6fb4653830e0dd406c83db0a1a03b46bf803311760d3c6fd831f1bf1143622d86531b0e004c076845b17fa296c2864653802603b4464834f1082259c3d843db92ce061c06c83db0d961e4c4b38de9002a0fcc54183d90a52114425b8501027620b420189671bc6185c5748de5095e28ac42e82df01be194c36f479392ce3762365cdd9084b0fcc541829f853e0f621edc0d9084a03644b383da846304fc36582630f7a08c2265ca5b10f1109622d89671bc10f6e3d88d7c8463053c1114121983a21bc1cf8120830f08c42658187069e29bc06c818704620d3c3ff83db01da35d42128d6d08b63592212c34f063e35944648d7287b7259c6b140ed959e04fc25c826314ee1ef41138ad101d908c61ed83a7005e003c5a58e1d005e003c1188425159e22ec1d3834f0ee3389418f8e22884b0e9c6ef4231801e1a4c1638819239e070c0ec91b5100608c21edc18701b20d3c537802f001e000c09f91b510062d2c1ed84251bc21436472888304ba12bc4558e2e884b00bc00791b51006000c09f83db16960d3c21288bb11ca220c12e84af0ee20c7c59882df0dc2185c71d44918c2e38f2212c00f069e376453f8de9063e379a1edc693058e20648e781c303b208c60be825d046208e403d429f8a02100c8bf424584c6064a108cb5d084a084210cc5d90431061e06c8967053e0f6c0c38491048a132e1d38d6a848b35b46b7819d0c2e1b2c6b88d75130a17646b9890b047e1fd440d8225048a01fa248c3db030e3a2c7268a6116f10f6e017800f030e2d2c1ed83a71c390f6e007802f1696061c6c3802f001e000c0c383db110612bc8da88e504ba2d2c455800f12e50f6e017800f169637820c3c4911ab612440c383db1ad5061e0198491069e171459884cb030e00346ba8a77237a2b442aa4187869e17145988acf1176061c76c44cb9d2604fc5308bfc892300bc007834f0b8a2cc426583db1bbe2b3c45d818722310f6e29686910f2612441ed44cb805e003c001813f099622ec007834f0b8a2cc47208187803a12ac28683030f4a0e7c0c38b6b183922ee8da8821047e2dbc8b444cb805e003c001813f069e17145988de8853f259c265834f053e3c1c727800f005e2d2c5678f1d1e4a0c7c79184c71e3d0a7e265829f11763a6c5538b789177003c4de8879916637ca14fc4cb053e21e41d38e9890f3132c4b3829f1d0603645538033236a000c47888e511063a8c12e84af05be35bc30b8e9e853f003c4b384cb01b20a7c43c88f111760d3c18f83a72122131c84a48bb874e425a43cc3a720650a7e019800f000604fc1a78dfb063e0a7a2f4c25d16a515760ce882e8aab27f443c893489230fb42aa852d0921132e06c801308b6132c6c3855d0bd238748da896717fa37844b988e51106097425788ab85be27fa265c0d90026259c45584cb1b0a356c01785e88997004c1a780330bd2377c6b588f11c4a0c7c26548ab869e1ec46be8d5b119223a409f88419b1a0c7c6c747b188b6004c1a78a5b17fa29fc09f8771063e2cc46f386e111ca220c30b825d095e0b7c71d47719c82215434ece3d0c2e38da320c48b11e918fe24589fc8bd314b4348879323aa0f7420184059626101457a455d805e00cc72b445b802622f2208c95509090cce2ec890a840f08e431f40d9840e03641a792788413083c0de420781b20ccc0b9820712b600945af841f091e0ab42ea850104121f341cd845708b60e5c04181d9095e1ec21cdc2ad157210045af420981b2081c247850116be0f744ad89670baa177c2dd85b5055a2ae420f8025170e0ccc0098841041201e40c3845b072e020c257869d09020e6c4c78641005e35ca1cdca8f0e6e06fa103c9ad01b22e1c55e88cd040e2a9c2378967069e0a7c55f8a0d1e3e185c790429f9aca37646fc84c71be9081e00989ad01b22e1c55e88cd12ce0ccc10388bb1692183c4b0420781b2259c199834f0baa22ac103829f005e39344648e5c853f004c0018a7f1b19081e1a780d90baa22ac00989ad170e2af446683dd08de00cc52a88c1005212041cf89230736183c208870f00f217a42ae82070b6e086c3b8829f016926b606c846f135a003c51c8d70935b11bc3908a0d11f600bc4d68a398c2e35ba4b0c96116963c3c5678f4e941b11bc5bc89ff9c56185c71449739bc223c47174961805e356a47dcb4b1b0d19060098b4b0c8122ee009846f069e00cc5bc800314fe190443a86e114c647b48958acf20c521d630b8e2a8c83004c2ef8e2f159e378229fc03312e50ea600c83f30752128c1b941478b8a2d343cc8146855b123c2948ab9083e2d7c012853f055a0e5a1d9c01311f5036606c83b30026003c4b38d671bda376c702882d07e62a0c70483d90a5211442e28e03033a1e3452c825d1c16185c70384d389a616ba2cfc393164a0b7a1d9c6410eb6036432088bb0766381c2cf8a4c8c830ecc32046338c66055a269c4c505bd0ece06c833309a6259c43a89610766376c4648dec876700641f985c5076525861a788ab1c1121d64b3834f115621d41ba8961141a28e48f7850b20f52586464896113fd283683f8f1911e240ba43ac967069e22ac8668f330066290c30b91ef21a6142e28588750b5d0dd600c83f315060f642e2816506e927fe0018a7e89a70d3c06c88ab066627fc4b38a0d0d16)))) (q (q (ReplayFast.packedGroup 6 0x20b4541872306ea0dbc7c08f871f06067430b8f850db616bc2ce837309de1b9c16c8f8914b20ab2148c0cb02420a441ed4423964a09bc03043db869e49e46cd43a59ee611bc7bd439b8d162e421bfc12502830e943c287ee824308440658d9302820d3c537821102410c0613184728243032c6ae81210523032c4b382911b32116c6d042919b320d3c6cb890f119236a418f8da68243050406582910242366a148c0cb0282003c14883010282123c2808b5f004a107c007837f07b606740a987f915a211b4257839708ae0e6a1edc0cb1b410dfe06581c71b450c061568f811f12098c46542918996366a0a0c2110196357410882910282032c0078301005a35e2180c90f000646d45a588bb11062394257825d1b420d3c180885505be3e7a180c34f06022cc418f89090c2e3e6a180cf990c2e3e72148c211001e0504065834f0602259c76e802d00062d2c7bb85c516620a42180c00f0282032c1a789671ee23b7422d802d1eee000c53f8f7d063e0a4609f8f7e8283032c148830102820bac7328ee1001e00b41a78acf11762d2c7c48f87063e3e02180c291060205064ab83f10a6623140c487a902810c0614880cb055a0bae01480e6855b259c7b9429181960a441088d9885230a4410880cb1aba366c6bc8013005a23245a5834f1b422afc6d3429181962db4108c533059623140c48103151e04b43b24141951e1d92076c02d0005032e076875b019503b6076800d1792032a076c141084603b406c8dbf1abe108c06c802f05d5061e3298dbc8283032c0a0800d17910506065842301b205041568e6d005e46d432b82908283032c21180d9069e05040908e6d1f7223a453f8fcd063e08447e486171f95050606c8dbf01b22b3c0178d5e8243177c4ad40cb830e050409080cb07e62a0c1ec84030a0245fc57484af01b20fcc1bf882d15060dd40068dbf06f605cc1ed40cb8602050409080d901c61a2c5c8800d069e194c6de80e70eea17644c284d30196030410c8aed09e30cd459444d38d1628ac27b89408603061c21180d9121e36fa090c141030e0dec06c817306020dd41bf801907e62a0c41683d9080614048bf8ae9095e048477a83db8d160ed62cf86ca824300cc5fe81208603108c0c380d90d6e0c04175d1b50006220c257865305d50c0606c8acf1b7d05060c38423060205021d4c34f0e760b7c2d984f10b5e0f641fa85408603243c06c8dbf0ca636c41a7854b1b7a1b6c27583010e761fb49108db90b9e100c44f83a103b2169459d870b0fa90c061a78b31063e142a175cdbd05be081612e88e4828305040cfc56b154d057e7e080111ce5050606c86b7030e108c00191b5100603b4472888304ba097c257814102be081416f8e711f7e067c7f042059f8239cc7f2819f87420f6c072415f869e057c34582df063e134c53f8fee82bf0d3c7e08ff110aa29fc7f941418e3a050430b8ef082831e8c3e18003112a05cc52f840f03be3074037844b040a05042f383a10f9905060cf880702be233c44c83010c9a185c0a041878846155c0c383f307b20364071836f06ea2a0c32b8fcb0b5e14a41bf882d043a0fcc00c84a301be25341758373065a157c46c436f87520ed20c3c0d901c60dbc0068db302aa2e1c0c385a10b3a24fa0c3cb87030d0dbe06c86b706de1e343b889bd05232b3c37685c50b92239412e86e508de0a447f846e59f963f3c16f84af09aa131492388cd0dc90dbe06c86b70cae00a456780d9162236fc34585df071213041b78abc8caf185c7e445578aae03641a792791b65155e21180d90cae3ee47358aa701b23bac2378fbf01c62a3412e82631f8200a434585df0aad195e2b586568ddb0d3c376846f1fe21ab62ef8a628caf036435b84230d5a1e3406c834f0cae002c0148db28ee33bb42378ef28caf0d3c0018acf0cae16dc34586ed08de3fc232bc77114fe195a3c6ce6d08de39c232bca2908de3bcc7f889790c1e0e7c32b4771869e16c4376846f0bbe3fc2376cfcf0e763f2a35bc02f00663922356c0d90ca7185c6dd450d95a246f425c86b689a73efc5c88ff0899717544ad442381b2259c6d74187919a2af20a3c01d028d03660c3875b01b10f6e5288c1c84eb09d41eb91d50a520e5213ac42307920e5439140d9874e09d406c818709960f6c00980151be2387470f83f3027606741ec882d0a1a388c30b878d1c420974269450d802a04ec416819d1c46296471244cb87b6004c1ba8df087b70f6c6c28b791c390f6e6c2834f006623c445d877084eb03641d3823192ce377a06cc187069e00548a8818701b2038c1ed850d0ca6132c1188967002a0dec0b9827507e62a0c09d83d9080620b4280852915d2114425785b7096e1ab43658a2b10ba0b7c06f894c8d970f6429484370b521154376805b164e1ce40e691a88d5b00541f983d90a5204ec4168e2f1c8238dc0ce86171c7a1e3436d85af04ba167406f82eb01a20cb409c427582e60d3c6fd87cd1bea185c6fb86db09d6176439d87752442173c405836d113e09d420186ac8997143400a80ed099635fc1f98a8302760f64201882d0a022ba42578d8f1b0e36246c6823f0f72185c12e82df1b15193e32785f6899703b401984cb16f22ff452d88bb0276220c472882d095e097488f912b05be185c892465381b2061c1ed850d06ea194c1188dfb069e) (q (ReplayFast.packedGroup 6 0xdc37f834d12ce2afc30d8f5511763c42022c04500ea00cc8da882100d6028c4b38b79079607140e3861b069a447456a8472838f00cc3d38b79175646d4410861b069a426c88e84730f2e176c37091ec838b259c8da88211006038c874904d0bb622ec2b990eb21da056e4168312814700cc8da80a316f2186c86140a3916642b2035c0330f4e2eac03a85e701460d34035861f03ba259c55f861b0f4e2eac8da88211006056c3cb88bb206d056e83491310dc215cc39d913680d717541a68033236a208403a806b0b8a47bc4b391ed06f901ae2ea834d00661e9c5d5879b22aa46d4410880300ea2afc4b3806b117615cc87f84b3166103c630d8e04814700cc8da88211006028c287861f12ce03642b99247095e03c445d861b219903c630d90cb1436433a06cc61b2081028e01991b51042200c857854b12ce40f445d8617216642c434285d109d615cc85a87750e0e108c377406ba062414c0148926808b01146c28045014601d4065806b01b203c40ad81c50c363ad20e2c61b122e436a0add05b220a06745bf81ad221a08fc2ed882d221d03c606580d90d2603c40ad82811d81056e06581c481e31a4c140910481b30d2c2e285d523b6387c6b581c71bbe121411f91ed1c4501ae03a815a808b028c03a80450e0201ac07880cb01b2394c08cc61b1cb103668da88030ff2036430d8f111e96067430f81ad13be3d4c11f8f57130a3d52078c06b00ea032c8da87f9100603c42c68e5681e3036430d858d1e95036679e855d1e7501ae03a896701961e9c5d591b5104217141a5806b0c7221541fa406b8f4e2eac035861b0c2e3cfa035c1dd1e7901160518075019646d4401811908220364022806b0c3e03c42ed882d0c363b2474682911d9d03c64df8ecc80d70d2c75b8e87040e06744ef8ebb1d7e176c416894a808b000c42d87a70ec646d441088030ff20d2c0ed850f0c3611442ed882d08e606743ce815303b2070c0dd82a701e203cc022806b07a111ce82f911f0dfa252c89044518c36187c8da88b32239076e1a5820708a2176c41681db038e20bc242819d21d608fc82641db8e3a252c0ed42079306185c87340d988221a4c06c82c700ba08d412e82390f7235b206cc0d90c3638a40ce82070359036606c81c5838e071424240d981b2439a228d0f10aba43a2208c7a7175646d44108967079617141a583db07eb077470a873b06f90f6e2ea91ec8797187c120c6171c2504660518075019604641e580ff236a200c3fc83f50a1e187c30d82412082430c923819d095e080c4ef825d05be433a1e5c0750232032c8da880307b60f2a1fad0af0aba42b21edc693058e017411a825d047213943dc90c2879716347554119819646d4410834b0b8a04641e583db0c3e090430d873b2082433c37e90cc87b73a9c857903d098e42ca1e5c34b10aa0dbe120861f1bfd090612090b08233046450882438c3e090630d90ca83bb138c3f88481095e12ec5a641db937a208440181db03ba1bf411f836f21d9077687590ff033a277a0edc9bd1006333c6669053209a06743ce81ad03ba076c38d8241048619fa1becddd1c2e1bf470c4119942242c43e48b0e814701d405180cb02323a5c30d8e9c8233046478d861b1e3d04661be8119076b186c6fa43b3869a2afa08cc34d137a1fe484381c7105e12140ce8239210a2afc845823f023240c21bec8a920e90dbe0ce81ac852306745b04281858e01742f482348147028c03a828105223ad430d8ec2852301d4065829105fb186c6b742918f4e2eac3cd9155236a2084401834d01c63ae44b38e870c2e00a475d82910bb63af403e8abf033a0c4c4ef8ebe85231bf449385df1d7d0a06051829105010b5e208879a85230a44156c61b1c3d0a461f080750196143c00188c110b60e7c1e89247080612bc4094207840e080a143c98909090a0603a82811c1d03660ce80d88503028c03a80cb1b0646d43fc834d0502258c417848b033a385c55f8e1085031e9c5d5879b22aa46d41a680291166439c2ea8abf124e43ca13ac2631396277c8b989490db2066c14341c58472046206cc7c90405028e03a80d90146056e85581218c3642ea08cc2c71251028e05180ff9d4e03be30d8eac8147032c3d3876301de000c42d8bab236a200c3fc8dff07c2186c3dd88c107a2120c243843d079615a407f83b3035a293c0bc82d7038a04640bd8c5505fa0a04051411981de080c17e828100d6056c079821f199103fe2b4843d033a0df43638d010e31036603a8e010a1e37fa065c037006625b203ec34d1d6e2afc75e4075874e01d46db80cb00fa0e9c06c80751b3d01f6299895711a601f410840cb874e01d406c80ff02e6032c6cf40ff8422036403a80ff074e399c771800f005a0d3c45d8acf16963e347c7831f1f1503fe06c807512ce0e9c7ba4075824201d44ab88d30a66046403ec2cb118a062403e805501fd04660b980cb92ae0fd429988d30a960b2c46287a90fba2c7c32e81f880ff255c46f8055031101d60658d930242032c14883f300322a0c1ec8723080614a4156836f04ea1144251867b0b8a0dcc2fe8075073e13f408c805b070221c40e1884704721fcc03f8da086df032c0908291055a2a0c1f98375003204ec416817308060f64280917f06f636a43458ba907690ab61a7879f07e60f6429480190276) (ReplayFast.packedGroup 6 0x136c130808b0ada0dfa16bc34d157e37e2003c02d07c2187c16b8007166238f442a8e4086fb26f441088030ff200b40c48907117615cc6f78e110386293c557819904720df41bd8e191c2e26ac252808e86fb386470b843f063d0b2629889f506e1019603282c907090dc616588c5147e062217dc3510a62273c47c82cb1206002a164c07500760b242c0406580ea00ec2c082c91bb9011659890b480770dc4022869100ea00ec006801305f6240401f837d070612748e4861f0872140425787e300ca2134428861b07ba458c8cc8de31c660dcc2b987d90be238da1c1c075008a00ec00983b506fb1a446f78313093a16b450b85c91c22385c0ce8a590ee6386217dc03b008a1a4417d803f06fa12742d685c90706380c7048ddb033a296449243838d22058c2d6437d80260d4455392791bd90bee03a80130d22285c2a48dec807700cc022807507060bec1be867d2282000c42887a722c61a441fa87e3165a12bc1cf861f08721eb4379841109ee108c1318e2f007637ea211d19310f638b2208ce2b007637da1fac67d2282081c7088e15033a464c4ef825d0a9e38621bec0330006214403a837d0fc612bc30d87ad07c722ec71a437d80660d4402e885505210bee1c1804500ea1044019867d22821e9c8b1869107ea110c22882fb0bb6294c5bc842306f90bee0b982fb13be0f8c71e4451806619f48a0898313960df2221c0330cfa4504701819d16fe277c0bd8e070b46382a1fac2071bfe0fd470a4411808a01d434884110a9203c2211c2630c3621ec37044118a9237fa1c1c075070601121fac5db13b90e0e1c1803f070b186c6f14383807e37721bece0307c638ba0a2c69102890d9e8cc87bd0ae500ee0ce8409074200ec1b38b2c808b01141b8c0750c5d011603a8045050f0ab4707421d8c3e38820e6c18d0165038e00980a38c364242022c04500ea07341bd828701c61024287861f22fe2ba425780a3058e05d630d8e3681c701d402281cd050e0d2c1bd800f01c60dc40338d690a9649d40ba8e190d161dd439d82c7130a2e44090821909aa030438a895082eb08740a781751c22067443f8a59073e0c0c70b41758d920d2c00685c510aa15540ba837c86e301d4189c9671bb90b1e1a5873b130a28ac4ce8a7a850f003c00982810812143c30f8ae922fe12bc6fb8d650b3e37ea140c0131bdd073602281cd04bf0d34120c00d24ed073607881cc83f716940eec93b00c1053e43787bd10ce45044ef814f129107360e68967008a004c00680751bde0d2c0ee8dff0bb620b40fd85ff23dd07ee6ee8e111c3228b470b41dd873237fa0e6c0670253187c051c61b1c65019e03a805d84823852022c07501461c0c4b3805d008a01d40518129139219f426f9141095e019c0e685d90eea0b7c12e817d03b21ed20e6cb79038b187c88340678252137c25789c90cfa45041bd85d300ce1dd416f872704ba05f40ec889f0cce19d421885970aee1dac56583ba80cf137c257806704ba2c3c0ad40678ba6019c38381c480bb017402280750146073409441db8c36416a0e6c9c90cfa45043d39163039a186c88841cd8c3615cc82d415b8c36443202ec07501462724349867d22820172094c9c90252436c0ce815b21c619f48da81db06660b1a0adc12921b627240ce867d12fa45044ef904a825327244b3904b0f4e19f48b191410ae6438c34585d3117643842e181dd21be0a1c325890a815308e427240a3808a01d40518d83006e19f40ad80a90c3e186c7a982811e9502a601b87a70ec60e148da88030ff2000c437850f16ce3d3c638819d12fa464c3ce81ad02a63c5c12f826103f608f410f87f1015203cc25a812882b7360c01b800310de056c345861f0c361fc45c88f53095e3c7c3ba87970e4e3d520adcd83006e143c5b3867282430974137827b12ba073403040a3808a00cc52d8bfd0cfa2144051815b0242271c30d831306e21764485819d1c510dc60198450862722cc890412194b600cc33e80750242076c16385d912160b660ce8e10858f22cc8744281833a0cca0edc033040d048652d871d03b6048445990ec824300cc33e85ef1a2604820edc8b32099056e03a804500661e9c3b18bfd10b6179c0ad84df0812205c2878385096a12c430d839f07a20f741e3844309020d542a181db19d623f20edc5c506e1056e051803317fa21bc52d871d0502056c3458b9103b60a4645d8e16850f0e7c60e8795080612bc549860305b1076e453904f20a640c424588270c2e2c4c25790510c561a8c16c415b97fa21bc428803302b6076c45d90fe83b7296c41086fd1a3a04820adc15b0b8a076a140c0330cfa1a142e182810ba61c1c0ee8e150eea0b6437784af07050a0652d8821100637740efc5731c3107762e98a5b112600cc33e840f03be2c3c57a89e104ba12bc33487670ded076e82a815b003a15520e3c8bb0ae643fa0add05520a618fc818412194b622bc4108803006612e45b3850904e9028e52d880300661a4c02ec2c700ba08d412e823902fa07641434045808a361403a80451392028c03a896700d6038c4c08b791006208485c9059117615cc58a9109221614fc2ef815b220d028e4e48967014604841a68abf038b377c45d8e22814742ac825834d157e22ec870406b9696436a022c075008a01ac6c1803711f501ae02280751b06))) (q (ReplayFast.packedGroup 6 0x2fd40de82a703860a445cb823f1c2d00ee2e8837b0d0a170c2d881f517ea06f415381c3011e00bc5cb82391ad213ac01d87110d7e1d7439a86610cce19d42168b34811f170c8da84850ff2200c4108239149e15cc0cc8e19144e023a051c2a7037e07040e181d9137101f611f863280db24340414065809601d42c0800100ca37fc51e8d6880cb00bc14885c31bfe0d341ed404b80ea0c4c4b38384808b0f1c54b403b8a961ecc26e400180ea18bc02280750076160400380010096035c05182ac8097003c44b8d6a80030194022804b000e000403a803b0b02031c036807d00da0b2c462818903b238443ce8177017501b61bd800f00021c746b4840900da23140ec8d6d1aea06742f9861f095e0b1c6b840c780ca01140038075007616040b980e30cf60b2c46281890fba2d6c05d8029062e031c0a78e0b058e07e2071c00f01ce00a46b34045808a001c00980750076160417d80e3210501be2578392808b01140038013000201d401d858100de37bc03ec409059623140c481d916b602ec08f836080db102425c89c722fe01b442688510a0e458c456919904e901be0038013154d012e003806500ea00ec2c0806f00fa012c06b82fb0559035e17d8e0e809717141a5804b050a2cc40ba404b801a053c2aa91bd009501f6003801300ea0ed46f7406f80de0114003800d00ea00ec2c0839905f63802038ce0b0e76381a037c045000e0034037839901dd01be0328007001e003403a803b0b02053c1cc8d670596231405d8188808b001c009825f1bd9001e03a803b0b02011400389071b0d001e0388045000e019403a803b0b0201bc03e861b05f63d1a03ec2fb1e7101be03a803b0b020d2c2e2807d00de2cc46c7406f8e3a01bc040c3cf079a45fa03ec2cb118a062459881d903863d0c13184b902fa20dc4008f4101ae47b2038c07100ea00ec2c08907008a361a038c007008a01d401d858100e201f40a28d8480fb0bec795407180ea019400380451b0600ec2c0807100fa17541d585c5069623148f791ed0c261954539407d87363cd2038c71d00de00c4392826302fa20744018801054e2b448b186fd129208e41be83831ca101be13191b5048a200c410823d13be05f48b9819b05ee0ac430f81e10f0e20aa022c045000e019403a803b0b0201c4037807d06f6046426f84af139e38941638907038901f644b808480df0114003835300ca01d401d858100fa00d420488171302137c26d8803096a19f43e088c5120e0764037407d80ea00ec2c0808100e301d401d858100ca001c02280710b8a0d2c03e812509be12bc4e78b311c4904962e2834b00ea00ec2c0817316620b24871407d84c601f44c0820680fb098c2e2872904c6200c40089bd22c621ec111823910da3ad403e90e080e317142f3835304760a1401a8409102e260426f867d100612c425a87c10e4a01be0be807100de0984092844b02810a162e2834b1662386211dc71d0972137c02591bd15a226f449a89f30aaa27f4236843d081a0064270853d186a30cc1d1420790061ca208cc9810097200c02540458232011401a800700ca01d401d85811302200c02589071176380c71785df105a38b208cc007008a01942e28035069601d401d85811302200c02580ef0baa22ec8f791ed1c8103be2e2834b1662382a022c075007616040228081920e384203ec4ab0509011603a803b0b0201940038081005a1714022886d01ce00a485540458b8a0d2c03a807d008a17548f78ebf005219ea03ec5e70096200c4008ad122c6252437e917304720a9c077837d00f903be1be8ea6810b241c86d4081810203bc11d834b047e021408c868b040e177c41685c10bfe43e211dc9072159046648390ec810b46d440182d913bd02068da880301de08fc2e2834b1662012c85a8abf21fd012e1318728800f0d1400380750076160448380478c3638a2003c345000e011c0038d7e808f01d401d8581008e0bec6c2404780ea00ec2c08b450902011c00a8111050a1f5c14e88c503120254025404780ca00ec03a858106fe2d14243848b09020b2c46281890386046411c823d0476011c0188e5d15b61a142e182f10d89011e0ec81c3000646d43cd808110a2211440187bf03362e640be835504c2356c5f38be3010a011a08cc485006204621bfcd81168e0dfa1c1c34d157e39721bfc34d157e36321a2c00700ea360a051c111002a0d12003c07500761604003837f1bde0bec0518189118a0b2c01a800310de02ea1bfc37f00ea00ec2c0818903860bec00382cb006a000c242884504720e0c1428481123a387a1c1c035090a08e4001886f06f90dfe003806500ea00ec2c0837f059623142a587dd05f6437400a8b5b062e018406e87e90fae094c240893121c10d164e7899b018e0d121bfc0750076160400382cb118a06242a587dd06fe08e45ad87e9062e0374030437f838601d401d8581155e1fe456880bb802a02ec5ad837d0a020c5c2358a8b09021f5a1bec285125a02ea077c9870909001e03280750076160400389071ada35a46b282fb01de35ac16bc409006a2d14001881709be216c1aa846281df00d445d80ef069a2afc6b9408b8cb21d12003c06500ea00ec2c0837d0c3623140c48907038638a401688bb0dc207644de8803104215cc33e87c1000e0b5c83c840909be205c0be806f00e2) (q (ReplayFast.packedGroup 6 0xe401f82d8814f006c06e80a706410b6616c80850c36187c833831322650c860b7878302e10b6618b803985b2038c0b18038808b058c1ea804485b30f0401e85db05b20c8414643478c3618848514321810a260441088030ae60b2218fc24f1209038e042831f0562000407182b1007e0ac419083458bbe2c1a190c085063e0ac400083210c3e3fc2190c0010642187c7db432184c600d430d89d51fd10c7e15883178bb62c1a189c98114ed07860f08a3685ef176c59f42ed8c3618847f642d98d1a2772164c61b0c4244e2163c3c10b150ac630d81398c4238e2027c04f0b0a163c09c40c78bc62c1a042c0c7010a0f0414842998b3210d2148c5e30a26133428d83f7086a161412685e300890a3630d862120d909d634682750871031e063861b0c3e2c1c2ed9020850f13343d64085842a0212142c61b2045036e23780da849b146c49e414f8d06053a05fc24d017d09d634584f68087010c59142698b6a2bda130c01b016d08663458218812b0cb404a423d854218c211dc6eb156d048e1f68122846317541d6422383d629f2103c55b05d907f627a842883cb0cdc3c441e18aea19ba0efc0050bf904ee34689e68033006409d41c78baa0a320e2c3f10a2d06be0188a908337177c26041778d1e09a2000c14d000104160088104829f171c4d141458b960d1a022c4cd0c1a011429d4085810a031e310861b204d028e310861f2051021644e85d5078202142c084cd0c1a05fc05580a3018d038e30f8ef2818f0f0431089fa815700ac2ea81ef0e8e1a6c303829881471334306839f2472146c1e083ff167212043108dfd06b62ff44224085878201ae015835100160fdc2ea84cd2472146c21a83ff025e03f40558b38808b133419083788077106445140018076003400080c70089019e38586c2808b00ec00980450002235c6f8403b80ce00ec03a8e11010a0bec035408580ce028c01d800100ea160401b80850c3e053c12288bb01c60514893414f810a01d42c080370146187c8da88211006019c01d823f0ae638bc0a2c691099e1dcc3d684f72249021605180750b0200dc8da8821100619f40428067008a00ec2b9910b0c3e441c58a833281c707d433681bc810b019c051803b000201d4035808505f61602042ce03006e46d441088030ae61a4401289e71c5d01ae033804500763872033c00100d60d44071800100d60d4403a80670f3e16045a5802f1ad101ae033819d008a00ec000807502e600840a290ab010a1604073806b210600bc1d08eb5035e0ee40e241458002011403a8067004228f475a80e7028a420a051c14f12ce028c000817706a21e7c6b14177800200840738dd9001e0512071c53101c628720a7c231008b000446b804500260ed4022801300ea37ba022c17700ce011401d8df2808b05dc022806780ea053a022c00102ee01d403380450b020b2c462818903ca04ac5638b5b03ad019e000803b033628f46b6819b00ce05dc01883e1007623048da839f1006208430785731c5d066e01d8e0282ef01d46f7871d033605dc0ce86bb074222cc3fd8145090e46f492c888b070207f42fa843b0c7a189c1f588610c45066e000819b147a01d46ff41c591d61e7a0cdc0751ad205dc0a2c0751166241c0a2417780ea00ec708414f9696241c01b8580811f23142c040678002235c00089670146019c16589070026003c0478e8280cf01d403389670146053c2c080451bb1053e0ce903100260e843fd8845111607f42fa8627209d028e4b3803b1bc10116009850f006e01140519246828b236c2c040678002259c03388ff1bb5019e0338075000200ec0a2896701de0c4a0a2c02503ea028421587df0986117c041406792ce376a01dc00100760b2c5fa8129000200ec1658bf500cd05062c3873e824b03bc6ee4119a1ea185c87d40ef8c3e3792071d151015648fa047c12b16b500ee000808f001a01d401d8287018f0d448a8408f811e01d42c08001018e00dc4b383510bce187c30d91b5100620846f188bb0ae61b844fa8b311c79031e4b383511bba031c017879f1ad1031e8da88bb1006208470b8573063e3862047c03b00cb01d4143404b838601f201dc00100760034025834b22a1012e025803b00260ed2025c03b00ea0004140834b0ffd00ee02580750b0200ec032808f0a1e00dc2e2834b018e2d9c30d861f01c61cec45d913681c717141a58b31117644ea063c001006e27c425780c711763822063c025110d023e01d834b10aa01d42c080650a1e00dc2e2808f16ce186c30f91330ba647b2047c03b00ea1604032804b069600dc2e291b51006208455f8b310ae6186c86740658076012c03a8581000201942e2834b011e00bc59880c701af098c4ae81c3106e385a047d1b51006208459881c680cb0194017808e818f20a475f408f905235a2032c685236a20844018b9103bd00ee02580750b0200ec01b850f00ca138c4f891b516ce186c25787f91006208409480a3018e023c84f40c794364282051c0370006211442d88510a1e27dc5cc408f814645a2036c4810ed9019601d804b00ea1604000806503ea2fd40de8acb054e070c063808f00fa41f41a68025085601b48ab40c78d0a26d40784065806e019404788bb0c3e4292047c85f0c3638d2032c685136a090a01dc0751bde019c032804b00ea1604000803b03ea) (ReplayFast.packedGroup 6 0xe8e29785be865f14bc54f8a8717d210dc2cb898d0d122a12192c023116a07b41828acb156206d62eb82cd065a0cbc0da832487372ff409f439987b247545f48b2b086d0e5e19c81fe87233f6430d8fea871f14048bf438782ba30445ed4383963a09cc353815d17b6009c11785bb0b4d035e14185d701ad0dfe2f6878a815702ac60881d703820cbc166411b82362092195c32b066e07e4565430b86163702108c5c90d061c2435e41df80fe084208dc3f315060f640ef8577023614e21bec3d723aa14ac46643798a8e11fa07ec52f02222e5407e898d072a2a1a1b0c40f15e9086e1db821a86ab097432343458942129c1c883c910610d061a783f311022a0a18bc39d15da16643ab4315862a3f6a15ac2b51f660c5c4b38fda862f0ad418ac6191fa50c4e30b8fd2856b0c4c7d089671f5a18647d3424790de1552062c15d17b607cc6088247056a03141174313861601d46e0430b8c3236ea0e2c49d003a039c4cc81c50ce2148c54183d7111e1d3446642f78d66124c25e42ef881e00cc60e429987b220e40ef857702362a6a13ec5df0c1e135c13e893684bf00a4073802904be0a64177800105910bbe000834d05ee00c431082ee85ef004c56742efa4ea35da14cc25f00020d1a148c3f70079097e12f82878c36373a12fc3f70251080e00386150406001c0b9862104bd080e00382031b95097e6e580011c4d096e09580fa8407001c1fb821c83fb00d40188e4c83c30d240e04141859623140c48c11158e1d7c0a04181830202da02fc05f20ad06c610189430325060625680b0814b0294847413b8bc61d2a06dc61921dd035e0c080608147185c86e40a180222c2a04ec7bd116d001e0038025099a027451a80a1083e2d7c0fe83968143133404e8a35000e00941a68291013a2cfc2ea84cd146a06c406d8007004a078204ec4cd000e0094050841f013a2d7c1cb85bb03fa10e2050c007004a274c14c8ddd000e009409d829901420a1c12f8db501ae3862050c0db000e1334050825b0145078626481e08533001c06d83c1099a028401e429182560e3a12dc991000d036e0038025069a036c12d8291000246046da429184b6036c266869108ba372212dc007004a0d348c0825b0002001c26680a107f1096e00384cd0d221174050861f0c36408211dc61f1475055630e8e14822f045c0804017802e2c0a067c91f2012187c81040a38146402c30e9010818f1a1c24f86350d8100ee012803a815706f40df830b161a1592052c619210d01ae0088d68809f26fc75c40078cd6001a022c02b0bc60a641554007800e013c0228006809f0e1c0aa804f0b760d041778438809f00a411d40398a5e2162003c0070d2a00e435380a48073001c17b806b000e133458480390d2a152402790891e7e402c8748013033a1a9c2bd8581232a00cc3d5404f800e13345848039009e0c4c30e8f44809f001c34a86a7000e15ec8ca825d099a28d42408b090d2a00a401c804f002602ac31d8397073e0d6c41f91410c3a465c80840ab800e1334584800100723722027cff90002187484740078072001c027846f1bb9017e30c904e809f00e4003846f009e031c189858a809f001c055804f07ee033a027c03908de00a409d8fd90bb62c1c7ed834d0b0200cc157804f1f461914148404f88de00e42ed8b071fb6160415780330dd2017c027919504ba0c5411340cf899a00a4213813b0bb60fa42bf86e90932105c1d7860116c613f45ca824d04b60c5a055c007099a00a421380ab018e033c24c83ae819f00a400385db02760fa4266851b0afe0efc20580cf01a62d8c12d8b39062f03d405a40c787ee001a055c00708de176c01c85810066031c18b82af015600a41f4813b068a2d5c87f43459b920a4618a91728157001c18b871d08de2ad4266857f01560a4218bc0c7000e11bc2c0803300720d542378317068a4044014823f027609148814355807200ac34d8a3304ba066416e823f062e0d1623785db07d244020a9c7f91042054c5128226818f001c23780390501017e237805f1f75001e00388050072031c1b09050818f031c402835515620d121aac0c7014b20141a285bb0149031e0038039018e187482b40a5892e148c00280a4800f2014002800706aa0de42dd8ab1092e148c052c4cd01490de64028007068a0d5601c8e14800f001c40283610072360a003c805000e01ac1aa83a713ae0de430e8ff686f30e9c006861d068a2ac44788f6286ab18741d383551f5901ae01c8db4800f2014006806b000e0d841bc40a5814a10e21bcc61d0072386a035c80500d60d861d38005099a0d142dd8ab1092e10e42918a6509f22aec3598a1908ae0e5a1aac5e3068b0014266823b8a361944289841b047614bc53586b280d700e40358dc8818f133440280050d22273c46384390a4a02960528a6480d71874402800d0072031c847829100d616042f184cd0a36194428983ff073e10cc5fe876881b71b7424f80da86273bec0008eee817f0924355408d811a02fa104c2091bb10a665f68299081509060538dc480730d34120803885b337640098dae858f21f46d6421584c6276a104c0111ac5058e6fe80111aed038e6fd80111ae9029e008805f1ac102160e8820908f900e604280e302e600e426689cf00521a441a0852514ca10e40b18215014d00e61638039068a))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec5fe81ad05dd072645f8df0835b0e9c30b81ad0bce28843708a63036b443c09f9136835b039c6fa83a11c5106ae24285950359061e013811b030d069630c90ae833f1a1c1bc8ac4823707bc564869b14661f4c0e040ef869e0fcc5418881023500ae01580ef030738340bfc6191c09054e30e8de48283378c30b8de481f3185c7ac40f3855e144407c80f3044d03be077802b052104de0258e3281e70d540794117809638e2077c02b08de03bc089ce3301ff187471c40ef88de012a06bc6171c41030e30c89f880971864022c6171c7d00d6299895714f20402015c0351bb600d45778d7d01fe001c015904b000e076a015c3f7005603bc02283b301fe00ac0258581118a062416581eb03c60a0c39080d7114a0dac08b82f10b0e04bc03c873f0b6e08c2025c03305b200ac1a680c3000612bc42d884505560aa4201839f24ea044c287861f07a2012c81c41139f66414c3249030808b001c6ef802b01de011434280ff00560d34089858107ee49d40a0411385b200ac2f18033026e0bd40f78a33114220cc4248199042606ec39a8153095e044c4f68fb2822700cc00181ad10de08e408941538056178c15484950815044e2578869045611a2061c033000621bc3f8846920a6122c818404581fe054c2c083f7008a178c46281eb005606242d381e3069a49d42f180070986304408980c3066a045c52b415385b20fdc09bc033008a377425789ec81ff35f401585e3051608b407f8377164208b40f185e3005604dc14540ff800e377c07f81df170e08b450f81a481ff0b640ef80ff0b9e1ab207fc0ff206a05468318f7702772ff453f40ff88de379c01585e31bb237946f4888d02a1032601680331cc900d601a80c901fe3f1430d8fc881ff009c5148b10818f177406340c987ee03241fc83131fa903262378186815f175c3214035804e039c01a80c9015e03fc09d834d005649d4727819f01de097c74b8b87045a077c50f8e63034a00cc45d8ea0827704ec1a6802b24ea054c5c3846f045a077c50f81a51daa185c7674153805603bc12f8d6881ff0d34015927504063a6475a8b8708de08b40ef8a1f02fe069476340af81fe0d3c0578d6681ff009c07f854b24ea16f41b7802709d607bc06b8832826f1c8406b8abd0e1e0ae41bf40c9806a032409b81531bde11bc6fb86171be9054e0a98b87045a077c50f846f02fe060c0d2ca21045a078c0f585e300560a2c3b7824d00c2130c15c875f0e1e041a0c1c46f1c76185c71a417f8276058671086171c3d054e709861707ee385209bc1370bba047a09bc11f05ea07bc0e082c10ede0e5a08fce070c2e3812064c0c906ee097a077c17f04f9032606485dd04850326018800f048607bc01381ff01921a6a063c1ef03fe0bd43b78b54806b00d41d38083800e37fa01ac083006a031c01381ef001e1a6c51980c984ba06640a9800f2369031e00382428107009c1a8927505f9012630f8eae806b001c01a803705f63b82011c83d001b0be401180ef0019008e0068049078201f417d8581006e0d44011927503da070415381bd159601f41a88aa3121a075c54a820d03d2047c12e80c912421eba025c3e11d1d01260da807d05f200341e080070091003617c8083018e061c006904f0c2e4142006c07d06a222d40f68aa3054e06f4006804a8107020c06382f91231031e03e83a70649020e0d58161034a37740b081a50106004c03e8351004604dc0fb85dd15e6210c42a88a104ba066442482dd04721f9c39980c6826f05840d2805c81070be403e81c9000e0d4401181ed037a2b2c551890d152a020c09b842f089e060c6f741ab85f2061a0d2c9eb00fb264403e41178a4206ac08b4157a176185c85e407d83da0efc8e7838d15460be40ab8187037a2b2c011890d152a020c18d8afd1bbe07b41c68aa3001a06f40e188b5054e0be403e80a3034a443c30b91148147087405190de834b07b41c68aa3001a0c142dd81bd038622d4160883d10d606940118415079e1cdc28e83c904d60ce40c7825d106a184208cc1190c36187c899405d825201720abc83d05f21a7417c815706de07b41df8acb116a473c1c681bd15462434011808308060a9c0d282f901ce1e7c0eb820d03d2097409282270252206c6f783af07a9055e0ab883d05f21a720abc02303da0efc0de8acb071a2a8c4868083082a2a5418d83050b760e3c0ab8afd079e14741e483bf03da23148e78501071a06f445a82a715961e7c06f81d70aa6083447381e9016a0974240846b07b621ba0abc38f004607b41df81bd1596473c1c68aa3121a020c20a8a95063622d4160800d060a16ec0e182a7107a21ac0d28afd079e147439b83c91b6609ac19c818f0c2208e40ab87f722c608946ed426b84d61c4c570829b0d7d0f6e3de82271bb50e3e01181ed071e0efa1ead14900990e3e0de8acb071a2a8c4868083082a100c54a831b060a16ec57e838f079f0f6439e871f13290f36001813e878f12e43f043bf830a05860da8023071a49d40b0438d8b7a0c1205cc0b90a9a1c5a098c577026106160f6827315b20e340c2829b103d06d60f6802303820c1456581b4876f147c56643af874238421d6cbfd0a0901260248161825605821d5c32b015501ce039805682c3058454a832388aa0c8a024c12b06a245440b08a9508aa01242178527247d) (ReplayFast.packedGroup 6 0x15847148b791b45039e0d2803b01de0a6c05480eb00f61a5c2cb877f084247543e292450a0219dc073848108d621bc2b081db001e03b2073c01d069611ec28a86f1017a223a054c25f00f6031430c8d6f0ac202a471440c59aee1584007802d169638c203dc01d0b8a088c41c403b803a06945e481a5007601ec00e8b11053605cc19580c5070e039c126872f0c3a1864061803316e64472073cdab0e5e030c019800f1696297489140c587e60a64541403b80f600740d2829b028e2f2411685c502e60cac1ba8183070e00ec126872f0c3a1864061803301ce44ca01dc03b0e5e08c40aa40a9801e26f4459407b834a0a6c1a5805102fe02a403d80c5049a18640aa85610626090a062c01d16220d04062407b80a205ac0c7817702b208e417485a5037a070c12686190ac235bc019807a849b18646d140a985360694141817f003a2c44442834b05ba390c7188e39033a09340548e45140e0e7c90a83730c4a0fcc18a40a982d6063c0ac8dab015235da126ce311c8611bc25184a9049a0da472286fb097229d4226854684ef108434f424d8d1e05dc511824d0bb209dc5768a9b0a890a0e00e8b11045a0a0c062805102fe0c6c0aa84b90c3215846d1830b1add0c6e16e8e45062b35dc6d5831389720c2e0078a9c82ff11bc706846f02fd0c168d68a5e83e307c40de42f7a2a23cea17ac2b11c35039e00780e685e3188430d911285df186c31090d0834b0ac40da419b834a42da01dc00f1aed009626880250bbe066c01d807885db3cd45118f3085bb2f246c840ad81f6040c056809f06860342145c24905150abe2e6801d055d011600e834b008a45443e742d98b9a00741b28249055f0b7458c428b941e08d2140c28b050109c62e68857003a09240b881cb06ca2c6400b823d04e2018214dc8d704e50116031827305360b6402282ae85c310842d28664855f0b8415786191bd63914706890f1c4d0abe17086190c360aba170c5cd02e60b82022c2d90536018c139817305da0a0430c85cd0d2e1f6c02242ed8b9a0b8600e836504922c6400b82dd847a0c82140c93912f60a04109897085b30a6c03182730c32186c02580631c3617642e68857003a08a415d824d07da050c46682e111c613f4130824f0b4a26dc33042afa206439485b806920ad0a6e031829b04e50aae29582bf02050a6e30c829a855316944b5829d8382072c15f80608537186c30b8e1b1c7e0a460d485cd10ae169411482bb04460fb40e589b708420b3a145c4ab060625ec31b82590c12081c36042118b320842141ca6706e90a0612c89a084fb01f47d2427980c609ca015c14d0055008e0118088801b003404441a983520c7a03ec07d011108ae474822a815711bc2e4801d0c6e12ac5d3831101120cac3cc83f306fa02aa0c7c18f15ad071616281c502b9022e1e085010a1e1604165808b118907b613185ef1416206c433884d03da45ca139c0891b5a0c2c03a827884d7122c48d425f8b3210841be41439072050c90a424d8bb21dfc1b6422d8d1e2e42111c01d07da0fc42ce87a500f1071657585a4832f1a240e241958a020f420c7c17703a5061e37a86951222212c3a986b2819b2ff41154089830e0e0c0138273163a03342dd82370466088c0de8089031d03361398027032e0654066860b163a08b2123c02f1dbd090e2128d6e844709cc0138223053a0332118c13f000600b4061422d84461b42020cc1d080601041eb422b908a21443c7422784963f6210ed2211775080e1768314830f00ac0c340c38186279476941ff8b5e0f648ea8421072907de1f2810483db22b415383c683d7000c42883a116ee1e5482e84b920e107a6019802d1cc5075e8788aa91d75042e019810a81cf000c0eb40af815e185c07341e3a0d2185c83741db9ade18646bb41d790a2091a0e4d0730c3241aa0a9c1531bd5031e79386191e3d00ae01580c6836b386c0d6c6191c25055672286191c6d031e06381548357234471341558096044a0a4c61d1c6500ae0a4802a81772eac05d414983be23140f7805c82530bdc2df410b805a398207cc3851bb903ce58085aa81cf416c1cd906a815f41741cd9070805700ac06381408057009c0158013015e039c08d8df6815f292c073861f050100ae01580af0b0203cc6bc802d16ca3572079c0f3074e046c4e140f3823603cc0a489c481e7046c6d280e70c3a103c1bd8dab1b32367c4648da7183a288449740af815e03cc01980371b0503ce057802f00662d946ad40af81f202bc15791b51042089c310825d0d360552057c0f90056046c057861d1b1502be08d837b17fa22ec07981c50c3a37dc71d88bf015e38aa079d1b510421e9c3b18bfd10de046c30e80f31c4103e607c83cb023604a470a40f98056046c085814901f23d7a0a4c11b074e06ac7a48003117604fc7ad8f5d144205247a688bf1e4106ae07388bb0c2e3c7c00188bf1b0e28846c6410b805606ac08d8e3f11762ff41b084af02161eb4721410b9176039c0d6810b0c2e1b82085c34f1c4e390c09f810b1c8906b645f8dfc83570e9c45d811b035617842eb81ad17fa039c0da88bf1c5506d6849813f214d06b65fe82ef073e06d430b81ac836b06d470e813f1c5d06d645f81c9027e37ea0d6c303036906ae8da882117fa046c0d581ad01ce075c51086d483af38ac45f8df6835b)) (q (ReplayFast.packedGroup 6 0x5ee6c0811d1acd0596245815987421542034d0eb00d243b20abc9df14d2253a0a1c1430d5d051e1828b76828718f43b0883e82671a2c2ec8996825f0e842ec8775025e097416f86ef095e1be44e68876825f05ec3d087fd095e1cb432741238b9604ca04eca0b03da21442db809c8173171c42b8993035200ec05c8685127225ec12c81cb05c606644bf81e1024604bc59381c107121d140ec85fb13d214040bc848110062b4423590771e5642ec48d8ea8824706a42e38857132602e449c81cb05c6078412c897f12f6066401d81230d0a006c0a1834f038217e442a81d9028e05e4401869d121e05920a1c6850b8e03e408c89df100222b40a180a2828f37ec4ef8801115a050c6f840b98b8e215c4c981a90076036c0568061058202e40a38159038207ec0ec807b12de1f441318a0102fa200c8cc815702c3004453f89bd11b63b9a0acc5c7015a04bc03041478352171c42b80ad00c202e416080db132600ec0a381c103f6076403d815902c2243c131817d100605966cf88db1ad505862e389930076038c07781611eae185c7ae4161892244dc09d8f9882b300ec0ac890f16f5056601d90a70c2e42820a3c1a90b8e215c056806101b603e402e40b98582006c3458b370ef21d14489873f05e602e20a1c2630f6e12e4240898a8267098c3db84b9013a1204458898a824725ec0d382590d0a06a42e385d30e0e048c552877500c209ec37741238d0a174c4d58707094a2a9403087790e4e1bbc26c821a823b00440d8407b8a66255c4698be9086e16142cb8a8480d3122c3db403b80760004034886d0b9a0a6a034c0690076000414d406985d600741a59151007604cc3a8806902e601ec091811d023d04ce03480f11bfd01ee01d85cd00d206a442b80ad01b6018403d812f86de03e616085d10ef607cc33080eb0cea10c42cb8577163d01a646b806881df445c30b911081b7215c0d480ad06920772062cf110c363c2a034c1730076000413980c501de048c03480db01f103be34280ef026501a6062803b000209cc0b98069024714cc091837080d305cc00e803b000209cc2e680c510ae06240e58143025e0ab40348174828723141a5868b0e760dc40fc84e712bd04ce255814481df173407740c58076000413985cd13260312077c4ab060625ec12c89e2818b00ec000827301de031406d81730282047615d81cb0b9a215c0a140ef8076000413980c5023a04cc15d81cb045206342e6885702e603bc0b0814383f6093c15740ef8076000413982bb039608a41f6801d0b9a215c0348e370c2e38f40fd80ef049e23340a1859d09fa02d209cc68b0b2e14a43bb8914826700ec000827302e6031408e8adf0d16173400e822905760b0c1f6818d02262c6419082a3052a2a8437887770b39044e1278112823b0d2c01d800104e6173408e81390e7604cc06d8d7d1bbe37a44e384b9109a2eac3f88d96827300ec000827301b60492099c03b000209cc06d8ddc823b047430d803b000209cc02e8e1f069600ec2e6873b00d238da08ec03b000209cc08e812f9c3201a4707411d8076000413985cd06961cec02e4113822605b410681b28227072c4db82e31225042625780d081b71a4c14540c58076000413981a90b9a007442b827100f6042408983b1018a2054254859d000209cc2e680ad00c21df41a58b3705820eec58f895902ca16ec07580da818b00ec08483b10b9a0312089c03b000209cc2e6885703520424056806105820d2c59b807b088e0a2425184a906d625a41fe84790a6e044a084c34b0d0a0c0c084897a82271d0c22c928081d7169433340db814604940348118818b215c0d480ad00c20b045f0847906321d0203dc5cd10ae06a411483f1057601ec0e589b70a520b8c58f40b385de066a022c0db21cd00ee46b803b000e065c059861b0076001c0cb81b4807705cc01d8281069600748a88044815317642be86f0808b00ec054814d008a02ce09c8e12815b072c0d38a08815300ec0a680451c3e00ec0a6804501520bac70240a9807603ac11482bb0226072c1f682c30b9a215c00e837b015203140a18437119a167427e91d50f8e0984059806101ee03d459280ac818b215c062852b025e0184081824f01ba26bc06840a98076007411483f301d605cc15d811306f60b640e583f10586173442b811d055e093c4db8061164a02a425188228227044c091c22907da173442b801d04be0aa4466859d0f8d044e00e822907e60fb41f885cd01de050c466859d151103be237822907da0aec47185cd10ae166421083bd23aa111c280857909020b84332846b049e076443389a7163103ae01d814d008a0a4408940c582660aaa055d0c10c3242ea01dc1ab034a0a6c00e834b0076454431b858307e20c0c22085c90956048c5d88311003a05cc05580c5077a166427e84fb021e09a436082e904a6039c1d5843723aa02cc07b80f504fe0342073c5a5166606f2062c0ab06060e7c2e484ab17620c4400e817300f61e9406283ab06fa100c073880d1c19039e39780c3005a003c60e40c58c6e160c2e484ab17620c44181842104be17448ea833d0af2199c32f81e70b4a145412b403b869600748a8803a81530e7437886970bca0e2201dc03b034a0a6c07780a90e5e030c016800f155a012c1f140a9834a03bc14d80a901ce031430c8d6f001e) (q (ReplayFast.packedGroup 6 0xd3c018803b03522cdc0fd82e3136e01ec0e081d9015e1a144bd825910121d140cc85fb0a0205e4361806d100502be0578e85208241143208f72815f02bc8348f111d1a07747bc40af815e185c74740af815e03b630b8f12815f004430b80af1ef50366089803101da03e42e380d903a206f40fa812481f3264c06d80d981f2036430d8e8d16a2417a07cd03d209a413c74383e5148e1a8420184b9024a41540fa814a81db044c01880f91bba03b42e385cb017203640e881890c36048482f40b98172186c8208d6f025e417a07cc1130062264c01d80f9023e186c820905f1e223a34354812f8812291a08fc993207a3c2c826904f0a323a1a07cc857035202b403080f90249044e01880f380763762076c61b1e21035e6f383a1140a12e46f440d3a0c241bc74783a1002203ca05cc3df07c235ba042c1e9048e393a03fc5c70036064c8da879b0472200c48281710332070c4ef90f503ee3afa018c66b006100a601489d8806301fc0188e0080ff00c407880310172006c01d8173008e01fc34285cb135224e44bd8259028a215c0e58035090242bc753891b00220f94794836f101e00845fa84af03f60cfc06e80d280ff006c0b9807f132616e48a8897704ba098c6ff80851c1501fe023801b00fe433475690af091600445e4850301da3cba03fc01b007605cc03f8035023e006c09e407fa1663a9c1b7848b123623d403f8f288147431c86190ad1d56122c5e4891b1e5901a601a897a808f00ec6f640318146011c4d48031025e01a2051c04712f606644d48685006202e400d803b02e6051401a84812106436c75a80d70022048c24d826321c5011e018801b008e028c089861f0286264c2a581d10d9a16e40de895d22a2098c0a38169049e16940ad414782e6066410681f90c36048c8884143808e028c097c0310226186c5a88ec281df460c4ef40a38062006c0b9812f0286264c2a581d10b7205a40de915112ee093c12e82630b4a028c04280ee8287011c08983a10062006c7078bc91c3e35ac5548d84827b04f45608169037a093c2d2413d8036072c0e781fb049e03740b788111651035e06b90dd221a2f240a38f46825f011c08980310172006c0b98199025e264c0e886cd0b7208344ae81bd22a2098c0fc81231c4904be0cc83a1007605cc01a90dd025e185c0918e20806b08340d98035047904be871815721c1048e345812e822700c405c8e1c80d300ec6f84047807637c4018c0b90062011a01ac2cb006900c600d868504b2048c4bd8199135201a40cb803116a2186c30f8ecd025e3b42018c61b1d920044018867d0c3e44741999120820b0b8c0f040e7804204f2034c1730d0a0514240801b04b2048c49c81cb12f626a42e58069020a039c00d813300760fec75f90f5022623d47a1807f02e904ce87691211d96246c0994105807605cc84680e78bf2018a034c1730d0a0514240897b033224e40e581c30b96215c12c89a9003600ec03483fb02fe039c1d0812f020a05d475c90f10022050c1ad41758742185c79f8ebb22a20f942de83b90bd504161d0814703ad039e8738eb707ca0274016802f1e7636748a882cb11da23cc0f0821f04de23ba04ec011020a1e6a034c9a5179201ec031c23d0365011e02380b90036018c03480e7013a05d209cc5b922a1039e03480e709720d9c30d88c3223d039e30d912080d300ec034813901ce17bc40d91730c3608ec1538bf51e3d04e601d840901ce0c0430d909e81cf00ec6fd40698c36426a031c0b9008e006c0738069013a018c09c8bc91b1d04e687a90ff1e86122c01084b7136223d408c807f91c23672031c01b00d202741d0803b00c6044c09c81d10d9a25dc03f825d1c6e390430b8a051c7a12bc0ff859901be236209cc3a11c6e038c55481651db1044e0d3897704c63862034c01b022604cc03485b905ed04ce5e4890f1e9d044e089897704c638ba089c063036a243c890912b04d63b2a073c047007601be6f7890f1bf5011e05c801b01ce011c0378113132607442dc818922a218b4090c3a10c362cb471a8da3109a2eac3cb411380de011c5a882fc80df011c00d8173022616e48a881330a960744366812100de02160e881bd03121b3400d8139010901be1d08e131c2e185c502806f1c2904ce00d8047022616e48a881331556360c0b28d8c8267011c089801b0b72069c40881331ade38d4008816482672c441d08617155235cc6b8848b02660d5c10241138d16006c0b989930226264c01d81730306069c6c1418390ae264c345801b069e060a0d3cd690a32384a023c047034d044e010811302de0c8409ec2a104de04f20d3c03b034e079c2a581211c2238a41d4887483cf006c2dc9151036a20446d08d6d1c5a361c0eec011027506d687390eb1d6e09ac79d41a78036264c1dc81a7179245448738eb707f60ebc1f288f6834f35b47168d8704d638a20cdd0e71d6e2aa479d40e781ce065e01d83b4827b1b8c11e40e78172006c0b981970b7245440bf81391022039c2a581d10d9a04840de8085891a0ea4107808503f2016c0f28395013e131406840e78b72204400d8b110b6a00ec6fa86171bee04f43ba813308260974137895d039e039a099c21905be04cc06084f0832f1a2c05c801b007605cc4c9885702fe0d3c5e481838e7601ec0898b2901ba0c820bfc03b1bdd) (ReplayFast.packedGroup 6 0x1a203fc36714ee0584061407b80d600c4556890f02a9010e018807b019a020c059801b02e205bc1098017006200ec0b9804300fe0cb40d482a30542267c36080b10b7612942ac80d306520f5c1db89470b36043c32f40d3815e07e406b4083819a00c404180b2819b006c03d816f002e215c03580310076033406c80db055206a415080b70902034c10481c9013e1ac206dc0310079036600d817102de005c42b80310076010c06c82a903520a8c3608481155a0f043db80e302b204ca06cc173003605c40b78213007602bc03f832d054207e405880d781ee0702066c01b00f605bc00b806b006200ec06681a9054202dc240808301a6035c146804481a71edc0718b451c31020e03d8082819b01ec42b80310036020c048407b8036215c1278031012200c403d40c9844a20843de91b502c229fc0648e5c8197032c0d78d9c817f05e43b68802815f47541ec8be9148a165c21b409ba0821864824406b803601ac05781390036005c0b78857017e08f44bf834903820c3404d40bf90ae006c0b7801701ce0282057c06b049e09541a480af02ce06f2057c24f00d609541a48031015e264c0e082cd061a021e043832312a502be127825501430d24038c29d037901ae01d817300e201ac2da85b70b96171c036c01b0142079403640ad81ba2ca2054c01b03ca01b4196833501ba0b345ac8b28814309bc06e80b708920602036c1b302d2073c4db806104f62bb2035c0710062006c0b9801702de05c442b8213006a01ac594823d00c625fc2e9806d007a16943c080eb0cc2114c302843104f602a2036c5d316222c9c59280c10de2181403685a50cc101b6036872e80d705cc018801b02e200d40b7819910ae005c01d80830122162c01e80b303520a8414a85d9016e060422484810b522674471835f03b205e440191bd24b2027c596806b06b5027e1d783a10c4238c2041c857003605c40b78017007601fc1508295016e02c40c085590b521a045228c0d07b101fe00d816f0332215c00b803112fe0aa415f872f0186070400881d902f226f440140718062093c12a807100fe059c4b2803c80ff01c412a824f047200c400d803b1326024404e809f0b1600f405985a5010601fc0dc8096813f00ec01889930036093c12a8091047202b403085d3013a162c01e80b30b4a1e0407586610cea10c42c2827b063a0a9c04b409d80d618840b1409785ae367452d8821044a017a048c2a90079020e2d282cd00c2072c0dd407f8b4a17643c080eb128a1982038c255049e096411c803100e216d42db85c702ce06fc0de82a703b2169403f825d02fa20048b18225155901fe18b830e80e3264c12c803100e201ee127825500362c4416981cb00c22c944c982a9025a0afc39780c3020603ec008802d0a02027c06884af248d01c62b0806d80da18640ed826b1c8501b60ed8e3503ba368a027c501013e042423640498022359a01ac25912f624e42e5801b0d06053c01a404780360cdc19a825503aa235201ac321028a0a8c100402195ba008412d8115026214d2018c031074e00c405f8031006a001c0788031010600d6023809d006a0e1401885c70b96006c027854b03a225dc0de82630c3e186c024805d0b4a093c0b48199024638da024d11d00924482027c5c70c3635bc5a88e28806b37740188047006a25dc13185cb0b8e017470c8049899e09d201ac031013a012434882fb1b3a00d46b44049808e171c70840478062001c03d8ddb00f600c40038047009e025c6c08031000e0bec4c98a530192020c02486391ace0f84018800706a201b40384049800e03240b985e5009215bc048404f808e01ec01882fb1326001c1a8801b01b62cdc0278f291e6a06bc131817a809f00c44fa804700f60bec4c98a53000e0324027804907c2187c03681c6808f01ec0188007008d01ee018807b00fe37740508097015e10246be40af9326358c1f08a471bc10286018807b00fe377417d89930d2227d406d81fd000e101c30d861f1ef202bc747407f81e601ee01882fb1326027403f807b012e06bc0508aab1266361a050c03105f61a440038409019a24bc596884722aa02846ae40cd8c3635bc057c01107c223a4202885b032901ee01882fb13260d4400d89f501b62cdc0d780af0c3e3d7403d8e5a815f187c30d913304c60474766407f813a00c417d89930d223674027809700fe394c01a8f3a80ff00c417d8d9d13261a44708806b0199013e01882fb1b3a264c1a8801b13ea036c59b80cb009e394c7a1801104c601fa027c11904c60474027409d832e05fa04bc351012d01ee1f0806d8022006c10a8245038608e404e4035802208aa018ca2f006a00c46ef4035945e00d2034c00314fe078a01ac66b003603645e480d9022600c401a8ddb1022171c2e5803b00d205040e881bd0d9a152c00d81ff0b4a166407087c7049e1234276816916d20342034c06d002201a48348f1102763de2036ce4d1cc23a44104813a80d300440348f0f02ca3c52034c3e50022042c0728150806b006c06c803b02e6264c03680690062044c00d80d913262c44169806d0396215c0b9803b006a07ec057818300f502be8208617208501ee01d807b015e3c44746905f021600440f540359326006c127803502dd02be01d807b01da042c30b80d280db006c08980d916220b4c0e588571326)))) (q (q (ReplayFast.packedGroup 6 0x89c7e2400b837a199410b800a803f070410591d507e60fc43d4837f020e1974590883b151e07e4012801e8057010c01e883d0055010e0a6800d007b373c30b8dd0806b00d476d802d1cbd00d60178a9880631a3c511823705661f2c2ec81770252104c33c402189161f9200fc683172200c4341822907da007c2e5834500420944033403184520fb410382110576073c0e582c3003e172c01883bd04a248544db80610d6a2c9437840318d06172c0b883210e16267a010c0210053072c106816c804300840e78104804307c40b8401792ae234c29982cb118a19741bf40078a4628c2001c003000e0b541248ae506a2006c1b280170125002636d8128800f000c1a8801b22a2008412783350012171c00183510062006c0b98007006a00f42c540078012008412783350b8e000c00383510062006c01d8173006a00a401ec889015900a6059807f013a027c40b81a7033500860b9803b0062000c00485b50b6e172c2e3802100520d4401a815300861bd442586a508020ca42cd84590cc6197c2d2884f04aa02a2010c0310ac200a400481730062171c0018351006a172c2db803b007a008403891b5159e239437a825d073a24ac6fd4021806200240b985c700060d4401a8029007a171c2e58003006216dc0ed86f500220e748da8acf11ca00840aa403d805a00cc6b786191cd100a600480310006017c444807b0079008612e892a801300240188aac801300840148031008e002401d807e808f215c01880210ace00ec0048993010a05cc00d8047064208e404380710b4a025a023c857039601844db8003003600c401d8087164a2c441a885d10b4a170407581c108261084186804708ea11c406081cd07b1011e06880df10962c1403c40218012000c018803b00920084249806d00fd0026004805680170f5c03482ce8013002c004802995f201aa004c993001205cc00d83210016000c42b80310ace072c4db8061164a00a4023406988b21992014c4cf0ee60b44378400b8006002442b800706a200c400d803b00d2002c014824f004205bc2408493033201b4059803d013a027c5c7835b01de020a036ca9f150e09dc003832e8013002402bc0310ac1012600d8857006200a40014009803600c40018857035200a40048993008f00c40aa81db002223c46d186191b5500a6003809105520cba004c351024d000e00d8049001200c401d8173000616e42e38035005237c201ac1d116b249d402381bd0aca01cc0344029800600a400d81388053000c018803b0012376402b807f0076021401885c71bb2172c2db85b502e60f0401480c7012a01c44de8acf104201b4054803480af00ec004803100ae01fa036c23902ce15c2010c01b0041015e001801b07ce0f04001817300be00ec00485c70b9616dc2da8031018e02540388087005a01ec567824f00da00d603780628043093c2b140039326000c018802110ae015a010c0310006008400d8bc900070024018803b000601fc237808680070024018803b006a00ec0048031000601fe1a380a4800700ec004800310ae00c40388567010e021442b806b00fe169411c809794261c32043c8b9213a18748514003800600ec0048df08007006c018803b00120d1c0528035142a00ec0188009068e000c0524035a076186481b4003807600c4004801b00e2031c04a802d159e05cc58882d3000600d40aa407182c6013e30c8df4800700b442b801b007619f400181b1228221bc12e804f02de06640bc81d900e2037405b80b1010e060204acea50c323a72027c01b16220b4c0e58857049e0aa40308071073204b402780948093092400b8365009216dc2dc82350466024e15980bd1651015e0358056801300c400481aa810f15642d48681148a03d41ec40498036092400b804880f7169403840098cd6006c004824900f6005e00b81d10b6e2c5a03dc00904920d9400d807b0b6e08d415e82b316522a040f2806080f70024024c36500d62d0a004c01b001204e44c9804900d6215c004803100af159c0e5805680d7006c127823d02dd015e1a48061026a021a024c009003601240e8805700d616e48b581bc80d7074400d81110126215c57c83ee8093006c0048139001200c4024802190ae006c010812b010e02840db8afa8093215c00d800900d600c40b9834f00a2028412781a902de17940cc82a10b8202dc0588697090212942ac83c923aa140407b81c103b202fa004c03102e600242e3807b00920744023856680f70124034c1d100ae0bfc3ac81bc809300c402480b30092002403585c7006201a406280b91bb901a604f8a030105012603d806b1bb60124018858900c62b3c01681da80c7436430c90ce80bf073c15b4043851a017a004c85700d600c400d803b02e6010c034801702de05c4109823d00c2018c03f809d0012032c556889b02a9002634b803d0b4a17442e08009136e07040758309061a2dc406a407f80362ca406f80970aa601fc3a49188812f02bc1ec91d5031a108434f918880ff154c8c487051566166c2bb8af080d3010c01880690166093c11c8857006200ec4c9809d007a1694509807e81070b2470c407f812e162a034c03100d6096434b824f0472010c42b801b00760f041c4899300f6012403486390b4a17440e080a3054e03241d2904520921ae43a740698fa201fc7b98f090066) (q (ReplayFast.packedGroup 6 0x419a81a100ba046c2ee8ac903de2b0c002819103a20a4c14b8b28807f0ae43d940218002000c0104001808a000401f8041001a259c0158fa280830224067403f807e0104139403f8c3e00340208fa8801b01f441e803f00190116000802100870be40444021850e3722000c001004236d2020c967006b0004015402380460614044402180060ac400081a2803300040098015807637f2008c011007617742ed8dc7008201442ec85dd1baa010c00880410042005400c85d90bba16ec0238035079a003c6b04035806a186402240478bba35ea022c02d0bf23a02021c0110082006401085dd002a17648128e7b001e0f3401680511e0101062ee804d1b91008601085dd1b59008601085dd006f373c30c8dd6804b108429591d4804301342ee8dc9002217642dd85b50ea20aec2fc81cb039e01ac0fd40158bba372c01d8011802a008400880031f7a000484c86192121005601085d91bf6008400885db006e00540018fb90002420200ac037004200440018041002a00947e14041806e008400880011bf900de010804e802b00840088003002a3eea010c5d1006e38742ec85db0042004401b85bd0082010c00080ab08b60e840ce86bb0ff61204428884511162e642fb804521c61b3c3fa4043806e00440018db68083000c00989750f3e09ca01bc0110006176401b8041002636fa020c0370022000c2ec804104e601441c840418022000402080370bb21744021804707421fec4598851108a0e0459791b5078a3862023d12f0c4243b2021c011008200dc2ec85d108b638ba020c0370022000c2ed85d91f9e000403140378022000c2ed8041008e010c000807504e63f140fa8967118a3ec42c08037159d010e02080430bb602ca023c0131b65010e01080110082014400182730bb617440218e03008e097423b809a808f004c3fd88450bb217442dd85b50f72270411c81c3037e06f432d83d723aa0f741ae848113d21b1415286df05ca02d2021c01304c6232c70140418022008425c80410742282c439884709021fcc3968043008b014c0ce82390bee1be44f440438082282c4268bab10a212e400880030bba09cc02881f50406000c462858106ce1fc415a40418022000c2e885bb0082000403a82731fa22fd44b3808b054e18a47da40418ba20044001804104e63f9c02886211fa101062dd85d10022004c02086a700861864022890f20bd011600980430c420112021d065121e2b3c04090ee8083174425c80411f2a010c877808113d9010e028839b1ea1010630c85d11f22186431085d10972016470880511e95009600182730b762fd40458967054e18a47d740158022000c02882728023009402180210bb217742dd8047008200447b385f9200218647fe40118bba17642e885bb00a200447818edb1dfe1a9c2fc8ef71e0a092c24084b90b7616d42868015104222bc39587310da6214c11240118bb217442ee8639002214042dd8049002a0b9c81285f90c3240b2024c5bb112240642fc8619203d005625c8ae3141500462ec85d10bba0f648ea83dd0806108432d81bd002a00440538a408023407473c84b90022107200ac3d9002a0e5402a88628083011c02b8043004217642e885dd0b6a014402f901d1e060e8401980410022004c0248e7e80bf35ec25c86990736220c4748013136609e202bc047008600842ec85dd1ffe014477c839b058e26a41204047808617642e885dd008e015c026900f200e367425c900900be07040df8a0b0d42213405d8e7480bf0b2c30c9010809b177414340478bb2177402180210ba237142dd8dc90c36011c1d09018808f186c2879019204a12e4125846d0902219c432914922aa05140268fa707861d52021c5dd1ff6008402380430bba176c8018ffb0ba2404c1d085d90b76014477e804100663da42fc90150c32405a021c5dd00864012023c011002639dc4d4827c8087177430d90148043008402185dd1b95010e0108043008e015e2ee8dc4808f17742e8804700ae09946e640578bb217746ea4049932636b2023c5dd0b6a011c00880131cfa264c7d540478bb2177481585d120360e84505884722aa0d641ee8047050a4032023c5d90bba40ac14f83d680870084012c5db0bba371a010c021000636c400080211bfa013c010c5d10006176c0108025217e44247ef80012236116c31090e0804b00842ed8e09000617642e885dd004a010c02382731fe63fd425c8a0b00ea21347eb8bab03ea1fc404740478002390a021c0031fc6000489640259c5a000c2dd80250c421864021819d056a243c7eb40439416211c3f984b90742000c43f87a1056a09740298239046641a2012c0031fe6116c31090fe8043010c023848b004a004c0ce8021074223741c5883f03860b6a010c19d0026176c2ec8b4f0092008452c88c92169008624585db0bb216ec2da863900ae42d482386a716ea0eb401082ec80af2d042ed85bb00ae1a9c6ed40578bb637fc24585db0ba224bc1d680211b0101260008e0c804b000c2ed8db3000609cc24585db0bb216f41d08a0509721e7c0af80250c42138c7fb88e11ec10096245800302ca0092023c0030086011c0248db708b6383a024c0030bb63f1c00080aa808f000c03282f08087174470e85db0ba2380c2e885d91c5e174402180031b71010e25c801309162d142748e10804b) (ReplayFast.packedGroup 5 0x47068003000a0004139801506a6004c00780259bfa22f4718401f803a0034237834f000a09cc000801f004600946c881db1c1a0f9445e8e310ba200a4713800f155a062c721813b091636ac2c88a7102ba08e441f81d9137608ba014c00d00020074002827308de383445e8e310ba2364401686431c86008445d8dea804b008c0008e38804700040ed8005001a11bc30c801d003e0d3c1398001004600447028e1f1b1222f471480271bc6062c71a828f0276122c6d180250c4a05ac0ae82c5070e055442782e9097203a4117846704ba1b5c4334027869e232448786e11c6a043471b40238c3200342378e05004e0074002800d003e09cc45e80070002008c6d18e2907462a7c444852f15622a1c0aa8413033e2e5413180791c6a0454582823f020212bc15386d710360882013c01d000a0034237801f04e6381445e8001005e008c5c088bb0dc213fc0aa402380022ab4714802180621a5442c8331011a061a00fc03b009e00560008014803b007430c800504e6000401180191bad00760118dcf000a09cc009801b807637d200bc8f11c89003600686190291003e48788c91c8a2cf4721400d8002045a002c0050002014402580ff0002014409b4005834a00060028001001a0222000c005004e276400040058002001401e800f0002005c00e81bf03822d640e785a50036093c056401d800201441608005002e11bc007834f074e00444048dcb1b2a371c6bd8dd3003a17342e38dc51b9a04ec13280a71baa07fc2628392803b006c15c899312d600a403582e280171194005400f8002001400782731f4e185c0288fa8801f00040ef801d000a003c8ea83a712ce0084015846f0eea0144008865d03820a9c0008005074e259c6e58d951b86371c6bd8dd5027e0e6c3de801322d200fa007c001003a1ce40e0852d0a66140400289670042372c015846f0eea014432e83d71b2a371c6bd8dd500662d9c007887d07e6358200ec01f000206fc1538819000a008401587eb04e600d40208dcf1b8a00746b084891b85007600e81bd07e62a0c03b805a808300d400083a7002200fe0028dc5105a374a01ac7eb0002062401a8013031200040028819074e373c01f8dca803f000400283a712ce00840158051002e09cc6e7801f1b8a004c6e58035007f164c53f8f6517fa3bda01ac01308de00141a78d951b8e35ec6e98bfd10aa22fc6e6401f874e0044028801d003e20b42db85c513de06dc222401f90720fb401a91d5003e10840db8223166500d61f6852907a6088c58d402b806a3ea2010c00112ce001431c861700563e9a002c00300e900060108001060e001401f8362800b))) (q (ReplayFast.packedGroup 3 0xc0028d89001e387c13988bb006603f46d14015869e1a5401c857b13a213cc0e984bf04ce0342007c00f00060014006846f00121864139801d1c0a38a4008c8bd0035003e001800d08c200441a780150316003c0048619000a007471a803b004637d436d84eb027602646d18791038900562f380090c32000c006846f000a09cc6f18e050076009c6fa400f800a00042b0400980060014006846f000209cc01d8d91003238340128013001e389c01080fd001237ac00b8daa801f004c1a78003000a003427586db01321e44000846f1c1a09cc00c8d91001e37ac0c78e45073607146d540138006007a007c00d08de) (q (ReplayFast.packedGroup 2 0x2b240f780050382166c210833b0439001e0068007000600040028009800200da002c0430bba2b240f781c10676002c59389b704da0c9a001c003003a000c0028273001e003423780090c320044702400f801e002430c800d000a000400986db1c52174470f8643002e2ab442c80150d65005e00486191c6a) (ReplayFast.packedGroup 0 0x80030c4206b2000c00105ea000e0018009000e000403e8307001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37837 : (runProg 6 (evenMask 217) (s37837,get4 s37837 0) p37837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h57 h68 h69 h74 h75 h85 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7596,(R u1 Z4 1)⟩,⟨(R u32 Z1215 32),Z5263,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1976 u118 118),(R (R Z5996 u4 4) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2670,(R (R Z6849 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R Z348 u69 69),Z3763,Z7740,(R Z348 u69 69)⟩,⟨(R u32 Z1414 32),Z5413,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨(R Z2892 u118 118),Z6970,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4676,Z7816,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5686,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R Z6583 u118 118),Z2295,Z2295⟩,⟨Z3075,(R Z7102 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z968,Z5068,Z968,Z968⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5806,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6739 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3255,Z7455,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3560,(R Z7623 u118 118),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5293,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,(R (R Z6028 u4 4) u68 68),Z2017,Z2017⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z6865 u4 4) u68 68),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3832,(R Z7761 u118 118),(R u74 Z498 74)⟩,⟨(R u96 Z1456 96),Z5507,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,Z6388,Z2176,Z2176⟩,⟨Z2965,Z6998,Z2965,Z2965⟩⟩,⟨⟨Z738,Z4780,(R Z7835 u118 118),Z738⟩,⟨(R u32 Z1628 32),Z5711,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2331,Z6624,Z2331,Z2331⟩,⟨Z3108,Z7133,Z3108,Z3108⟩⟩,⟨⟨Z1017,Z5137,Z1017,Z1017⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R (R Z6787 u4 4) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z262,Z3637,(R Z7700 u118 118),Z262⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨(R u48 Z2039 48),Z6096,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,(R (R Z6881 u4 4) u68 68),Z2795,Z2795⟩⟩,⟨⟨(R u75 Z547 75),Z3866,Z7781,(R u75 Z547 75)⟩,⟨(R u85 Z1507 85),Z5563,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2223,Z6446,Z2223,Z2223⟩,⟨Z2995,Z7016,Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5744,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),(R Z6678 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3155 u117 117),Z7149,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5167,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6805 u4 4) u68 68),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3384,Z7529,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z299,Z3677,Z7719,Z299⟩,⟨Z1371,Z5379,Z1371,Z1371⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨(R Z2835 u117 117),Z6935,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R u74 Z607 74),Z4152,Z7800,(R u74 Z607 74)⟩,⟨(R u96 Z1546 96),Z5647,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6532,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3035,Z7073,Z3035,Z3035⟩⟩,⟨⟨Z924,Z5001,Z924,Z924⟩,⟨Z1750,Z5774,Z1750,Z1750⟩,⟨(R u48 Z2402 48),(R (R Z6718 u4 4) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3206 u118 118),Z7409,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z1172 u21 21),Z5230,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1931,(R (R Z5956 u4 4) u68 68),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z6833 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3447,Z7553,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R Z7607 u118 118),(R u65 Z27 65)⟩,⟨(R u32 Z1221 32),Z5267,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,(R (R Z6004 u4 4) u68 68),Z1990,Z1990⟩,⟨Z2674,(R (R Z6853 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨Z356,Z3799,Z7744,Z356⟩,⟨(R u32 Z1425 32),Z5417,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2142,Z6328,Z2142,Z2142⟩,⟨(R u113 Z2928 113),Z6985,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4751,Z7820,(R Z692 u10 10)⟩,⟨(R u96 Z1599 96),Z5695,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2308,Z6596,Z2308,Z2308⟩,⟨Z3081,Z7119,Z3081,Z3081⟩⟩,⟨⟨Z979,Z5072,Z979,Z979⟩,⟨Z1797,Z5813,Z1797,Z1797⟩,⟨(R u48 Z2457 48),(R (R (R Z6743 u4 4) u68 68) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3264,Z7459,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3572,Z7629,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1281,Z5305,Z1281,Z1281⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨(R u53 Z2738 53),(R (R (R Z6869 u4 4) u68 68) u118 118),(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u74 Z502 74),Z3852,Z7765,(R u74 Z502 74)⟩,⟨Z1472,Z5524,Z1472,Z1472⟩,⟨(R u74 Z2180 74),Z6408,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2978,Z7002,Z2978,Z2978⟩⟩,⟨⟨(R Z749 u11 11),Z4803,Z7839,(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),Z5720,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6636 u118 118),Z2335,Z2335⟩,⟨Z3115,Z7137,Z3115,Z3115⟩⟩,⟨⟨Z1030,Z5142,Z1030,Z1030⟩,⟨Z1846,Z5837,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R (R Z6791 u4 4) u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3324,Z7497,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z284,Z3644,Z7704,Z284⟩,⟨(R u74 Z1341 74),Z5359,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),Z6112,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u53 Z2802 53),Z6887,(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨(R u75 Z557 75),Z3877,Z7785,(R u75 Z557 75)⟩,⟨Z1511,Z5573,Z1511,Z1511⟩,⟨(R u75 Z2228 75),Z6499,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2999,(R Z7022 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4880,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5750,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),(R Z6688 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3163,Z7154,Z3163,Z3163⟩⟩,⟨⟨(R Z1119 u21 21),Z5184,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u53 Z1881 53),Z5866,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u113 Z2556 113),(R (R Z6810 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,(R Z7534 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z310,Z3701,(R Z7724 u118 118),Z310⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6156,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2840,Z6945,Z2840,Z2840⟩⟩,⟨⟨Z628,Z4236,Z7804,Z628⟩,⟨(R u96 Z1556 96),Z5652,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z6550 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,Z7081,Z3044,Z3044⟩⟩,⟨⟨(R Z930 u81 81),Z5028,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨(R u48 Z2406 48),(R (R Z6723 u4 4) u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3222,Z7416,Z3222,Z3222⟩⟩,⟨⟨Z1180,Z5234,Z1180,Z1180⟩,⟨Z1946,(R (R Z5960 u4 4) u68 68),Z1946,Z1946⟩,⟨Z2645,(R (R Z6837 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3456,(R Z7557 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3531,Z7611,(R u1 Z42 1)⟩,⟨(R u96 Z1236 96),Z5272,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,(R (R (R Z6012 u4 4) u68 68) u118 118),Z2004,Z2004⟩,⟨Z2678,(R (R Z6857 u4 4) u68 68),Z2678,Z2678⟩⟩,⟨⟨(R Z379 u4 4),Z3823,(R Z7749 u118 118),(R Z379 u4 4)⟩,⟨(R u32 Z1432 32),Z5473,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6340,Z2164,Z2164⟩,⟨(R u113 Z2936 113),Z6989,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4768,(R Z7825 u118 118),(R u74 Z702 74)⟩,⟨(R u96 Z1603 96),Z5700,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,Z6604,Z2314,Z2314⟩,⟨Z3093,(R Z7123 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z984 u81 81),Z5103,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z5824,Z1808,Z1808⟩,⟨(R u48 Z2466 48),(R (R Z6747 u4 4) u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7474 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,Z7689,(R u1 Z201 1)⟩,⟨(R Z1302 u81 81),Z5330,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨Z2748,(R (R Z6873 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3857,Z7772,(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5534,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2191,Z6416,Z2191,Z2191⟩,⟨Z2985,Z7006,Z2985,Z2985⟩⟩,⟨⟨Z765,Z4823,(R Z7843 u118 118),Z765⟩,⟨(R u96 Z1646 96),Z5730,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,Z6652,Z2340,Z2340⟩,⟨(R u53 Z3125 53),Z7141,(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨(R Z1039 u68 68),Z5146,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨(R u112 Z2485 112),(R (R Z6796 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3328,Z7513,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z289,Z3651,Z7708,Z289⟩,⟨Z1348,Z5365,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z6132,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2821,Z6892,Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3881,(R Z7790 u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5582,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z6504,Z2232,Z2232⟩,⟨Z3018,(R Z7029 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4902,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5757,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z6700,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3175,Z7162,Z3175,Z3175⟩⟩,⟨⟨(R u85 Z1127 85),Z5191,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1893 u33 33),Z5870,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2602 113),(R (R Z6814 u4 4) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,Z7540,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3708,Z7728,(R Z326 u3 3)⟩,⟨(R u75 Z1398 75),Z5396,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2112,Z6163,Z2112,Z2112⟩,⟨Z2865,Z6955,Z2865,Z2865⟩⟩,⟨⟨(R Z643 u9 9),Z4512,(R Z7808 u118 118),(R Z643 u9 9)⟩,⟨(R u96 Z1560 96),Z5666,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6560,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3048,(R Z7090 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R Z934 u81 81),Z5059,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1759,Z5783,Z1759,Z1759⟩,⟨(R u48 Z2410 48),(R (R Z6727 u4 4) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3234,Z7434,Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1188 85),Z5253,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1955,(R (R Z5976 u4 4) u68 68),Z1955,Z1955⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6841 u4 4) u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3465,Z7562,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3553,(R Z7618 u118 118),(R u65 Z68 65)⟩,⟨(R u96 Z1244 96),Z5286,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R (R Z6020 u4 4) u68 68),Z2010,Z2010⟩,⟨(R u53 (R u49 Z2686 49) 53),(R (R Z6861 u4 4) u68 68),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩⟩,⟨⟨(R Z404 u68 68),Z3828,Z7753,(R Z404 u68 68)⟩,⟨(R u96 Z1446 96),Z5483,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2169 74),Z6364,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2946,Z6994,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z714 74),Z4773,Z7830,(R u74 Z714 74)⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,(R Z6612 u118 118),Z2327,Z2327⟩,⟨Z3103,Z7128,Z3103,Z3103⟩⟩,⟨⟨Z989,Z5127,Z989,Z989⟩,⟨Z1814,Z5828,Z1814,Z1814⟩,⟨(R u112 Z2473 112),(R (R Z6783 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7481 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3619,Z7693,Z247⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨Z2029,(R Z6082 u118 118),Z2029,Z2029⟩,⟨Z2787,(R (R (R Z6877 u4 4) u68 68) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3861,Z7776,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u85 Z1501 85),Z5548,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2203,(R Z6432 u118 118),Z2203,Z2203⟩,⟨Z2990,(R Z7011 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z774,Z4848,(R Z7848 u118 118),Z774⟩,⟨(R u96 Z1650 96),Z5740,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2344,Z6668,Z2344,Z2344⟩,⟨Z3147,Z7145,Z3147,Z3147⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5152,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1867 u68 68),Z5856,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2509 113),(R (R Z6800 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7522,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3663,Z7712,(R Z295 u69 69)⟩,⟨(R u74 Z1353 74),Z5373,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2070 112),Z6138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2831,(R Z6896 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3885,Z7796,(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1531 32),Z5597,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2236,(R Z6516 u118 118),Z2236,Z2236⟩,⟨(R (R Z3025 u51 51) u57 57),Z7034,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z920,Z4916,Z920,Z920⟩,⟨(R (R Z1735 u33 33) u50 50),Z5764,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6712,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3182,(R Z7166 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z1148,Z5217,Z1148,Z1148⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5934 u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2612 113),(R (R Z6829 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3437,Z7544,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z344,Z3759,(R Z7736 u118 118),Z344⟩,⟨(R u75 Z1403 75),Z5408,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2131 u73 73),Z6300,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2876,Z6965,Z2876,Z2876⟩⟩,⟨⟨Z660,Z4572,Z7812,Z660⟩,⟨(R u32 Z1575 32),Z5679,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6568,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,Z7097,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5063,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z5788,Z1763,Z1763⟩,⟨(R u112 Z2430 112),(R (R Z6733 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3250,(R Z7439 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z1199,Z5259,Z1199,Z1199⟩,⟨Z1972,(R (R Z5988 u4 4) u68 68),Z1972,Z1972⟩,⟨Z2660,(R (R Z6845 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3495,Z7589,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3505,Z7598,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1216 32),Z5264,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,(R (R Z5998 u4 4) u68 68),Z1977,Z1977⟩,⟨Z2671,(R (R Z6850 u4 4) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R Z349 u69 69),Z3764,Z7741,(R Z349 u69 69)⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z6982,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4708,Z7817,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5690,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z6584 u118 118),Z2302,Z2302⟩,⟨Z3077,Z7105,Z3077,Z3077⟩⟩,⟨⟨Z969,Z5069,Z969,Z969⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5807,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R (R Z6740 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3260,(R Z7456 u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R Z7624 u118 118),(R u65 Z126 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5298,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨(R u53 (R Z2705 u21 21) 53),(R (R Z6866 u4 4) u68 68),(R u53 (R Z2705 u21 21) 53),(R u53 (R Z2705 u21 21) 53)⟩⟩,⟨⟨(R u74 Z499 74),Z3842,(R Z7762 u118 118),(R u74 Z499 74)⟩,⟨(R u96 Z1457 96),Z5508,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2177 74),Z6396,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6999,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4781,(R Z7836 u118 118),Z739⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2332,Z6626,Z2332,Z2332⟩,⟨Z3109,Z7134,Z3109,Z3109⟩⟩,⟨⟨Z1019,Z5138,Z1019,Z1019⟩,⟨(R Z1843 u4 4),Z5833,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2478 112),(R (R (R Z6788 u4 4) u68 68) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3321,Z7493,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z263,Z3639,Z7701,Z263⟩,⟨Z1325,Z5355,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z6098,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,(R (R Z6882 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z548 75),Z3868,(R Z7782 u118 118),(R u75 Z548 75)⟩,⟨Z1508,Z5564,Z1508,Z1508⟩,⟨(R u75 Z2224 75),Z6448,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2996,(R Z7017 u118 118),Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4865,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5745,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),(R Z6680 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3156 u117 117),Z7150,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R u53 Z1874 53),Z5863,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u113 Z2550 113),(R (R Z6807 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z7530,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z300,Z3679,Z7720,Z300⟩,⟨Z1375,Z5381,Z1375,Z1375⟩,⟨Z2084,Z6148,Z2084,Z2084⟩,⟨(R Z2836 u117 117),Z6936,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z618,Z4172,Z7801,Z618⟩,⟨(R u96 Z1547 96),Z5648,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6536,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3037,Z7075,Z3037,Z3037⟩⟩,⟨⟨Z925,Z5007,Z925,Z925⟩,⟨Z1751,Z5775,Z1751,Z1751⟩,⟨(R u48 Z2403 48),(R (R Z6720 u4 4) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3208 u118 118),Z7410,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u85 Z1175 85),Z5231,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1934,(R (R Z5957 u4 4) u68 68),Z1934,Z1934⟩,⟨(R u113 Z2617 113),(R (R (R Z6834 u4 4) u68 68) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,Z7554,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3512,Z7608,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1229 96),Z5268,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,(R (R Z6006 u4 4) u68 68),Z1993,Z1993⟩,⟨Z2675,(R (R Z6854 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨Z357,Z3800,Z7745,Z357⟩,⟨(R u32 Z1426 32),Z5453,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,(R Z6330 u118 118),Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z6986,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4757,Z7821,(R Z694 u10 10)⟩,⟨(R u96 Z1600 96),Z5696,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,Z6598,Z2311,Z2311⟩,⟨Z3082,Z7120,Z3082,Z3082⟩⟩,⟨⟨Z980,Z5083,Z980,Z980⟩,⟨Z1798,Z5815,Z1798,Z1798⟩,⟨(R u48 Z2458 48),(R (R Z6744 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7468,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,Z7630,(R u65 Z130 65)⟩,⟨Z1284,Z5306,Z1284,Z1284⟩,⟨Z2022,Z6052,Z2022,Z2022⟩,⟨(R u53 Z2742 53),(R (R Z6870 u4 4) u68 68),(R u53 Z2742 53),(R u53 Z2742 53)⟩⟩,⟨⟨(R u74 Z503 74),Z3854,Z7769,(R u74 Z503 74)⟩,⟨Z1476,Z5526,Z1476,Z1476⟩,⟨(R u74 Z2182 74),Z6410,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2979,Z7003,Z2979,Z2979⟩⟩,⟨⟨(R u75 Z761 75),Z4816,Z7840,(R u75 Z761 75)⟩,⟨(R u96 Z1643 96),Z5726,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,Z6640,Z2336,Z2336⟩,⟨(R u53 Z3119 53),Z7138,(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨(R Z1036 u68 68),Z5143,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1847,Z5848,Z1847,Z1847⟩,⟨(R u112 Z2482 112),(R (R Z6792 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3325,Z7498,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z285,Z3645,Z7705,Z285⟩,⟨Z1342,Z5360,Z1342,Z1342⟩,⟨(R u48 Z2048 48),Z6120,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z6888,Z2807,Z2807⟩⟩,⟨⟨(R u75 Z558 75),Z3878,(R Z7787 u118 118),(R u75 Z558 75)⟩,⟨(R u85 Z1512 85),Z5574,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨Z3005,Z7025,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4882,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3164,(R Z7158 u118 118),Z3164,Z3164⟩⟩,⟨⟨(R u85 Z1122 85),Z5185,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u53 Z1885 53),Z5867,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u113 Z2557 113),(R (R Z6811 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3394,Z7535,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z320,Z3703,(R Z7725 u118 118),Z320⟩,⟨(R u75 Z1394 75),Z5393,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6158,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2841,Z6949,Z2841,Z2841⟩⟩,⟨⟨Z634,Z4276,Z7805,Z634⟩,⟨(R u96 Z1557 96),Z5658,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z6551 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3045,Z7085,Z3045,Z3045⟩⟩,⟨⟨(R Z931 u81 81),Z5053,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1755,Z5779,Z1755,Z1755⟩,⟨(R u48 Z2407 48),(R (R Z6724 u4 4) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3228,Z7417,Z3228,Z3228⟩⟩,⟨⟨(R u85 Z1185 85),Z5236,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1948,(R (R Z5970 u4 4) u68 68),Z1948,Z1948⟩,⟨Z2646,(R (R Z6838 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3460,(R Z7559 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3534,Z7612,(R u1 Z45 1)⟩,⟨(R u96 Z1238 96),Z5274,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,(R (R Z6014 u4 4) u68 68),Z2006,Z2006⟩,⟨Z2679,(R (R (R Z6858 u4 4) u68 68) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z382,Z3824,Z7750,Z382⟩,⟨(R u96 Z1440 96),Z5476,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2166 74),Z6344,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2937 113),Z6990,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z703 74),Z4770,(R Z7826 u118 118),(R u74 Z703 74)⟩,⟨(R u96 Z1604 96),Z5701,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,Z6605,Z2315,Z2315⟩,⟨Z3094,Z7124,Z3094,Z3094⟩⟩,⟨⟨(R Z985 u81 81),Z5104,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1810,Z5825,Z1810,Z1810⟩,⟨(R u48 Z2467 48),(R (R Z6779 u4 4) u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7475,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3616,Z7690,(R u1 Z205 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5332,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2026,Z6069,Z2026,Z2026⟩,⟨Z2749,(R (R (R Z6874 u4 4) u68 68) u118 118),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3858,Z7773,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1497 85),Z5537,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2192,Z6420,Z2192,Z2192⟩,⟨Z2987,Z7007,Z2987,Z2987⟩⟩,⟨⟨Z766,Z4824,(R Z7844 u118 118),Z766⟩,⟨(R u96 Z1647 96),Z5731,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2341,(R Z6656 u118 118),Z2341,Z2341⟩,⟨Z3134,Z7142,Z3134,Z3134⟩⟩,⟨⟨(R Z1040 u68 68),Z5147,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1858,Z5853,Z1858,Z1858⟩,⟨(R u112 Z2487 112),(R (R Z6797 u4 4) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3331,Z7514,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z292,Z3654,Z7709,Z292⟩,⟨(R u74 Z1349 74),Z5368,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2064 112),Z6134,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2822,Z6893,Z2822,Z2822⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3882,Z7791,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5583,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2233 75),Z6508,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7030 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4903,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1712,Z5758,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z6704,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3176,(R Z7163 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R u85 Z1129 85),Z5197,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z5871,Z1899,Z1899⟩,⟨(R u113 Z2603 113),(R (R Z6815 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3433,(R Z7541 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z332,Z3735,Z7732,Z332⟩,⟨(R u75 Z1400 75),Z5404,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2115,Z6164,Z2115,Z2115⟩,⟨Z2866,Z6957,Z2866,Z2866⟩⟩,⟨⟨(R Z644 u9 9),Z4520,(R Z7809 u118 118),(R Z644 u9 9)⟩,⟨(R u96 Z1561 96),Z5668,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6562,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3049,Z7091,Z3049,Z3049⟩⟩,⟨⟨Z936,Z5060,Z936,Z936⟩,⟨Z1760,Z5784,Z1760,Z1760⟩,⟨(R u48 Z2411 48),(R (R Z6728 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3235,Z7435,Z3235,Z3235⟩⟩,⟨⟨(R u85 Z1189 85),Z5255,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1957,(R (R Z5978 u4 4) u68 68),Z1957,Z1957⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6842 u4 4) u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3488,Z7564,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3555,Z7620,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1245 96),Z5287,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,(R (R Z6022 u4 4) u68 68),Z2014,Z2014⟩,⟨(R u53 (R u49 Z2687 49) 53),(R (R Z6862 u4 4) u68 68),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩⟩,⟨⟨(R Z405 u68 68),Z3829,(R Z7754 u118 118),(R Z405 u68 68)⟩,⟨(R u96 Z1450 96),Z5496,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6368,Z2170,Z2170⟩,⟨Z2958,Z6995,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z715 74),Z4774,Z7831,(R u74 Z715 74)⟩,⟨(R u96 Z1608 96),Z5705,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2328,Z6616,Z2328,Z2328⟩,⟨Z3104,Z7129,Z3104,Z3104⟩⟩,⟨⟨Z990,Z5132,Z990,Z990⟩,⟨Z1815,Z5829,Z1815,Z1815⟩,⟨(R u112 Z2474 112),(R (R Z6784 u4 4) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3317,Z7483,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z257,Z3620,Z7696,Z257⟩,⟨Z1309,Z5337,Z1309,Z1309⟩,⟨(R u48 Z2032 48),(R Z6084 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2789 53),(R (R Z6878 u4 4) u68 68),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨(R u75 Z544 75),Z3862,(R Z7777 u118 118),(R u75 Z544 75)⟩,⟨Z1502,Z5560,Z1502,Z1502⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨Z2992,Z7012,Z2992,Z2992⟩⟩,⟨⟨Z777,Z4854,Z7849,Z777⟩,⟨(R u96 Z1651 96),Z5741,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2345,Z6670,Z2345,Z2345⟩,⟨Z3150,Z7146,Z3150,Z3150⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5156,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1868 u68 68),Z5857,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2512 113),(R (R (R Z6801 u4 4) u68 68) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z7523,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3670,(R Z7713 u118 118),(R Z296 u69 69)⟩,⟨Z1355,Z5374,Z1355,Z1355⟩,⟨(R u112 Z2071 112),Z6140,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2832,Z6897,Z2832,Z2832⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3886,Z7797,(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1532 32),Z5603,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),Z6520,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3028,Z7069,Z3028,Z3028⟩⟩,⟨⟨Z921,Z4926,Z921,Z921⟩,⟨(R (R Z1736 u33 33) u50 50),Z5765,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z6713 u4 4) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3184,Z7167,Z3184,Z3184⟩⟩,⟨⟨Z1154,Z5224,Z1154,Z1154⟩,⟨(R (R Z1923 u69 69) u117 117),Z5938,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2613 113),(R (R Z6830 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3439,Z7545,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z345,Z3760,Z7737,Z345⟩,⟨(R u75 Z1405 75),Z5409,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2133 u73 73),Z6308,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2888 u118 118),(R Z6966 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4620,Z7813,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5681,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6572,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3054,Z7099,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5065,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5792,Z1765,Z1765⟩,⟨(R u112 Z2431 112),(R (R Z6735 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,Z7440,Z3252,Z3252⟩⟩,⟨⟨(R u32 Z1203 32),Z5260,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1973 u118 118),(R (R Z5990 u4 4) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2663,(R (R Z6846 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3496,Z7590,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7605,(R u65 Z19 65)⟩,⟨(R u32 Z1218 32),Z5265,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1984,(R (R Z6000 u4 4) u68 68),Z1984,Z1984⟩,⟨Z2672,(R (R (R Z6851 u4 4) u68 68) u118 118),Z2672,Z2672⟩⟩,⟨⟨(R Z350 u69 69),Z3793,Z7742,(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z5415,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2139,Z6320,Z2139,Z2139⟩,⟨(R u113 Z2924 113),Z6983,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z4720,(R Z7818 u118 118),Z671⟩,⟨(R u32 Z1581 32),Z5692,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2305,Z6588,Z2305,Z2305⟩,⟨Z3078,Z7106,Z3078,Z3078⟩⟩,⟨⟨Z971,Z5070,Z971,Z971⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6741 u4 4) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3261,Z7457,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7625 u118 118),(R u65 Z127 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5303,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2019,Z6042,Z2019,Z2019⟩,⟨(R u53 Z2736 53),(R (R Z6867 u4 4) u68 68),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u74 Z500 74),Z3847,Z7763,(R u74 Z500 74)⟩,⟨(R u96 Z1458 96),Z5513,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2178 74),Z6398,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7000,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z747 u11 11),Z4782,Z7837,(R Z747 u11 11)⟩,⟨(R u32 Z1631 32),Z5713,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2333,Z6628,Z2333,Z2333⟩,⟨(R u53 Z3113 53),Z7135,(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z1024,Z5140,Z1024,Z1024⟩,⟨(R Z1844 u4 4),Z5834,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2479 112),(R (R Z6789 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z267,Z3641,Z7702,Z267⟩,⟨(R Z1333 u10 10),Z5357,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2044 48),Z6100,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,(R (R Z6883 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z555 75),Z3874,Z7783,(R u75 Z555 75)⟩,⟨(R u85 Z1509 85),Z5565,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u75 Z2225 75),Z6496,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2997,Z7018,Z2997,Z2997⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4875,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5746,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),(R Z6684 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3157 u117 117),Z7151,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1107,Z5178,Z1107,Z1107⟩,⟨Z1875,Z5864,Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z308,Z3697,Z7722,Z308⟩,⟨(R Z1383 u11 11),Z5389,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6150 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2837 u117 117),Z6937,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z621,Z4212,Z7802,Z621⟩,⟨(R u96 Z1548 96),Z5649,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6544,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3042,Z7078,Z3042,Z3042⟩⟩,⟨⟨Z926,Z5012,Z926,Z926⟩,⟨Z1752,Z5776,Z1752,Z1752⟩,⟨(R u48 Z2404 48),(R (R Z6721 u4 4) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3210 u118 118),Z7412,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u85 Z1177 85),Z5232,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1943,(R (R Z5958 u4 4) u68 68),Z1943,Z1943⟩,⟨Z2626,(R (R Z6835 u4 4) u68 68),Z2626,Z2626⟩,⟨Z3454,Z7555,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z7609,Z35⟩,⟨(R u96 Z1232 96),Z5269,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1995,(R (R Z6008 u4 4) u68 68),Z1995,Z1995⟩,⟨Z2676,(R (R Z6855 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨Z377,Z3806,Z7746,Z377⟩,⟨(R u32 Z1430 32),Z5459,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2159 u10 10),(R Z6332 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2933 113),(R Z6987 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z695,Z4758,(R Z7823 u118 118),Z695⟩,⟨(R u96 Z1601 96),Z5698,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2312,Z6600,Z2312,Z2312⟩,⟨Z3086,Z7121,Z3086,Z3086⟩⟩,⟨⟨Z981,Z5092,Z981,Z981⟩,⟨Z1799,Z5816,Z1799,Z1799⟩,⟨(R u48 Z2461 48),(R (R Z6745 u4 4) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7471,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,Z7632,(R u1 Z195 1)⟩,⟨Z1293,Z5309,Z1293,Z1293⟩,⟨Z2023,Z6058,Z2023,Z2023⟩,⟨(R u53 Z2743 53),(R (R Z6871 u4 4) u68 68),(R u53 Z2743 53),(R u53 Z2743 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3855,Z7770,(R u74 Z504 74)⟩,⟨Z1482,Z5529,Z1482,Z1482⟩,⟨Z2183,Z6412,Z2183,Z2183⟩,⟨Z2983,(R Z7004 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u75 Z762 75),Z4820,Z7841,(R u75 Z762 75)⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z6644,Z2338,Z2338⟩,⟨(R u53 Z3120 53),Z7139,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z1037,Z5144,Z1037,Z1037⟩,⟨Z1850,Z5849,Z1850,Z1850⟩,⟨(R u112 Z2483 112),(R (R Z6793 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3326,Z7500,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z287,Z3647,Z7706,Z287⟩,⟨(R u74 Z1343 74),Z5362,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2050 48),Z6126,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2812 u51 51),Z6890,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3879,(R Z7788 u118 118),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1515,Z5576,Z1515,Z1515⟩,⟨(R u75 Z2230 75),Z6501,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3006,(R Z7027 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z883,Z4889,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3165,Z7159,Z3165,Z3165⟩⟩,⟨⟨(R u85 Z1124 85),Z5186,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u53 Z1887 53),Z5868,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u113 Z2558 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,Z7536,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3704,(R Z7726 u118 118),(R Z322 u3 3)⟩,⟨Z1395,Z5394,Z1395,Z1395⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6160,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2852,Z6950,Z2852,Z2852⟩⟩,⟨⟨Z638,Z4436,Z7806,Z638⟩,⟨(R u96 Z1558 96),Z5660,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R Z6552 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3046,Z7086,Z3046,Z3046⟩⟩,⟨⟨(R Z932 u81 81),Z5057,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1756,Z5780,Z1756,Z1756⟩,⟨(R u48 Z2408 48),(R (R Z6725 u4 4) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3232,Z7419,Z3232,Z3232⟩⟩,⟨⟨(R u85 Z1186 85),Z5242,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1951,(R (R Z5972 u4 4) u68 68),Z1951,Z1951⟩,⟨Z2647,(R (R Z6839 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3462,(R Z7560 u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3536,(R Z7613 u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1241 96),Z5280,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R (R Z6016 u4 4) u68 68),Z2007,Z2007⟩,⟨Z2680,(R (R Z6859 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R Z400 u68 68),Z3825,Z7751,(R Z400 u68 68)⟩,⟨(R u96 Z1444 96),Z5480,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6348,Z2167,Z2167⟩,⟨(R u113 Z2939 113),Z6992,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z704 74),Z4771,Z7827,(R u74 Z704 74)⟩,⟨(R u96 Z1605 96),Z5702,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2319,Z6608,Z2319,Z2319⟩,⟨Z3099,Z7125,Z3099,Z3099⟩⟩,⟨⟨(R Z986 u81 81),Z5110,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,Z5826,Z1812,Z1812⟩,⟨(R u48 Z2471 48),(R (R Z6780 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7478,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3617,Z7691,(R u1 Z207 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5334,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2027,Z6071,Z2027,Z2027⟩,⟨Z2750,(R (R (R Z6875 u4 4) u68 68) u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3859,Z7774,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1498,Z5543,Z1498,Z1498⟩,⟨Z2200,Z6424,Z2200,Z2200⟩,⟨Z2988,Z7009,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z767 75),Z4825,(R Z7845 u118 118),(R u75 Z767 75)⟩,⟨(R u96 Z1648 96),Z5733,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,Z6660,Z2342,Z2342⟩,⟨Z3135,Z7143,Z3135,Z3135⟩⟩,⟨⟨(R Z1041 u68 68),Z5148,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1865,Z5854,Z1865,Z1865⟩,⟨(R u113 Z2506 113),(R (R Z6798 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z293,Z3656,Z7710,Z293⟩,⟨(R u74 Z1350 74),Z5369,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2065 112),Z6135,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2823,Z6894,Z2823,Z2823⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3883,Z7792,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5585,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2234 75),Z6510,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7031,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4904,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1723,Z5760,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z6708,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3179,(R Z7164 u118 118),Z3179,Z3179⟩⟩,⟨⟨Z1138,Z5203,Z1138,Z1138⟩,⟨(R Z1919 u69 69),Z5872,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2604 113),(R (R Z6816 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3434,Z7542,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z333,Z3756,Z7733,Z333⟩,⟨Z1401,Z5405,Z1401,Z1401⟩,⟨Z2121,Z6166,Z2121,Z2121⟩,⟨Z2872,Z6963,Z2872,Z2872⟩⟩,⟨⟨Z648,Z4536,(R Z7810 u118 118),Z648⟩,⟨(R u32 Z1573 32),Z5669,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6564,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3050,Z7093,Z3050,Z3050⟩⟩,⟨⟨Z941,Z5061,Z941,Z941⟩,⟨Z1761,Z5785,Z1761,Z1761⟩,⟨(R u112 Z2428 112),(R (R Z6729 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3248,Z7437,Z3248,Z3248⟩⟩,⟨⟨(R u85 Z1190 85),Z5257,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1959,(R (R Z5980 u4 4) u68 68),Z1959,Z1959⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6843 u4 4) u68 68) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3489,Z7565,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3557,Z7621,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1254,Z5289,Z1254,Z1254⟩,⟨Z2015,(R (R Z6024 u4 4) u68 68),Z2015,Z2015⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R Z6863 u4 4) u68 68),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨(R u74 Z496 74),Z3830,(R Z7759 u118 118),(R u74 Z496 74)⟩,⟨(R u96 Z1451 96),Z5503,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2171 74),Z6376,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2959,(R Z6996 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z721,Z4778,(R Z7833 u118 118),Z721⟩,⟨Z1624,Z5706,Z1624,Z1624⟩,⟨Z2329,Z6617,Z2329,Z2329⟩,⟨Z3105,Z7131,Z3105,Z3105⟩⟩,⟨⟨Z993,Z5133,Z993,Z993⟩,⟨Z1817,Z5830,Z1817,Z1817⟩,⟨(R u112 Z2475 112),(R (R Z6785 u4 4) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3318,Z7484,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z258,Z3632,Z7697,Z258⟩,⟨Z1312,Z5338,Z1312,Z1312⟩,⟨(R u48 Z2035 48),Z6088,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z2790 53),(R (R Z6879 u4 4) u68 68),(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R u75 Z545 75),Z3863,Z7778,(R u75 Z545 75)⟩,⟨(R u85 Z1503 85),Z5561,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2218,Z6440,Z2218,Z2218⟩,⟨Z2993,Z7013,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4859,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5742,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6672,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3152 u117 117),(R Z7147 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5160,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z5859,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2513 113),(R (R Z6802 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,Z7524,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3672,Z7714,(R Z297 u69 69)⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z6142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2833,Z6898,Z2833,Z2833⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4124,(R Z7798 u118 118),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6524,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3031,Z7071,Z3031,Z3031⟩⟩,⟨⟨Z922,Z4932,Z922,Z922⟩,⟨(R (R Z1737 u33 33) u50 50),Z5766,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R (R Z6716 u4 4) u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3190,Z7168,Z3190,Z3190⟩⟩,⟨⟨Z1165,Z5225,Z1165,Z1165⟩,⟨Z1924,Z5951,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R Z6831 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3445,(R Z7547 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z346,Z3761,Z7738,Z346⟩,⟨(R u75 Z1406 75),Z5411,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2134 u73 73),Z6310,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2890 u118 118),Z6968,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4628,Z7814,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5683,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6576,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3055,Z7100,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5066,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5794,Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R (R Z6737 u4 4) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3253,Z7441,Z3253,Z3253⟩⟩,⟨⟨(R u32 Z1209 32),Z5261,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1974 u118 118),(R (R Z5992 u4 4) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2664,(R (R Z6847 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3498,(R Z7592 u118 118),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3508,Z7606,(R u65 Z23 65)⟩,⟨(R u32 Z1219 32),Z5266,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1989,(R (R Z6002 u4 4) u68 68),Z1989,Z1989⟩,⟨Z2673,(R (R Z6852 u4 4) u68 68),Z2673,Z2673⟩⟩,⟨⟨(R Z352 u69 69),Z3794,(R Z7743 u118 118),(R Z352 u69 69)⟩,⟨(R u32 Z1424 32),Z5416,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z6324,Z2141,Z2141⟩,⟨(R u113 Z2927 113),Z6984,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z679,Z4732,Z7819,Z679⟩,⟨(R u32 Z1582 32),Z5694,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2306,Z6592,Z2306,Z2306⟩,⟨Z3080,Z7118,Z3080,Z3080⟩⟩,⟨⟨Z972,Z5071,Z972,Z972⟩,⟨Z1796,Z5811,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R (R Z6742 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3262,Z7458,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3566,(R Z7626 u118 118),(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5304,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2020,Z6048,Z2020,Z2020⟩,⟨(R u53 Z2737 53),(R (R Z6868 u4 4) u68 68),(R u53 Z2737 53),(R u53 Z2737 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3848,Z7764,(R u74 Z501 74)⟩,⟨Z1466,Z5522,Z1466,Z1466⟩,⟨Z2179,Z6400,Z2179,Z2179⟩,⟨(R (R Z2971 u50 50) u57 57),Z7001,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z748,Z4783,Z7838,Z748⟩,⟨(R u32 Z1633 32),Z5714,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,Z6632,Z2334,Z2334⟩,⟨(R u53 Z3114 53),Z7136,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z1028,Z5141,Z1028,Z1028⟩,⟨Z1845,Z5836,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R (R Z6790 u4 4) u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3323,(R Z7496 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z272,Z3642,Z7703,Z272⟩,⟨(R u74 Z1336 74),Z5358,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2045 48),Z6110,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z2801 53),Z6886,(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨(R u75 Z556 75),Z3875,Z7784,(R u75 Z556 75)⟩,⟨(R u85 Z1510 85),Z5572,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2226,Z6498,Z2226,Z2226⟩,⟨Z2998,Z7019,Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4877,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5747,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R Z6686 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3158,(R Z7153 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z1114,Z5183,Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z5865,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u113 Z2552 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,Z7532,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z309,Z3699,(R Z7723 u118 118),Z309⟩,⟨(R u75 Z1389 75),Z5391,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6152 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2839 u117 117),Z6939,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z622,Z4216,(R Z7803 u118 118),Z622⟩,⟨(R u96 Z1549 96),Z5651,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3043,Z7079,Z3043,Z3043⟩⟩,⟨⟨Z927,Z5020,Z927,Z927⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨(R u48 Z2405 48),(R (R Z6722 u4 4) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3211,Z7413,Z3211,Z3211⟩⟩,⟨⟨(R u85 Z1178 85),Z5233,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1945,(R (R Z5959 u4 4) u68 68),Z1945,Z1945⟩,⟨Z2628,(R (R Z6836 u4 4) u68 68),Z2628,Z2628⟩,⟨Z3455,Z7556,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3515,Z7610,(R u1 Z41 1)⟩,⟨(R u96 Z1235 96),Z5271,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1996,(R (R (R Z6010 u4 4) u68 68) u118 118),Z1996,Z1996⟩,⟨Z2677,(R (R Z6856 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨(R Z378 u4 4),Z3808,Z7747,(R Z378 u4 4)⟩,⟨(R u32 Z1431 32),Z5464,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6336,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2934 113),Z6988,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4763,(R Z7824 u118 118),(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),Z5699,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,Z6602,Z2313,Z2313⟩,⟨Z3092,Z7122,Z3092,Z3092⟩⟩,⟨⟨(R Z983 u81 81),Z5097,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1801,Z5823,Z1801,Z1801⟩,⟨(R u48 Z2462 48),(R (R Z6746 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7472,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3614,Z7688,(R u1 Z199 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5311,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2024,Z6060,Z2024,Z2024⟩,⟨(R u53 Z2744 53),(R (R Z6872 u4 4) u68 68),(R u53 Z2744 53),(R u53 Z2744 53)⟩⟩,⟨⟨(R u74 Z505 74),Z3856,(R Z7771 u118 118),(R u74 Z505 74)⟩,⟨Z1485,Z5531,Z1485,Z1485⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨Z2984,Z7005,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z763 75),Z4822,Z7842,(R u75 Z763 75)⟩,⟨(R u96 Z1645 96),Z5729,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,Z6648,Z2339,Z2339⟩,⟨Z3121,(R Z7140 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z1038 u68 68),Z5145,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1852,Z5851,Z1852,Z1852⟩,⟨(R u112 Z2484 112),(R (R Z6795 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3327,Z7512,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z288,Z3649,(R Z7707 u118 118),Z288⟩,⟨(R u74 Z1347 74),Z5363,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2058 112),Z6128,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2818,Z6891,Z2818,Z2818⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3880,(R Z7789 u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5581,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2231 75),Z6503,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3009,(R Z7028 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z897,Z4900,Z897,Z897⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5753,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),Z6698,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3166,Z7161,Z3166,Z3166⟩⟩,⟨⟨(R u85 Z1126 85),Z5189,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u53 Z1891 53),Z5869,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2574 u118 118),(R (R (R Z6813 u4 4) u68 68) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3397,Z7537,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3706,Z7727,(R Z323 u3 3)⟩,⟨(R u75 Z1396 75),Z5395,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2110,Z6162,Z2110,Z2110⟩,⟨Z2864,Z6952,Z2864,Z2864⟩⟩,⟨⟨(R Z640 u9 9),Z4480,Z7807,(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),Z5661,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6556,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3047,Z7087,Z3047,Z3047⟩⟩,⟨⟨(R Z933 u81 81),Z5058,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1757,Z5782,Z1757,Z1757⟩,⟨(R u48 Z2409 48),(R (R (R Z6726 u4 4) u68 68) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3233,Z7421,Z3233,Z3233⟩⟩,⟨⟨(R u85 Z1187 85),Z5248,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1954,(R (R Z5974 u4 4) u68 68),Z1954,Z1954⟩,⟨Z2648,(R (R Z6840 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3463,Z7561,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3540,Z7617,(R u65 Z67 65)⟩,⟨(R u96 Z1242 96),Z5284,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,(R (R Z6018 u4 4) u68 68),Z2009,Z2009⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z6860 u4 4) u68 68),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩⟩,⟨⟨Z403,Z3827,Z7752,Z403⟩,⟨(R u96 Z1445 96),Z5482,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,Z6360,Z2168,Z2168⟩,⟨Z2942,Z6993,Z2942,Z2942⟩⟩,⟨⟨Z707,Z4772,Z7828,Z707⟩,⟨(R u96 Z1606 96),Z5703,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,(R Z6610 u118 118),Z2326,Z2326⟩,⟨Z3101,Z7126,Z3101,Z3101⟩⟩,⟨⟨(R Z988 u81 81),Z5122,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1813,Z5827,Z1813,Z1813⟩,⟨(R u112 Z2472 112),(R (R Z6782 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7480 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3618,(R Z7692 u118 118),(R u1 Z212 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5335,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2028,Z6080,Z2028,Z2028⟩,⟨Z2754,(R (R (R Z6876 u4 4) u68 68) u118 118),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3860,Z7775,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1500 85),Z5547,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2201,Z6428,Z2201,Z2201⟩,⟨Z2989,Z7010,Z2989,Z2989⟩⟩,⟨⟨(R u75 Z768 75),Z4839,(R Z7846 u118 118),(R u75 Z768 75)⟩,⟨(R u96 Z1649 96),Z5738,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,Z6664,Z2343,Z2343⟩,⟨Z3141,Z7144,Z3141,Z3141⟩⟩,⟨⟨(R u85 Z1070 85),Z5151,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1866 u68 68),Z5855,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2508 113),(R (R Z6799 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,Z7518,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3660,Z7711,(R Z294 u69 69)⟩,⟨(R u74 Z1352 74),Z5370,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),Z6136,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3884,Z7794,(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1530 32),Z5586,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2235 75),Z6512,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7033,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4910,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5762,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6710,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3181,(R Z7165 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z1147 u118 118),Z5211,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5883,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2605 113),(R (R Z6817 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3436,Z7543,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z336,Z3758,Z7734,Z336⟩,⟨(R u75 Z1402 75),Z5407,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2130,Z6168,Z2130,Z2130⟩,⟨Z2873,Z6964,Z2873,Z2873⟩⟩,⟨⟨Z654,Z4556,(R Z7811 u118 118),Z654⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z6566,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3051,Z7096,Z3051,Z3051⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5062,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1762,Z5787,Z1762,Z1762⟩,⟨(R u112 Z2429 112),(R (R Z6730 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3249,Z7438,Z3249,Z3249⟩⟩,⟨⟨Z1193,Z5258,Z1193,Z1193⟩,⟨(R Z1971 u118 118),(R (R Z5986 u4 4) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6844 u4 4) u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3493,Z7566,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3559,Z7622,(R u65 Z71 65)⟩,⟨Z1255,Z5291,Z1255,Z1255⟩,⟨Z2016,(R (R Z6026 u4 4) u68 68),Z2016,Z2016⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R (R Z6864 u4 4) u68 68) u118 118),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3831,(R Z7760 u118 118),(R u74 Z497 74)⟩,⟨(R u96 Z1452 96),Z5505,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2172 74),(R Z6384 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2962,Z6997,Z2962,Z2962⟩⟩,⟨⟨Z724,Z4779,(R Z7834 u118 118),Z724⟩,⟨(R u32 Z1627 32),Z5707,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,⟨(R u53 Z3107 53),(R Z7132 u118 118),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨(R Z1015 u4 4),Z5135,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R (R Z6786 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z261,Z3633,Z7699,Z261⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z6094,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2791 53),(R (R Z6880 u4 4) u68 68),(R u53 Z2791 53),(R u53 Z2791 53)⟩⟩,⟨⟨(R u75 Z546 75),Z3864,Z7779,(R u75 Z546 75)⟩,⟨(R u85 Z1506 85),Z5562,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u75 Z2219 75),Z6444,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2994,Z7014,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4860,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5743,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),(R Z6676 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3153 u117 117),Z7148,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5164,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1870 u68 68),Z5860,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2518 113),(R (R Z6804 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,Z7527,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3675,(R Z7718 u118 118),(R Z298 u69 69)⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z6144,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2834 u117 117),Z6933,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4148,Z7799,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1535 32),Z5641,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6528,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3032,Z7072,Z3032,Z3032⟩⟩,⟨⟨Z923,Z4971,Z923,Z923⟩,⟨Z1749,Z5767,Z1749,Z1749⟩,⟨(R u112 Z2390 112),(R (R Z6717 u4 4) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3191,Z7169,Z3191,Z3191⟩⟩,⟨⟨Z1167,Z5229,Z1167,Z1167⟩,⟨Z1930,(R (R Z5954 u4 4) u68 68),Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R (R Z6832 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3446,Z7549,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3762,Z7739,(R Z347 u69 69)⟩,⟨Z1408,Z5412,Z1408,Z1408⟩,⟨(R Z2135 u73 73),Z6314,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2891,Z6969,Z2891,Z2891⟩⟩,⟨⟨(R Z668 u69 69),Z4632,Z7815,(R Z668 u69 69)⟩,⟨(R u32 Z1578 32),Z5684,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6580,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3056,Z7101,Z3056,Z3056⟩⟩,⟨⟨Z967,Z5067,Z967,Z967⟩,⟨(R (R Z1787 u3 3) u33 33),Z5801,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2433 112),(R (R Z6738 u4 4) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3254,Z7442,Z3254,Z3254⟩⟩,⟨⟨(R u32 Z1212 32),Z5262,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1975 u118 118),(R (R Z5994 u4 4) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2668,(R (R Z6848 u4 4) u68 68),Z2668,Z2668⟩,⟨Z3500,Z7595,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37837 ok37837)
