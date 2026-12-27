import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37406 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878300893987373086) (lf 90119) (lf 90119)) (node (lf 100067236438178) (lf 675614718278418440) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921925) (lf 8707601875600417259542) (lf 44535388921925) (lf 44535388921925)) (node (lf 113643749955258445950812216) (lf 129755660517446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624270987) (lf 954875284275494988) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9076743914961557405704) (lf 11879686289) (lf 11879686289)) (node (lf 7852466261) (lf 7748371185964799000602) (lf 7852466261) (lf 7852466261)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023))) (node (node (lf 96766755192972) (lf 9297978751853001097240) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416524441) (lf 909804095509250060) (lf 12416524441) (lf 12416524441)) (node (lf 2072781) (lf 8707610890496253411364) (lf 2072781) (lf 2072781)) (lf 3309875)) (node (node (lf 87421711769747) (lf 747672313591545864) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466222612656) (lf 9224119712466432475150) (lf 104466222612656) (lf 104466222612656)) (node (lf 68726792233005) (lf 137450094542886) (lf 68726792233005) (lf 68726792233005)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 9002749773083725561864) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 107762206408726) (lf 130305886822541) (lf 130305886822541)) (node (lf 1702429936633724986) (lf 15838593132) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 95117487743115) (lf 1135024764781297750) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094074917) (lf 7748272099076415275020) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 9224119719063502241818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 7748542346939895201862) (lf 3178773) (lf 3178773))) (node (node (lf 47830836387863) (lf 6862972508620426952734) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 7748542315054057996300) (lf 1548349) (lf 1548349)) (node (lf 12987084340326780502048) (lf 891802890870865956) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3522881)) (node (node (lf 103914386186381) (lf 11141128230) (lf 103914386186381) (lf 103914386186381)) (node (lf 7822338331541218279556) (lf 78072707956750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574767) (lf 9224254833649393369126) (lf 69826572574767) (lf 69826572574767)) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 927840490224205876) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304007577741) (lf 115457848393736) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813011087502) (lf 1107967979624480790) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980599029) (lf 1107993268392067122) (lf 16980599029) (lf 16980599029))) (node (node (lf 25840603766799) (lf 9297933711458680799248) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 9224065668171392303116) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 84669777723418) (lf 5973385241) (lf 5973385241)) (node (lf 3277083) (lf 9224471024023693590598) (lf 3277083) (lf 3277083))) (node (node (lf 118209782145171) (lf 6641611587432091074604) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 7453160223793056235534) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 7748524313849688014884) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 104464276209806) (lf 909835981346619425) (lf 104464276209806) (lf 104464276209806)) (node (lf 117661167575234) (lf 9002902898769591320590) (lf 117661167575234) (lf 117661167575234)) (node (lf 68727597867093) (lf 9002956955159259398182) (lf 68727597867093) (lf 68727597867093)) (lf 774708756306296856))) (node (node (node (lf 756688309946753156) (lf 918836589504331834) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 104465417232550) (lf 882780301137838088) (lf 104465417232550) (lf 104465417232550)) (node (lf 118211795902611) (lf 9076707893861119770646) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204511772862) (lf 115456103563314) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 113811198828687) (lf 9297933715856727310360) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 747674511339733004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698569883) (lf 8707773014585280905242) (lf 14698569883) (lf 14698569883)) (node (lf 3227941) (lf 1098993765584846930) (lf 3227941) (lf 3227941))) (node (node (lf 12349284488) (lf 7822257255745224917044) (lf 12349284488) (lf 12349284488)) (node (lf 12819325087) (lf 7453223274187839537166) (lf 12819325087) (lf 12819325087)) (node (lf 16712081609) (lf 9224317882944665042980) (lf 16712081609) (lf 16712081609)) (lf 3211615)) (node (node (lf 6641602578041397330052) (lf 7231763262812585050120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50033081294923) (lf 1125977980356378638) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 14093533234) (lf 2023543) (lf 2023543)) (lf 837759151358033948)))) (node (node (node (node (lf 1335429) (lf 918823944785068062) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7453178234893030866952) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 9224110709665224228886) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905775554745) (lf 137452242026566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944059559947) (lf 1117004868713644108) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686353) (lf 1107960283043577864) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 9076536759274302636058) (lf 134704470319301) (lf 134704470319301)) (node (lf 3211529) (lf 9076707919149887209540) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 8043735262827291246616) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487963) (lf 1098955282677383180) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 9224119724561060380708) (lf 6376087639) (lf 6376087639)) (lf 3473719)) (node (node (lf 120407194820755) (lf 891789700690919436) (lf 120407194820755) (lf 120407194820755)) (node (lf 1728707) (lf 111060204470286) (lf 1728707) (lf 1728707)) (node (lf 1639378441399271468) (lf 945847186716246054) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424633))) (node (node (node (lf 1543577607) (lf 963864889196724268) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 747672308289945608) (lf 11342749833) (lf 11342749833)) (node (lf 44535523139655) (lf 129752439291926) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372081034555501134042) (lf 16375513198) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 112709673787525) (lf 1135026963804553306) (lf 112709673787525) (lf 112709673787525)) (node (lf 103366442524836) (lf 675616913275142156) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804116164759) (lf 111061009776666) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326229) (lf 9224281872839343685702) (lf 3326229) (lf 3326229))) (node (node (lf 30238650327047) (lf 7896017198347805163550) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074909) (lf 945832894944395276) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 90167335862308) (lf 1876131) (lf 1876131)) (lf 3227973)) (node (node (lf 103364630364300) (lf 13153894433) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (node (lf 62129856946257) (lf 891803993067012134) (lf 62129856946257) (lf 62129856946257)) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 963877534721294388) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 135249057988616) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465169) (lf 7748515298953851863062) (lf 5436465169) (lf 5436465169)) (node (lf 16980598973) (lf 1062958370958917682) (lf 16980598973) (lf 16980598973))) (node (node (lf 43433863667727) (lf 6641530511643681980440) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7231862344203410636812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 7453367395972985421850) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 9076743951245441122378) (lf 3391773) (lf 3391773))) (node (node (lf 963870386017198226) (lf 7600869300864496861228) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564735) (lf 9002686725987477143566) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 9076689887159191650340) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 270361) (lf 76974940848136) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 909805197436993550) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675407238955171892) (lf 9003074048749571244070) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878304192119652376))) (node (node (node (lf 900812294652559497) (lf 963872585778118714) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 8707754990291166740488) (lf 3288719405) (lf 3288719405)) (node (lf 133605092909203) (lf 9224317875248083648534) (lf 133605092909203) (lf 133605092909203)) (node (lf 1056893) (lf 129749754937394) (lf 1056893) (lf 1056893))) (node (node (lf 927837191354310794) (lf 6862999526919656341528) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 9395650572) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 9002956948562189631514) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211559) (lf 1099008059236008044) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 7822338320538517733428) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 9076536752677232869390) (lf 17114325175) (lf 17114325175)) (node (lf 136355549839560) (lf 1098968476817408036) (lf 136355549839560) (lf 136355549839560)) (lf 3440993)) (node (node (lf 8412526040113556504708) (lf 8707502788712033533960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486237360156401674) (lf 693636809342795798) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66528440148023) (lf 16509747250) (lf 66528440148023) (lf 66528440148023)) (lf 927831143905607708)))) (node (node (node (node (lf 1597579) (lf 1134996726899245086) (lf 1597579) (lf 1597579)) (node (lf 10920724719606218145800) (lf 6125057697579801018376) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13758980293) (lf 7305658333195195957270) (lf 13758980293) (lf 13758980293)) (node (lf 2056315) (lf 134153975529546) (lf 2056315) (lf 2056315))) (node (node (lf 42334217674763) (lf 963883583041880142) (lf 42334217674763) (lf 42334217674763)) (node (lf 168229171789875) (lf 9224479997138087886856) (lf 168229171789875) (lf 168229171789875)) (node (lf 48934106587207) (lf 7231871359099246788634) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 9002956971651933814852) (lf 3244301) (lf 3244301))) (node (node (lf 5704491033) (lf 6641602571436743295004) (lf 5704491033) (lf 5704491033)) (node (lf 67623924949019) (lf 7453367388276404027404) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054863) (lf 111061680865316) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 8043618172539944263826) (lf 1062927584633036814) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1459212463857270853) (lf 134149948997646) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132507057627309) (lf 1107976775717503014) (lf 132507057627309) (lf 132507057627309)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 747672312316477448) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 137449020801046) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298289549712696230074) (lf 137455329034356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6346382602072256233604) (lf 1144052856904466556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134153036538020) (lf 9002686724887965515788) (lf 134153036538020) (lf 134153036538020)) (node (lf 135254360342678) (lf 134150754304026) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277079) (lf 9076743949046417866822) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856673923078) (lf 7600878300367170224158) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107741) (lf 1107962482066833420) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 7453367401470543560740) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 86441664369572614550798350) (lf 13557047370) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4899528711) (lf 882783599672721422) (lf 4899528711) (lf 4899528711)) (node (lf 16577896691) (lf 7748542329347709157414) (lf 16577896691) (lf 16577896691)) (lf 878285499884830736))) (node (node (node (lf 110510650499205) (lf 1135006073083625524) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877965025420) (lf 909801896485994504) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965201) (lf 9224254824853300346902) (lf 7583965201) (lf 7583965201)) (node (lf 1139548161054703804) (lf 1126008766681628722) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 81605370723245044522893318) (lf 6862900447727854010392) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015642742935) (lf 738667312084975628) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694859) (lf 9076680874462378754074) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522845) (lf 9224434997425697816650) (lf 3522845) (lf 3522845))) (node (node (lf 1677910025) (lf 8855247897879028072492) (lf 1677910025) (lf 1677910025)) (node (lf 8523341883) (lf 84671925010446) (lf 8523341883) (lf 8523341883)) (node (lf 974919) (lf 909817292064899108) (lf 974919) (lf 974919)) (lf 3277139)) (node (node (lf 1351717) (lf 630578722004631560) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 945833994456023054) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905641074869) (lf 1107976775717994534) (lf 136905641074869) (lf 136905641074869)) (lf 963877532842246168))) (node (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 3288670225) (lf 9224263824355973709832) (lf 3288670225) (lf 3288670225)) (node (lf 8929188018558074372242) (lf 1107967979624972310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3195139) (lf 135247849963570) (lf 3195139) (lf 3195139))) (node (node (lf 82209907429036952849072140) (lf 7896017195049270280216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 115458116829196) (lf 8120639513) (lf 8120639513)) (node (lf 1126020317460381850) (lf 1125984577426145306) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391789) (lf 1108019656671527022) (lf 3391789) (lf 3391789))) (node (node (lf 32437673615371) (lf 8855392017465150701620) (lf 32437673615371) (lf 32437673615371)) (node (lf 499769) (lf 7231871352502177021966) (lf 499769) (lf 499769)) (node (lf 136355549610152) (lf 107763280150566) (lf 136355549610152) (lf 136355549610152)) (lf 3244397)) (node (node (lf 3691323431) (lf 6051207670890045292552) (lf 3691323431) (lf 3691323431)) (node (lf 129207314800843) (lf 693636813369327638) (lf 129207314800843) (lf 129207314800843)) (node (lf 140204444672183) (lf 115461874925636) (lf 140204444672183) (lf 140204444672183)) (lf 981874339434151964)))) (node (node (node (node (lf 9463472261) (lf 900827139132686376) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 7305649318299359805448) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 747680008897871894) (lf 13758980237) (lf 13758980237)) (node (lf 69827243499579) (lf 14093762642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 9887797112474236461066) (lf 1080980471888609364) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4094074931) (lf 639588116256112652) (lf 4094074931) (lf 4094074931)) (node (lf 47834326425623) (lf 8707610884998695272474) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 1098986069003452484) (lf 3244303) (lf 3244303))) (node (node (lf 151738242203672) (lf 9297996768450533867548) (lf 151738242203672) (lf 151738242203672)) (node (lf 104466222637210) (lf 9224254819355742208012) (lf 104466222637210) (lf 104466222637210)) (node (lf 6375989279) (lf 134151425392676) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 1286173) (lf 882787998994300950) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 891790796242960398) (lf 117111747322053) (lf 117111747322053)) (node (lf 9298240007368015970476) (lf 8707745999584586399782) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309947))) (node (node (node (lf 4765048839) (lf 1135014320159031342) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 9127215112) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893189830) (lf 945838390623223830) (lf 13893189830) (lf 13893189830)) (node (lf 14020102025499227619388) (lf 945863679390810162) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7527046286980775231620) (lf 6641512492847125954576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 7453178237092054122508) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 891797393312727066) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 1098987168515080262) (lf 3408153) (lf 3408153))) (node (node (lf 100615582834835) (lf 9297996769550045495326) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091067) (lf 82472901722126) (lf 16980091067) (lf 16980091067)) (node (lf 2007269) (lf 9002893903664964468772) (lf 2007269) (lf 2007269)) (lf 3539273)) (node (node (lf 105014031999119) (lf 16375513121) (lf 105014031999119) (lf 105014031999119)) (node (lf 5839052807) (lf 7453376396575170412558) (lf 5839052807) (lf 5839052807)) (node (lf 16577880275) (lf 9076707902657212792870) (lf 16577880275) (lf 16577880275)) (lf 918823943845543952))) (node (node (node (lf 92919001391241) (lf 981884785264377910) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567662002190) (lf 1098953083654127624) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 185823237144659) (lf 9224263832052555104278) (lf 185823237144659) (lf 185823237144659)) (node (lf 115457138711704186097745982) (lf 1098989367538040882) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 113810124972175) (lf 9297870665461944008728) (lf 113810124972175) (lf 113810124972175)) (node (lf 855785096552431766) (lf 747674507313201164) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765696389844703002698) (lf 8707755000186771390490) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490079) (lf 9076897073632771997770) (lf 3490079) (lf 3490079))) (node (node (lf 101165338640520) (lf 7822230230848925761582) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341871) (lf 90169483231246) (lf 8523341871) (lf 8523341871)) (node (lf 16175112393) (lf 8707809048879858073636) (lf 16175112393) (lf 16175112393)) (lf 3490135)) (node (node (lf 160532187676709) (lf 6051171642093026263048) (lf 160532187676709) (lf 160532187676709)) (node (lf 13490512009) (lf 9076861011850404134926) (lf 13490512009) (lf 13490512009)) (node (lf 9298276040563618382004) (lf 9224480013630762303526) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 756694358065217564))) (node (node (node (lf 9597722763) (lf 963880284506996808) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 9224281838754483224584) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 738675004639838234) (lf 64327135158341) (lf 64327135158341)) (node (lf 3318163) (lf 7748524331441874059332) (lf 3318163) (lf 3318163))) (node (node (lf 97316511015053) (lf 9371756720948718764056) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 135249326424076) (lf 16711622839) (lf 16711622839)) (node (lf 1794205) (lf 747687701452734500) (lf 1794205) (lf 1794205)) (lf 3162419)) (node (node (lf 10404224882845128286218) (lf 8855364999165921312826) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564849) (lf 8707610878401625505806) (lf 1564849) (lf 1564849)) (node (lf 137454793089226) (lf 129753513033766) (lf 137454793089226) (lf 137454793089226)) (lf 3482023)) (node (node (lf 100617059377319) (lf 7231799291609604079624) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634004080183119200394) (lf 738672805616582678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117028513516011702) (lf 135253084520516) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1144003926019784732))))) (node (node (node (node (node (lf 17314168838) (lf 819744752982736926) (lf 17314168838) (lf 17314168838)) (node (lf 1384489) (lf 9002686722688942260232) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 738672809643114518) (lf 59928551710789) (lf 59928551710789)) (node (lf 13872528070710259286072) (lf 13288456262) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13624369291) (lf 963882483530252364) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 9224317867551502254088) (lf 16174686381) (lf 16174686381)) (node (lf 7852433477) (lf 8707601877799440515098) (lf 7852433477) (lf 7852433477)) (node (lf 3514795) (lf 8707773037675025088580) (lf 3514795) (lf 3514795))) (node (node (lf 96766755192968) (lf 9371765728147973521432) (lf 96766755192968) (lf 96766755192968)) (node (lf 16711622825) (lf 945832893065084940) (lf 16711622825) (lf 16711622825)) (node (lf 1679517) (lf 747687705479266340) (lf 1679517) (lf 1679517)) (lf 3326259)) (node (node (lf 87421711769739) (lf 9127075848) (lf 87421711769739) (lf 87421711769739)) (node (lf 1614019) (lf 9529868302) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868428) (lf 882796790993535014) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342709))) (node (node (node (lf 13221798021) (lf 837764099630121004) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 9076536749378697986056) (lf 11342766217) (lf 11342766217)) (node (lf 15906480269) (lf 108861718052886) (lf 15906480269) (lf 15906480269)) (node (lf 140204713140467) (lf 134156257230956) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 112709673787531) (lf 1135024766928781398) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171301) (lf 9002650696090946486284) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038939215052822) (lf 10335174682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195157) (lf 909835983762571334) (lf 3195157) (lf 3195157))) (node (node (lf 30238247673863) (lf 6715425577628246376478) (lf 30238247673863) (lf 30238247673863)) (node (lf 4094124077) (lf 909804097925365772) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 909817289648783396) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 10537361549) (lf 891803990382395425) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 1098956382189010958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735119) (lf 7453376409769309945894) (lf 8523735119) (lf 8523735119)) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 954862087988478004) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 129751499767816) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1125982378402398230) (lf 5436465229) (lf 5436465229)) (node (lf 139105067245757) (lf 1126007667169984562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 43432789811215) (lf 6715425569931664982032) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 6125057699778824273932) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 1098962979258777626) (lf 8120901705) (lf 8120901705)) (node (lf 3293467) (lf 9224480031222948347974) (lf 3293467) (lf 3293467))) (node (node (lf 118209782210711) (lf 6862999537914772619308) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 7748308128972945932302) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 8707755005684329529380) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 104464276177038) (lf 909835985037639750) (lf 104464276177038) (lf 104464276177038)) (node (lf 117661570228418) (lf 9076689875064563744782) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727597867061) (lf 9076743931454231822374) (lf 68727597867061) (lf 68727597867061)) (lf 810737553325326360))) (node (node (node (lf 900803498022609028) (lf 918841538850160698) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 96768768655502) (lf 9002893888271801679880) (lf 96768768655502) (lf 96768768655502)) (node (lf 120410819158163) (lf 8707809041183276679190) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114808510) (lf 1098993765584617522) (lf 17114808510) (lf 17114808510))) (node (node (lf 783713206245908618) (lf 6862972505321892069400) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 9002758782482003574796) (lf 1515577) (lf 1515577)) (node (lf 16846119115) (lf 9002920919765170602010) (lf 16846119115) (lf 16846119115)) (node (lf 3260709) (lf 1108000964973805650) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 7896044232040197341236) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 8707601871202370748430) (lf 17114325179) (lf 17114325179)) (node (lf 16712081577) (lf 1062939679395774500) (lf 16712081577) (lf 16712081577)) (lf 3318163)) (node (node (lf 8412526040113757855906) (lf 7305550239107557474312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 50032947060747) (lf 9076897040647423164430) (lf 50032947060747) (lf 50032947060747)) (node (lf 69827109511223) (lf 15838576690) (lf 69827109511223) (lf 69827109511223)) (lf 878304192388087836)))) (node (node (node (node (lf 1597573) (lf 927848736225869854) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 8707556831907562078216) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 91269531746326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130745) (lf 115462277578826) (lf 16712130745) (lf 16712130745))) (node (node (lf 42332338626571) (lf 1135019267223158860) (lf 42332338626571) (lf 42332338626571)) (node (lf 32439284441139) (lf 1125974681821495304) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 9224110711864247484442) (lf 16443416773) (lf 16443416773)) (node (lf 3260681) (lf 9224281871739832057924) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 6641539521041959993372) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 1107962482066341900) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087631) (lf 11006263332) (lf 6376087631) (lf 6376087631)) (lf 3506487)) (node (node (lf 120409073901723) (lf 9529729038) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 115458251046926) (lf 1613893) (lf 1613893)) (node (lf 132507057873101) (lf 1062940778772709414) (lf 132507057873101) (lf 132507057873101)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 981879287706239020) (lf 2617319431) (lf 2617319431)) (node (lf 11879653513) (lf 7305658325498614562824) (lf 11879653513) (lf 11879653513)) (node (lf 52232104534087) (lf 10067230742) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372081034555501134010) (lf 16509747310) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 112710479126669) (lf 1144034163059310682) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 7231799293808627335180) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116066455) (lf 115459056353306) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 8707809067571555745862) (lf 3162391) (lf 3162391))) (node (node (lf 47830836371463) (lf 8043591150937750011934) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 9002956940865608237068) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1098968476816916516) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 1302559) (lf 13154394180) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 7453367389375915655182) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132188794928) (lf 9002902911963730853926) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3383707))) (node (node (node (lf 9740061028098951421958) (lf 981883685752750132) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 846773498580074636) (lf 137448081276936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 8707745990788493377558) (lf 5436448841) (lf 5436448841)) (node (lf 16980549869) (lf 108859033698354) (lf 16980549869) (lf 16980549869))) (node (node (lf 81605370651179753903570950) (lf 6715317487938654404632) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101717107859607) (lf 7453223273088327909388) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 7748515301152875118618) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 9224317903835385970762) (lf 3440925) (lf 3440925))) (node (node (lf 963870386419859607) (lf 7822230229749414133804) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341815) (lf 9076473702282449567758) (lf 4228341815) (lf 4228341815)) (node (lf 974959) (lf 9224263839749136498724) (lf 974959) (lf 974959)) (lf 3162451)) (node (node (lf 270353) (lf 630578717978099720) (lf 270353) (lf 270353)) (node (lf 44535120453641) (lf 9002920913168100835342) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905641320629) (lf 9076861025044543668262) (lf 136905641320629) (lf 136905641320629)) (lf 900827138058944536))) (node (node (node (lf 1138699) (lf 963877535123947578) (lf 1138699) (lf 1138699)) (node (lf 3288719377) (lf 891787500392595464) (lf 3288719377) (lf 3288719377)) (node (lf 133605361344659) (lf 1062931982814380054) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056889) (lf 1099008059235991602) (lf 1056889) (lf 1056889))) (node (node (lf 1187857) (lf 7379508360984463310872) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 107761535320076) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 1062934181837635610) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 1108015258624966764) (lf 3424553) (lf 3424553))) (node (node (lf 32437539397643) (lf 7822347327737772490804) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819226783) (lf 9224110705267177717774) (lf 12819226783) (lf 12819226783)) (node (lf 136355549839528) (lf 1125990074984284196) (lf 136355549839528) (lf 136355549839528)) (lf 3473761)) (node (node (lf 1368103) (lf 639585921259388936) (lf 1368103) (lf 1368103)) (node (lf 1486237360290619402) (lf 7231817313704694988822) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826975031351) (lf 16778215474) (lf 69826975031351) (lf 69826975031351)) (lf 954852741669879836)))) (node (node (node (node (lf 1335443) (lf 878297596123529256) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218129416) (lf 90169080578056) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130305886871749) (lf 7453232285785140805654) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827377979483) (lf 135253487173706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 24740957921293) (lf 1135020366734786638) (lf 24740957921293) (lf 24740957921293)) (node (lf 168229171806259) (lf 5682236762817187397644) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587159) (lf 7305658335394219212826) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293453) (lf 9076743947946906239044) (lf 3293453) (lf 3293453))) (node (node (lf 5704687645) (lf 6862999529118679597084) (lf 5704687645) (lf 5704687645)) (node (lf 11585104751533025091610) (lf 7748515293456293724172) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 115459727441956) (lf 8523604055) (lf 8523604055)) (lf 3506491)) (node (node (lf 8043618172539944263818) (lf 1062927586042937358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 178125984563269) (lf 135249460641806) (lf 178125984563269) (lf 178125984563269)) (node (lf 9298240007368016167116) (lf 7305793449980110340134) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 918829992434565166) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 9002758780282980319240) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 882787994900512790) (lf 61028197523471) (lf 61028197523471)) (node (lf 2072701) (lf 137455463252086) (lf 2072701) (lf 2072701))) (node (node (lf 7526974222789667537028) (lf 5756068777307456864272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 9224047653772882788364) (lf 1499191) (lf 1499191)) (node (lf 135254360244374) (lf 135250265948186) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293463) (lf 9224317901636362715206) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044749778950) (lf 9297978755151535980574) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685107381) (lf 9224470992137856385036) (lf 12685107381) (lf 12685107381)) (node (lf 1990819) (lf 7748515306650433257508) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 14093533217) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5839118407) (lf 9002893891570336563214) (lf 5839118407) (lf 5839118407)) (node (lf 16846332147) (lf 8707773021182350671910) (lf 16846332147) (lf 16846332147)) (lf 878287698908119056))) (node (node (node (lf 92919001325701) (lf 837769597188259894) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763625100) (lf 945830694041829384) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 7453376400973216923670) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 945866977925742642) (lf 2089087) (lf 2089087))) (node (node (lf 96216999387275) (lf 7379409281792660979736) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322663) (lf 9002749775282748817420) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 9224254827052323602458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359007) (lf 1098989367538335818) (lf 3359007) (lf 3359007))) (node (node (lf 3825410071) (lf 9297969755648862617644) (lf 3825410071) (lf 3825410071)) (node (lf 4228309023) (lf 693632415322816526) (lf 4228309023) (lf 4228309023)) (node (lf 974887) (lf 9002920925262728740900) (lf 974887) (lf 974887)) (lf 3293523)) (node (node (lf 29140078370853) (lf 9076428662987640897544) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039095304) (lf 9002956941965119864846) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104664330421) (lf 1125991174495911974) (lf 139104664330421) (lf 139104664330421)) (lf 981874339165716504))) (node (node (node (lf 1812062219) (lf 1135014320964337722) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 7748542312855034740744) (lf 7583703057) (lf 7583703057)) (node (lf 8929206032956583854226) (lf 1125982378402889750) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3227907) (lf 137447141654578) (lf 3227907) (lf 3227907))) (node (node (lf 82209907429036952849072136) (lf 8043591147639215128600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 129751768203276) (lf 12416639157) (lf 12416639157)) (node (lf 1794261) (lf 9224470999834437779482) (lf 1794261) (lf 1794261)) (node (lf 3359023) (lf 1126034055449444462) (lf 3359023) (lf 3359023))) (node (node (lf 50029859659787) (lf 9150539922645040398388) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 7305658328797149446158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846266603) (lf 108862791794726) (lf 16846266603) (lf 16846266603)) (lf 3309933)) (node (node (lf 2751782919) (lf 6124994647185017716744) (lf 2751782919) (lf 2751782919)) (node (lf 120410416439435) (lf 9002704744784033169430) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905775308983) (lf 129755526299716) (lf 136905775308983) (lf 136905775308983)) (lf 1116982328255512604)))) (node (node (node (node (lf 11074084997) (lf 981877088682983464) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 7453223270889304653832) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871693) (lf 9076545764274534137878) (lf 130305886871693) (lf 130305886871693)) (node (lf 1702429936701104218) (lf 134154512400466) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 9887797121270329483274) (lf 1135023665269669972) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3557187621) (lf 7231763265011608305676) (lf 3557187621) (lf 3557187621)) (node (lf 65426781003799) (lf 747682207921127450) (lf 65426781003799) (lf 65426781003799)) (node (lf 3457297) (lf 1107993268392411204) (lf 3457297) (lf 3457297))) (node (node (lf 151738242203676) (lf 9371783744745506291740) (lf 151738242203676) (lf 151738242203676)) (node (lf 137451705696443) (lf 7453376395475658784780) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523603999) (lf 135250937036836) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 1946378253) (lf 10335035418) (lf 1946378253) (lf 1946378253)) (node (lf 112713432342661) (lf 909805195020877838) (lf 112713432342661) (lf 112713432342661)) (node (lf 9298226494919463764140) (lf 882796793812254758) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342715))) (node (node (node (lf 1122313) (lf 837768497676632116) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410572) (lf 107761266884616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 113813011087502) (lf 1062931982679687190) (lf 113813011087502) (lf 113813011087502)) (node (lf 14020102025499227553852) (lf 1062957271447273522) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 7527046286980976582788) (lf 7600743184681767469072) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 34638307680279) (lf 7748326142271943819276) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901719) (lf 909811792090644506) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 1107994367904038982) (lf 3424537) (lf 3424537))) (node (node (lf 118207768879251) (lf 9371783745845017919518) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058221) (lf 675618012786769934) (lf 12685058221) (lf 12685058221)) (node (lf 1876165) (lf 9076680879959936892964) (lf 1876165) (lf 1876165)) (lf 3162443)) (node (node (lf 855771350710796430) (lf 16509747233) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027664488512367419398) (lf 7748524301755060109326) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846315731) (lf 9224281855247157641254) (lf 16846315731) (lf 16846315731)) (lf 954870333050617872))) (node (node (node (lf 110511187435657) (lf 1135007172595253302) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594819598) (lf 1107960283043086344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 185823505580115) (lf 7748542320551616135190) (lf 185823505580115) (lf 185823505580115)) (node (lf 115457138711701987074490430) (lf 1107996566926999602) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 113811198713999) (lf 9371657641756916432920) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 7305658327697637818380) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765696389844702937114) (lf 891797395997245466) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522847) (lf 9224471026222716846154) (lf 3522847) (lf 3522847))) (node (node (lf 10268885128) (lf 7379517383576880857140) (lf 10268885128) (lf 10268885128)) (node (lf 8523341855) (lf 738668407570071566) (lf 8523341855) (lf 8523341855)) (node (lf 16711983305) (lf 945846089083928612) (lf 16711983305) (lf 16711983305)) (lf 3359067)) (node (node (lf 99517413531813) (lf 6124958618387998687240) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 9224434964440348983310) (lf 13490495625) (lf 13490495625)) (node (lf 9150688575524852891828) (lf 13153894450) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 774708756574732316))) (node (node (node (lf 10403029131) (lf 981894680869027912) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 8707809033486695284744) (lf 11879702673) (lf 11879702673)) (node (lf 5704933445) (lf 7231862351899992031258) (lf 5704933445) (lf 5704933445)) (node (lf 3326211) (lf 891820485741428804) (lf 3326211) (lf 3326211))) (node (node (lf 97316510998665) (lf 7379517368183718068248) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 137448349712396) (lf 12416622761) (lf 12416622761)) (node (lf 1745101) (lf 7231871364596804927524) (lf 1745101) (lf 1745101)) (lf 3195187)) (node (node (lf 10404368998033204142090) (lf 8043735281518988918842) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548473) (lf 747675610851360782) (lf 1548473) (lf 1548473)) (node (lf 1941613) (lf 11140972582) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 819750800968704162) (lf 7305586267904576503816) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8634058123378647646346) (lf 7231862349700968775702) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144050661371592886) (lf 137452107808836) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 878294296917508126))))) (node (node (node (node (node (lf 1138821) (lf 837759151492251678) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 9076473698983914684424) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 9002749780780306956310) (lf 42336231399437) (lf 42336231399437)) (node (lf 13872528070710125068344) (lf 134153707094086) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 909811796654784651) (lf 981896879892283468) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879653521) (lf 9003074032256896827400) (lf 11879653521) (lf 11879653521)) (node (lf 14295916741) (lf 738675008666370074) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 909834884250943556) (lf 3547567) (lf 3547567))) (node (node (lf 96766755176584) (lf 7822257240352062128152) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622809) (lf 1062926485121548300) (lf 16711622809) (lf 16711622809)) (node (lf 2072733) (lf 9002758795676143108132) (lf 2072733) (lf 2072733)) (lf 3359031)) (node (node (lf 102815008792731) (lf 9127862280) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 107761669537806) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868396) (lf 891803990382493734) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3252619))) (node (node (node (lf 882795696314450053) (lf 918828892922937388) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879653541) (lf 9224110701968642834440) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 111060741341206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204713140459) (lf 135255768875116) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86321394720901) (lf 1144031966183538774) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025317) (lf 9076437672385918910476) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 107762474844186) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277077) (lf 9002920943954426413126) (lf 3277077) (lf 3277077))) (node (node (lf 47830433718279) (lf 6862999530218191224862) (lf 47830433718279) (lf 47830433718279)) (node (lf 4094124061) (lf 9002920912068589207564) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 945846087204618276) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 12684861595) (lf 891803994342080550) (lf 12684861595) (lf 12684861595)) (node (lf 8412670170696942895236) (lf 1107963581577969678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735087) (lf 7748524314949199642662) (lf 8523735087) (lf 8523735087)) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 954870335466537012) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 9127706632) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 7305793441184017317910) (lf 5436465225) (lf 5436465225)) (node (lf 16980599021) (lf 909835981346619442) (lf 16980599021) (lf 16980599021))) (node (node (lf 43433863553039) (lf 7822230214356251344912) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161703) (lf 90169349013516) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 1107970178647736346) (lf 5973286937) (lf 5973286937)) (node (lf 3326235) (lf 945866979804856394) (lf 3326235) (lf 3326235))) (node (node (lf 819742003801809042) (lf 7379508371979579588652) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091037) (lf 8707538820807587446798) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 891802893555384356) (lf 16443547845) (lf 16443547845)) (lf 3457357)) (node (node (lf 270367) (lf 1126008767151816774) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 7748542316153569624078) (lf 1646665) (lf 1646665)) (node (lf 1675407239156768852) (lf 9224317884044176670758) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 878300893584719896))) (node (node (node (lf 900812294115631236) (lf 927848738104918074) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 104465417232526) (lf 9076680864566774104072) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605361377491) (lf 945838392502534166) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114775742) (lf 1108000964973576242) (lf 17114775742) (lf 17114775742))) (node (node (lf 927828394321764490) (lf 7600842268271616311320) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655849) (lf 9076545758776975998988) (lf 3825655849) (lf 3825655849)) (node (lf 14698504347) (lf 8707809043382299934746) (lf 14698504347) (lf 14698504347)) (node (lf 3309861) (lf 1126015363751723090) (lf 3309861) (lf 3309861))) (node (node (lf 17044376608779) (lf 8043618184630142189620) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819292335) (lf 738668411596603406) (lf 12819292335) (lf 12819292335)) (node (lf 16174882985) (lf 9003074047650059616292) (lf 16174882985) (lf 16174882985)) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 7453124191697502322696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1486237360290627659) (lf 6051225692985136201750) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121147479) (lf 901170) (lf 8121147479) (lf 8121147479)) (lf 900827138327379996)))) (node (node (node (node (lf 1204363) (lf 963877533244899358) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 693629116787933192) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386380) (lf 747680004871340054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16712114361) (lf 129755928952906) (lf 16712114361) (lf 16712114361))) (node (node (lf 24740957888523) (lf 1135019269370642508) (lf 24740957888523) (lf 24740957888523)) (node (lf 1378133375436881971) (lf 9076897037348888281096) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134154714497220) (lf 91269800181786) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326217) (lf 8707809066472044118084) (lf 3326217) (lf 3326217))) (node (node (lf 115459056910483) (lf 6715326497336932417564) (lf 115459056910483) (lf 115459056910483)) (node (lf 34638576115739) (lf 1125976880844259340) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604059) (lf 107763145932836) (lf 8523604059) (lf 8523604059)) (lf 3522871)) (node (node (lf 6862900449933387776138) (lf 945833992576573454) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 129751902421006) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873069) (lf 91266847490086) (lf 132507057873069) (lf 132507057873069)) (lf 3473785))) (node (node (node (lf 4764803079) (lf 1080958479508570156) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 7453232278088559411208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556295) (lf 134150485868566) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372081034555501002938) (lf 16778215534) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 112710479093893) (lf 1135043456478969976) (lf 112710479093893) (lf 112710479093893)) (node (lf 134153036562613) (lf 8707538819708075819020) (lf 134153036562613) (lf 134153036562613)) (node (lf 135254360342726) (lf 129752707727386) (lf 135254360342726) (lf 135254360342726)) (node (lf 3211543) (lf 945864780781600838) (lf 3211543) (lf 3211543))) (node (node (lf 47832447049751) (lf 6863008537417445982238) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9224317869750525509644) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1125990074983792676) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 17044242358287) (lf 13288128545) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302198343) (lf 7748515294555805351950) (lf 5302198343) (lf 5302198343)) (node (lf 16175177905) (lf 9076689888258703278118) (lf 16175177905) (lf 16175177905)) (lf 3441023))) (node (node (node (lf 9740205143287027277830) (lf 1080962877555081268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062952877965025444) (lf 882780298319118344) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436448785) (lf 882787997719232534) (lf 5436448785) (lf 5436448785)) (node (lf 139104664527037) (lf 1098987168514752562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 81605370723237347941498886) (lf 6420178589958019465240) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802102669479) (lf 7748371178268217606156) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195859) (lf 882790196742488090) (lf 67626341195859) (lf 67626341195859)) (node (lf 3473693) (lf 1062960570116702282) (lf 3473693) (lf 3473693))) (node (node (lf 963870386419851410) (lf 7896017206044386557996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341807) (lf 6051225688587089690638) (lf 4228341807) (lf 4228341807)) (node (lf 909383) (lf 7748542328248197529636) (lf 909383) (lf 909383)) (lf 3195219)) (node (node (lf 1351843) (lf 7748263089678137262088) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 9076707889463073259534) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104933028053) (lf 9224434977634488516646) (lf 139104933028053) (lf 139104933028053)) (lf 918823944382414872))) (node (node (node (lf 1006739467) (lf 981886984287633466) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 9002902895471056437256) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056162730178) (lf 9003074039953478221846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1056881) (lf 1108015258624950322) (lf 1056881) (lf 1056881))) (node (node (lf 9346855575561) (lf 7527082313574408159256) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 108861046964236) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 9224434971037418749978) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457321) (lf 1126029657402884204) (lf 3457321) (lf 3457321))) (node (node (lf 50029725442059) (lf 7896161325630509187124) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325167) (lf 91268994875406) (lf 17114325167) (lf 17114325167)) (node (lf 131956697792680) (lf 9224471005331995918372) (lf 131956697792680) (lf 131956697792680)) (lf 3514795)) (node (node (lf 30239724216359) (lf 9002650693891923230728) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 7453178242589612261398) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575)) (lf 954870333855924252)))) (node (node (node (node (lf 1597587) (lf 810740302842593320) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 738665109035188232) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 7748380190965030502422) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827377979451) (lf 137452510462026) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 42333143965709) (lf 963886881576763476) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 6124958620587021942796) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 7453232287984164061210) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326221) (lf 9224317900536851087428) (lf 3326221) (lf 3326221))) (node (node (lf 151736094523416) (lf 8043591149838238384156) (lf 151736094523416) (lf 151736094523416)) (node (lf 138001394393243) (lf 882782500161093644) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 10066599958) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178126521434181) (lf 137448483930126) (lf 178126521434181) (lf 178126521434181)) (node (lf 9298240007368016167084) (lf 7453367402570055188518) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244411))) (node (node (node (lf 2617434119) (lf 927848737299611694) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 9076545756577952743432) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 891795194289471510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727732084845) (lf 891820483057057842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7527046280383705464964) (lf 5829855753602429288464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772796967) (lf 84671790792716) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 137449289236506) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 1062958371093446726) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238889312262) (lf 7896044219945569435678) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685107373) (lf 6051207674188580175886) (lf 12685107373) (lf 12685107373)) (node (lf 1089999767986520226) (lf 8707745998485074772004) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3342663)) (node (node (lf 87421577519247) (lf 901153) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834057990151) (lf 9076680867865308987406) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 909818391576526886) (lf 16443662547) (lf 16443662547)) (lf 878294295977984016))) (node (node (node (lf 110511187370117) (lf 918834390481076278) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 1062924286098292744) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 891795196973989910) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827243729007) (lf 1062960569982206002) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 113809185431691) (lf 7600770210677578252312) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322647) (lf 9076536751577721241612) (lf 135802505322647) (lf 135802505322647)) (node (lf 67626072694811) (lf 7453376403172240179226) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408159) (lf 1107996566927294538) (lf 3408159) (lf 3408159))) (node (node (lf 5972893719) (lf 9371756731943835041836) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 9002704740385986658318) (lf 8523341879) (lf 8523341879)) (node (lf 581671) (lf 9076707901557701165092) (lf 581671) (lf 581671)) (lf 3342675)) (node (node (lf 160531650773029) (lf 5534662808028219293704) (lf 160531650773029) (lf 160531650773029)) (node (lf 13490512069) (lf 1062927584767868942) (lf 13490512069) (lf 13490512069)) (node (lf 9298276040563618513108) (lf 9076897053841562697766) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1134996726496591896))) (node (node (node (lf 5033287691) (lf 1144016570873266234) (lf 5033287691) (lf 5033287691)) (node (lf 91882494582086001678942224) (lf 909801898902110216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8929206034056095482002) (lf 6125057707475405668378) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3260675) (lf 1108019656671526962) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849055752) (lf 9150395792063801491480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 9396142092) (lf 12416639145) (lf 12416639145)) (node (lf 1794253) (lf 9224480007033692536858) (lf 1794253) (lf 1794253)) (node (lf 3457327) (lf 1126035154961088622) (lf 3457327) (lf 3457327))) (node (node (lf 50031738740763) (lf 9298113875234985246772) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 7453232281387094294542) (lf 1564861) (lf 1564861)) (node (lf 15906726091) (lf 111061815083046) (lf 15906726091) (lf 15906726091)) (lf 3342701)) (node (node (lf 3691307015) (lf 82472499068936) (lf 3691307015) (lf 3691307015)) (node (lf 8634058124478226456770) (lf 6125057705276382412822) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1144050661371822294) (lf 13154238532) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1134996726765027356)))) (node (node (node (node (lf 13221568645) (lf 1134999476013858856) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 8707601867903835865096) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480325) (lf 9224119716864478986262) (lf 15906480325) (lf 15906480325)) (node (lf 13946306041455445753914) (lf 135254024044626) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 9887797121271134789642) (lf 1135023667417153620) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64324987412517) (lf 7305550241306580729868) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9002758790178584969242) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490065) (lf 1126007667170328644) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 9371927859933582409756) (lf 1237015) (lf 1237015)) (node (lf 137451571470490) (lf 7748524300655548481548) (lf 137451571470490) (lf 137451571470490)) (node (lf 105785658223678075989245982) (lf 137449960325156) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473729)) (node (node (lf 4093878299) (lf 11006148641) (lf 4093878299) (lf 4093878299)) (node (lf 117111747289221) (lf 945833992576712718) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298240007367613317292) (lf 9002893904764476096550) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 900818892459933748) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318390243469) (lf 108860778528776) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893189774) (lf 82470754467862) (lf 13893189774) (lf 13893189774)) (node (lf 14020102025498824900668) (lf 107759522054194) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 65425170161715) (lf 8707556834106585333772) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401625) (lf 945840589646479386) (lf 5973401625) (lf 5973401625)) (node (lf 3195163) (lf 1126008766681956422) (lf 3195163) (lf 3195163))) (node (node (lf 118208171548823) (lf 9371927861033094037534) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 7231799294908138962958) (lf 12685058205) (lf 12685058205)) (node (lf 1876133) (lf 9224254832549881741348) (lf 1876133) (lf 1876133)) (lf 3244363)) (node (node (lf 87421510402190) (lf 16778215457) (lf 87421510402190) (lf 87421510402190)) (node (lf 118211393167559) (lf 8707754993589701623822) (lf 118211393167559) (lf 118211393167559)) (node (lf 1126035163149394130) (lf 8707809049979369701414) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 963877532305375248))) (node (node (node (lf 110512261177481) (lf 1135014320695902262) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 1125974681821003784) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505596499) (lf 909809595483504662) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578889919) (lf 1126010965704917042) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 113810124955787) (lf 6641602569237720039448) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 7453232280287582666764) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698569931) (lf 9224263834251578359834) (lf 14698569931) (lf 14698569931)) (node (lf 3178789) (lf 1062964968163213394) (lf 3178789) (lf 3178789))) (node (node (lf 12349284502) (lf 7822239241346715402292) (lf 12349284502) (lf 12349284502)) (node (lf 12819325111) (lf 7231862345302922264590) (lf 12819325111) (lf 12819325111)) (node (lf 16711983273) (lf 9002956954059747770404) (lf 16711983273) (lf 16711983273)) (lf 3391835)) (node (node (lf 95119098552453) (lf 78074452492296) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514207752328) (lf 1098956382189502478) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298262528114529304756) (lf 13288128562) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 810737553593761820))) (node (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 945830695921139720) (lf 16174686383) (lf 16174686383)) (node (lf 7852433491) (lf 7305649328194964455450) (lf 7852433491) (lf 7852433491)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 792713258540826760) (lf 7600878297068635340824) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416622745) (lf 882782497342373900) (lf 12416622745) (lf 12416622745)) (node (lf 2072789) (lf 7305658340891777351716) (lf 2072789) (lf 2072789)) (lf 3227955)) (node (node (lf 10404369013426366930954) (lf 9298140900131284402234) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 9002758783581515202574) (lf 1548465) (lf 1548465)) (node (lf 68727060930637) (lf 134151559610406) (lf 68727060930637) (lf 68727060930637)) (lf 3178869)) (node (node (lf 95668787273890) (lf 7453160220494521352200) (lf 95668787273890) (lf 95668787273890)) (node (lf 8634058124478159274122) (lf 7453223278585886048278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144050111280234678) (lf 111063962566726) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 783715955963707422))))) (node (node (node (node (node (lf 1204357) (lf 878304192522305566) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 84671522357256) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 9076536757075279380502) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130805) (lf 135253218738246) (lf 16712130805) (lf 16712130805))) (node (node (lf 1155085) (lf 1080976071694614604) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1098953083654619144) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 9002749782979330211866) (lf 16443416787) (lf 16443416787)) (node (lf 3178761) (lf 9002920942854914785348) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 9371783742546483036184) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 76973196328972) (lf 1531963) (lf 1531963)) (node (lf 1135026967093543068) (lf 9076545771971115532324) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3424567)) (node (node (lf 102815008776339) (lf 9395511308) (lf 102815008776339) (lf 102815008776339)) (node (lf 1663171) (lf 108861181181966) (lf 1663171) (lf 1663171)) (node (lf 1639371844329504812) (lf 909818389160411174) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408249))) (node (node (node (lf 1006706695) (lf 954857689941966892) (lf 1006706695) (lf 1006706695)) (node (lf 12416524453) (lf 91268592222216) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 115458787917846) (lf 1695823) (lf 1695823)) (node (lf 140204578791611) (lf 137454792163436) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 95117487743109) (lf 1117012565295038554) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 82472767504396) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 108861986488346) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 9076707920249398837318) (lf 3293461) (lf 3293461))) (node (node (lf 47832447000599) (lf 7822230222052832739358) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9076707888363561631756) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 1062939679261081636) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 12684861581) (lf 409633) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172895966150788) (lf 1125977980355887118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 8707755006783841157158) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 963869287243235380) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 134149546344456) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 7453367393773962166294) (lf 7583965263) (lf 7583965263)) (node (lf 139105067180221) (lf 945864778902454322) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 43432789794827) (lf 5829873772398985314328) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 738667308058443788) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 1125984577425653786) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 9002956974950468698186) (lf 3375389) (lf 3375389))) (node (node (lf 963857191877664914) (lf 7527082324569524437036) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9298010295745849426076) (lf 675618016813301774) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443547813) (lf 9002902910864219226148) (lf 16443547813) (lf 16443547813)) (lf 3490125)) (node (node (lf 270365) (lf 1098993766457311314) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 8707773007988211138574) (lf 44535120453701) (lf 44535120453701)) (node (lf 1675405039931916340) (lf 1062940778907402278) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 837759151089598488))) (node (node (node (lf 900812294652502148) (lf 954865386523361338) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465350049934) (lf 9224254817156718952456) (lf 104465350049934) (lf 104465350049934)) (node (lf 120410953375891) (lf 9002956946363166375958) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056895) (lf 1126015363751493682) (lf 1056895) (lf 1056895))) (node (node (lf 927837190414786698) (lf 6715425574329711493144) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655833) (lf 9224119711366920847372) (lf 3825655833) (lf 3825655833)) (node (lf 16846119067) (lf 945840591525789722) (lf 16846119067) (lf 16846119067)) (node (lf 3326245) (lf 9224471030620763357266) (lf 3326245) (lf 3326245))) (node (node (lf 32437673631771) (lf 7822320306140008218676) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 9002749776382260445198) (lf 12819292319) (lf 12819292319)) (node (lf 16711753897) (lf 9076861023945032040484) (lf 16711753897) (lf 16711753897)) (lf 3408225)) (node (node (lf 8412526037914533249156) (lf 7748272096877392019464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486230763086635018) (lf 84672461881366) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8121147447) (lf 16375513138) (lf 8121147447) (lf 8121147447)) (lf 918823944650850332)))) (node (node (node (node (lf 1335435) (lf 981874339568369694) (lf 1335435) (lf 1335435)) (node (lf 10920724715757726105608) (lf 9224065665972369047560) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12249124496039062568972) (lf 7231871356900223533078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905708437688) (lf 13556891722) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42333143932939) (lf 1144026466477916236) (lf 42333143932939) (lf 42333143932939)) (node (lf 168228903354419) (lf 9224470989938833129480) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 747682203894595610) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 945863681269973060) (lf 3178765) (lf 3178765))) (node (node (lf 3557007385) (lf 9371657643955939688476) (lf 3557007385) (lf 3557007385)) (node (lf 67624193450035) (lf 7305793435686459179020) (lf 67624193450035) (lf 67624193450035)) (node (lf 6376087583) (lf 108862657576996) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 945833995731091470) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463857270853) (lf 9530359822) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104396091565) (lf 1098969576328544294) (lf 139104396091565) (lf 139104396091565)) (lf 3539321))) (node (node (node (lf 1543626759) (lf 1116987276527599660) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 8707610875103090622472) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 135249997512726) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372081034554964132026) (lf 135256305746036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 112711552966797) (lf 1144052854756982908) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152768102564) (lf 675616917301673996) (lf 134152768102564) (lf 134152768102564)) (node (lf 118211594469526) (lf 10335666202) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227927) (lf 9002956972751445442630) (lf 3227927) (lf 3227927))) (node (node (lf 47832446984199) (lf 7379517371482252951582) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389107757) (lf 1098955282677874700) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 7305793448880598712356) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 86441664369572614550798358) (lf 13556596769) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5839069255) (lf 8707745986390446866446) (lf 5839069255) (lf 5839069255)) (node (lf 16175169712) (lf 9224263840848648126502) (lf 16175169712) (lf 16175169712)) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 1116991674574110772) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062946280693858444) (lf 891787497708077064) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436416017) (lf 9002893895968383074326) (lf 5436416017) (lf 5436416017)) (node (lf 16980549821) (lf 1107994367903711282) (lf 16980549821) (lf 16980549821))) (node (node (lf 81605370723245044590043142) (lf 6641539518842936737816) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135802102669463) (lf 8707601870102859120652) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 9002893898167406329882) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 9003074068540780544074) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 8043591158634331406380) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 6125012664882062114830) (lf 4228341791) (lf 4228341791)) (node (lf 909351) (lf 8707773020082839044132) (lf 909351) (lf 909351)) (lf 3227987)) (node (node (lf 1368227) (lf 8707493781512778776584) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 8707809036785230168078) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104933028021) (lf 1098969576329035814) (lf 139104933028021) (lf 139104933028021)) (lf 954870333587488792))) (node (node (node (lf 1812045835) (lf 981891933633462330) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 9076689871766028861448) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 9076861016248450646038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 134148204118066) (lf 3162371) (lf 3162371))) (node (node (lf 82209907356971112272592904) (lf 7822230218754297856024) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 111060070252556) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 1107970178648227866) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522857) (lf 9224471044914414518380) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 8043735278220454035508) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 747675606824828942) (lf 17114325151) (lf 17114325151)) (node (lf 136354744303784) (lf 11140481062) (lf 136354744303784) (lf 136354744303784)) (lf 3539297)) (node (node (lf 30239321546759) (lf 9076437670186895654920) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813212455051) (lf 8707556839604143472662) (lf 113813212455051) (lf 113813212455051)) (node (lf 140204444672215) (lf 111063828348996) (lf 140204444672215) (lf 140204444672215)) (lf 963877533110681628)))) (node (node (node (node (lf 873787397950750852) (lf 837761900606865448) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101716168335525) (lf 7231862342004387381256) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480331) (lf 8707610882799672016918) (lf 15906480331) (lf 15906480331)) (node (lf 68727731871803) (lf 129756465823826) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 42334217805837) (lf 981901277938794580) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639475) (lf 78074720927756) (lf 3825639475) (lf 3825639475)) (node (lf 65426781003847) (lf 7748380193164053757978) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211535) (lf 9003074065242245660740) (lf 3211535) (lf 3211535))) (node (node (lf 151738242007064) (lf 9297969746852769595420) (lf 151738242007064) (lf 151738242007064)) (node (lf 138001528610971) (lf 9076680866765797359628) (lf 138001528610971) (lf 138001528610971)) (node (lf 8523604047) (lf 11006754852) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 882787994900373526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 178126521466949) (lf 882783596854001678) (lf 178126521466949) (lf 178126521466949)) (node (lf 8855504637150434525356) (lf 7748515307749944885286) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277179))) (node (node (node (lf 4764917767) (lf 963877534318641198) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 9224119709167897591816) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813078204559) (lf 909809593067388950) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020102025499227619436) (lf 909834881834975282) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7527046286980976582794) (lf 6420151563962208682000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772796951) (lf 693631311784656908) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401685) (lf 882790193923768346) (lf 5973401685) (lf 5973401685)) (node (lf 3375385) (lf 9224434995226674561094) (lf 3375385) (lf 3375385))) (node (node (lf 10256777044239291965446) (lf 8043618172535514284062) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107357) (lf 6124994650483552600078) (lf 12685107357) (lf 12685107357)) (node (lf 1941733) (lf 882795694300626980) (lf 1941733) (lf 1941733)) (lf 3457353)) (node (node (lf 105014032031887) (lf 1056878) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302181895) (lf 9224254820455253835790) (lf 5302181895) (lf 5302181895)) (node (lf 16846348531) (lf 9002920926362240368678) (lf 16846348531) (lf 16846348531)) (lf 774708755769425936))) (node (node (node (lf 110512261111941) (lf 963877534855512118) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 74774173073416) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846528083) (lf 9076689879462610255894) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 115457138711704186634616894) (lf 111058056986674) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 96217938927759) (lf 7822131139562495524888) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 91268860657676) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072629275) (lf 7748524308352129875994) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473695) (lf 1126010965705211978) (lf 3473695) (lf 3473695))) (node (node (lf 84628054252200188107210760) (lf 8043618180232095678508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 6125057700878335901710) (lf 4228243487) (lf 4228243487)) (node (lf 16712081637) (lf 9224281854147646013476) (lf 16712081637) (lf 16712081637)) (lf 3359063)) (node (node (lf 160532187643941) (lf 5682236760618164142088) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 9003074035555431710734) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298276040563618513076) (lf 9224471006431507546150) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135014318682636312))) (node (node (node (lf 5033385995) (lf 954873085252239432) (lf 5033385995) (lf 5033385995)) (node (lf 11879702701) (lf 9076707886164538376200) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7453376426261984362564) (lf 3293443) (lf 3293443))) (node (node (lf 79724190736521) (lf 9297969744653746339864) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 134149814779916) (lf 12416639129) (lf 12416639129)) (node (lf 2072795) (lf 91270471270436) (lf 2072795) (lf 2072795)) (lf 3211569)) (node (node (lf 50031738707979) (lf 9371900851529957670964) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 7748380186566983991310) (lf 1564857) (lf 1564857)) (node (lf 16846250187) (lf 115459861659686) (lf 16846250187) (lf 16846250187)) (lf 3285391)) (node (node (lf 10846928735012546469894) (lf 675614714251886600) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8043708269824413548682) (lf 90170020102166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144050661371822262) (lf 134153572876356) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 1135014318951071772)))) (node (node (node (node (lf 11074117765) (lf 1135014319756378152) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 738665113061720072) (lf 11879653543) (lf 11879653543)) (node (lf 13758931085) (lf 10066739222) (lf 13758931085) (lf 13758931085)) (node (lf 1702428837122097210) (lf 137453047332946) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86321394720907) (lf 981902377450422358) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852171315) (lf 7453124193896525578252) (lf 7852171315) (lf 7852171315)) (node (lf 103366625961301253300994070) (lf 9076545766473557393434) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3522833) (lf 9076897070334237114436) (lf 3522833) (lf 3522833))) (node (node (lf 30238650343447) (lf 6641602572536254922782) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705688218) (lf 891789699415851020) (lf 137451705688218) (lf 137451705688218)) (node (lf 778273) (lf 882795691481907236) (lf 778273) (lf 778273)) (lf 3506497)) (node (node (lf 10478020867438799962124) (lf 11140382753) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8412670172896167502018) (lf 1062927584633176078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523751535) (lf 9076680881059448520742) (lf 8523751535) (lf 8523751535)) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 918833290969448500) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304007577765) (lf 111059801817096) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893157006) (lf 1098960780235522070) (lf 13893157006) (lf 13893157006)) (node (lf 139105067245805) (lf 1098986069003108402) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 17043571204107) (lf 6641602564839673528336) (lf 17043571204107) (lf 17043571204107)) (node (lf 30239992635415) (lf 9002704739286475030540) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1062934181702942746) (lf 5973385289) (lf 5973385289)) (node (lf 3244315) (lf 9076897071433748742214) (lf 3244315) (lf 3244315))) (node (node (lf 118209782161559) (lf 6641602578033813061672) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 7305586271203111387150) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 7453376408669798318116) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 104464276209814) (lf 16778272890) (lf 104464276209814) (lf 104464276209814)) (node (lf 113263121064130) (lf 891790798927478798) (lf 113263121064130) (lf 113263121064130)) (node (lf 2007157) (lf 945847188595556390) (lf 2007157) (lf 2007157)) (lf 734172511369134104))) (node (node (node (lf 110512261243017) (lf 900827140340645946) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105872015) (lf 7453367386077380771848) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9002920917566147346454) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114808566) (lf 1062964968028782642) (lf 17114808566) (lf 17114808566))) (node (node (lf 113811198697611) (lf 7822194189957278826520) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107986675685179542) (lf 8707610877302113878028) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16846119123) (lf 7748542322750639390746) (lf 16846119123) (lf 16846119123)) (node (lf 3195173) (lf 9003074072938827055186) (lf 3195173) (lf 3195173))) (node (node (lf 101165338640520) (lf 7896026217641687826484) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819325103) (lf 7305649321597894688782) (lf 12819325103) (lf 12819325103)) (node (lf 15369576617) (lf 9076743930354720194596) (lf 15369576617) (lf 15369576617)) (lf 3490139)) (node (node (lf 99517145063557) (lf 639585917232857096) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 1107963581578461198) (lf 1663051) (lf 1663051)) (node (lf 9298276040562678857908) (lf 13556596786) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 819744752848519196))) (node (node (node (lf 10403045515) (lf 954875282128011340) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 9002956938666584981512) (lf 11879686313) (lf 11879686313)) (node (lf 5973385285) (lf 7453223280784909303834) (lf 5973385285) (lf 5973385285)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251))) (node (node (lf 79724123619464) (lf 7896026202248525037592) (lf 79724123619464) (lf 79724123619464)) (node (lf 16711622837) (lf 891789696731332620) (lf 16711622837) (lf 16711622837)) (node (lf 1745053) (lf 7453232293481722200100) (lf 1745053) (lf 1745053)) (lf 3277107)) (node (node (lf 10404369013426501148682) (lf 9371927876426256826426) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515697) (lf 9076545759876487626766) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 135251071254566) (lf 68727060930605) (lf 68727060930605)) (lf 3277173)) (node (node (lf 100066833784994) (lf 7748308125674411048968) (lf 100066833784994) (lf 100066833784994)) (node (lf 1679437) (lf 7748371183765775745046) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 115462009143366) (lf 2039929) (lf 2039929)) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p37406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0a302c66b0c09180e3358602833f071c0cf46578cce195a32cc6670cb103be0e580ee8c0319ac30040f5839603d2078c1cb01e1055e0e481568c7319a431c463d8cd218f231bc6690c6d18ee334863a8da31c8c36847158eda1d6236cc76d0db119ee38a867a8e071c5438146c58e2a1b1235ac7150d691aa638a86a88d2b1c5434a468d8e2a1a32361c7630d851ace3b186b28d4f1d8c35346938ec61a4a3a2c7790e891bd63bc86f48e0f1e2c383475d8f421d72388c7a10e211d6e3d5875a8ed31ddc3bf46c18eee1b02352c7770d491d9e3c287708d231e14348451d8f26147213ac79304e91a263c986888ecb1e443be45218ede14823b0c76b0a411c7e3b485208e3b1d9c29046f78eca148228ec7610a390dce38f83728cdf1c741b942758dee09d2001c66f000519ee33d80028ce319c400144d98cd2143430984d89e3f0e0c78f41af838a06ba0d8c1c5036103ce0e580f2836707140d94fb980423ee21d2c02307493eee1c18fbc9f6f0e1c7dd4f3787063cda336c1cb1f6d16ae33685aa9eb70e0c7ad43a387060e8a1fcc38707f10e861c183a0874f0e0c1d34471871211c2237c38908dd11b61c4846c873f0e0c1cf43c1870a0f021dfc385077d11ce1c4847288eb0e2423a43f5870e0fd21fec38707f907f60e781fc87ef0e1c1fb43fb870e0fea0ffc1cf03fd07ee0e781fa83cb07340f24efb82123bea0f3c1cd03cd07860e681e083c707340f141e9839a07a27cec3831f391c6e10883730e361bae3c586ea9e4318cc318472186e6148479087209fbb11dc22c47178e2e0dca7edc3730e461c827ecc1b501c93f5e03c80f701693dfe08381b51efd3d1607b80e49e2301fc788426784ae35ca131c26306f2099a379c7ab0de51d063108f450e8119d633a8002819b03b40664fd580323eb27e9c3071e491a6603986988f5f13ac1fe47978eee1e5a3afc79b0c41136626c86570ebe1db43d74fd18caa18827e7c0771f9b135c1f54fcb8c423cfc22e4fc9820e06d40a64f11836a03a234cc1ad005e03440018f110d313f1e17f85cf0c1d3f1614082509f870cc431d4f9d803a14ec7ce4fc1827e3efe17b815c9f7b15041d14f378a820e9a0bcc0031e6e05e27ddc07d07ed3ea61ea8fa89f73105403e80b28ef71dec34ec76d0d393ede139845101e13e5e03d8f969f6b16c47d9c5390a6924f61c2801d07ae0e8a49dc7a50d9f1db4367491d8b6214d248dc5450a69243e49d891d123605d4487493b927a24ec0b4897e9df30e1429a46db870a04242da8ef88d0b1a1436d493d82de059c49e4fb186223c927d7c3d700c50e962a483a49f2301fc7c846ed8ef21bb27d6c10703253eae1b981570e361aee3c586ba9f5314ec2b44f679ece0dca386c78f05921a1438647058f561c127d3c1c702d2143c364c6c9033d1a6e040801682bf04fc0af46818d021a6a369c7ab0da53e9622c8fa39e460a3a7d0c52b0ba93e7e0e6854703cd3e761ed83a29f370e5c7cccf8503ad1a7e342869e8b3b028400b45998b3a148c2cc4f978216005a39bc78d0bbf1de439b45d98bbe14942ec4f95803e005a7c9c019002d1bbe34286ee9f23041c00b4f8f80fa005a7c6c083002d16ae13984510b553e2e3c3879f8f421e7a7c4c38f1f0f1cbc33e81d89f0b1b94396c7630e59015e02b80169f073d043c34f8180ea0f9a7bfc07f032d3df622e875180061d443bb86749ef706d40c746878f221a1a7bcc4a707853dde085807f002d3dd615181d89ee7134422d467f8a4219fc3b4478986e61c6c33fc67f0f12180a466c337018b0d741c040c3818a030c4664f7184ee09420c9c07b002d06460c9800d03213dbe1c184f309ea0e9a472c8d50182239238cc71906e53db61c183a491ff0b0c47f4f6b8b6e17d2790c6850edd1ab679086ac9ed319fc3c446c98a421b243d087669ecf1c64378c7a10de11d1e3b687468f531eac3d44f658f261ab2100c1cf040135866b084d31aad3d8e22d817f1ec31d3c35fc7850d7d3d7e1888ae89ebb0c446ed4f5b8a760e927acc5730b353d5e2db85349eab15cc29b85349ea715cc29a46838d9e0dcc341871e9ea30e1400b4f4f88ba1cf639e86ac9e9b150429a4f4b8706005a7a4c3e91e8f1c943a74f458ec61e627a1c7850d311c3e3d5870e8cb7199c32d4f418f421b222c2c6690cda161279fc74f0f2b1e143ca4f3d8a8e14d23abc7ab0ead0f0e1c283c28ea7116c33cc7530b9219e43c04f3b894a17e2358c7770d613ce678983ea8ce719cc0014f379e221afa78fc0791e3d19de00186790ced1af60d6817f01a21af434bc7930d2d1cf63c9874c8e4b1e1439e46e78e4a1e4437c467d8cfa1b9a79ac387004210541d34f339e121d2a780c0031e020762350c7910d413cc6037819b02f9170e2e185c11e5f0a44796cf2308b53cae3b187529e531ddc3a84f2787aa15a2792c45d05263c8e3a987630e013c863c986fa9e3f008400b4f1d8336046a78dc2c105253c6637c86dd8f221b7278bc29d05211a3e3c8868e8dff1ddc37f4f1587d23c4e001873d1e231e143394f0b9e160e4a787c7630e813c3620183e89e171cec784c7910e493c1e03c80f701cd3c160eb8f0380063c0636e87910cdd3bfe03b8239080e066c04e4efd80f2005a399c7930e653bee296852b1df3129c23a46e98f261ba277bc48f08ad) (ReplayFast.packedGroup 6 0x462e08484a90b7211c28c4c6f10475461e04b8581230b067c49d863aa21b104c886403d800200f404c5183860a05828c0c289020945fe2af8534a2fb156429a858d8b1a16ba8bdc4ab078545e629e81e2a0db1084836517789ea45d627d8472a2e702e4059828102050c7e01786971eca03447f58136863b088416681fe85630c741ba831e855f0ac41bd82aea027404c1ca51718dfe3c5a48bc40b1e7923de4ba88f70222245a8b7cf2b0f0145b67f0845aa2d71c0c1484f999f320e528b4c21903fd459e20a8f9ca2cb416c3588130921b11e43bf48cb921a0484465516381ee018a8a9d15312e119b60cf866d0d021b328b0c02303c9457e0cc86a1023545767f58456a2b700647cb5159857e0a3a8abc72d07293f6603f8fd8a2ab129c23a51538afe252a7ebc0191fad4546269845aa29f1c948a6c07707d5452e37f828e9f6313547d85149810203a28a3c6551f95451636e81d88d7b01cc01786bc926b020c27583fa925b24d4496812711a1450e039905e815302a4082514180fa10541fc513f80c2157c0314fe780ee3f9a89ec1cf0a6944ee19886c9812a1b2289ac01b226944e601a8750a26f071c19680970d9144d610c81e4a2670a8c0eb51318a7e14d2861c203218544be7848394a25b073c7ab4f879f0e0e4a895c29d1f4544a616e81fea04b4094395512780e619da892cf2b0e5a11e41ca90a908ad448e2028f3ca24307342a18534a23f01440824447888e1dee3cf871c8b5716ac3bd866ca23b01fc0c680a501c5446e268845c813701b404d5119878a15a248dc06d1235445e14e8f9a9e5b3cb41475115843207f2889c5730ef944462ba807d08360fe2887c4991e7944362ba83f8a217001408080ff050a019a884c0230745441e11081fea20b098c132827903fd440e1b581c0a203017c1808160a1ff16ec27690fd821611ca87dc27b020927ee015803513f53fbe12a8feea1f310b41f350f7829e019a87ac21b214a07fc0f382f321e70d9416e50f18e4a0f9a877c3c5078143b60db825f01d143ae24d9006a1d3027434ac6950e851c663cf8718a1cf126c22c505985664162872c403072e0fa423b84c908e5438e15981fea1c3086c0ff50df813a1a4433950dd8a7a08a485690c503c9436e0848c3ca1b314f429a50d788ee11b286ac4ed02164192869c02f1f793e5e1c48f969eef0e247bb50d1837e03a2867c33b04ee0e02866c4032071432e2d985d30c61432623c85c8a18f0b041475061880e100c57e438f871e1ca439283e7084e41841e150c5850616ba861c29503cd43067b48604a07b126c81e50bf805619ea85ec3d9202142ee39283e8a173404c7f850b7844e42d61528f9ea167126c85050b1803e3bf2857c483212d0e3e1c783c5078241862479060a15b14f411483d90ad942ae22c90a9878a429e24783c0a14b086c0fe50a389fe02da850c2c3200d40c61ed9030a13f15b484ec27d0b5d42562539094a1371cb41cb5099805219ca84bc403072d425626f90649f7b19cc82f87251f79424e3738290a1230a4c847c6ff0ce902ee3738396816f02ec00280b6a11b16ec26f8472a1170d9413250898c560da4332508785f2183a790cf210b9142161618292a1070f5c1e050818b76002400982e1874e13d423942df85c20ddc16f507f8b76137c83ec48708e541ee29d83d5074541e6264847308ee41de8098396a0eb151424483a6a0e71cb4787907187263ef67de83e6a057154c815506fa0ce11ca836c021074541ae244906988e2419e00383a6a0cb16ec23a50639e120e4a830c4590e9e1d2c3928f0907ce3ef41c7505fa0260e4a82ec221059607fa82dc0290ce9416614a828ea0af0fac82acf4708b5414e2018f3ca0a3087c0fe504f804e2cf2826c1a3031d412e23e84589f6716cc7d950498536411e37f82909fcb134c7f250458abe07fa821c2c3202941063a88458a07f0e9c23b845aa07b0b1c01a8136a07340e479e503b8d2a1cba81cc48f206f0f0c1e08427078a40d678583e68c5f0f541df462d8c5e14ac316503384120752818c01d1eb540be2a58d02a05b00b44f9502b8aa2152c6d45029891e408a813cf65026d4096794845c8db31b64389502387aa0f02810c53b0042407e7ad84fb074540762b6856920370c0c307501989921172388c7110e31405e1c1853b0a69405614e828ea0273c24001501181ee0192790c3071e41403e159900d840607fa805c21903c14026013867aa00f054401481350d6219d2802c0270ced400e33b90018e020a3a7ffc2f505b93fee18a8ffa9ffb0a7c1474ffb862e0e027fcc7870f3e18e27fbc21503f93fd620f83a69fe71c0c147409b81da026a7f8c40308f60e5a7f7c2b304013fb61f58feb891e3fa621383c29fcf134c1df83c1084e123c7f2c3eb1e8e1d8a7f1c0290ced3f8679586e49fbf0a6c3d74fc388fa0a7c7d24fbd878a3eb621383be9e9716cc32086309e7b11ec3bf491b804e03b433986910135239614e87af851e1eae78c81d88f4301ec0108f4a8f270e0c2d9891a8b4f11e422c45838c66169c2c147918a920e9a3c5c54900460e9a3b5c385039a1daa3c2c42707cd1dfe22c8f33072d1df60e685b31e791de614787778d5a04d23b8c3851f591dbe20383e68edb1c0c3a1476b803e3eb23b1c4d308b9030e06188e48eb3020c3d747238cd2)) (q (ReplayFast.packedGroup 6 0x2ddc790c54f16c92dde5ab8b7d16ee4b7479052a596f615345b9843d22f53c865ba85250a4614dc5bc92a5212e1cbc39587031e521da422d84c916de0a747908f16a5bb2dec96e854b16fd4b765bd8b7d071615345b992dd166e49b45b783c5091a0a741ca872f0e5619f43b485370ab23dd42e48b7925c308bc8a952dd96ee01f45be852325ba4b7e27984fb07f54b765bd853716f215345b992dd257e276c08e852505460544477918302b20bdc2fc52dd891e116496dc74b25b33c249598396a5af4b4c3aa8762a5ab01dc96983e70052109c2e589daa5a701dc33d52d189a64532967c5e50b8d4b362a98bc2a5970a7486352c98992499a963c48317c54b1629485271f254b0e21385caa583485c8c752bf87b20f0295ec4d300ee3c52877d0ef07294aee01a92b70e021cb479592190ced4ae60f8828ea56f0a748ac52b58ea2478a959c2a30dba1d947ba858121912d3620190970e521c949588b4d00ee3fa41f352b18a4a042c957c471255b13cc23a52ab85660a32954cb9b08062e7a953cb4108062d12952cb7517022de4268840323814a8e8478f16a543123c15985ff0bf14a7e14e8b90a53b1c04264872d23260fea94dc2930c420acc32985fca53308247cc5297853a4a5618884d51e5d4a4e2418bd2a52301f420c918ea51f0fe41fe83ff09924652944c4c925114a361fc928b89ea0ff2944c3ff07f54a1e08d8f75250b0664941c22f01714a063a8845a9f5707247d542138396084a3c4c1c90f11468603a91a0a2fb09f48be5189864a4622826c07b209907b617281ec8cff072433f51cf80fa3f3207fd1cf01fd491601b924483c30bd40f05229839a48a28c3c32f230d458e00c9162a10314a4840506b8a8a41aa937c4c724dd48f62ba923c86af14441ab527f898e18028ffc08123fd45560849154a43701f490d458d84ee16328c7c577231d466e29e919a8eb30e243ac46b78a861ada920c3672481479e2a191e6a4fb0dbc330527b86de070a836c54120d949e6182815ca213152488452778602057289ec385227949d62a382a703c549ce14d81d6a4e30b5c10046b7803e091c0f245eb86fe0df415441ed86b212f409385eb03da055c16487050d6d49be1788602a4b302f421f4045808a113c92c8520a4db12ac1e04fab898e0bc47d5526b8b7614d2109c27100860bb433786ed042549a678e86a1000524560b389148cf30a7433c8458a4cf01f41fd46238c46405a932c02f1e71498e2dc84a508e949862ba807d08360fea92fc22903c9497629c86070ad1496e29c86070ad5468e8d183e88f130bc42638788a4b31a7c92c4ff99ff2181292cc19b01e919fe33582f1098e19fa7e6c41500423dbc1fd474180ee0c4426b8fcd0caa1d0292bc109000e495611181ff1f7e019a929c00d0aee13a48c784fb08d9494627a8f4aa49f04740b1924d88a60432925c3bf078649261e2848f23bd491e23e847b1a71453e8a7874ea48b07240e284990265490e17e8160a483050c0df523f80e619ea91ec41307f548ee01c867a9fcb01dc7f2522d80ea48b291cc33b055144c62d89130a46f0d0c13b824a8e631cc41dd52358ae616cc31f8630a46719d435286ff2463046c917c16f052148b601384311e7148ae3a183eaa453093c4124f7b800e00147bd403d807a045a913c47b244b0e54911c72b24433ca490a4ff580423fd290fc52b0a4648762ea82ff0bb9486e20a83f6a43348541f18396a42f16ec8bb521588f6116a909c4a507850e961c183a4a4231a94371520f80323bf279fc45b1e7e187a36cc34f06261b640d8520d87aa14ec2b6520b843615b2904c2b321c1481e1838290a40b11ec8ca52038c6a1d4a900c499057e3f0a8f9c3c523e547fe21b80e4a3fb18d424182a30b9147ee3d58290a3f30a6c14851f78c0e175a8fac6d30d8d43060cf90c10d9547ce101856e8cb3146c1ad81b08caf19642a58656a3e30cc431c51ef8a72181c2b7512fa2ae1c02398d12f0e61189e3138662a3db0bec17981fea3d71494295833b067e166a8f4c6a70e5a19dc08c804180820e528f3c01f048e07a28f2c4f90319172e1ec83be84a715ac17f85cb0559093e127837d04a54686019842f234219ca0f0c37f06f60bcc0f381e10a86094228bc385070e10e21abc5190a2e20341b788a4836703041ab81b28e3f100438f460185e218028f1c4d508b54786122823f070108f611e82430701477e22c8f339e660e528eec07904be038c1b38200a3b7020421b83f8a3b315dc7ab51d785a208028eac49908b1474e241839502324746354872e81ff473407f51cf803e086c8e681e5047a040a8e6c219003614f485281e7226a472e0ff836505e6433a8e4c54903cd471e17b81fea2d30dbc0e041df83be07f2805d00b05e645a28e2c21b05f207fa8e1c5471239470623c91948f23008c3c884f307f5323e6068107191d46fe31a85c8a37b134482b51bb803643728dcc6a9023546de00d8219236b079419d81e6a36712ac0a4500b8036402a8d8c3c9072546be1808144809f054402751ad89a246928d5c4e920c946a611181fca34f10c41f551a587d6468e7a3845ca3431c947c0519f86ce050c0e1519d89060e528cdc21b0add466622d91978d521d528cad191072d464e1ff8396a3233ccc22d518f89d20fea0c5c361031606fa8c6c5f3210d) (q (ReplayFast.packedGroup 6 0x27a25f1cbdd0a962f8a942c525094a0f041e1855b0bf217d41698663252210f25a6cb63169a2da42a58b64a08b1cbc1cb4b4d96ce129482292d5169a13ec96d8b6083f70acc0fd4b5f845e02d221dcb5316be4bcc21d93051795428e14d92c8887714dc9798b530876170a84dc28f0f5e1c042c0909a88772d7c151843b2626428c9648bb90aa22f32851cb990aa22e9221dc525214610ec308928503fe080410f855d0bee197413252858bc20a8c15993110b92171c98e828f0f5e046408d870124de1cb43c383970f3e1604391514b83ae452c3714ff3801a001c98e811b250a1eba21dc2a312d60acc21d83ff072e3fcc39750a3973215345d0496b8a4a07fc100855d0f1f17dc32cc36d0cc510ee18e85e105460e2c29282b305a60b5c98885c72636196403d843b12d611cc10f81fd04ee09ec85146598bfe0b5c169831d0bc20a8c29485270a4a005c00c81590cb211d48cf83dd209a25ac10f81fd04fa15c232cc5ff0bc2149421d81630386198c2fa845f11de249c4bb926f0cb21a143c7443b837610ea98dc2a3001a001c98e931ea6231e043c1872d0e064c6a4b5c1bb05660a8c29282b1087611cc1c084fd09fe4c441a3443b89e6057421d896908e223bc493896b231a110c28c867f12e54c7e988811b033202e298ec6a50d4e1cac380931b872e0a3c95453198aba17da988c22f1fbe2e0a979d2f30b864c4426e9260848309241208380a6234c445af512fa25e3c5a988d29126222ef498bc54d17a94c4696d83ff072e1cac3b49310a62b15342a88bdea6272ef42a88bd8a62347f45ca50f18e520edc87849938ca617da2e1cb530b86264c5c5530f853a4b22986c15902a223ba985c72f261319f438192f4a60f134c959cfe708b60f14799499393264acc5e58b59260b2e8c14d93052593425c201872f25923e6a982c53717ad4ace4c98b590716123415192b3260a1cbc395867d0e063ca43b481d70b8e080c0ff82b308b20a3c2f28b3b208a2e92982c2a30a6e0e5c1ca92a9254e0f14822905d0782183c247897317862f642f38fc2a5670a8c29b92b30e5e1cac33e87031e521da40eb81d908b21724101822f091e07fc1e082b30ab20a3c8a98b9ea5670a8c1cb8395078a0f0424784590e961a84959811900324bfe11190f693272d641c5899317ba152c5f19045063a14dc9748ba313da2d24246815902a20a6c4775125853a4bd24c9cb5900fa4bfc15191250e5e1cac784867d0e063ca40eb820303fe0acc22c828f13262cea892c5370a460e5c1ca83ff078a499c26491250dca1e040eb85c7040617fc0fe909d0ae14bfe03e852325fe1cac794845b09924c0e20c83faa60305441518118a5ff14dc291839707fe499c264845b25d21d2c959c6a105460464959815113d14b263818b4497a30ffc96445c38b862eec2a68bd0a5fb134c1f452fb860e3c5a97cc6e525ef1c0497acb4503ad4bc63958f2923a94a9629183ff24ce132422d87530e9616048a24bc3853a116433c8b3f8e961b7478481d90b020e5a4c8c72d1e564a922e1cb5316b20e2c24685c325e614dc1518b3f13222ee45de8b9908064b647cd86f9168b080c871828e93230a8c2a892b10cfa1c0c899820303fe0acc16b8990967f0a8c29b8b4517722ef459f84031fe24b6479e872f0df21aa408c8b99024e0a3a5a2c2a3168a4bc45e14b4588b21d2c7848395075a10ec4b545c396a62d6429b8b450b862f045d1855125620a6c5f1867d05ae40340eb45c380fa07ac15185c313263c2496c8395075e2ef24c9c5230df21d2c22d84c907f60ffc1cb8f9b0e56080c3b481ff0b8e0acc16b85e513230a3c5d245c38546148c79e845907fe1d2c93386a10dba3c243b292b30992046c08c91331eea0e5486485c7132626445cf804905da09bc19685c31f860d2c38d4b45871612345a292f397824bbe2a68bdc968b14dc29282a325de123c5e18b4525e22cfc5cc92d90df20a3c15981270bf249e44774b45977a12645a24bc3a5e62cfc24d8bc2a5e7154424c8b4aa5e3123c95884990e06259c59d52ef854612bc4b652ed8a6e2d8a974d2bf25cf0f6411181fd03fe42748c68570a08b49b416b9044a5bb088c03352d5966a4afc4ec815b02a223bc14f8b5a96bf2d7c2a68b64a5134a241cb49678a4a0a7c4b6828f075e0acc4b3855b0bf14ac63aa872f254b11641d7839496a72d4c2418b7796ee2df288bc03525a52dde2a78bdc96a72d4c5bb911725ba153c29b8b7516f2100c84b854b0e521cbc5bf8725254a129459b92b125aa2d3a5a9d2dd16ee445c7908b7b179214dc5ee8bd5212e154c974872f17be2d1c252803525a64ac45a952dda5ba153c2a68b72a5bb4b745bd511796ee3c8497392e50a9e2f742a98bdf094a4b6c95f83ff13d6082488b8ba0a5cf2df45bd854d16e62dec292854b16fe129429b8b7925b60ffc1cb872b0ed22dbc14e85c90c6a2e0492991aaa5b7148c95dc4dd24cd3c867908b5696ef2ddc96d8f2125ce4b942a792ed0a9e2f245ee92bb17414b762aa8bbea5b72ddc97292db25ba2ddc2a792ed97ba2d1c974c2a325d14bae37281d6a5d3154c5ef84ab24da4afc1e2929913d54b6e5bb92dd25b64b9e2a78bd0a5b701f4291854f17ba4b6c1fd83ff072e1cbc38192b717414b6e29b8bd509924b6c22d52e58aaa4b8e2a78bbea5bb) (ReplayFast.packedGroup 6 0x4e6e8a08cb0a72b0fe429c8e1b272a15546bb5395853e4e549ccd3871a254e5e2778630a72b120c00386a70e5a04649a68395029e29049c9c3c525b9400615f8a1f20014e4617f82aca71f00dc1e4815123621c9c39786890d5219f4026811503b203ac0cc822f01614e360398a1f0cea1b943528483271241da9c5c483072d4e261ff9286a70741dc33a86e507fe1a9494352938a9a398292cc4ef07f9450650f9386a24f0a6c78050f7840643da50fc033224d0fe629e83a90a460fe48a08415143d0fe61fc8e9b24b13a5e29c85371d2d3a6e2a8854d0a4a4db49b88e9b1c7a14e416b93871d3207fc795847d0aba4a4c22c52598a464e0c2a4841522820ea450fd259143d4e0e29e83f927061534626538785364be29c1c55507f24e0c6b8538585463c029c1c3f91bb60fe49c18f2b23aa11f429c8df6a7070fe45a2c7010dca343429c829b1bee2d1489953818a723a62813d0270df503460d680d0a6ff03dc030532d806648fa660c0f701610fe629e8523198200341fc83a924b24cb29bec7552429330629c83ff265a00cc1c58453198211ec79e82af091a0e5c83b848f092e126439780730e064c844b3c54d1806041c643896719114dee1119364a6ef053c09a4cc1a6ee0ffc01985550a9a11ec95887030cf601cc9bd810719820a6c9b0828f0406438c646537b987a4de614d9361051e080c8718c0aa6ef0ffc88740d18d2e3d940685321a64231e2068c0d11fde04da9bac14f02314d9e660810718794cb620c83aea643041c5fc52678a9a345a770cc03020e32121d7c539143e4d9c9a983af0a9a14ec6fa4975890635a24b6c4831a550ebe2a8854d0aaa148c933853712ea0ebc4b685510a9a1554006852307f2499c99680db26ea436c77081091b7e49c47714ee19dc2306414d8483264207f286dd0db1cc14dd62a693751dc20a748e94ee189ba3b829bace6f26e70a8c8e9c15123a525b6006852307f2499c53e8a871462295c544810b0212463c23382af063a0a745068a01265a0ac4545815901b20c4449443af8a9a0f241d78a7d150e295c2338463055e0a74241896c92eb00346ad8d691a52358c8c78463055e35ac27b829f090625d250fc539143d4dc62aa936f8a9a366a50fd353143e4db450f854d0a76148c9958e98a6db153429d8d36943f148c93384c9143e1534291926709924db41e49226a6db4cac5434bc388f22f0a9b5c4792449287e2a68d69143e11e41e492249e4b1d347928f6526d305c409b53678a72021c21d852326a602ac20a8b848157001c006932d015645ca9b2c2d703fd4d8e11190e2a6c311ec14d8f9aa6bf35142a78cfca6bb0a7c08c535b810e10ec5d653598e061e6a4bac63512e94d4e0439353087614ec9a98b84a6af19ec919d23326ab1d5422d53538a4610649a9513f800e44fa9a9c0f7265b001c006932d24cd4d462698077080642ec7f84fe19fc244ca9a7c119242244ca99fcec7267e29ca9a6c3c923394d2e5fe8a1b268634c29a4c47b07294d1e01b849925ad4d161e4847925e14d0e1e4934188f64bc69788394a66f03dc0039336a67f316c151815123a614ec74051d38792474a99ec4d300ee4a0299dc4d300ee11f4940522b80ee134c969922aa67311f415191d5232e046299bd16324ef49dc03253358a9a126460153338546120c08c91d1a3a20e5a998c15d00c14cbe2a68e8ea65b13e40595327801a4c9a995c47d24ce132422d874b0d421b74943c007001a0a8c9434f839f0649ba994c54d1ab54c9e07b8f0701ca4c961b581bea51f0034291928e8ea300dc3a891d4a17742ec39440ab815613e493353238162140c05a532184063e6298fc07716a14c763968f2b215742ac1ca531b894e0f02989c48f257d4c462a9854f17bd4c162018fbca5e7001c1ec8066a5b70cec126443b855e10ea96ac37d067a0cec963c10301614aee01b8676a553100c88752a783b216243b386e0a527123c2fc4f239e4611625a9c3c91f31245627c80b888772d4c48a843a9fd33fa48a65285a11e0a428d7c3c920bd25963a183ad07cd245648a8965250a4b1c894c54b171d3ffe1bc837f043e44a25ebc52503fe080410f855d04ca2d361b685f692cb2e1c4b1c54d171d24ae1008fff03f9249611181fe922b11ec949491386ba258a485c913122a242c0b7892a922b05d448a4913922625940b4892493d30b2c8d781fe92c70d7c100495f851e049c08c492392be248c09088e69253258c492812111d123c64f48929023e23c24f4c12d024e233a462c0b3068202d22e1c8ef0242249a2d5c15b11dd15c61b581c2887714dc5a9843b0b8614945a6928513d21cbc33e8bd7040607f40ff8ff303b208bc2d5857109f613d42364571a10e0d9425382dd06fe15c42e5810322ee140c0068007016116ae1178ff303fa4a1429285ab257e231405b909b84f6040a462c4f909fe11b22d5c22f03fe421c0fe8365094e0b741bf8571077e172c2ac8103016e13fc282897512d225c446285810b553fce151829b174515c61de85af0ae12f5e0eb927305462e8a4f4d2850a460e5c1ca83ff078a0f0425392bb25524a9c96a82c313d22f5c84b8bca93d30f14151914b26224c747f985c90232001484d814f00924b744f452d597b2425c5e64ff3854614a4293914b26224c747f985c90232005c84d80490032)))) (q (q (ReplayFast.packedGroup 6 0x6244b383b112db14e47084967806e4f621d8c67b075f1cbc3a1840307ce0eb41c941898a7a259c1d883af031201bc56241898312042c1d88c7692cf14f44b383b126d9259e29e8967031204241d883af158e2fe401b85370a72349c4b693a892cf14f40c481090762259c01b854d1805259e29b81892766000c350810b076225d464185391aca120c4b34975a76619ec39783b108160e5c29c854d12e94ece1d883af0a9a4eca994c037184d062629e83b103124ca29e3c5390a7a357286fc107192d40ee08490de813b40ec04e4ce58a72398a631cc63020e33929d6d3c7020e33a2667c5370a7239aa55fc539157d0ec666793d702120ec460f50df8a7230fa1d8d3d70212437c66793db27a20ec47c4c53b18410ec614e8483275a08e420583b11f114f469ed93d70212042c86f8ccf27a20a749ee806f1e0208e49d653dd8a762faa9e8d3d117cd4f6e9eb8109199e4f6629c8c2c97e714e45f953d783124f5c6f04cbd9872041c65e53d7a1be07440c483af27ae16fc14e93cf0a6e14ec70b824f091a0abc11c848312954f5e0c493d58a72386a9e3c53918cd4ec658181091551437e66783af21be042455350df83120ebc2a68b28999f062401b90df199e4ec429d8e39021632dc03785370a72000c71d8e3f0dba1e32667d3c70216437c01b83af2762333c9e592bb00de4f4e29d8ca4999f0a6c29d8cce9d2f08e47804ccf9d2e08e4780806f0a72333a9d8d0df27614f1e86f93c6a79f14ec6f853c78a9a062429d8e8ea3a714e476f4ce98a7233a286fc03721be474c9e393d327a21b949e7810b0f1a14dc65f53cf83124f4c37293cea7a71a9c3968677011f0a8c04753d1890649a29e7c78d279b14dc72f53c7a3a6437c1d793c7279714dc9d253c7853a1a9c39692bb011f120c08d808f072d474e8e983af15d12ade55b810b1605474e29b90df053a0ebc00393a50d4e1cb424191d302320e544e4814f078a155496e8ad6a74b0a7438092b72749437e9e380372796062429c8e63021614dc6618e6b00de066c205823921bd4f2e29c8537278e00dc9e5829b196201bc78082391c454f2e0c493c98216386a595c53916554f1e1d7853915ed4f1629c8e3e8de314ec9c041898a761bc422981890a9a38f29e1c2a31cd51bc622986f0a78319ec95853b988f24752378c1890de149a603782a324d14ea62059076a67332fc0838c3a9d37307c0838ca2939f102c0379076932301bc33d46f18a9a273c378853908f64ac4354867d13224ee49de867b00de1e1c1518f75011a046a4c8c9cf0de214f429c847b256219f42a6840b0efe0ee483b806f0f0e3b843c6c2391ee91e1e616810719851bc62a8854d0aaa0ebc9d9847b1d364ac44c882a30d5219f43c0811b023217242e381d903ae0cc493782f104de1e1c3c68f410de21bb40cf823b04224b6401683c9000605b491349cf8a9a126401b89cf0a723cf420593b908f626448ea86e50eaa19ec0488f752751273e01b84990a9a15541d78007276614dc23d928f23aa109c3a58731078a0f2474d933925b2053c4e792dd15bd1d6e3ad863aa77f1a8437c53bd87720ec48ef53bb881601bc82f4967853e3c720c4c54d031214f429d8d37031215341d7853927724ecc205853b091a259a9dcc5371ac714f46b149678a7a14ec92389910e020abc2a8877f091e12641dc907700de259a9dbc4c907f54ed6036867aa76714f456853b1875e14ec2a68b149e333c6414853af88fa47529d6c53718514eae14e92f8a75314dc7744e9b8a722cba0c4c18902c63a6c08653a780de19da74dc1d1075e15542a685370a764e5414e93a5271a3a6a9d2c6e525f207649d1cd79273708e456b53958a7238a29c7c53919614e3623c8990831314ec29b81888eb71e743ad84daa6f31cbc944d2892429062629c848d03a20abc0c4810d1d36249e2aa847b13224e1c6464189853614e40e883af0a460034083938d07f606249bc829b0aaa11ec9588991124e1aa4381938702320a3c08f8c0aa71b0a6c29c81d1075e0ffc9b993799bee093c5758df308fa08e44a553738aaa11ec79e92b109321c0c9bc518f80da19da34bc47b25610ebe29d83ae87f31a5c06543af875e0fe46ed50018a6e38ea50fc17f12d71b0c38043f9943e0ebc29c83f90a4a37dc6f8810b021214f46528c2126a600dc14f8a3b02a22d1435386b30cee045408c816508ee04cc098848f093a0acc15f846d1bf235c4274896a968b14f46868701168a400250fc3f90a720ebc6fb8df10216042429e8ca51842343450f93870e02400695b8d70875f463c8008109075e14e460f8de70a7a4d4c68593731471463e019900102160ebc29c8de71946120c0398a1f20ee19d437283ff0d4a14f49438d0aa0030fe46f083af8a7a14e480083af26a60ffc9ca810b0212463c9c68bf714260a7c8e9538d853a4e3424183970e5e1cb478486a90e064be408d8f1702d6000c91d802d144d4e3650391d317cd463e68c8007001a30b4523829b271d40069ca900102164e340858033001a31dc0398a1f09060a7c380907705220ffc188918f1a394e369cd8033271a4e862aa8c8ca73f14dc656539b853a001c97c86a70e5a287c241934d072a046450383c525fd40069ca85391a3204240858539273632c46168d7d053640029cdc10b0a724e6a9cec677270d) (ReplayFast.packedGroup 6 0xdd41269152a7d306249f48d0ea61b4c3450c53e9853e11e40c492d927ce1be495b8d72a7cf148c9e292f8a7b714f49ed53e58a9e35f29f1c7550e5e42aa9edd3db12d94f8623d931ca7bf3f7c9eec9c3226d4f6e7a4847b0a460a6c9e28701270e0a3c15f9052a7b3153c6a24c858a9e32129ebc54b19114f5614e85250e021e0497c92b7051e171c15985ff0bf235fa9e2c00d0e5a3cac944538982c604329c0c02f247d4cee291800d1ac62d62994c3111c114bf60b9845ca51714e46a350538a7235f281dc5391c0940061b486629fcb102c786c2391235358e8ed84372515062629e818897ff01dc2698f0c884b01dc97e43b19a4a04245fc418983120ec429b8d6283130ec45ff8189084a14dc1db4cc39866042471c43b79876042472f418987622ffc212818920023f946618541076e38da800c537084a30ec0838cbf199e10940c48e5508f64ca25ffc3b117fe14dc661c4250a7638ea5ffccc317fe00dc1d88425199e14dc2418e5f021632fc03b92690cea000c83b8b050d4a1b749c44fe59fca15142a08e6a9fcb38ec29f8e3e99870ec45ff8425199e14ec800847925524ee41ff84050e961a8436e928715d12ffe0c48425076214dc72a4ab788fa116a1d8c3b1084a06246918bff26422fe40848ab71a492ffe0c483b1084a348c01b8bff1a4a042c63c80770a7214ec6958d1f197b100c65dc48320ed2ffe0c483b1084a348c24c853b20a6347a55bc5390a7634ac68f89678806259a1d8c53b07611a7e61f81091cc5155e61b810719750ee634f8520876310940c483b10aae38dc55b83b792e630cc0848e3926760ee41db8fe4956f10941d88557278925ce6198107196d155e2ab8bff08062adc4b3842512e6307a5f4ccbd021604245f44ab7884a3a6a4b9c1091bc123de81d8ce48aaf10949b643b1884a376c5ff8557006e01dc1d8455799862ffc20192a90b7e00dc21282a309064ccc157909720ee053c39780710d5219f455b811b1eea4a1c0cc822f046e13ec280819f11ee1b2c8a98f690aae15449378972a55312644864cc3a7022ffc01b83b100ee10949548ce5021614e4661536d8a72379a5ffc54d084a062472b4be597fe042c0848be497ff32040838bfe9f1334cc0848bfa8de32fec0838c7a884b3e242a486f1084a4db27c4c6f1084a153429e8d36968b042c0838c488de310943788b4502124f3a5a2cb45084a3e22378c53b084a4dc4378842503124f5423e93871e56116c2698deea7ab2d142128c2127a7041c65253d1985a042470d53cb984204246f84beb999604245f553818a9a4e029e3d00f05194e867959386a73f409c1494b458de24e7c21293a100ee4aec5a253a18de24e8421293cf02164f4a9d0c425275e3cac5a2c53b16894e7e29d8425031215347424f4583563d12378c4250a9a1bc29c7c53d0a7230129c6c53d17f94dce29e938ca6c714f429c8c8699bf14dc5f74bed99be042c0848bec99bf337c0838c5aa403071c0e48114876b0ed43b14d638a9a358a8e8d1d10a8614fc68c4c639c2e04246144bef98c6042c0848bee92eb385c0858cac884b14dc4ba9201084a4d8c8e8848326e64e3c29e93939ab20424600538f80ee0a7c01b92d32576000c3c187010d4217242e3828f0522046c08c82c3062249bc7c58722a6e714f46ac810b1905474629e91d0a6c725d4900842523a6120c70b810b02124e7c6148077006e000c83b92bb0d421b741ff928727954d2e3548703261f046c0b58290a40314dc4ba847b084a4c3c29e8d15240230a4083939f2676259401c8f2b270e35e2900c29f240247546bc933f9e564be2994d3bd26754c3e21291d38a72388a8e8c5391ac9454629b8e16a1e314dc8e94f838a6e3832636c5370a7231b27a4c5391a3133a6241930e9657344c6bb829b0a724b242418e1a92cf01dc2698f4912cb11e48a84425884a25d4201807712ca2cac4b3848321e2425a4b3c96702124f52595c47b27792b362058abfa3a23c724bac53d1f0606240038d11053a120c2aa8d75270e1a9c3968119269a0e540a79393147d249e34986e4884b14f46748927084a31da4b2d05f0cf62592212c38b0af60624212810b020e25d42018abf0b7e12345958acd2652120c887c07120ed2cae2df82af08fa0a7c4b44abf82164f1c0c4810b020e25d42018f3d0a7212646024975959635345fe840b221d249e6748975267e2cac4938071157d2cae0c493d092eb0e2c2bd8189084a042c4ba85bf053a12341578b2b0806120c4b44b2b871616fc246829d0af60624212848312d2102c57749759f06100c083810b12ea01c49b98b2a9f0706244b64ce999d23e0c99ac54d19093e0e6748087071606240858107266a120c14f934b212e1cbc39586a90ed2046408d85c90b8e15441988f83033d4d2e6a6934b17fa12649008fc326c633fa99ac107021633a40c493c7271a100c99a8f3ca71b14e46a94ce999d24e3c674933f83120a74654848325924e82674cce9053a4cfc37287010f024be40eb81d91e2e0a3c137823706960b9424191fd0626171c38785550cd6267c38b533f853a041c08586a70e5a4e3485785bf0312001c99f8483072a04642aa83c5029e4b746d84ce9831225b42018107021614e470d910f1859249e0c493d10762259c084892719d14f4629c8ce2a76711e49de4975820e)) (q (ReplayFast.packedGroup 6 0x4f242df9159217a00a46ef93fd27f2277c29b92e8a17b120c93490bca2b351349fe8b82a17b120c15180070cee19ec00190770dca1cbc35083ff22660e5408c928704060f140a7815121790c7e7c1843b279200bc9c080730e5e0c7c00186a10cee1b9400382a3090649a48999077072a0464101820907fe0f140a79287217b019c4e5431f805e3e0c03980030d4219dc372867127021cbc0d680cb08764f2400382a3090644cc1ca811904060f140a78151063e019c514417b841205449a740cb8876502205ac0b5017203ac0cc80cb07c205ea7c1c43b1f0641ce0858ca29f071e3421d8de0952736249748a5288774f242df81d108762a4c83990bd006a4adc3808f830ced42f683993c908762a4c2df81d1217a3e0e039806f00ee502c9fe8f82a17b4f2421d90bd22b200a454985bf0a6e4ba452149d78b7e275ca055159853a19dc97c90bd8a6e35e2839c78d087614dc4ba4b2b8cfa1c0c8924a938312282629b8e0093af120c78e443ba7920a742df81d1000e4d4c929843b006a0afc95b88e50e021be411c872d0cee1b74a0581d727fa080c10489d700ee2bbc85e8a3e93af1e344eb810b1952100ca0b49d7a15e382a21dd3c924a64d4c0e885bf053a2cac08589d7087601bc03b940b27fa35d497c84830d4e504408d86e302d645c221dc9d724a64d4c2bd829d023a28242018fbd20e600a497c93a5144e515421d4a098b7e15ec9a9925314120a746ba92f909061a9c33b9159282128269fe8b6d25d24e1c7f189dc93af494c9a985bf0af60a74a2b86a70e5a275c54990af0b7e2824a25c48328a52a4e2df81d127fa023c54949d78af63f8c4eb944b141328249748c9493af4ff45a792e913ad2cae3c693c9053a516439686a724a64d4c0e88b8b27fa2cac0038db1090604641ca814f02a20f1496e8a72a8b34be46bb52538f1a00bc92992b70e0219dc2a780731c3251260858caea4a74d4c869802f053a1e34a2480730cee1c0497c8291208635dc6ba8d7f062212949298d80a89302f42df857b053a148c00680ab021651640368c8d1952512455a54598cee515e97c8c8c815702f42df829d0a4635dc97c872d0cee01b457880ab1c1551561ec9336a8a7054408c443b853a16fc0e88483159a10ec54a538b8a963b22055d2e901560ffc9c55353853a16fc0e8878d0312514ca2a8035057e4adc47287010df208e433b86dd1bfe2bb40eb810b0412329c51e807726a637f2a2ad453053a16fc0e8818928aa35cc97c86a70e5a120c84b8acd023237f4576815126a628f2a2ac189194e1e340c49454a2b31b8c37f9158a8a70a743c68189005e515c33b94530e024adaa2bc073194e51560858dfea8a7062433b92f91ae5477600380f723ba514c0fc8fbf00c1514e07b800d28a306fc071544d80ee377a9e4d36d272a4f22a03d40712d9474e29b91d2a72b153c9ca544580ee38429e4c5372792474aa21c6a502314f269e49443288a5134829544f89be121c236544da80e25b403b840320e64e1aa25c40320e55126974930309ea02aaa23c4a524a55116039802f00061b7433881ad24e6080c829831f83fe07f4159831ea887062481d53c7a78e49caa20c54f1cc150fe03b9304a4a7149492953c98a724f2465850d38806434a9e4c78d0a724f22a1ec2b31fbd1e3629b878ca8770f147f3543988762b12097c12f051d50de50f8292a4331cb47959218a86b4f849c3543380ee32b285dd0bb072d50c60d080b88f1b14f43c6542f853e4562a15c4d3285550b626980770cf650ae3aa87431fd31d8c2478fe8a853109c656914f89a6453c90a54278a9e33aa8acc11902460a3a3c6d42708f64f8c3c693e11bc61c0c68a9387053645646bc542783121e3470054258cf64f8aa11c02f284319eca0fc47b27c5507627783faa5cf4afc29c92e6a837153c6bc541980de2a7a3c6c53d0f19505e29c8cb1266644cc0a7815104064a3e9798a068f1b1e342018ff10e5e19f494781891bba342c9b691332666080c0a7815125e628e2a0acd512827153c67f5411854644cc08c8203029e05449798a3e8f1b4a3c3c68ddea2bb45741f24a9388762a4a04ec2390139503e6ef940d80ea42e204ec06f01391e3629e878c93b300a44ec540b88762a5a04ec40b033602741cb5407a7fa14e45c84ef78eaa1cbc83b839507fe0f141fd83c109923bda3c6c47b251e501c2df940927fa4f8c33e878d0cfa1aa401794031a162ba420c9286a81306246ee5407a51e4db23c6cb5b0f1a4fd2970cf7525c21722a02c5391745500e205806d20ed50062a78b1ea7ff14e472653fd8a464fee0068d62a0c7100c83153f98a4600346b18b6ea7ef138c98153f588762a629f9cd8727e3153c72b5143805e450a9f7c54f1c954a3e947840308f64f5414d829f0a7a3d229f6c17f025a0a4a9f5c6c102fd0c7e12a831e94673f9c01483d914654f6e1ec8fe6a0c710947f3873b078a418a869c07521a54f5679e83970e5e1aa4381895ea51f14f49474f63835a3d8a66dccdb0a9e324a947d3db08a604740c485250a460a7c086928f1bfa4f843808781051e0a4486482c3060e18cc31a93d51aae4fa62738630a51f114c1c585bf091a0abc14f8479251e4fa49f084370e021e0414790c905660b0c15f93eb19ee4f5623c8bc3091e4f529f5c57b040207fc882909d043e) (q (ReplayFast.packedGroup 6 0x34602080d100e64562068c0d102c6010418f847b0d7215ec83183b1284a377c9fe89d711ee009c29c92e914b6152c52b48f7974a152c5d046b9863e11ec068810902c60bc40e8804101960e2c66785bf054623dc157848d283e4f84a1286a90cfa1e0408d81191e3a3dd486485c7033a0bb401f826f098e055c35c879f231218ec4b0861105610ec618f847b05e20104291800d20c62a4c9fe83b117ca0a8c96c88f7159a1d2c90a81f309924c0c56c4be5a80a00c429c8d8e952711ec17880411b0e14e472c92d911ee07cc00149ff9cd2152c736478da2f6052c0709270863f034408482f103a201041c58ce5279a16fc24182a30af60abc2468acd16060c7c3c68d891526417497491e902c21b94477803f22651e36084803100564d6c3c68a5293af1494255814b05ae275a47bc2f1226619f4a0f46e798ba153c60943b18a46003433d8ef6863f120c18f40d18082032c0688537187503460b1810d08a60104065857b11ee14e424183b1186e4ff459d90db00e6153c0688c0d004e4ba44fb43b185e201040658163021a114c47b82a30906100ca1f93331f36053c01f820325e627da178c53d0082477402083b1020e0bc429e8c7885e314f402086e70b7e0bc4831847b0af6348c9fe8d2916b601cca12854f004e33e49748a148dcf14f429c8d2a85e3010406582f08763010406583b10a7a4c821d8c57b0082032c9c785bf05e2418c9c6941f27fa14f40658b3500e619ec018802721790bc629e83b081571294620404180820bc414d80ab08f6507c9f086a90cfa04640a786e7020e49cc101829b28ae082494746e785e20a6c055941f0cfa49cc23d86a90232053ca1a80cb0bcf080c60592f3041227d2055c0410196337c02080ab020e042465540ab8bce0bc414d8483019602ac20192c90dce3e6c0f893f881570bc42f385bf0af601040658bed27fa2fc42a78be702162d0c60a80ab25d2009c4ff45e78082032c9d6810b02122fca178c04101962f9423d941f27c21c0c3c08c63053e3ff42e382b30bfe0bc47a4810718da179c6734f498a6e14f460042f197ca507c3818c631ffa0a7c148834b27c21e04864847b0d52046c19380410c6a0bc4201838f062601c438986cf033d0bc67a48be527c21e0423d8c63053e171c2ff941f0e063ff4159804105e2041c6368ce69e932f949f0878108f6318c14f85c7283e1c0c2f38ffc99cf14f46444c6d8a4a12ac2fc42f198c62f9414f93e10f02432431a941f0e063ff4148834b060e11ec2e386a902320bc4319845301961494291810d18da179c2a7870d24dd31b662e939718e5318e065804126c6041c9c74be58082032c29e8be497e32fc4083810919cd2fc65f8810b18c9275e8b485fc88cf11ec98340418a6e119c065804108ce058c4eb8c63021243c423d94292495318e4eb80cb18d9275e2339063019614e49e8404192be0104631495f853e120c03b840312be425c85d872f02de46e2233c9d71e9201048e9423b84760c344d08f6680834f843c0941f0e061aa423d80cb053e43242e38467252a4d5c08c811b05220bc4263816f0e4648543d1874b0d763c2402081569e93275c065853718c5275e89f89d7267614f47a4533ba83e1c0c33e86a908f60a6ca1a927303b2119c9ab829124020464147826f007e0bb411b830d03de4c3e4d0871a9e93507c987857b19ee4cec91f8f49004e16fc9748a12a61f4ff40f58f831e41275e89f93c90a7a4ff42bd80cb261e0a6c9d293f9270e1a9c2a5853927a24ba42418b2b13ae1e0c03991fd23d24fd452053f99aee042460553f5821230bca238c30a793032c2a793a59856042470c530f81962fdc0848d12a27f14f4065913f261e4e0e6ba94351a214c3ea0f870308f63e0ca03829f1ffa119c0fa9356a27f30940848e0aa17b2fd497489f082970b5c255926d03fe44040a54f83806248fa3c6c0f7257e04ec89f4467a7c2507c38086a9261d03460018f0908cd032e29e80cb1f06032c29e80d10a6e3452068c53d0196342c3c6938301a2100c065853d021631dc03b90bd1e914e0e065853d26a7153c68b534f857e400a976c54f1c414a362a78d5a8dcf120c7fe86e7212d424615f9090a4a70f042b385f8a17b120c7de90bd072d477629b8d26a3a3129481b50bd8e5e1aa48b8495f89060a7c84990968e6f06648b944678a46003483b839507fe0f141fd84670781034629e80d1019633da068c53d217a1cdc3c680cb24a64bb4065810b0a46003401791d1090631dc6888d0b00e64a3414f86770ce219d4213870101a21a944af51d18196474239bc53d217a1e3408580cb23ba16fc241873718ee494c5ad829f159a50e2929d3fd1a211cde8ee810b0196062401792530e6e342a929c07318ed1cde14f848320ee19d433d84090d4a1bfc3b4872f02320a3c2e3839502a605540a882c30c061cdc1e951dd81963d2285ec53d217945c6381942ea17b032c7c1c1891a1d1e3629e80cb0f1a344a21dc2a309062afa18fc677270505ee0a8944320b502d61ff8073000e003405a40cb83a204749e4843b1f06032c18f9171006a0a8c24190bd24d201dc92993fd160251540bd8a50a2e30c7c7c1816308764f2408e917100ee0a8c24190bd00522afc5c18d6f147247745744abf880a2afa929c5bf27e947768ee8924a2e30c7c0658f830876) (ReplayFast.packedGroup 6 0x1c9e8ae8727000e01042bd8cde8e4f00f40fb915d28121c9c9a8940b9816041c64654098af601040038cdf1ae9501e61281071951501624d8f2321094ffe10d81e68e4f1c9c990d1191af5430e03a8b6c945b11ec9904727808228b42018ff10e4e1a2479e848f07820f146c390c2a23301046c350c388f6047402080072516289c6b7804f21864f52516c041145a361e0039158945b11ec08e857b0082001c6c3941f0d1a1aa42a58db9251628b40a88119052a0a7c0f38db704060894303804f0b5e44629facd070b6234128aecd1722ba00f423d8d1105e24eee63b810717ed302660481071915457601e804108f64fd42018ff10e521cac3928f2922ba13443bf849b1a3634742db8d0b27aa0a5414f93bb1a314fd601e847b03ee15ec0208015002633fc691941f0d52152c6aa928f1436054408c8295053e354c2d88fb50c0e47742bc52239fe2134491153d18b624cea926c311052507de01e81f7249a153c9e893e7995e041c61553d18a9e4f442bb847b0aa638ac9f38c2aa7a3153c0208015002614d49e8847b02c6114c2a98e2b021a4f9e93683c5072a1cac79491e31c594f462db93cd8aa638aa9e4cf83283d4e3e21b924b88f6492a621cc43020e331a9b1c47b280549369a9803d249a07da99dc6070bb5493601a854f249a11ec9258437023a0104003800d171e4a2ca018af50ecf1064136c1a322e507de0fb826d0dd11c66213917a8dd3161408386d98a9e32ba2c2c54f185509b601e854f08f60bc470741f7a6a600f499d9363080600d423d8ff1281a1c9c394872f0e563d9437487250ece1c0c794915d09a2132c2a78de508f600d40208007057e4e3c9ea8293052a0a6414b81e703d21b64101822f026207dc2c485870b0a07241a6863904da1c629ddc60723b94eb60a89397852a04629b1c54f26c6395c9c7c2bf271b507c3818ffca6c7153c72b85530a9e15ec0208007057e507c3468703051e0a540f381e9040609fc769811d1daa16bc945925d14ea0f14027535b8aa6384a99dd24f0079493608e924ca67316c430385f4a65748641c75321853e4f5296cc54f1aa14a3e1ec8223213e07f2945c22907b2300c979526f89ae0fa20a0c14103fd356e6ad91591b7d46de2a591591b8500f601e91b71c3147a635a872ea36f00f48f491b6a4d7152c6e152578c0e176c27e85d6a3d30104003854f22b235da8eec6410bad474e01a943ea3a310648dcc4e507ed46de01e8d1298e30f6492a4c03a4f215ba500d1b7222a086489a81ff03ce09dc1b291ed07010fb60158fbc807b042c01e8caf0082001c084803d2372004c00a857b001a474460190dd22b2280460c802b0aa631c42dc84a50a6a0f041e183c5086e0fb41f893bb08da13fc8b98aaea3a346e401e8007008204248e88d171c56154c87a8d7aa3a3004c00a80410b72129429a83c107860f1421b83f108da11dc1ca872f27022e3a8dcc03d237251228dfc553193546e601e91b9237e474c8e8446988d214d28e9c1090082001c63891590aa630628e8d1b9007a042460151b9807a46fc8e8857b0082001c86e91b90aa6474c20180771f7a00a48ac8a30a3a745646da51d1807a345a838c40300ee41c28dfc03d237d472e0f391b5055946fe4af8e0ea37315ec00390dd1daa3d24544403d807a010408580070a9e31dc8c4d1591919032e2a58de8807b032c01e90bd0a9601042a780071afe4566852821b03ce472c0f250bd8a96346a068c29f237d00f6009801500820424003800d0b72129429a83c107860f1421b83ed07e211b423b83950e5e13fc95f9173007a4e0491f802713e900f61ca872f0d521ca43488a9713ba102c0cd803d2775032e06590bd01a1440e2a7854b193d42f6085857b0082001c2a78cdf1919034606880cb819604242bd8041000e440c20180771f7a257c2a58cdf217904a60bf81290525454e8f690cea27f152c6dc51038af601040038cdf0a9e35d2878c029006a28b266fc21b19bd42f600390bd183600ac86e8a04a17b001c014803521ba28d281bce131c221294a2750018bf240042fa40cb8a96153c81b8d110212042c065503799fe257c68340cb880601dc7de80cb12be00a45118f6787b2495a7a4c029287d3bde3148ead86c61992027c029009d339e6558107184d339603a8b8a99bf079c0f291b503fe07f48f6827704a20d9411e4ccf88623e02631c57727ed304e013923e97e7257c732414b829649c43c6910297db100c03b903692bf100c4af4be59cb6445c6c849618c662582549c3111a39275e2bb926a92c30a542ee495f82c601dc81b87878956129408640d1821631da065c10d23a2301a020c1890082032c0688107194d1ae601894028197010406581890a461ae461a81091c8e11ec9ff85370a7a392469082f1054639145668aff08324caa35cc041031203445048109008206243c3829b12c211ec566903b15da257c96c8dfd0df21d2c35c93e7254a0a3c90a81771ae607d483b4961808206246ff48f78a9e3ab23c3c041031214f468746b98a460034148929d1e5d0ec629e928a863f0a7c6a342f189a601dc20190ba81a30104065818918450106068804101960bc429b933885e3010406580d117d211ec22982f103a20e2c29c82af091a1e1c15192d90e96507c9f084590cfa1e042478f7521920f04117855922a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6009159182d2e9614092da8f0f10dc8bd41d3840649ca055c54f1add00f60558787007a074c5d2866d094a338c1e1872f086e4e045c14ba58f0e00f40848c1e8f0f00f45d28787288236223c3c1d302c600f40558ba52496507c21b8be50a9e152c5b78d9100e61e1c33d8027280d2f966c68f8317412e960e98163021a052c055803d0af601044af924b283e10dc5f2854b174a4a3c039900914b52f9601e81d30af601045d080730cf64a3c0138a5692bf434c730466d81963792055c03d0cda4fcc5f9866d007a074c5f6907112be02ac8e98be50a963632901c5531bd13d26151920297e719b45f9803d27e52fce0e99063007a36242a98bf28cdb00f46ef935b021219b2055c109187a152c055466d807a074c2bd8041183e3d24336535b807a074c0b1935b0296503ca14ce570a96396aa07c03d03a6418c5f9854b1cc14d6e9c481d2a61f0b5c086513fa6b644fc6da5037862205fe842802f00e6423a058cc0b058635fa01ec17f021200f40e9829b00820054009903713ae02c498787010e5a338c7b3c8e3120f153c9e648e39af623462a58d7e816340dc0bf803d05364c243978ce303a6058c00980150082275c158857b03a20424003800d281e152c6178e3306223d9c7ff82911492056c38081511fc6197c47486a7022a241c0b2807300de4b6c0cc85a511a22e4c57c80b101ae238aa07c45305364e947168e2b06220b0c84286fb0e023d9c7b286a7148a00a40a88fe3022a0594098503783a640dca07907120e5503e0bf9037021200f40e9829b0d5219f4381920124e60764148828f046e08cc1a582e503e2302c4d08d751e921c6a987c291051e0c4461882bf1b0140de0bf803d03a60a6c2bd8041002a004c984872f20e2383c2a58e13094a16e41e08535078a15e41ca8483206d49ae2a9854f1dc546fe9358dbe82ff05fc0e98163021a04748df944727f146fe01e81d3053611eca0f86a90cfa1c0c900811b023249cc0ec8291051e0c940b582e704660d2c33d81f3007e4c3a838c72f0e8641c276bc54f1dad435e2a78ec4a0e735d4346c54f1c1d05fe0e98163021a052c0bf942883a71a3483981d3281e042408590d7007a46fc3978ce3220546fea2c8be6a1af00f414d81d3281e4c24085872f243e338e0208015002612942dc83c3078214d41e283f121ae0e520e9c1d30216338c6515103a20646fc6774ce383a6042c671921ea8b30a6c381828f057e3232671d459007a0a6c0e9810b19c61cbc33e870324e60a3c0f88c8ca8b3074c01e829b26121cbc671810b243f32cc2a58cae99c7042c01e81d1008200540098007001a12942dc83c10a6a0f141ca839308ee120c1ff840b080611b46718ab909f213dc05c85dd243e48e2346c68d1bc2503e34687130d1a503ca14ce192823152c70e540f807a0a6c98487830e5e15ec0e9868d00820054009800d191247640868e1f26fe47f486f8e1aa6ff0efc1e2839307fe46e2995c54b1b211cde9b3854b0e6d1a360e9868d2496507c23d932b1bca152c6f48013002a01048ec867d0d5210dc01e857b170600bca0190df15d210649438de6a6573a6c346d41f0e0619f4354847b007a001c006829b02fe0a3c0ec811b045e08e40cc868d27aa0afc1ff80b915ad1a369f3854f2815074e0e9868d1bc1434e2a58e648d1b074c70581d30d194096003937e8d1b1a34389d4471aed1a36201803d053615ec020930925921cbc2418e190726386c2a583c5281238720e9c713204a1a349f9941f08f600f420190d31e7a4cac1c7848f0ee6000403883c1078a074ca03d2bf1452153c52b468d8d1a1c4a86fd4111f691a3681290df017a377c01e941f08f615ec02084031e7a4cac1c7848f0ee6000403883c1078a074c336d28f1471074e354868d02a2013c08c8117009a074c150866d0b0d437e86f8b9b005e503a86fd0d31705409623d803d053605fc9ea83ff0816100ca0f8add8536001c00686a90cfa1c0c08d81d9051e066411782bf01722b72673cbf10a9e437c60a47138e26339a38acc19020e326a389ce9b007a0a6c23d83a9283e1aa433e8703023207641478291280e08dc1a58403285240941898f3d0a121c4c2f684bd0e2a128a0bfd435007904ae095817ea8af153c6d854498a963862a23c54f1c31510e21b83c2a5fb4bf481e497980e600bc0d689790ce950fe2a78e28a873153c779542f8a9e38aaa14c4d12049509614a9308a7d701cc01781ad27d619d2a0bc52b0c0e3dac31285d6a04b100c812842707ca1cec39f8f091e520e4c854845ca04b0efc1e183c5091e40941c954118a56502430383bd20015026303925d271f15bc662c2870b5d3226083814a988342742b54737998a041c62041f789de126c1fd83ff1e7900f639b803d03ee33da603c54b1a0d25e635881368ecf152c5b447279912041c603403d8ece00f439b872712f2492c21b8b59283e058c9c090dd8a962fdc0a58d1a92f31cdc68b4767807a1c9c39b938f08f615ec0208007001a31dc5ac810717ee00bca018ac5251e1d9a39bc72703ee00f439b9119249610dc4bc4fcb89fe45ca4bcd41f0af6001c5b680730cf6009c86e8a268b3f13547e5859f0b4625e29a8c2b3132545760a5810c8e6f507c354924b086e11ec88c857b000e0034a0590dd16da00bca018a2715ae054420c8737022d) (ReplayFast.packedGroup 6 0x28762ba8cde8e2750d4009801500821b2c8ec803d2232375c8398a1c8d971b2c70586cb0e262b8c56e86cb05aa04740038c71063a3ccc0388d1305364e1c353811d021a01045208af102a2108c38c81190906386c7eec5b124ad3cce16a86cb000e04746388f330cee2b749cc4ae3807a1b2c16a811d021a058c4ba4add8d96446438946eb807a2b8a356c6ad051d1b2e16a8fdd0d961baca0a847b0536507c9ea86a90cfa0ffc08d81d9012e2b7282ac29b051e1c0ca0f46eb8d963f7482a847b05aa04741c58007286a31c40ad8a1b02a2434c24682af1aa60a7c47746cb88f60b5408e810d02c6424414d941f27aa1aa433e8703080a046408d927303b20a3c148815302a20c940cf826f057e1b2c3758210a1230b5408e90551fba45ec848807500e2453c5ac8ac528aa284a848c47b05aa42442e592bf084e123c8de8459227234228cbcf2b242945ee16a811d000e50d46388a13286a453e23d82d507160544869848d055e16ac897c29f1a31424623d909117ca2892848d09105a941ce23d82d5007a0e2c0a890d3091a0abc2d5829b1acb0a7c6b245ab823a00ec0a885aa96cf0a6c14f8b669fbb0b5488c8fdd023a01049458a271fdb153c5224fdda2323fb482a907305aa3f740a8807121a611ec89781190d52507a897c295053e479c57b50d388f601042d8860724ae400414a848f023242ae8cb8458a1534efc1474dc9807a372282ac03d00823d4c82a8dc900823d4c01e94351a2942460149420a0ab01047a98fed807a179c6e44fdd88f6010400381511fba416c10186a5272e079a7eec02920b6000c794868708b242a40274a7d8a9e29f2799c02914813bbe2028fbc9dbb134c82a84249d9f1c0c9f14dd780824a3a6e4d41b1c4136f601a909099e70c447134ced8052426433a8f7d0d7e1bfc9f64ce789a629fa66fc00d182d327623c93e2982f105c600c4e507f52f6e202838e94ff19ec53f4b2583fe181c8c64a7f9efa1d0c7f6496f88f242aa3b6c48f1fb91c66003800d247250c415445e78082001c66f42d592de179c93683c519120b5438c8041002a004c3b685350b6e16c4592831117b60a6c14887010df21cb436e839524e6120c10483d914fd2f6e6e08483225d2c961e28dc51dce0a6c2418f9904120f64541476d92de179c8bd842719120b5438c803d17b630043b68b2506220a6c14887011e1e3f3c86b476d862236f42ba829b1b620a443b68fce980337246e24bdb8ae62b8e76e854f1b7925be2f38c8905aa339a2f3cc2705ab1c64020801500260b5429a85b70b62179c777917b24da32248648ae312de4feca0f8f83172925be0e882af071612340b184f1053611eca0f896f0d521c0c9184ae3884e300423d93fb1bad283e3ab84a28dd311e494b45e78026010400a82d50a6a16c42db87190bce041c9368c89078a1ba476783c519e611e414e8f9904120f6450746e9993a33b465045e7982e07ac14d847b283e1aa433e811924e6053c2f342d58e3200f457186e91dde45ec93683c505aa3ccc2ba843717b53cce21386e915c63ccc864c29b08f64a52799d14f1dad0b56777917b191212ac38c86e915c600f496d82d49ddf1c649c486e89dcb181c80046e98dd2305c0838c891919305e14d941f2612302a571c03d0082005400991d90ae6305c7728ae322f6109c8e94ee5807a30a48bd8c89084e453c6d94c17807a0a6ca0f867d0e064c24939828f03e2305c0838c98964b15d470b47198e322c94a234dc98a9e3b92670c54f1db92c966e4926d078a45ec2138719007a010400a8013249614d42db85b1164a4fec6708bdb1dde0c4426a935b08f6485494a874f0eaa0a5435f8f831e622d9c8f38aa29ddf11eca1c829f283e0e5435487030e56046c1488f2902de48525edc47b17b63ccc8f14bdba7922f6a670c10719c23b3e6588ced88f60a7ca0f83950e061cac1488f290ed2485430b90c899c3041c65a4b25820e00f46708ced1d9e0c4426a847b242a4a543a78295053e1afc3928f311f9e2c948f38d529d9f453c70a4ced820e32d49b58ca899c311ec6708ced23c64a543a787251f9e0a7c7674ced9da2434c7774ce199c24894676524b9b9245ec0838719007a01041c580150026492c9fa857507e20ac4656847b280e0c4426a897b21be1232a03c54f1dd94fd638c8dc9249614ac8bd84270956041c1c584f10db20ac4800847b229e3b5c18884d512f6181c246536b88f648962689224a49745ec2138107007a010400a801323b215cca13803d23a7453c2a78ecc9ea7005400985b71ea54026a1d90d29b93161438c4ae38a9e31aa38cc7192012474c92593f924da12ac8bd85e1007a010400a801305aa10dc96d85350b6211ec6eb831109aa478c94a874f052a0a7c35f93f51b923cc48f38ae29baf2e046eb8073053e0f649ab8027146d4d6e26a936aa5b715d46bc42d5884e010400a801305aa14d42d88c0085ab109c2958c010c0e17e42fa82d50cc5492e8e98107201232328e9d0091815434e23c8f3312c940266449008a0af1344916500980823986003915917ed338e2698dba980311ec8a78dbb1b6e2fce14f929497cb492c268842720ad1c6601e8041002a004c8ec85b70a6a15cc5f2816317e636f46d98c170e32453a5f9c03d0082052c003915918012f9601e804117ca041c0a58c9897cb)) (q (ReplayFast.packedGroup 6 0xd41478fdf0e0208bc353872d1e5619dc08c811b072a485404881550332112c26680b9131244da047c51d0e8e023c1d6854d0082001c69491591add023e1d6811d08f6010428e8747093200dc9a191d51e7a1d2c3aa83ff0d421b74784867b072a0f14047878f139715442a68e70811f0e541e281d1000e16fc1519287011e04644e592ff191d1e3e00a8013000e1e3c48e925514b11e3e00a80131f6a363a3a3c3ad237919fe2a58e4a8a3b0eb42aa854f0276392a1e3cd7f000e0f1a1d6c747093211ec8ea85510e963c241ca83c50dba1a8479e9343023a0104003878f16560eb46bf83c78dd6495451143ad88f64d0c24c8f3d23aa1d2c35086dd1e120e541e28b2b023a010400a8013000e17841d683c7123a456492a8a20878f00540098fb51af90eb623d91d50e963c241ca83c70eaa1c0c3b286a10e9a126414f870b0b92171c14881190c2e185433f811f075a1472595c3ff000e003414d927303b2046408d8203045e025c0a781990172019c4e4478f8aaa1d1e08e813b00821d1c595915d0f1e35263758d490a9635128aec13b05364574381828f0586381a8aec47b02761d541aa921508b2134424d8ea696571d1c09d8eba8e8f03bc3a38b2b0e8e010400a8013123a1784229847b02760104003838b091a39cc14f870b056635cc0ff821b023a0abc18e8223261939ce9188daa965711ec09d829b27aa1e3c98493870eaa1cbc1aa86a7242a11641ca811b0232134426684930896049c9ef47ada26e3f7a3c7c13b1ae51d1e15f85e102761c2c00a80130a9e4572385c47b053e3f0c5168ffd092a1c0437c86a70e5a1d9408c83950b8e112c33f47098a561c1e3c782008e0b2cac3aa46f5a322425a376d3bd26ad0a662a68e2c81df03bc14c8e2c8d3b11ec14d835526964d5a14cc54d0531196e9de933c8a3f153473943558e5e1d540069288859315346e9429981de04ec70442978a9e3af2077c0ef236e09d62a68de484b71554107c54d1b1903be864932b236e493c18884d508f6485494a874d0e9e1d2c3aa829705321afc3ca8f090e064cb4798862105260d5418884d51e7e19a42a88395072e0b242a693bd07920f1c38587090e0a1c1c99e869d0e8e1bb437a87ad01de1034107825b0cb616042be851f04ea1c5a995c555236d4c8668d8e2523ce2be297ec5751f694ae62a68d7aa52f380c2a78d72a51f153c701528b8b62181c2ea524b8aa6393a4b0c6ff0f2e25841485225a44a3ae2918d1591a8d48962a78daa92c3258430f51d388f637f41788e00a37b04ec6ee502ba0563aec6d651b788f604ec02080071bba380c86492950a9e343c14a93ff1ae5464e725917b8a96393a75dc54f0aa63aea8aeceb91f6a3aea8a7c4d31c294266703854b1c05336666e922319b13fa6751854f1b453b9626a8ea89b2300e499e413b88a604ea359c0350d6619da6afc6550c35356e2a78d9096172c1c2a58b0a991f363c67c928715b1305e03a942088cf4c8468b413b88ce023409d8ddf023a4e2401e8de3001a1c646514915a4c2106c12389148e6f0a1408147198aea305a09dc467011a1cdc0468de508f6328c01e8de308ce0104003941f0d5219f4336854f1ade0c7409d915900e2342c57484230e324a1c7ee8de698e316c47724975a656363209dc04112ea3d4c23d941f02762f9433d802914b925d601e80411cd2507c33d854f0052362c9478a548e7b1cf422c473780ee3f9c39b83d914711cde269802921324b4c39287551fd1155e2a58c2e88cf02342338163021a3794336854f191235ba233c08d12ea119c2ab808d26ce15d4006854f0e6e323c60b915c88cf02342338e9a92eb023401e8c3b1cd2153c2a58d8b191239b216ad3590c4102c603a8676811b023405882d524d5023605882d5237e00f416a80b11ab60a6c003800d270e1a9c09d8c71023a04340b18e1d12ea290416181511fc63f7c08a822f033202345788423017131c616a80b11c3a152c9d2413b800e04ec6384d5b81620b5402080071ab6152c6af8007236d37267f18700816302c46e482d521ea44e614d941f0cfa1c0c88cd2b924e543d62a98d1a8d67126c35950d386de1992359c6b31e564bf2848c073205f0c446de4d07a05e341a821d1930b353c8e24d84791e46410a839c54b1ba5373e2a58dce94f74b7c2ee419d89360b0c33a8f7d0d621bfc09b8175210902c66e482d5033a047453d8cf701624152770c54b1c410b9e8479084833b11ec6e482d5007a0b9c53d819d19ed04ee111813b257d29eea1a87279a36152c68b42e794f650d4770854b0e4d08ee2d98f54833b0a6ca0f86a90cfa1c0c78e92010236046493981d905220a3c0ce82e704de08ea7f5c47916564f8a7b0cf611e613bde31f8ef724693cce31f85dc9dd7153c7754edf9852041c6564dd7807a389266fc02902a204d253dccdf14f5372688c82d51ecd35662a98d7499bf152c38a4a7b993e041c60d4a1d8e823fac8a34713a5164afc114813b82764bca375c00721e91b2e10d81e485ab1b2c16a811d021a287453d87130dd529ee36582d5023a043450e8a7a95c7120c4774add85364c2253dc2d50d961c4c88c8013002a01048ec811d021a00f4003800d1ab20a6c9c386a70e5a31c49bf8a7b21be054476f848302311c4e36582d5023a043450e8dc90d960b5408e810d0e26) (q (ReplayFast.packedGroup 6 0x2c9623d89098622478c3aa870305260afc6bd4905862213540398f62831711ec0c548d78b624cec94582950c660a449ac861e8d3b073c34dc3870d35062e0c5869d18b2385234ec18b1c2a11643a58f09072a0f140c5838711ae1a7410d919b1c122c941e048d788b21d2c7848395078a1d549c0818b0a9e2e0435e8dae83170474229838b09aa0c448f192951e7e1d3c3aa82950c661e5438186210526194c159808f091a32e42478127025a17ec93c8909120a062c46b4cb9a52a0a5426a83111e7e18cc047854f053e43246848d53197236da684d295052a13541888f3f0c66023c1c393e50d3a32e610d891494e3352c8e68a7098b3123c70483c327c610dc9c08b949887153c6844915a1c63ec234ec69d0aea2454a0483c523bd24562ba89151526347426a8f3f1a2a18d468c49158aea11643aa91df27020f1448a8b2b077e10dc5ca4b2b9d822f0c75b49158dd22e4470286bd886e0efa34ec1cf1f6a05ae22c874f0f2a05ac5498d1d09aa188468785a30b4a1af45ac865b8102358a0b5c4590eaa1dfc9c083ff02d62e548ed8e0882d71ba470291db172104961888128811f16c48fb403f824a00fc4c4808e827718fc7ac408f827600fc0928152807f05ac047803f0d3a010432d47ad892e477a32dc5510a9a196a34ec13b007e023c2bb8013002a01047ab91928cb715dc00a80131eae39c21aac007001a24520b5c03f08f604ec6ee865b1bbd03be2a88e12807f001c020803f22b203bc23d816b06aa0bc42aa8d7486ab05ac077847b011e0d542b98d791b2238321aac08f008200540098f5702d603bc01f847b06aa125c2aa8f3d08b235d46bc83ff080a1d5499e8ad7265a00b41238b6d1fae289a1aace131b2235fa0b5c35501df00fc020800722b2023c2bb8041002a004c7ab816b0aa203ba0b5c7ad01df01040778d87007d03be077813b0aa635ca077c08f0276010400a80130aee03ba01fc16b0d3a00fc23d865b1a211a7600980150082023c2bb8f5702d600fc2a88d1a82d700fc09d8d0e807f05ac34e829b007e04ec6fe84d30ddb4cfc90a469d8d3a05ae14d847b0d2e1aa4381811b052205ac376469d807e0d56047813b008200540098d730aa603bc2b991d2807f0a6c23d808f0aee4f1434e83550dca1c0435492730522046c08c816f007e48543a58f09072e0e541e28b2a98133a9c2a58ea2945b07642f3c63303ed0f1e117914483ef08bc2cd41558b663cca092c12504ea0554092811d008215442aa847b26861a5c8ea874b1e120e541e281f7078d12562bb941c83ef19f4354800705362b74939811921ee28d20bac57724b105560478041002a004c09284990aaa15348ec8f5308f63cf48ea8f2b1c42100c6da93871811049609d8ddd024a055409d902b023a04ec0208d48824b055409d829b024a1c04147938705860afc6d6415582aa07dc09d928f0276010400a8013011e16dc7a984950bce14d423d800702ea34a420193d48bcf179c6a144958082023c7a980130b6e005429a847b0276001c5168d2927a90556020808f08f607dc09d829b27aa3d4c09286e50e024e1c939828f03e228b2092c47b05364f540fb924f02761a9c3968f2b0232046c1ca845908b605542258495024a049c33b8fdf07c64f72516cfe90806369a0fbca2d03ee023c0208015002647620fbc13b249e023c2bb800d197207dc7274a2d811e15dc006811d08a6043427783fb07fe04ec0208015002614d48ec8a2d1e7a16cc24d8ebe981336d42f38d509807153470741759a7e179c7f441378d6205d409b4a37806e1264161819d138a05dc0b990272109271601b84991e4a11723d6c5551afd147e6878a011479119e2a58eb881df3d5c703408f81de023c233813b0a3e01044e28c09000e15548ac87ac8e1f1c3c18949c5827603bc04784670a3e11ec621855525622b743d6cc1d020e328228fccdd020e3162233c08f08ce04ec28f8e5088cf119c08e808f0082001c2aa847b268647543a58f2b1e120e541e287ad138a456492a8a24938b342451b82291806019a3d6c555011e4e1c16444678276023c020800708ce352c75e854f22b236ba233c13b011e03bc23d89c505364f5414b8daf270e1a9c3968f2b0232046c1ca921508b20554093844b0a121eb2047c13b01de023c2338e610a9a4d9a730ccb9020e30d24c0c1c713011c562a68714931315349f349818392045a233c467011e03bc02080071312119c04780ef13021a5a4c4d3bb1312041c2aa9188931315547308c0a9303155456e940a88cf023c077813b02a7329c0838c22811f054c2a6808e881315d46f1408f811e37920a9d1bd011f023c2aa81530a9a119a185cd150aea34420a9c47b0aaa47543a68f65248a1d54381874b1e121b74350800705362b749399343072a0a440ec8119040609bc1e2830b061e053c0a9871b00ce2602047c08f08122622739c2d304be0802694c52b052a0a7c92b8e72991f05748124989827601040038d7322b2343a3c7ce010e8f15d46fe451d80e22bb2204c13b251d0eb626886f4811f023c07783ad08f60a6c9ea83ff0276001c006851d0812102c6b993870d4e3cac08c811b242a11640aa8127033213347ef9137045e02e44c4451d8a3a04ec700451d827615d46b98dfd270e13448cb43ad88f60a6c9ea83ff01de04ec003800d057e) (ReplayFast.packedGroup 6 0x5c601a903d02e206720b5c12f024a05ac71783b1288a0bbc0ce43b189360b0c4bc85770cb62e42177c03505de36da0b5c1251d7e154c6d5412f82560e1422981250b7a05ac097847920120ec40e6853d0a6a44fc09285750a3e1bd42a58e2c8deb3bd42a78dd88a3f11e409284d50622242479f94050a9e18d46e543b19526501468d416b824a04bc3748f231c6504be0928e2f09360b0c7d88e30825740ac092c3b10a7204ac0e781250b6e05ac269811d025e1bd428f83851eaa352452146f58c0e14e403b80291fc64b5c99e8701091e11dc2fc90592675147e28f870914d104be29c84d308062ffc37a92bd0e7e11dc37f8f2926761d8c14a812e8e13088c30ecd4b03f9147e29c81cf0b6e114c7aa863f00164a2c30e84770566264c0ff822322b228621d8c12b024a05ac1d8851f005250b228fc1cf0b6e0e147aa92e90a3e259c521451fa0c62a121d8c12b024a05ac46b87090762147c4b38d47239a29b228fcd43239a29a21d8c3b111ae073c2db8f550016147a46bc029267a11e47024709825605ac51e822303fe0acc702912b12c9187629c928b011e11dc14a8f2c876314f429b83b112ce350a095c12502d604740958709006a00a430e8fe707b2289a30ec11d02d604940958709005200bc01a85390c3a33f45b98a2b0452006c0f390b5052a057423d8abf00c203dc56d47098c0e14e42db92d7267a123c23b8f6b0bf24cec32e82f305b11876095812502d6047401a847b08a60bc44c98da6825705ac30e812a8d8b07347aa461d8c3a11e44b2933d0e961d5435091708c3b50b4177c035146504ae0b5812b1c0a11e44b38965267a1d2c01a80291e1233f46d38a2b072e08a420286b715b504ae2698077025611e44b2829d267a1d2c7978bd100521b743b2830d0612268c4d281d703b2171c177826f0e3504ae6d5803508f64cf2092c12502d604ac7f3942b07b24b4c0148a4a8257134c03b831128561b14381812982524b4a092c16b11ae1c242698077024a0ec4095847b0c3a4cf40148a70824b134c03b847912ca4cf43a7875500521afc381812514e11c26269807712da1c2423c8965267a1d3c3aa80350d7e1c0c0928dae91af05ac2698077132233b40958d0908ee382429c88d69a1314e430e8e0899db1ba4704412b9d820c446768a6d044607fc1598fb105261c04361812b0ced264603b89910e1225b629c85b109a601dc4b6847726760a545e88daf11af0c4446b4bd1806a4d3a4b6c61d12d9264623c86e912db4cf401a8dae8e133b048178daa82d705ac3848bd112da264429e8d1093230e1468481cf0b6e3d544b689911a22429410d8d4ba13a496a4c8cd111c2245648e68479003e28fc9f18aef00522642684c96d1a1214f49b98cff057e17843854d098b6e352c7088d09283d352e2f08d4a9d5308a4730c01b03cd352e6ba8d29857e1c2a4b6cd291fd625b46a54d91a702507a6a5cd291fd60e142db81cf1eaa38443038d491b2211dc6a54d919fd638449f186a9147e4eb48ee4d4987b25022694cd490a72384423c8ecf1a5135a63818d6385360a3a6a4c5b71a924f8c23b84791c22352e320928a9a931c0c6848e111a534adc6ba4d098e0635d415f828f052a495a5ebc00b22b12f460b587091bf9264e2b98992965711e414e85c708b24a8414747fd8a9e3a8a384c5770e121ff429e85391656196c5eb82b317a211ec62c4bd18aee196ca0f870327024a7c1474b2b8e121ff459585390a7a15dc32d8bd108f2316265cc54f15a131669f1938116b12cae38487fd0a7215dc32d8b2b00d631649f18479272a414a62cd3810cf62d9e01a8b6c965715dc32d8b2b08f24e546be47fd8e1215dc1c385b71eae44f45b387fd0aee0e1c7ab8b3f001e16dc89e8c5908ee4cec94582950c7e15dc65c8b6d1af201cc01793f727363c0265cc577006a0afc14787010cee4e9c03993f7152d31669f193810aee2db401a93f713222a5a5b3cb670ffb058c08e8577167e06f413181cd1a2e33dc3fe8b5897a334142a78d6896cf058c08e8577167e06f40078b2b08f2098c7148d7d17221ff60d682570ff92cae9f1870327022cac95b8b6c967f003c6b14b2b8aee35f401a93f713222bda384c3870aee1c247d981cf252d264e30385390b6e18fc047829513260acc592c4af0bf1264e14787af0e0208bc39690428e131c2429e899308f240ea4c9d03b1a1e264c14e8a09170e01cc017940320ee4a9457649938aee16dc040899316562c945044b2b860e02042bb84c907f614043184b25853a116c59f875293270a74797929d1e2d25ee3aa93788e1315dc1c38f57039a073c91284791ae600d49af92b70e021cb479593a7072e116c5e88aec8c3b181c2d8831109aa478c94a874f0eaa0a543ca8703011e0a4c31982b3132618720c5c06f025226420b5c7091c5a1c240c585370a7214f40b58ea91db6355c7688bc3091e2c920b5c5370a7214f4291897b1c622c9423c848f02d52c9629283c10ab640024bdcec11a9611e462c8b2a920b153c6c04709831614e40b184530e1213c4158890508f225b2482c31109aa114c1c5848d12f51c2629c853d0a461c2432d847b252a24145b3470988f64a54864831e8317062c716818b164a383c23d83870622478c3aa870305260acc0ff821b1a2e1c243748e288e13073c30387091239)))) (q (q (ReplayFast.packedGroup 6 0x13cc3ee8851107e35d44258331080a2b5c7d39173016603643ff43c78a5200240e783c7203e35c21e3cc59039e073467b8d7d1ade0a7429980131a12210c1e3884117874ab46bb4841839e31646b781cd19ee35f414e8d0910860e2c229848c878f073c6b781cd19ee35f414e8c591a12210c294852f091e21046bb8bc308b213f427d8d790e960f1c2cd4841839e35bc0e68cf71afa0a7462c8d0910860024007852f08be212c6a1806300ce080c7cd83ff07f635d420283e115ae210407b843c9a87073c6b781cd19ee35f414e88430a66004c004800f0a5e053c08c84ff22ee4b7c99986a51aea1b8c2028d2983b24a0c56b4d09839e120c6be4c59839a0aba516c1cf2572073c6b981cf0a5200247b68d710782123c6848d77145a31646be4d098782073c2528f66945b073c6b781cd19ee0a74294852f08f22f0c9f1877f0cf235e433e83ff145933b60e783c1190b4ae46b94c59839e14a47b38a6d0c9650225f5c1cf25712f5e20a83a295b737d412b8d709327073c00b490984720762066cf4301991bd623c897a8c1b155437a928f0c1a0afc484460d8aea14ac291860d057e07ac2a78f671c5246ec5229257052a0a3c380847b02a21a9c08c49098aa61c2a37ac5530c1a073415f81eb070e1c2c4c9460d8aaa153c68b860d057e0e1c37a85230aee15d400481eb0a9e3d9c70189090412452c14a829d1c52437c9e88c71077e11dc92449099c4229144848adb091e2f0c71446f58c1a0afc00286f48c1b07ac2aa860c96e7020c63b4b4580f6474259fc5bb289d259e03d896695b714e46a4471981061c62129c52504a52b36003911c923b073c48e49d7870e275a55fc38723b12a3e5a28bea81ff14f407f4a858a7a2f5a047c539011d29c62aa8eba94db14e49454a698aee383a51bc1cf22b528ce03a931e943300747d749c58b6a41aa24ac083092905d60418174934b00648084045839601124d1c0831919183630693529327153c7b38fb51c5126460368b908c1b0afc306896d8412245614d914a8c1b0494306806b0106323409286b31909200e29c94168c1b183467b860d26a51d4626481968c1b18341c3803f002e200c3a88387007e005c2978125191a2db448a896715ad24560178a27257e267c4d0811d08a601b433d80030cee4f8c36e870108ee11e46be8915052a3c0414781d7046208d415b82bb0e35259e2729302922b14cc294933b0961242695f8a448ea30e1c01f8751002d235e2a78b8e900735cc3a8c52f057e1bd623d8d6912f5183601f83870c1a005a359c29b17a11836297865b252d0ec61c28efc861307348e1419d8b6615cc29f913c82e718fc3144155839a3e5209bc3d90add04960928a37268e05547098155024a28dc09b9343149104de0aa8125026e04748e6822303fa24940b9836505ba0be42b783c5268105560928155268e300a0aac137039e04941c381550a7a473410d91d9061206747da925b0aea431484e81e303be0792184c499268a24545254155824a12640aa85390a6e05cc0ce934514862f0c509419da686291a0b9c5370a72148c09b8125124a0acc0b9847925521d441ff806b276e27120b9c49912f234645c88387039e00fc907847b1c462bdc14d8acc82ab0e1c09b81cf024a0ea41c591d902e605547da857502ef0f74a04415582aa34649a28a1282ab05dc9a286e902a905de9a190c9151d05ce1c38137039e476409284990076088c0fe892505663ec40aa8e311f6a496c2ba909c82ab155401b849908f24ee43a887551a3a0a744de89bf02a905c62a88d7e826f049409b92b882ab1ad433e870303ae07640aa829104de0adc15d83090e3504de01b8499057e04dc4e2817702e64e7a09bc2bf006e126433a8f7d026e36f20aad369052504ae29e9158824b04ac092811d08a605541d8849b033a119c0b885db00524b5c2a58e0e8bb7152c522417188a6047424d82c31f6225e40978171172906761d8849b025605541c281cf024a047401f845308ce176c0b8860d0052067496b806b00de511400b8aef1fd6007c688460d8586126c7e18a468bb7126c1618979070a073c01f89dd00520674035806f002e2e4454b84791fd6007c62c43b182aa049408e84530762119c5248029285a384a233c4b1257d0ec6092811d02aa114c0b88d91172505c6258944282ab04ac092815509360b0c7d883b108ce00a40b88e090b6628f429c849b023a088c0fe892506ca0b748f6860d0ade0f142ed851f88ee477a0b8c1711479119e24d92d71bf90ec60aa849b05863ec409583b11c1204be1c381cf025d0ec60aa849b058625e4095803f02e228f4014819d00de38145768b871e461a7400f8d0e82e304ac8e684671e46343a0aac1251c0d04be2bb8fb2825704bc092812b02aa05c42a58d7a82e3126c01a86b3033a1c04842817102ee3d3a0aac11d05be35fc29c80350762384c28f807725a611dc5e88dbd0e860a541888bff1c66055471243b1857e0e140b1811d076238cc2bb8fb3167e06f45c981ad10050ec615f84d506223ec49f5848f28862e4a177c54f1de905ae7819032825f0bbc0b58479025e049498383b11ab2147c6dc43b188f215dc1d8849b0586501422c877f12f21d341ff8f6523b605c45b6451f806a4cf470943b19a5235fa177c16b08f20494703849b280a11643a68d731eca) (q (ReplayFast.packedGroup 6 0x21ee241847b1b81210606c81bc90530a2408045ed8b6a11ca2e9c36504fa0e022c6c21b0a7a078c2c690a4878f05840a24399878e13cc1e384c9039e17b424783991aee11743a586dd09ee174a1ccc1cf078e0e642708c8c8733073c2948533078e13241cc8d6f1052360418884f712c21b8c2e94829802641fc1cc4679862225822e9c5d3078e073c0e68cf709f213d443d45ed8ba60f1c2648399039e35bc0e68cf70a66004c29484711aee13e427a84f7108217543d781d90dca3cac22e8399039e181c2f68d7e8ba7073c6b781cd053633da2e6c071080a0fa222fc54d1ae50f1e0e788291b02073467b8d6f05361734007852f08be0fec6ba8399078e0c1c8659235107e35e4201848b1ae10f1e1e386a70e02073c0e68cf723f235ba1e3c1cf039a33dc6b7829b0b9a11dc08d86791e320e642e681cf039a33dc6b7829b0332117c1e385d310f70764420c1cf039a33dc0048529001e14bc11780b90b364e8a1e3c1cf105236040e68cf71ade0a6c1e3800f0a5e117c1fd8d75073214cc00485290bae20fc31f8d79080e34a233cc1990cf2004c0e7800f060e05bc4204829839e073467b8d6f0536173423b887b0d4a1bfc08d8829052121ee0e781cd19ee17341cc800f0a5e117c1fd8d750cf213446bb84891ae235bc23b83c70a521b8c395927323e60e5233cc5cd08ee0e640e78d6f039a33dc14d86791b0221ec6b884891aee116c797874b22be2f0a43dc1cf0cf236041cc85cd039a33dc6b7829b1096174c22f888508ee003c29783fb1aea14a42018d790b3608bc19d923903b20ddc372831b0d4e21b408d882983322f0a33cc3990b9a073c0e68cf71ade0a6c42584770a5e432c1838f2f090e35da2e6c3c7039e003c297845f07f635d41cc85330026002429483a708e617546b88d770b9a100c6bc863f1b0213446a145cd839e002422f8529074e35c4299801308e620a46bb43c788be0e640e78d6f001214a433c83c50b9a0e9c6b88a2d052a173c43d888511160e4c1e3909290f728b41cc85cf039e002422f85290b9a0e9c6b88679001e14bc1fd887b1ae928b60e78533002617342398d770012117c29483a71ae2003c29783fb1aea0e646b781cd19ee177451684031af218fc6c084d11ab128b60e78533002617342398d770012117c29483a71ae220a623d887e8b9b073c22f83991ade073467b85d10b9a0a6c41f45cd873217442e6882890f7100c6bc85610b2520a623b81cf001e14bc22f83fb1aea0e646b781cd19ee0a6c4258851078e121c6bb84d109a60a4438086f90d4e1b7408d918703b119e60e783990a66004c33c907d1aed19e66a5848f105219e422c48298e963c2451681cf001e14bc22f83fb1aea21ec2688d811052002429483a31ae20e642998477212e3bdc6bc487b839e35bc0e68cf70012117c29483a31ae20e64442887b071a225c2e88d598536212a6a5c1cf07320f046b985510c0e35fa30dc4d10c35352617982a89a8f0dbc3314beb85e60be42eb48298c0e0e6222fc1cf0a66004c22f84751aee13ec5f58d711052350e23d889699db0ac418d8361031d2f0e0e78d6f0026003c1838311108306546464829839e20a46ba845f09f62fac6b885290a660e6428085dd052a35bc00984751aee0ffc29784d11b023d2c18382910e021cb41c983c519d920a627d81cf0a66004c22f84751aee073467b8417083220a222fc3ff0732073c6b781cd19ee14cc00985290a0613ec8bb85010bba0a5422f8d75082e10646bc8ad7049e08e40ec882b10621b8c1e3904688bf14a429983990baa177417f81cf1aee123c0e6845f0fff0ccc154445f839e004c007819508be323233cc477145905c60b88d7288bf1d8c7a384248733073c6be8bc31aee11f41cc43c7860e14cc0e7852f0c660f1a1ccc1cf1082002422f8d710a520e641d384f51ade2f0c6bb848f1afa073467b85330a5e116433c88970eaa18cc3818f17060e0f1e30b86311b010e660e78bc31aee117c6b88841091e0f1c23b839908b21ffc3a54bc3839e117c6b8853300260024294848505c1117e0e78d7d0906073c0e68cf71ade35f41e383c51082123c4238d77053a0e54397872b0cfa1c0c3b481d90b922f0c78b884108be18cc0e78d6f039a33dc6be829d0a6614bc18386311b02185c157884a978718cc11781cf0a66004c294852f08e613d443f859b0b0235e2423c47923bd21060e682af039e073467b88411ae20f1c1e28d7d1ade0a742998013108e350c23b83950e5e1cac3818f290ed2171c5e181cf039a33dc6b7829d0a662cac14785e91afd350e0e78d6f039a33dc14e8533002611c442184791aed21060e78d6f039a33dc6be829d0a66004c42084711aee0abc23e88429a130c446c04beb839e004c29984711aee002429483a7039a33dc7b78ff5083a20a656b824f1af208e4415882708aa20a2420c3c7039e35bc0e68cf71afa0a7400980090a52003c29783991ede13fc24292df055e35dc6ba884b09a61ffc64686f925f606523ffc477039e073467b8d7d1ade0a74294852f0dba1d940ec85c9045e18cc2cd8d790b020abc41f43c798b2073c6b781cd19ee35f414e80090a52407c6b883c70906210a1e3c1cf078e289c6b781cd19ee35f414e8c59107a14a40048beb1ae60efc80f8d71079e0f344d0800f0a5e13fc27e84fb25be) (ReplayFast.packedGroup 6 0x14a40e682c58baa0bfc15442738a5214bc0e684c3049d05b6294852f039a13ec27e82c502da021c139824f0676130e2c98283049505b67fc84f3098613fc27e84fb0a5e003c96f8295001214a40e6882f18b2166c2c985bf0ba208bc91c833b05060ddc17182fb05fa0bcc12580b302da1fc43fa87bf0fe62e9426386050c6d05b62df8013001e071c3ea85e3111622a4456866b098e05b418c831b02c6063c3088e8282db216c40e88a9038e004c0e7800f0a5e07347a5819510e205b46408a2d064a0d2c0cf82050d05178e2df852f066218f43d187a51ed21b3c0cf816306323d2c0b68859114e49fc2f085e30cc222aa0b6c163039e07340b7816d192a28b4429881703de3c023eac0130012003c3e987d5066218f43d286cf033e058c0b783190f8d3fe627f84fb039a15ec7fc86018c02093a741c75d112636ce06c843c8ebb142c221875c974b184430b831b0fc120be27f84fb15e61806004800f039a02cc5d280b88987004c0e68ce3055d0b160e6848b055d09ce13984fb104a3fe4297852909fa166c16281cd0a5e003c96f852909fa13ec2cd8ff904e6209415e8477052a3a0c0ec86e50dc61a9c39686ff072a0abc297852909fa13ec2cd800f25be3fe472a81cf1b6613fc13987db10620cc423b82950b7e174431e882f0f46046426190c71ed218027fcc27309fa20c427d88250a5e14a42cd8d4f8afa20b469ad1730b5d2b7e183819484e7073413982ae91133834162c4051be50af669a84051a9d09ce297852909fa13ec2cd8009001e13fc05c84f3002609cc15e83331e96065444482c5111622a4438809702de2af2162caf3012e2214162886091131fc43fa87e1058b185c71342bd84e617442df852f0a5213f427d859b09fe073c0e682a905c60bec17e82f311121fd43f987d90f7e1f7c334832f0c7a09bc0e487a30f4e3f6c7b4927f058a0af46c54889839a0aa417982fb04e617442df852f0a5213f427d859b0012003c27f80b909e60cb456f8af3012e22147fc888895bf073c445881d10b6025c0f88ade84e7174413985bf09fa13ec004800f09fe02e40e69171065a462444588ad012e463c19982a906ee0b8c17e83190faa058c26390c0a31f13cc27e88a909f6222c24384ff0a5e003c96f80131e9606544388c9702de100c55c518989f613f427f9171065a121c2e885bf0a5e002400780b909e64b7c00981cd0b0222144448ff906663d2c0ca88611902185c0b7823915813fe60e682a906ee0b8c17e87cd098e3fe43088617063621828b9c1cd0bd545c63fa85810fcd09ce29980090a52122c1d385010ba903ce13980f2a2c30df41bf82aca2bf0d9486740a181420182849c14721260532694c1b5028d1a8ea29802902a234a4351515d8026062429a4f8d831e0cdc18d465985ae12ac2fdc3c1040207fc2b38f8d0cb217ea8adc00722b3122c7914a5987aa4082510ca59142a0a7c5104a5985360a8c52c51558c9617728a2c5b509120b82808c389202116761c28019039a3a5429e82290e26167489bc3d900c944ae23b8fa4a23b15dc32d50f780ea10bc8d650e38a4a437e8aa84a72175432667b85551a1d42ee2798470a0c7104c2a090629f7f13448d14139924a4b7409c8fbea16b008c6d5853d221216442b641938032064a854c1b51f92051c849c2f702c1249e493809aa11f15cc896507d8a924582835c4a521a94036806804aa0c70f541cf5059803a1a6a829c42f1f01411e2dd846ca08710b47e7439d800e0e72231c00708c60e9a81ec4a5204540ee21883e6a05f1a647f78978a04f429c099502582a2416c3528114a02316ec7aa413b8a7e04ea74ac01b1d293fde26b8f14808b13140224fd789ae4faa7ddc15100953ec633d86f4819b03343394faf88ee42ea7d3c0330ced3d362b983831e993e5602483949f1b16dc2fc476f80e21dba7c5c47b23bd3e1621892d09ed711ec83b4f638cea1b047984f5b85363c72365c53d0d953d668478ffc9e9f104c7dd439d873a11ca79fc1cf202d3cb61048f0496a711e45a94f25891e3e92791c3d51eb53c0e1ea83a49dfb012408c4ee587aa49b265dc40519753b5e2db86c49da31a24338416582ca3f8a760cf7509063e141cb416b805605aa75ec02d235d1c3638686029d7714ec2b74eb99d6e08041b583808e630f243984eb783fe09e4100421d843a09740fe4eb38ca213dc6714ea9850a041274ac53d24bd37062d78719087936ee2b985ae99bb0dd41544cd786ce05240de4cd599ae33547728ea099af337475984d719ad337626984d119b936e61c38f8c8ebb0f8426dc71d0eba136a6dbcabf0cc91f1e3e387c9002d36ae2a481e4900f201440380168c0b3e2c3024d91867a0aa26b4c553133d3586018918e9a9726b46a1c54d136926e64d38d4b1372350a6acc53d1d5126e614f829b137226742a38ea89a870acc6a189a69a97269c15982951a8742a49004d299eca04c2671c4870bd9057e17b815e818b0bcc0624cd384ba3fda665c47d23323c72664c4f324692fce23e8bf292473b5c6dd48f191e2248a650d22f08b5325e64b8ca109a613547454ca19d2a135c7404c9799a6332c2688cc8990332546458c8109a231fa64acd6109ae13546a64bc380464722516ca2d1b8a325c26b8db0945b28b426a84d1192928b66718ca090f721ec6cb847d1b39))) (q (ReplayFast.packedGroup 6 0x9661ec926c82db024c41f88510662184418a91870e4620843d282730d9e021c0cf413da0622722049c7bf0026003c04984f50a5e316409e925106660bf4299862906c60c640c7816d14da434a0d7c035026104f604984f50f7e0d340d7825909420a2418686170fe204f40b38d47101d04f604984f502da06bc144830d0c2e225c3df813d001e004c1a6819505aa14cc8bb8cab065e107423d8ca4865f021c0e6832e861b0a243df809309ea0b541a6813d035e09642508087001e004c0ca853322ee073443687e1061a138c20b832f898e31da186c86d0026002400781691a8e201a144c7bf012613d41a6813d001e004c0ca8cb5093e0b540d7832f18b216fc31c87a7001e004c3df809309ea0d340ca813d196a19a414a81cd073226f46f58d1d061a08c414444a1801e004c0ca87f9115621d40b78617196909660d787bf012613d41a682590c2a184c436425985aa06bc1978669027a003c00987bf012613d41a6819505fa05b462c85bf098618e43ce87a70f5232d412c849f83361f8212cc5330a52175429781cd06a20e644de8d1d046208e412c8fdb1c4e081c2ca8563103509661a8850d0cad06be00780130f7e024c27a834d032a0bf43fa8871115205bc0d788af0c3232d20d7c2fd02da226c04984f51152003c00987bf069a0654299917710e21fd40b78cab08aa22842948c590baa0bfc0e685ef19ba198209ec00f00261efc04984f5069a065416a853322ee0bf40b6852918b2175409e87f5113621c4454832d02de067c65582590d8e133422a86190da6228445785ef0962198493e811d069206bc408413d8f7e024c27a834d02da127c09e8867112e05bc30b8258893f004c3df809309ea0d3429991770fc21fc430b825915f610648a78e1e84b3003c00987bf012613d41a68258827b0b54197809309ea14cc17e816d0a5231642ea82ff039a04f424f82a906ea128430b8615101e22ac1a781670cc2067c2f785f10d8e227c42c86d30a2a04b40d744a1839a14cc17e816d0a5231642ea82ff027a127c154837505aa0cbc3df809309ea0d3443688050c26143c0b48875033e198436385e10bde17c43ab886910a6115409684b70941138e65484d11955127e09e809309ea127c30b86151a8e22aa24fc7bf012613d41a6886d0c26351c43a413d85aa0cbc00780130f7e024c27a834d032a14cc8bb82fd02da14a462c85d505fe16fc26181cd23e21e743d287570d9e067c08882a906ea04f443687d302ce058440781c115f600240078cc0827b004c00481cf001e05bc0b487c7100e49e409e811d10d2142422a84b7093e15546e242d5812613d43df82fd098620c427182d4869b004c007834c89c70bf4049853302da14a462c85d505fe14bc0e687ff24a10b56009800f05aa208c1a6c33319d90b5641587db0026003c18382c582de185c12cc1951969024e3df82fd098605b400485290a5e0e9c283859b058a024c41288310fb6208c16a80950f6e0d342be825910590d361a68df3080a378c7138e0d06221394656434d89c60d3444443739c76101472a434d8816101c6f742d589860bf404988310f7e209429785290b36002400780b91a9e2bca049c2c50a5e14a426182fd0b36002400787bf017205b428383a701261fd44458871012e2bcc15a84e30f122bea15acaeb08062bba06bcac908062b2a049c2c50a5e14a426182fd0b36002400787bf017231642df8295065e0b543f3886101ae024c31e8af31c4e1e9c0e3832f0cd207341cc8d151bc608c418782899fb6081c15a914a8127035c16282d510c21efc3f3816d05fa3164004800f098602e429785290b361f3419786690a66175400981cd0afe221c144809304721ee46858d1d10520c4463b8607031a06dc330428990c22bec33787e7038e004c00781cd07322b1457482330622131c0cf818d0d9e49f41b985f1056a215206bc2c505aa21843df87e702da0bf462c85bf0012003c26180b90a5e14a42cd85070f9a184427391f10f3a1bcc06b857f1a6a221a134c0930f72096614485ae81af18140b3880922d202f457980930f72035c4198269069a0e642a7825885ab14bc29484c305fa166c004800f0f7e02e40b68507074e160416a84e311122bca16ac581052a05b417e87bf0012003c26180b90a5e14a42cd850709920b143e68653074e389c3ea87e1012e2c1416a82908fab2bcc44484e50c0a0c446f147cd8a6614bc31587cd039a218444786151c4e2bec11c8d1c8f9b16043e087f90fc2185471347c1812e2bca162c33305fa05b40e685330a520b1462c47bf8a660bf40b6852918b2175417f81cd1b211e265758ae908060c4457784e5156919be1878ae88c0b07342638c828c031d1433745e38aaa33522e8c16f19610bf60e682af09ee14040b68505067e130c0e685cf0c96190417e82a8898f2ad411c8cac85fb003c29783fb0a66004c239837705f60bf4179831b032a131c3e9889702221fc2263c009001e02e40e781cd190228b426387db0fe61f643df87df0fc219ac137820906960c8c3c482c71f55131e2948009074e325c26385d10bc604443e645e3812e04443e045d1904e025c43f44c7898e219c0b78abd15722aec1d68ac0898f004c004800f022211ec3e3816f1575024e04980951049130e0e68c5909861404282864b0c01130e19d816d0a66) (q (ReplayFast.packedGroup 6 0x7f40ff8bc31b560d948a943998a820d067b7923c85fb148c80e42c58a5e14b47c942b59e6a13cc90d4289882a1e42139c4a725be11ba134c311149505b66088c1b092e305209ec5551d61035e1af8260812f155470340938aaa315a007ccd7038100260048529001e14bc0e6813d012613ec27e84ff25be0a2413980b90b3605b4134888b1062025c56782b501ad05b6297809309fa14a427d828904e6166c004800f09fe02e496f816d027a07343f387db22e2349c56782bd09163592134c52f012613f429484fb051209cc2cd8009001e13fc05c92df027a07341628d111a2a101c914857f04d2221a162c09309f60a241398009001e13fc05c813d039a2b1215ac009001e024c27d84ff051209cc05c813d039a122c1624289812613f4279813d0a6614bc0e68631056a0bf41a0828909ae342c549886c8513004c04984f319c614bc00792df05110d06009809309e60ad467185330a5e13f4318816d027a0734696829f1ad90bf6009809309e60ad4671800f09fe06540b6813d039a31e414f8c8684e714bc007809325be13fc27e84fb09e605b4299801300120e6419a82fd0af609cc3088629010e02cc1b1831902c6063c1a08db3081a1fa43fa87e707c2142c195875a881b0d0404984fd09f605b4194819f0d9a1b3c3a287a50e46222c44983e1088610321a0c09309fe13f4279816d11521fc41959184856b14bc007809325be13fc27e84f3027a14cc00981cd032a18c41a0886d093e342c1888c76812704f42998013001214a4007852f039a024c28084f70a0a0e9c1fd8473056a12dc44b84a1104e0d0c27186450c26093a271c013001e073427144a1812614040e6813d0a5200241d380130a0a14cc27b8473056a12dc43f87eb001e08bc04b80b905890ad62998013012613dc239852f001e14041fd852900120e9c282813d039a1904250864f0c260bf4127819519021fc4442882b10da025c15a86051ebe389a162cad302da04f40e6829f158d0a260b6813d039a348c14f8d52812714cc04985290bba05b409e81cd225e342a0b6c13d01260024294800f0a5e0734144816d0a0613e427f883f074e0fec68684031a2105b628382890126214409e85330a5207340b685dd1086346431a847d0b02347468990811a1905b6283809309e605b416245818a0e04f404985330a52073423b84830bba3462283c13d012614cc00980090a52003c29781cd0a0213dc27e8505074e0fec4258473108612dc320864f09c7320417e8194896f491c69984831ab9127e0e68d2d1526322a0b6c09309fe1f7427d84f310a214a4297849f0af605b42cd449f812613fc3ee84fb107e04f4004800f039a0e6441080b90b02025c56743998012003c0e6824f066a18521a0c5330026003c29781cd032a18c4640413d827a141c24f857b01260024294800f0a5e073428084f709fa184c41f83fb074e093c4108239056904f61cc850709c6127c2bd80930a66004c0048529039a21441a0883f09ea45dc28184fb058a17744218307096e1704261884f083e3db42b3824f102a20841048239027912de70d847b052237dc37c841f0dba242457b43418126141c428849f0af614cc0048529039a15f42c0884d10420a0c1268341066a0b142798f6f0bba210c30b847b071a20f42b0884f0b8212dc70d46179bee18d426184df1bf5141e14d84e3801e14bc27185070cae140430b45078cc2138c007852f0a0e185e27b83fb1bbd141e049883f093e15ec29980090a520734428857d0b0221344108283049a0d0419a850709e63dbc2ee88431bb6120c6f344e3893e15ec04984e30cc220fc30b840710422ba42c0861310a119860498533002614a48bb850109f637842ee884308fa379a30bc1cd0af6093c0498533001214a441f8613080621442be884d050609341a083350a0e13cc7b785dd108638fc23e86351c72137c721450790761f7442885330026003c297884b032a18c40b78617198d138e24f84e30a0e2ba42bd8239080e48a2283c4e3093e15ec04985070c27002400781cd0a0a02e405983430c25138e04985330a52140427d85dd09c5195e15180930a6614a4007852f1bce29ec6ef46158166184e140824c8bdf360c2e8c54f1c79143e2a78de4893f0a2414d849f09fa0a2404985078546379c1cc8553011e37a224fc289093e128414d84e38546379a250c0930a6614a48aa449f8536378a144c0930942210c2998013001214a4144849f0bba192c32085010c9e3acc1d38e1708f637ca144c0930942210c2998013001214a4144847305c2137c27082b11076120c266cddb1bf60c4465242898126128442184c3051211f470b44c3890611f46f844a181260024294800f0a5e13ec27e84ff09e620fc3ee82c502da20842cd80b90f810b1642587dd10a214cc009800f0a5e20ec31882c4893f14cc0098e23093e386c8bb84b708e613fc25044b79bce024c26f84e1056238c465883111075128604987dd002614a4007852f09fa13cc2cd884b02da20ec0ca85d0893f388c04985330a52003c297849f25be13ec27e84ff09e638442cd87dd109613440b686311c61127e049884305120d3623d8df6865f0a6c72c416d8a6614bc19a82fd0c520d8c0b6431585362c22186c29b278505b618c816302d90bf6009800f19d90b56341819e85130024294841d074d) (ReplayFast.packedGroup 6 0x2772143c00705ae0e92116c6070a4649742b78287045905ce2d9857302e5201624485ec8fff0dfc307852305fa0a1c2b747f981024b023a9c47d05461d4a3fac4031e160fa23f9c06f1ec51f9e23e8f488fc30c4403b84d702530fac39f87430d821bfc09445eb8bd603122c0c58112151f7e29d901e8fbb0f541ec8a3a8d5f12c41e046ab9a8626b40af89b30ce216e43f046718212437a1cec0e10ae10b162a284890b6a0e7c1ce8f6c819f350c4d6815f1366129c4ca84a51376123c0e481c5019e260c357867102661aac35082c502161f9c6b442c580d6350c4d6815f1366129c4cd806f00e601dc4c3898b135e10648ed8437264e0b12357cd43135a26e40af89b3094e265401a87dc8ce3350c4d6815f1366129c3ef8994819f350c4d6815f1366129c4ca848f005219c46a189ad02be26cc2538995005200ec24781c9038e072c0e281330d5e1aac7a18687009a012c1e282030fe61fd4067898b086e26bc0388077130e266c08584e10346056c82680d91165033e0e581c5019e09540fe89b504ae267a3facd43077e26b23f9cd431f5a26b23f3c06b02be26cc1c4899300362674900829b134d1f7e247867183920714338473d9da201320afc15f1a951a2e2948189002d0e960a491830bf1057e3ef89a907aa1f9c4ca81c9039607143f9898300520e941e083bf091e109c09986af0d563d0c343804b040607fc0fe815f04aa198406788b501c2262a1d2c99f0fce26543f9898300521f7c4d481c90396071439e83a5133a0824025868b0d62409a39ec7f313061f9c4ca90a708ee00a40e481c50e791fce3ef877b13511cf639e8132828305041e047e78fbe26a43f390228fe310dc31747eb8cf632723f4c72f12dd1f9e25587e19376152c4da47df8fc226b43ef86a90d2d1f863f0847b0fbe1a9439590ee8fc3123c23d90ab0fbd19c63388f6502651f7e23d89808fbb24944cf47db839a43623eccf6526ed1f567398eb707011f4e1ae836703191f362a68a448f8f0e1c7c747c180f6065a3dfc5511c39028e11180a28f7301d48d343f980da009c07683f90ce10e8600283a107de0efa22ac3bb08aa0faa3dbc0070f4d189e29585fd06c6189a3d4c5b90f4f129495747a58536398c23d8e3e8d9301f463140c586660312226c44d0d911e46334844322751e262d7856a8ef714ec3aed03109f624f22f4c479108e0a741ca93e30e561c0c3b4828f0bd2171a3adc6070a7216c480083bd28111c8e29e81cd150a14d2379cee11c491b462a48a0082071b44711847702061bcc70b92ed1af200fc6f980070256345439184590e961a8436e82a32266514c10180a314851c8e247849920463802379c6d11c46040c23b84611bc60a7c13f8e010de635e415f8139257e290a379c27f1c021b447118de308c20f041e2829f000e0f540958df31a2a4c2c8ce46d18da2121c70b46d1807e37cc13f915b1c0109fe2a68e20820711dc61481091c2e3b7c13f8e0d09a6116c3a78725020638048a6842d1c4109fe61481091c2e378c76f800d0de6040c700801504fe16cc2bb915c84ff30a40848e17007e37cc0818e010312378c76f8007001a11dc71391e3252a0c4426a874f052a0a6c35f8d151e623e7c57984fd082a2f5c3c8852b0ace175a081cc290212385c01f8df31bc63b7c00384770da2388439185450eb6389c8f19295062213543a7829505361afc3ca8d151e6218847cf81e915e6195413f84ff082a3ee4712893d0f0e040a3adc0130e8b15dc3c947238da230a40848e171bc63b7c00686f39c462fcc713857725bd1b4661481091c2e00fc6f98de31dbe383426986d11c460a7c6658a5915e51b4661481091c2e00fc2458df282730a3c9df9452814707f41c183db003a3e7409c80651326034c051852e8d9f101481a46cd88423e72363c03d07611a0e281818e8cdf102c8d8466181b6426a32bc4051f01193e0ae80668c9315dc2d9913c8c8b475c168836b028918f62058239254d070e0c781c3032911c623884c91f5d185e1be837f0555185620582391f0d184e3098c61094e3a9a309c4a50952314a302d2df08e5170629292ae8b2f13a4239458186de06fa198c331033d15fe1ba837d04c914ce7b8827706ea0992297c27b020114b61ea848b08220e7a285c43100ea4992283c5450b6a41ba1a1c485069e0d0c1de850b074e41bc002852b0a0d14862c992370b2d143616090028a1712141a1834f077a148c2928473001a141e1fd8438869f0e841cf8007068b1494239434388da11bc292906686730fd41fb8523000a0e9a190c53b1e4e406c906416f866218f204ac1c70ef61c8a02dc343067e0d3c4aa850706860cfc02d8945068a244419c894306420df428084fd09ee251c4a5894f097e025207ac53b073d025622581c702de18643ae850d0a16252429080bd0da21a1407a819f123e025406c88be8a0f0cfc1a1866712aa0d3e1ba86490cc503d61a781b080b70d141a1833f12220ce44a1837b0642140427e84f7128e253c0b7852d0d9a1a042838161220200ec02d893f117e0254226827101e914b60cf80950a0e22fc02d81608a17112c38e8f41033e021c04a8101117d141e28388dd0222252a283c113021e237a271c5231f41070e1b081c289433dec7c840f388a203ca24fcd0f1c0208e4576440d86660d7c1c043e18046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a41ba81c0819f141c0e388c9038a233c27c810106f207040c080ce8203072c45c85070202071c46481cb1172071446787c30f8a02941b08181002d033e479818511d2141c0e288cf0d56057c067927b20ca23e430c89bc86c3141c0e288cf0d5606f20c2c507038e23240e288cf030a0d840e04507839622e40e288cf01b2352c06783c284ef09dc13d9322898b097441e87d4895b0b5c0a6449d8c0e14e41ee856e893700743274273821209ca226ccc9008909ae014826a8893042c40e444580e21b3a221c107215110d629c940886ab11f41aa442b80ee49ba214c53b0a59108629e86ea839b0e1c0e643e58a4e1a2a1e5c4890a0d0eee29c8fdc87470074368436f8b76165a1acc1071a510d5e00a915c86a700845eb43498036280219fc53d0e250ca629c93d0864f042484a43258b721eda18fc10921c5057e0af89b2862b14f46c342ff8c0e16c429c85d5067e4f42176c2a70c9a023a138c421048e09c202ec05d0e6d09c683e80231e6e442427e85650b3109ae0a8873c84971a6c1c3801700c601f488541b1800e1f7a0cfc54d1be9031e1618d9e817f1534657404f895e17f2025c02d0e9a12647b2804b03560544099404b809e031c025874d0932067c1e280be833f00b412540bf8312001c7b6847702a21d2c35094530e9a3d940168499026a1d5433d8133056615340168689201a003407580bf01ca20245d080f185362d92025c0c7009e00b43aa867b0e9a1ccc24c874b0dba1a847b2868903120ea4003842707760f142a68f6d08ee054408b8135056607fc101804b011203c45eb843881e309ac9398b06818f013c24c803f0a9a1d34016874b0dba3d940038151026a0acc0ff8203025634dc9398e3c809f013c01f9370809f00b43aa867b0e9a1ccc24c874b0d421a240c48007009e0eec1e2854d0aaa3db41d1847707fe031c0a8811728a603c40038db517ae2b82078c2950112012c1018bc31a060a6c6c640c78eaa19ec3a7872500e201dc03a83e509961d2c350874d1eca054408b9453026a04cc1948353036247d40cf404f805a1d5433d84990e9a3d943448189018e01c403b8075085210ac0a8813502660d4c0d886d50dae3d0434082ed078a013c026827101e10bb60a8874b0d42001c7b68477022e514c194819e818f153401687550cf61264229811d0e9a3d94344802d02a204d40998519018e0bb421a83cb08920132176c3530e921a149c481b084d72024568424b82a21a247b2804f201e04d2109c239206507b69c78568836708e45c6417385461e920b6c2391c41059e2aa8ddc82af11f42418e388277044472682a31a4104b6419831505462b1a093c16d024e36b424c8dc2824f126c24e8da4823f1c3c38b411185360c7a062c0751bbd030e14d90028183283c37b409586da0d7c31540458c7e14fc2d985d5008a201c09d833b05fe210a022c807027616cc31f853f0baa0bfc91c880702760cec2d9853f0c7e175417f812d05060e041a485610ac61644536801102e60e2400a83850ae615ec2df861103a21adc0d480c10c56422428b8815095a434c074814d105249e40618127008a1f24439886510be1f8c43184c50cd2110c04a4045808a1eec3d881110f6501160228669113a1fdc08887d6808b072c062879f0c6e21f441c87f7111a1f5c25c826b064a011422640c5823e0314193887c824f0d5c28a880a823f031440c82130f9503160e584b906b1030e40688831146225444887bd10f221ac3f781c50a32059c25f8790818304ec096863f02e6201c19d85b30a7e17542b186b703520bfc14183810ac229b42bd85bf0c220d8c1b080c506be0e2400a8385070e0bfc21c84ad088a0534414927903da18dc3ce87a30da61aec060880d106e215c3de88a50fa2146c08f81b28183030443b87e502221f2a060c4b9024e2ce406180c100920bb40ab41ed90fa22c441c881f10ba228c3eb87fb03d904b631f85730a7e04b42c94173900e04ec19d85b30a7e18fc2ea82ff0ae614442c9817306de092c5368664902b0db4867436f802a00448f0850306c60dbc0c6424b802a00441bc836306de092c057818c82e713d40b945118ae618fc2d982831ff64fa2222c01101d2039413d840c827704ec2b9863f025b16cc53684f51ded03266498551193d030e06188bb116a032445b4127888a04b409388d511a6231c28888d8888b232c42585150242205447d88fd1202199c2228094909724c449789330a23144422286690129210e88982a88b0729b42c1925c8f570a7411c87358f563c5a22ac67b0e6a1d0c22a92b0907f134c916483d85a60b341c0483b80320ec2419c29f0629188e31286229063001c80f482f8e5a3cac4b7482d8b7211d23a9c4d51ec2478a2f3c7530bce0d568b68f74839b01f400f81cd06aa005a415cc11104f153460c41cf839e0e140468016904b0b741c088238506496a410c22907b642d240ec4eb010624d42958473103713fc0e147df87aa1f7a073c0e5264a039a40bc54522892056481812d11b5204e4098c4f08f6319a409c47d090631221adcc05053e2fe21acc44f0e390d46487835106b60d6449047fb808e01243d847b585360a8c61f40c18ff61ed40608812902345840f1434d89860d3470d4315862a2b4a054c0510151203e2808a6c9013008c09548078b6614fc79943a58062) (ReplayFast.packedGroup 6 0x19ae2ba9063082613cc91e83f5000a0ef47a7427b9f2201fc78880e504f6447a2d5c7430b5511c6252847124c519a693d804e87fb020c27283fc8ccb00bc01489dc8cc3154c5da464f84722bc2326ce1f0c6a386a321c5531cc905a649c891902d225f231dcf5d194918e62a98e92858f0b1c4bc4565853e15920d9ca9703662d6231bc2a707010d0604083408b13100c2c44603a7664f02223c4470c71175e2d986430bad17266918c7f1a9a04945fe45c58b8a154c2a78b308b8b2b942a58ae08b8311e43d6452f8026149c00d899281a7001403080d30a5d1156018803915390dc6041810b25810cae009832a869713b4931432b894a1702174c5c706960ba438642eb88aa100438f871d1ed21e7c195860306e20bac31d85c88657171c2e2832b0c751156334866b0b890e3622a838d256118ae01483ff1e0205ec812822f071a066413580eb016d186600c87c68bdf11ec26991948bcb19cc33d87250b571cbc87245a984722bd22cbc35f0afe0c6202cc0590289105e16690e0850b0de414242b58026001c00684151e6a0ad47db893d086e3f2a15ac013239e0fc415a43fb882e0fea2c9c013001a3f322c1c48f2885004e29d80128ad30c040ac456580e6009c91f923280b7016c3284285850a51422b1cb4f00ee2dd22aec55d0ab700d42ad455d8aba2cdc01589d48abb00c4017855c8a37146c89943018602471a2afc4d309aa3972020c0270081157601389f28ab700bc01489da8ab30b0448a4481a8560c448b541c580ea06be013939c83230cd40c840c7805e4e72009c013018d0626247904a82cb0a6c78c92728087153c67d4013835e004a020c0030cee1b7497b401380860104009854f181d010e02180410212004c2a78d968087004c0e280410086153c29c8d9c80870a7c2408ffd0df21d942a787011e5606247e1848f0782114c2df848d0082010c29e85370ab2303c67d82af1b3205949e9448183120104159854f0a96367c0218c0f18da156c93641898082062400984808a5b14dc97345198a9e3a3a28ac54f1899141e7f08ab68977101c95e44a38a9e2dc2240c54f1b2511862a78d94838b01042f780138026031e0208df4802714e429b853d0082062400981c508c225cc547829b018e114c1579309091a1d543c18481020e265c4cc8c4b189e11f455b84590b8e142424784bb0a960f0425185590eae25c42d486f6890301040868c890a963342230c013038a010c29c85370a7a01040c48cb71c7e0abc71a810b0546055c974848d0b5629320e2c53d00821bc40218d1e8027004c0d781c502c6114c987804107a3152c6fc41c580824f2a009c1af00824f2c0d78525002a004c29181ff22fe07142ae82030a7201046fb804103121494899847d0dca3cac22c848f0a9617e41e08e7e838b14f402081891a5e2fec64481c48423152c5da41af8082010c6ed416588fa4b8437186ff0dca1a9c23e81359942046a063c041031237b2021c041031237b428381650a7201042928523002a004c063855b22fe0f641088043091e129409a90150df63d940d740438082141c0b280c707b2156c08e815b0a7a14e415783d10086298c74f8135053605442f288f480870f441e180410a0e059406383d90a4a156c00a80130a4645fc108811d02b614f429c82af02160a748a5846105be239c47888411186010c51d44618a4a010428380c70ab60054009852322fe08440b283d911ca08bc1e18537000e00340fe866126462bac02082391be50f46020850702ca031c1ec85250ab60054009852322fe084429c85f90bea0da433184df08da11dc6fb829d05c704e451d421185660afc16181ff1e76367a063c50700820f0425280c7058637e2063c50702ca010429c83c1091e12940638135202a1bec7b28041035f337c51d413594c63a7c014815105860a6c3bc40c78a0e0f0423084a502ca14f429c82af023a14dc02092e905be031c09a8518818f0afc0634135853a00ec1e0848f023a01040c49015122a3f7c4ae895b0df6080c13784811eca4bcc1e8814f02ba1ce409a82e30dde00d410841658a7a14e40858041031234bc69c8c7b053e145467d82bf1ffa1bec3808f6502ca0f0425285531a75059635383d9142e05440d781650229145602085390a7a34e414f810b18f6062469785370a4a148c00a801325d2285c014851507860f04213917f03fe07f4159825520061a6403b8b5d27fa34c228ac1510052123c2528d3b05861ddc7fe45078a7214f4020852d1a720a7c020852d0a7a141c15f8cfb031234bc29b853925d2285c28a8d3908fa14fe157848d0b5514b628a8507057e0acc29c80411bee01040c48ded008235c414e81ff0406157c1e0848f03ae146e3728f2b2095145602093ce8a0f01046f885070082062428a45198a7214dc02081891cfa4ba495f829b122a3674247828f040600d437d87d925e5145629c85151bee405438086a7053a11f4a298a3a8a2b14e414d8ded069a3c9495f45118a9e37d2283c5390a7a01042838a171a7212dc14f81388a0f010429c853d031234bc29b92e919f601041b0c54f1a6d071e1ff8edc838b152c69d41a9807e2fba0c2cadb1709060e2019097072611dc1e2858283030bb411382250701040633185b70cc9033e55a8ae906222bea04fc1c50396071c46788b91192141c0678183013e)) (q (ReplayFast.packedGroup 6 0x50fa417cdf9058e30823f4c54f17611d16947911d116e20bc3f485110e8a50fc1d28fed0a9e3cb414e8de48fd322c4947911d116e20bc1d286751e5219ec2bb83870fd21aaca1f482f91624a3c88e8577070e22ec01a803116721aac3bd83d924da2e445c28b93105e1c049658b829177447445b86751e5215dc1c386ab257e1dec247854f08b237d423c8e28874b00ac1d248b780de01cc54b48b5853a21e2459c5531d7d22c62a788b08d030dbc8d585bb09d215dc34048b19c3215dc27485bb10c2004c8d5836f1c061a0627e86310d0218a2457c0711e71047e191811e915b01ac33d48ab80e22ad2453c01d002d225603a804090b7004c96247078b6e2132263c5b10c0e1c1a0d4cca90352487c2638757196a216c38f83d500e2408455a485ba07a32aa263cc7710b6487c0d4887d19521d5c5f385b71032028c1ea87fb140e40846588029156a131c038938490b721f490f814b0ead125e24b8f7c8fff01c48d647ef854605ea3f2c02914fd18763ff8dba835306a465244e38b6e18743038539043e175c3f741a9817e06a465488a709c6336465484e310fa06a490f87e518ed147e23b82fe89c721f40d4921f114e31dc653889511560e1442d8c710c0e123c21e83bf0c960f1428f84e29157328c73983850cc6216c2d88c710c0e123c2fb82b30776192c14a912b09c522a63a185cc914f31dc0d4921f10fa32a44538ca70fcb19645f388950fca28cca118b508fcb39cc18e85390c0e1874101821f03da0e041e282ff08ee1f92453d21f194e22962db838510a5228e2db885291430974828489f804e01d453f489b853a010244bc22323524ba41ec8539213d22566518feb196106a665581a91949224695d9386835306a443e921f18ee02fc6518ca7094a0a6c1e09309078a1cbc441919d196106a690f8ca5112232a40d487568fb312a43ec41a9871216e442987a9094a21b40d492bf197e0a6c505870d2866224e23b817a91230e242dc8853190621b499a8c7c911f006400b488d8dca1c049e34137844604da445c027254522262da87b0910f0b0c0179002910b01d401385e491071294638487f806e3c0243ec6d9191905ae11c816a8e6740c43998f9c90f300ac796487780420ec2311c3db0c4521d63bd83d5045921c630385b110e11c762e5871d257d21ce10487e290e312ac800486d807a1ea236bc2bf12d9180e23c86028013002436b4469801211a2389c0090e250ad600482b484f7002413d474580121d123e3c0090f8d20ee004883a8d8f0024363486b80123be2250c0090941064e004819290d3002482c4867801236e2432c00921610ec600483b08d37002434d486380123d5a430c00913ad217e0048abe90bb0024907485b801244c242cc00922f921560048fd490a700247aa485180123e5a427c0091eed213600490168f4300243d040578012015a425c0091f211e4e00487928ee300243b8484380123ed2420c0091ea120e60048f1e802f002400b4535801214d241bcf0503e2400a40fc295011d1896004853907123d5c30385b7064e129499c85f90cba18945f582d8903b00143ef458b8012405c1ea853b0b1612141cf42c587aa14ec24482c509ea0e7a40cc0091e99205603a85e48db7129c36d480d8056417a405c0310161201e677854f193d200e23b80448ff7181c2d887f7063a087c3f7848b05fd08ee004823a8fef0f542a281fd241a4274245841d073d1fbe41e8381169a08023f2c5b10f62181c8ef8f99091e0a5440190008fc711e414e931d25d5188e00e901e845b00241c185b10c0e3ed41168ebb06ee0bd417d85f7011e188c331459d803608a42e5859d215a44dc06a882885db11ec7d2418185da06041c085ad24b517061e485c08f6300243d847b78c0e1edc99c47d98212462c279882c8faf1bdc27a89c48fab0f241ca47d187ba466a3e5c2ff05520ca236dc5b5021242ec36d47c980461f7a3e1c29f0f751ef610482bf22951eee24181388f6f17e41b490b705b11ece23b93ac8f6314e477c461980120e1c97e447180121862237c40308e1018e93b80628663129c084846e82df0cc449d816e8f5b467c3d2d27b0be91e8e33185f68f3f0a6c942479d9f1a065a3c8d1e5032d1de62aa813a8eef15345184757995e1534653474d8aaa329a3a4d2210ce91cf62aa86f8801f003c0a346058b721812238c5b908e11ce66f18cf319591cde01f803d011a397a399c3ff08ee0fa47a38f728e3f408c317871d891e109c8d64529894e0424849424b803a24f41eb90830a52004c7e0824a829b12ac0a6471786220a42389c3691b6e198a12bcb8904ae35d2224c08309d624d41fb8efb08910fd6010807d07310ce626e834306710d3e1a783f509ba0d0a1a7c34f0a4614ac24290688e1f054453b470d89be411a37dc4f509f611ba37ccddd2652329a128d1610676094237bc4890b6a11b2378c01d13251bbe15f81388dd70abc1a3434f8dd610441de848509ba0d3a375c411090a137419c43f589ba0fd215ac2b500421f1a35dc08109ba0fdc20c917702161aea36bc01f0f8d112621b844888d3004c23446d58a06070a369c53b0da10d1624283450da312147fa46cf87aa14ec0f642c587aa0b12356ccdf05361ab235dc0e7020a43ec1bc90d08d5700247d9468b8aea13741fd468580124042340c4a51d59) (q (ReplayFast.packedGroup 6 0x27dc3388a4e8bd3154c73645899476179452142c78aaa0b1c04e86d90b124a3c2f48661890a42322f4c09d0aa6144403980310b76179434287a91dd516263fe85bb00e600c42a98589035a19d435892af091e129438781328b1316ec33881eb18c227f431288790546317a163c2c7013a15542c485850e9a153c24792bf1c0516262dd8671251d0b1e2aa86d9058e3e741ff877b00e600c43fe867b0e8640ec70142c7813a1b6401880730cf616242dd928f0ce21a1495f848f094a0b1c2d5882e858f38941638c288b131ff42dd8671257e123c2528c37058e396a0e3cf9d038e40c22c3c7dd1fcd11fe2a78e8485830ffc81f416b9c0637d43bd8a44813b1554a23816b013a1b645c48b870bbe0b021e9d3db13c10b063f482c100563f9c2a783d913d50b0695e854f08062f520b5c6d9013a14dc2b9816b25c60e1435588630bbe0b040158fe7078a0f644f089df13de17a44f642c18a6e15cc4318163146619dc38088c682d714dc2b98bb9070a1aac4318b9b0b122f2c5e68bab08f23b3c965409d813a05ac36c82c107a6296436c847e897f0e14447447f80e600c433a8f2900063c246f7847f12de384223fc3850d5611562a78a68858300c416080210a7637f4227d33d08ee0e9c1ff92bc858301cc018867b0e861ff47c28eb517fe39ea0b5c6d902d615cc29b838510c61aac16083d380e612fa160c073006219dc380844e82d701cc018867b0e861ff47c28e02813b1b6447e809d05820f4c22a8bbb179e05ac3bd89e682d705ac550445587a60b0404e86d911ee1dec67088f521ae101c4798a7c87a70b0404e86d907a6115436c877b07aa11fc0158fe713c911fe47e86751e5211fc2c38a9e88ff19d4794847f097617be2a78bc888ff161c5e3445597722a7423f8bbc87a70b0404e86d911fa0f4c01886751e5219dc372854f08aa161c59144558ef6161c766821314e90f4e16086d90062153c58f8ea309763ad2160c2c1013a133c93542c1813a1b6447e82c107a6133c46143d3806219d433d8f290e8611542c383d288ab2c6c7c28b1e8583027436c82c108aa16242efc3d51fcd162626782a088ab0b0404e85730e0e4b320e3c477038d0b0604e86d911fa00c433a8f29058211542c3d0290ec511566b0870108a9133e2db881888ab15042b983830d56218c227c54f1cae3b549658ed2858323f43fe80310cf61d0c7c28d610e0215042b9838310c64cf423b9031008a22cc72592cb053a21e4537409d8db223f404e82c1089e2c4c7408bad1d1a00c422a8002889f23f42278b11161e2a6c25fc03119cd113e2278bab175e11fe20384250e7611563478efe889f00c433d87431bde3e146fa42c1813a1b6447e8573089e39e45d683850062200c7488e39053a400c16088d91d25113e04e86d911fa113c5888a9b006219ec3a18f851629113e04e844f17520e142b9853710c61982227c09d0db223f4018844f19ce358438080311c6e000c350819b053604545e89003218e053c62382b323663a22227c0310cf61d0c73b84479f0a39ea1e9c54f16450a862a98bcc826b0e14355409d88aa0e1436c813500620f4c5508bc508762f4c150809d04762f3a150c43b17a611dc1508045179e3bfc34a85cc8543133c21d8bd3080a26344c7861108ee11fc0228bcf1dfe08e434886930d1e1b843b9873b03b2161c2c4876f0542111a1e9c0310db2113c54c8a9f0536134c90a874b0eaa1b7438183d2889f17bc0188b9b053611ec78e86a50d4e1b8c38083d383ae05ce0f7828e826b115436c88fd026a05cc581829b1e5a27340e5c43d0b9505ce36c88fd00061a3c7058eff0db2382c33d87430b9a1b64705840520ee11dc82f80030d1e133c0cd843b0132072c2278173008a385a0b9c4bf138e05cc3b085df07a51d2633d88a8826b1b6447e84550e921b6447e86751e52000c35086770e02134c47d8b0108f60a6c09a48fb89a6000c78486a108f60e5c4e788fb24d2200c480c32f1e3923ee7ad837290070e1411d43d39e5a0f4a22ac6d9100600c422a8bb9177617be20285ee90071b6447e80030d1e1a8447d8901163a3a8477f843b080a3aac757880320ed2406269847b16363c7414d8e4491f723f447d8837853620da47ec07700e6506247dc8fb006211545dc8bbb080a481247dce4515fe391c202847b221d1d3615f89788db315543a688f90db24f6247cc5bb0aee21ac340c0130d011d363a686d9251923d62a78b2891b738642a68dfe8ff3236c3fc47458aaa37fa36cc74d0e8a1b62479c239124e084a3a2c495288e042c90b46d98e8a1b6246dc01310c122c63068bf68e9b1b249a9874d116244742bb870714e11d362aa88b10e9a05d421b8ded0e9a12544588175086e13bc040803f0d0606d4611860d1bb91d3646d88b10aee196c3a648b18aaa22c2474c53b10c522c645888db0db2237e20884949063004c41848b18a22236c45880830db122c628788df092a0ffc474928f119e22c44ee82090aee0e1c35587e3172122c62bb838700da1aac45848e991d223c69898f3c91d32e1c576803111cf01b47b548df8db2236e3a2935291b314dc43148d585361432469cde31e1a28e2467c54f15e9232e1098e208e8b15543a248c99542102c5e748c797262e0c9658b909187154c55248bb8aa637e23a2c6c90e8922c61d2867b0dea) (ReplayFast.packedGroup 6 0x55e0ab847b1cc5047e2aa811e817701c425f4091857e0a6c5e88fdf051e024405d416b89fe128208fc11f0cc20bf404e81ef023e05ac0f890ff08ee13b422b863906960c9c427829b004a41340d58553185e0afc3514639841237b414d8f9b08061a147004457947a0d2c2a98a4885fb07bc08f90d5251e09ee1ec82fc83e3114c31c8ddc82d7047c22986d908ad047ea238555023e07c404e81ef00fe111c1c586d904f64a3c3d0816b0056156414d87bd1e5a1c1e0388aa68c870f5411684b08ab30f541c1807f036a139c178c683094213fc07a427b947e37f41049023091e0bc4109c51b1c2107c608f855503de027403f844703e2084c01083b1251d084e13d88cf00e2084a13dc02b1471084e33b86e5070628e410986431bc505ce2aa928e829b06d413d411fa88e05cc08f87070aaa07bc04e8a3b1bda0a6c1048559122a1ef46fc82b3184206d40a647078ba2047e08f81f50a1d190e2b9853710c6480a0b9c555288e047c04e81730c851aae5878aab04b22c5a321c64303ea37b441d8aea8c87377441d8ae88c3b152c720417380e205cc6ed8ded05360f645e88c2124da22ea0b9c071080a11ec83b83970e521cbc39287030c3a0a6c0b993608c3b37743c285ca823f07bc36c811e8bcf458c4d2814f0406046490881d6823f18440b1815f1bde377c70589b1023d07be0f786610bcd05ae2a7816a892f01bc57741ef8aaa4a3c0f7907f0b764abc2528685064e190c36c81a9092e22ec30e802b00ee21e42f2830c8c3b27d401a80770b1107be9478643092e07bc6f881ef0db206a41c28a41005618742b9853710c649aa30ec0770cf641c470b42fd8b76129484684df19c613f4314861d05f918a63148ead0c61190e0f7928f257e511c25289068bcf07bca2344bf8cf61d0c20290790b99125e36c81ef08af1ff40f5854f1d8a16ec3d3913e83df15540f786d90352115c24b84bb8056071c2ef8a3c892f4b5c2479023251d115e0f781f18db207ac2a7913f14d21c1a0f7c55503de07c436c81a9013a1154288807708ae153c52288b51c51115e269854f1c0638a441d91c1080a2bd222ac4d300ee4a3c1c293db04763f9ca1583c50cf600ac51d87f5148507be2aa81ee87570a7439a41ef83e21b640f7847f05e21ff47088873147d07be36c8def013a1b640d483ab15de01bc0f886d9035207ac1788fe908f64c749f187010d5219ec48087e303de4052178c54f05e10eae41d8dfc85e316cc53487b11d450a865278a55114a296a115c22b1045081e55b8df683e3027436c81a9054207c426980771bb620e457482071bba00e424b84bb0c8615cc6f142078ef618bc51c8427040d07c6269807708f60bc48ca81f107fe378c6ee85730a6e0e1435585e71bcd081e0158f3883e300e491d8f390eaa1cbc22b83ab072902760f886d9013a06a410281070216081c5ce8bc516860a6c6728bd0840f081401f81f1000e2e143ef92e483e31b6404e81a9040a07c4085944683e31b641028007007e07c403a8def0fbe0ae20f8c6d9013a06a41028207007e041c0f886b31841081e01f81670362376a0f8c6d9013a15540f8820686271554925420591ae155410283130a1e07c603a880b0aa64a3c380803103d650bc43a943f053a40540f88f0486271b6404e81a90a1e0814103806d0a760e0c36c855306261e84593431388aa218a103c0310a760e0c189829d0aa6153c53488630f263b620fac74d03e707d40f98914840b081c1028b850db202740d484bf0aaa2e1c5c5834b26211d465c38b8b064e2ce2388c071224d12fe28786d9013a06a42aa871100f62e1c25f83a50e9b11ec14d883724321b9438091188e232e1c14d8711106e507c82a867d03de075a388c071152d081e10286d917110816288850f040a01d40188836840b1b6404e81a90a1e18444d789b1023e382c2aa85531bfa0d2c709411f853611ec26d86e50e0249cc0ec8207040a047a26dc72d1e56136a15cc5551bf9047e14782910572047a189c6770e0218447808f05051e0a44103820505720c8c18989af13621c4239dc1ab0ea1136e90a8459072e0e5428484b90896136a387ce05008a3802370c9d10ef62c7a358c54f0aaa39ea321cde90e0e376a31ccde121aa129490143d387a6190a223c383114d0f4e29b85730b6e21ac3428e4685431b649f8409d8aaa111c04e83d300ee07ac31c86b10dc200d433b8701256e153c5df82a10c4a2f72370c10916711ac60848b99167606c4342803525a62e5c8388b9e8c7301dc08486390a9e1acc615463980ee00c433d854f1c9606c43428e3d20e239a2223c6d90d190f4e2aa809d0db21ac422386e100ee0f4c015867b0c7206c4a158bac8c73004c0038bbb089e2ea21e9c6e10c7206c41e98bac8c732eec4f181c71751111e04e86d90d621b842a78447036238f431c83c3084e3a3c018922a888f00c43708013000e111c2278dfe8c7300c4247874d25ae31242558638888f01dc33d8743088e39e2370c03f002637fc04687371ea6190a358c2c7000e153c23f87df1d450b1e01f8ea1011a394a04ec55501390a865ef88d51741027604e8661054201dc163809d0b761ac45d48b9705362f443388b3c8d630a84163809d0b762e1c3428671171a41c488b8b3885430b1c04e85bb0db22ee43d382a08d2b3a8c3388c5c8d1f)))) (q (q (ReplayFast.packedGroup 6 0x26648380988c3b0f7c3b9446f807a11ba2d5c07100ea2a5a2cec4d71f9e0c4439f86ff0f2e4a6a2b1c1d126422be414a801f052221441888cb287a70bec8f582ac839316ec3ee8d8b03921ea204cc3df07a6156c6b783d307be02642adc12b064a17a4223d0e1043607f41b28fff04c902663d883d30132111c1ef85e90f92303a223c3d3067e02642b1855b088e15722b1c3df00e201d454a8b370ed6158a2adc67b0e8602641e9855b1b02302c6468f79084e3f3a2adc3df0ab617a459b455b98163de43b584270cae2b5a21dc7c91ae1026604c83d3067e156c861843b207a35c221dcd711afe3c0c161848920060a7c6be409987a60cfc2ad83df013210ec98280750ac510ee1e9843b00e201d454a8587803e214221dc09908060f4c19f855b1f790cfe19f8586813310ec86180991b022db43c28c8c8b131014215409987a6042c2c386390131161e1c2801b0b3a005a04cc10b023a14f42ae867b0cea19cc3a186ff0d222db45138d7f058642148018307052a479c56b80ed080a173448d8099099208bc0cc81e9000a065221dcdcd16f210ec3c28c98887718e430e43d387a61ff42c386610b1216ac6ed85bb007a10ec2f245ab80ea2e0a21dc685112e0c9c21d45898b0e1a146f145878b121a1444b83df0cc20c9c1d48c290b5606a46108077064e1a1444b8c290b7621b401e85e50b0e152c1938c2a8b5716ec229810b0ea2308444289f48b131a1444b83df0cc216ec2c48665035234546868077080600f42d58fbd27022762332c5bb021634543328b59102a34322c4c3df0ee61bcc1ef86610d0a225c2c481a90d3e01dc3428897080619947de4589a1fe41ac23b858900ea428c5c245898cca4354247810b0b7617942c490a11bf11bce34286f3100712943d481030e191ff61e987b18cc20c9c34287fd10fa302c34286610b7601dc6bc8d710f622db23fed0ff08ee35e46b88c0b16da100c017807520ed138e0ce84e28fa347343e846a38b621a8a3fac07119751fa60148fba82af0e2c0ab428584f20a12330c1b10cc10d062a083408f4f1fec43a43fb8aea0fea3a6c077115511a61c484688673104419c44638026118a37ec53d241507260098f52813f072404f409d83a20272351c53d24ad11fe6c083d307be1d340d484d7062211fc9098427229a04a439f904917e911fe351847f0b6a14e418884d700ee04a421385cb090e258433a80290f4d1a8e683831109ae1a8c78b87010dfa3c3c3ca86210fd23f3c2d18c188fd301dc09484270b963f8c3d3ca310a9628d2094c07702511d3642783251ecd0c8619086cf0b5e0dfc30743d387be17a41e946398b72042c3d343d387a60f7c3f481a900ee18e45b78b8116ae2dec188854b16fe129444192bf16fa157495146398e9a129495f855d1b0201dc26b87f506223f5c31c8f388feb30342858d8c8e9b1d344ba83111fae11fa3f4c10b0fc71ea47b346a39b9e3752061c2c3005e030a1e9c3df076e0f7c1e986a303511f7601e85e48f8302c49c347b1a70200f42d546a3888e0f7c3518773887a484a351c7730d451e4e44d8e308ee71d8426b87731bca30ac3c2c3111fad1dce28585568ec7042c3d485250b6a138409b83890216005c1b9802487a7042c3d4872702161ea435183df0bd20f4a25fc43d07850f4e03a810b0f520f4c25f85b50ec6152c6f48a49113638ba3b1cde5148a226c71447619c5a15c62a58e32897f042c957848f00ea1ea434f87610aae00bc3b182010ae244142a58913149248b425f84c90f822be23b1c48f0566152c8038a488ec301d46f28a4518564284715474da0e6376239ac21117611a8e8948b928d3f0f446fa4639886230622c5c2c5109a0c842c5857888ff11fc60c46259b3e152c6cd461d9b96152c6e345e9887a3de22f3c02f13b1161e5028027169513863079087220d12ee82789f888ab042c22a447f8a96306a22ac4e119c5111e7bc83df087910ee21d89df005e27da21dc02700522cea1e9cfff124a422c8d443b7887a18ba1b9c07b0216068c27081c2826306ac09842c788ee4dd20f8c29d1c0905360a684b0823f01fc223409d8aaa047c04e81b1251d027608f86d903e206a4085809d05fa047c01f851083e302740f8811f058e04241b981b100ee1acc6114373a51e0dcc01e851086e71a1497642c7823e07c404e82c706e606c447b4373858e0bf66ff808d1be10b1e1638013000e12ec22742c7807e0b1c01585871bd90b1e03b867b0eaa134c01f8455040d02762aa811f013a06c46ee409d8db2047c17e809d0352042c1e98e38813b376c08f82fd0db202740f882c7006a01dc00186dd0d420edc1e993ef007a1a147de83731cd60ffc5828483250d0f4e72383d30e6d0ede08f847f1bb60bf436c809d023e07c41638015076e06a40858e4704761cda1dbc03525a607ac6f08ddd20e21a1431285e8858f0b1c31c855517d218740d88cc3007a1a7c1db82a30876120c34288792762294c1ec85e68c73155431c8cc30362187231cc0150c3a00f411d83b68c3b391c0848c348ba3187471e42fd8aaa047c17e847f83624fba17ec03f0ba10b1e03b8e9a83e3047c36c82fd0aaa1b640f8811f058e37f422bc685069737bc01e8e0c85fb06c415c42c7858e3a020f8c555023e1b640f881b10ff907c636c811f007e11fa0f7d0c524b5) (ReplayFast.packedGroup 6 0x1721e9c06d15690d3e0fb834f10c10eae0368ad6869f1a040fb430b853e3842173c1e7236a182c15641f783ee026434641f780ba156c04c8d7483a7479c1e986b680bb01740bf83b700b905fe208834e81e301b444d40ad8aea14dc43540ab8a9e38b202ec0ab1bca01740558325019502ae0558b8f0156345c02e80ab015a03c40818c2a81e302642f48c5c815b02ac02e8325279a02ac078805d02fe001c00292c1005e04741928ef51ba2074c67784eb089205e42da8ef12756070c33b80ad00da2cc20bfc05d015603c408e81f7206e35ec003800502fe32ba0fbc05d000e001407892c1023a02ac6e981f702fe33c20fbc2c300e625e4443848f053a4abc2da8ef281e302ac04c8e0e815702ac02e854b01e1075614e86350c7903c61928b92815701740558325217902ae2a7805d01e202ac192855702070014338852b09ba09ca078c0ab00ba0c9404c854b0bd23182055c05d064a234402e80ab01e2040c2a5811d064a001c00281d3196605fe3b18179889213ac8ba4103864a15c2078c05d064a02640ea40ab864a001c00280992582075202ec05d1bca017408180aa810b1374931405d8206017404280f11a2e3c84621854f00860e140bf80130216042401e8c7517ea34041d5817882ff1ea460340f18206017404281f707e604240bf8b7b176203c45a3803d0f7a2f544f5857508d24afa0bfc1090216114c18583fb007a0b9c018846b02fe2fc2235c10b212233ac14d85750f7a11a495f8a0c85cf326c1738c1887f7366c666909118990c2e6e98cf1061631ca1f9c3f316f61ea498843f39c5a35ec43383f307f61ea42a98cee87f700c403983110cea1bfc78b8c2b0db638a21f9d091195d0c2e01880730cea1bfc95b8ef31106241a0fbc10300ba07dc009830b094600f42a7838516f215d42a5833116fd0c2e0fb81090216040c02e8085120a0c2c2a7803d00260e146bc8f67075715d4198c5b90a690c2e2a78c91181e0b9e0398311005e1e7a0fbc7e30207017408181f71bc90846307856a83ef07dc6ed803d0026102489e85b9019507de3d480ca820707dc68b81f7020601742298211001a3e2401e868b272508460fb87a9217907de081805d010a08440fb800d00260424626803d061631aa0fbc38510ce1f1c00b8e2d195e0c446158af5063e19c47bc86db0a560fbc1f98e2906621eac1d584fd03ee3882108c10300ba0214108800d00260424173803d07f616e489e857518510fee2a5868b18dd0b9e0848c2084230e143d48867002e15c41e8854b19660c44617931b1ef21b6c1e283f31c5e0cc414e847722ae2232081c05d020608445b28b5d05ce004c01e8b630aea44f42dc876685cf1ea43b3421182062e3c081811d00ba02141738013021606f410884a50b72484c89e83f1056211b424384ff055e3fcc4858b508423017408182e700260034108803d0a962f64185c575227a11ac1fd421182060842173c7a90a962e4a081c05d010a026427481031a2e34342f78013007a0b9c2dc830b22790b9e01e810b27ae05e60178073035a0c449f582e702f213246b3819b24c22b522f7c3850f52005c0358b7306220b9c68d4103810a017427481030bde042c0e98cae82ff0a6c03983112509040e042805d09d205fc2f78013007a1b9c25285b9242644f41f88575020611b2373c10b03a61a662a58cb283a700bc03983110cee074a2f7c02f070a005c035939c82ff021402e811d0bde004c08581bd02fe12942dc9213227a0fc4158846d090e13fc65282af0536242a0bfc4cd1bf205fc65245ef870a1ea44338017099a01ac1738df889d313a468e810b002617bc74e8cf1007a01cc14d8eed110e15d477a85b9227917be0098dfb007a17bc2dc913d0aea389a2f7c10b0bde152c67a45ef805e01cc9ce44e98f521d8202ec08501320174274810b021206a49f986e70bde505401780730cea1bfc4918613862247e22f7c5ef16e913a604c805d0f5244fa230c4611d090b9e01782e683a70a6c446405d81323444309805d0ee6042404c8c2501321e14a14810b035223f427483c3084e00bc34c800304aa1b740e981fc8c2702642cbc7a908ad12fe76c854b1da5115e70781d58a96384a02ec4bf021202646128851097e06a404c84e907820f0c2138773001a34445c483c50b2e00bc22b86990cee450c12a86e507fe07f4101805d16be0752274c099091e1294274459780e62e2225fc851035202642cb84bf0752129c30945978f520264274848f097d13a63c289791bbe0b0c70944579d0a152c744408591f20212102c4e90aee16ec89e832b00261e5c1b7408588ae02643d48785070a005c2dd92af0f5216ec338820501320ea404285970c27184c2a58c5c8b2f43fc23b84ed040a16ec04c85970ae61e5e27e86288b2f00bc6f78aef28063832102d291040a115e04c8456840b1ea404c92910b2e08146aa855319fd08161028d748b2f4a4404c87a910a2165c3c2cbc90d2b152c5e64597835216ec957848f01320ea434a897905660804882859706da1e1234ac6130a961a523c2d08d09be13f4316430186020572379c6f314c91dae14f8d048ea3129c95f40a18692086488a885b03fe0d9416e900b06020282379c54b14c119962a58e9c8c3b0f1440640998c3a026232bcdf90fba389231cc5370a6911be619846f1875)) (q (ReplayFast.packedGroup 6 0x3082067c04d00ba02142529443064a213c0d48077257e40f490985b9007a220c0ad8427019e04b488b80350e8619dc7e7870101d60afc13940cf80ee0f041e28e73037e033c07584d701a63ce2075c1031c85033e15782b10b3a03ac49484cd088a033a075c29b1a39013602e8085094a510c192884f03524afc3d4903d0782484c2dc803d2002159c3058883070a0cac29a8579078a003421383a90846036c02680eb037630fc5fc8c330d1e120c3da92988377167461840eb983a1674606404d80ba02149098325109e1ea400684a50b7200f4800860b0782159ca218385065614d42bc842301b606a403b8883055e4afc15883c5084e04b401a8f3900061324343846d09fe02cc07580d912160134510412d80ba02142529443064a213c0d48077007a220c95f903d025a360c6c78cf902f228a2096c03d08fd036e739825d03fa0e0406d88c4807b0214252805d0f52003419583250b721a143868b3f09fe13ec01e8315025a079c0dd825103c906ee0f380b3017203e412193910f1104b61e09253044e159c16c865d0be900f604284a500ba1c3423b8685257e40f41e083c5064a213c9098427288606a403b803d013a09ac096867b222e06ea096c7430e5e0af41ca8ac8807b017404284a528860c9442781a900ee2cfc157903d0d0a1c3427e84ff08ee137c2dc8385065614d4135803d08de0d6c09687010392160431641c9860e4aac313412d8d4e1cb478e81f6807b09ac02e8085094a510c192884f035201dc95f803d063e01742529443064a213c0d48077257e40f459f8a2102d200a40e48d82807b1a14127805d010a1294a218325109e06a403b87a9167e0abc81e92bf0e1a13f427f84770b720e14195853507820f1400685e1075239cc12e831d07020d1c1838627056604b420e8029088e0a34526803d0541111e380872d072a28ea20ed213084e19ec33b87430e02200c1f3828d20c104b602e84a528860c9442781a900ee4afc59f86852426109c510812d005219ec3a1876f100509ae02e8085094a510c192884f035201dc3d48b3f055e1a1495f92130e1a13ec27f84df07820f1400680b3017203ac06c80f9049a0cd44858a2104d60d6a026c15100990d6e02e8085094a510c192884f035201dc81e8685167e0d6c14d846e87f72aa42ce8ab287e716e430484870c9611b42ee84f524720fca15ec76f057a0f9a1f9c5610b310f46709835180e22be21a7c07115ed0d0e0388ad6863f289c56b8c8d03364092180c07115d50a160d2819484bb097414281fc8133088c8d48fc101310b1611c8cf6858701c42e241f7955a2aac8578ab0837700ac4f8417f959201c469840a1858a02820b4c29b0ed502861ea8485037502167b3808502fe19840b44085810a37940428c2b014202140fb83011bea138409b8e0f1c5638a452282c300523d640388af50b0e345c14d87ba8603138409b80a11c1e32bc7158e29148a01dc16180291eb104de296813683ef02840428df51c5611547078caf00ee07dc7168311210a1c047878fe31f9e4b0c52241f7833a41fc01e8e20810b07dc042817f02d106ee07a841d0641032e29085010b2902162ab8085019505e624187ee810b02140bc81bb0a6e115427081370602161c87082b3063e152c7098a491c5e2be401487f4863f37bc6fb8a3b15d60a7c014807120050c061e8854b1a362924717829d27561a9ca2541bb810a05e40fb857911123ffc27081bb02f2152c6fc8d1b1c4a384c6748e2e84f7120c96442739c62405468e41798216017432d852b02f102160428698840b15d432d41f7810a08142dd805d0d0a3ffc0fb8273035107de342853d03ed09ce03f810b09da43fc83f84e109fe13f40ca86291ff6148c110878883ef086c210878920fe13820ddc53d04361e22042c0a1010a155a050c05d086e196c29585cb0d75021604280a102d30b14270853b07aa408c317858b03da119420e834281431984042c169010a01742a58e331bf2384c6f4831100ee135c0c58af9003e02843638a491b92158a0c5c5cd0e7e1d0c36086ff031505a6042854b1c66346c7098de90622135c14d87e12612168c3af410394ba2c340148eee8133036c0344085810a108402e8085070a21942dd830101321b142a58a491c2600a403b865681a700a451c40998036445410c80d3002d02162dd8085002644f42b9854b1bae37e2042c0850a96292468d8e131bd20a6c03b8fe325f102162dd827b255d017604281f701320c7c08484a700ba0cfc081931b001e490c88081e6810b02145c7808502d2153c5b6408583ee05fc042416980ba0fcc223409989d6020c77d8272810b026404281690b7219c42c28c0a82d302647b340ab8a2a303a04cc3f303ee01742238103025502160fb811d07f602ac04c8ca50b720e140428013007a14d42ba8cac813304741fd80ab094a16e40dd834f07e6098c0d684490f5204741fd84a50b7206ec2f082b103ee02642298385002600f480083c30a6a49e42ba83f10e7224dc236892d09fe13f4389890f06a213640b4444984c60ac40c284cd124106ee8b481bb06ce17f21f9c32502560172055c11d07f60fcc0558807069e0fcc05584491ab639c2224cd7f21220bba055c11d07e60fec1a791030156154c6b740aba06e02ac6c043fb83ee020c085844909d61b521f9c11d088e) (q (ReplayFast.packedGroup 6 0x5e20bec03d01d605e402e8d771a2629040be8b8b0376386414d93092592152c3978775069a060e0c18e1c837701fc01e8d13070a385c70c829b22a2152c70e8659211e39cc613866303260d3429f4193863a16c430383bb0bee0aa419e85eb05fe13cc0ca417d807a344c0e28a4082f303ac02e803d035201dc6bb8a4102f22bc4202803d1c323ef40148c270a96196470e4179807a344c03b838505364c243a190711c2e454470c854b1c3a052c8478c271c3e18ac21540eb82f2028407593f281431dec19f817d02f202840d48193020e06ec01f8d1f12e6027401a8e4309a200fc95f83d90b96123c2138f7d115e01d457e9337172d06ee0bc817d007a51020c9c17902fa02840d4817f032601c495f85cb091e109c8918d1f013a46b47214193870a064c574417f807a37820bec77b067e05f40bc817f007e03ac6c1417f870a02840d4819302fa05e40dd817f00e2017c56c417f870a064c02f817e837705e41c280a10352064c0dd807500e22a620ddc0a103520e140c9817d02f203ac0bfcd8301be2b620bec179007a03ac6c44179867e02463bd808502f24b6404280a1195205e40489139010a02846548179012205f474492bf07b2123c2558c47057e24547e1820323de3a1a0bec55302f1024601e83851d02353404681931642154c76492bf07b212ac62d82bf01222454241820323de3b1a0bcc179010a4e0c6f74179810a00f470540858ef602120adcf0f25f103561c28ed6810b0cfc0bc815b01aa02141c2803d011a064c0fa8113197105e619f8385007a056c04680d50326021401e928d007a153c2a98ee316520f64936829b00e22f44632415b867e05e406a808502fa06ec0ad85e1075205fc0e4807116321aac95f84d105360afc2478fa308b9072695f85cb091e12ac21391ad0d6631420ddc385032621541ec85cb266e10f20adc03d070a34cc95f83d9053612ac6248bd100ea01c45d6815b162505fe69e817f0e39069e2478fd282fb22ec0424179810a027419f8360810b00f40bc808d01d60e140be81a7032602141a18ad7080a0e1495f83d9091e3efc4868d811afa08ec21a41a7814232320bec03d02f20234075838501aa064c0be8ad7080a23c20bec03d237d035605080d482f303ac6b8415ba66e064a089c4050225051e95f89250be604da096c03d1651044e038903882070a440cc84c915bd037e202903881bb00f47ec84b10785035619f81a8816f00741eb803d070a1d741e083bf0026005c25880df01aa080409f8a1881431dec05b80a11bbd034e23d80cf86221d4a05bc0a1016e034c067855301ba0cfc0508163007a09642e440dd867e355205bc0a1016e034c04e80cf1c2a1ba40928c251c22154c4388e1281a7034c06e40eb80be072a06ec0a11aea017c5c440d3817a072a067c0a11bdd02de1ec80a1007a3b14a2b80a1007a3b141e0803d0a96249409b85f31d9102869ed81cb00be00f404cd447010b00f46bb405fa57e0f642e580991249017601e8df080af05f40898716809b04945fb403d807a129c02e9443007a04242cb804d007a04243d49203007a04243d48085009a07ac02f9103010a015c02681eb00ba00f408487a9070a01dc05088650a9e154c2e2931b1512101430e40a180ee00f408487a9010a034c026854f0aa643d477888b51511017e02e803d02121ea42538385036a01fc42583591f920bdc16d837906ca0d740718acd0209015e01e84a72046013401e81090f5222ea026c03d0142013408487e2809b0e2c1ef805d007a04243d484a70786015c067905d0df6110c0d48bed009a017c01281610a52191407080d903fa087c1c081a7016e09244ff404d87be0e2c02b80cf00ba00f425383c3088606a45f6807702121bec82e804d00be00940b08529029219140d580e101b20acc0fe821f0702069c05b82490e7250dc26b8e2680bf015c01e84a700ba0f0c08483850206005a02bc03d094e0f041e1810900ba0e1402f801700ae01540fe80e1028d017e01e84a707820f0c084805d01ba037c0a3805f03f90286042803d02120e1405080eb0046005c01e84a700ba0f0c081c0dd0a5103ae0508085007a04243d480cf0c49034e36d803c819f00f4253805d078642940708528814302141ef804d00ba00f408487a9094e02847bc8427088606a42e880cf1b42366c3a08d9e819f00f408487a90142174482e80cf007a04243d48df8819f013402e803d094e0f7c08484430a5205840d484cd0356052403b82b3286e135c33240858ea200f2026c327007b021425285b9064a0cac1e080cf200200f4441804c807b017404284a5288600f4612805d010a12942dc80cf20020f041c2832b064a213ca2185350af20fcc81e92bf007a0f1406993f321e232a423080eb0e5a19dc8ce944481d71b943808d75057e49346ab8a7901b7082493940d3810a017490984a50b72033c80083c1070a0cac192884f0f52510c29a857907e6182c95f903d0ace0abc1589279007a32a40068e73037e034c24b80db1cb2348c71b817914a1036e70a8311061624a2069c42301b5033e04284a500ba16e41c2832b0a6a15cc3d49443007a40f41a5404d8ace0b9a01ec085094a0f0419583250b7200f480088830c16159c8e5805d010a12941e092130b7200f481e83c5064a213c21394430352013406783fb088a) (ReplayFast.packedGroup 6 0x1c04360805723c50fee0a58b3487f3288c0a589f087e701341f380431a3a31dc26a8311142610741fc841f07f6107c01385e716ba2cd490a814b0e9e0fcc5b4441f8cf61d5490a8d0c87f30fe4509441d80e62d621fdc02700562d5a1fcc2b507f2009c2f3836116690fe612c8ac4809b342c1f383f9009a05be04c8d4c809b347402183f9035232041fd83e7009a344403b8a1319ee05bc686404d8352320427882b1083a013468643f987ce0fec21b83bf28860f1424783f887f70f9c1fd80990fe235321fdc0431a3a0f9c3f88c8107f510760d483110296197c4bf86551a350fee0d4831117e6408c2ef848f1aa6451c3d38d5487e71e547e843ad804e305a195c5451fe901e601380cc8087499c021807907be028468741a79a4a34b450a905716b505be85f937c80f30e641f3804300f205bc6928d2d142a07d45ad416f8132347450981f516b101e6685832b00fe0f9c0218163013234745098d0d029213440e7847b242a00941d6874f0e96021c3ca86a100f22fdc0a8811726ba05bc68c861b1abe194c0c98d1a80f301fc1c281b500f2417426484f9078e110c0c682b3034d0cae68583e70086026468e8a1309a20cac5fb802914fe01c452c8ac48657041c195871e8087010c1f98d10803b020c1c3801d07ae005c009901e87e70e649338d0f07e61c6444b43f39a160fec9338d0f14263434689847b07e6507c0a8854b0d52046468d935d052a0eec68c43fba4ce343c1f5c08307aa06c41b0841109ca206c07a439ba47a13cc8314361a04610a4772866b0641035e1cd91b880870d841f59413219210dc2e590c9086e010c1df9443078a123c20e4043a192035c046804281af432421b807f1082009406b80431a2622c467b43eb86c234441f383eb040a225a1f5c3fb07d510766928f8b1a3d0fee21b8b4487f3344c7c58d0c87e72fdc2a586591a350fae01281490d350f9e9338d0e87cb0abc09d848d11dd0e662a78cf68493092478843619a22499c272807f1a1e10dc20883f686bf042c275860486bb14ac380879905264d44310435b887e4432066c06d01990d66111831d191d0d4618e87ca8293343401f8d1280a712a416b936500a60a1a03cc84b00f20092029c053029101e60da80791efe128419b80a506360d7c07142878b7212a414341fb84aa07ea07cc2d724e24d9407c8eb700a619140da826481f30b5c9b280530289035e1c3884b036a020c8a48fd9014a03e406b818c869f12a4416432b80ea01c45ac883915890c9e0388ac4864b008403e83e50da109661888258863f0b5c26342f1821613ac40240d188fa0342161c53b0c450af6003800d073109b6244833884b313543f94249a1f63f62121c0210f8d087e010807b083e09b20bec9e1005e12ea042c17d02d607ac121809907be021401581bb00ee06a403881b10f4217120ddc67b0eaa1d0c1ea90230c5e123c2138258810b06c41ef8085037601d403889ef10ee274a0ddc09d07be021438f8a9082fb154c0b5c21f0492090c04c90230c5e1f7c0b5848f084e00846ec87ff15c905ae10f83df010a092451a8243103a06c404c803d204618bc3ef85df084e00840d4829b15ca01c40b58b7f0ab2306c321817b08fa37520b5c16b037605f2124c2430fbe008410f809904920d4438f8e3284930264121821f07be177c0d48249038a0f540d8803d17261564357426b80e21c7a124c21f07be0214524421f84d6090c04c821f204618bc3ef848f084e008412482f1058646b2124c3df0132090c2ef81a904d6408c247821f04924e8488d42498132090c317842707aa408c24782a105364c243aa878304920af2178c0992046123c31784270fbe008457380712166307440e81b107aa0f7c1c285df054246940d48b81099206d417842bd84861f7c01090230c5e109c2478099172a0af40388afa857b20740d883d52166469426482bc85cf244c18d42bd9c6230c424581b50d0603d210fc54b043e35ea150c0750541087e14d824301320f7c98487550e861e0ca15824903520f540d890230c5e1e84247842708ba11642648477043e03d41ff834f07cd0a8601382518cf641043a18250851b3fbc801427380ea226a135c54b07be0214518824301320f7c042829b26121d543a1942b03520f540d890230c5e1e84247842702f2096622c825187ce11dc1ff80f4849311f4967904a843f20740d887f70442087c7fd8195032e1414869862c848707247b341f7862228720fac4d1113d072ea1a809883930264a1a869e82f301c44e4416b804e02c204cc03d1a2600f404c81eb02f2056c3ef862f0a760f54010842702d506ee380920682fb01c401383f90e763ce20b5c03d15e201c414d83df010a29041c281af26122e2c3a183eb07ce13241ff839f08ee05ac0bd8c2682f30f7c01e83a905fa05f20adc03d1a2600f41ef80850352056c03b8d77148222d404e802b1c36387c33d867509ae0c443cd86ff0c3e3c6c38b8633103e38720adc15b007a344a0adc1790362056c0bc83df035200f40dd8b8b10722bc401e8e1907be021452081c91c3a052c2678e73184e13c470f82b10cc600a426b831112fe168c45741c9807a51220ddc03d07be02145208077035d056e0bc81b1007a385c1ef8085148205e40d48077035e2e2c41c8af1080e18bc21383e70536056a0bcc3df03d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4073814b01d606a4023855f289a377c51c87e5183d011e0a581a9286a0a6c0238def090237ea07cc05900fe210407380f91ce6198c06b80eb013e111c6ef8deb1472307c268802914fe01c457488391bb611ec90a874b03261a849808de6888f016406b80eb00fe210407380f90ad239cc331809f286a0a6c0238c21147605440c9826b855e12341a688ee808f0a6c0758839008e408c247826b088e4cfc88d444794962bec014842980e24e72135caa704d630c2023c29b01d615a451f8c2502a203ac51f83d520461fec450848f055e384408288eb0a36011c45c40e780b2035c04f80e70cd910762a58de481cf021422b40d780b21a6c0408437077e035c158841d029639cc12e80e7037e02a488f914907ee029405384f309ee0c741a886eb0989107602c8437077e0f14a21848f1f1618bc34f40d780b210dc1df80810d36009606b843700be2d14012409f8086345a02cc41d1bfe107404f81571c1237f46ee84d1088a37b441c8aed00b206a437c861312d63cc202cc09f083a37f421481571bba382426884451bda20e4576807105360164611811f147a05ec23b847d063a1f2c702444585361bb2214d099083b027c20e81a90852344c7058e1f1bc2184c3808f0f20863862214c41d013e06a493383b58532300c1da87010c2609d21dac0771e1e3cac33b83b51f9d107e2a68e2a883b057404f80f300b2499c1fe849918060a642a6911b274237921fec54d18550f969c58ec480b301fc0da83f305ae4d9402c83d7887203921c7c0f700324cc2030c0f70032018204fc38f1bfe07dc04f838f0df2055c7048ca71bba135414d8bf31e5e0e6617c8e04871f057493381f7013e15346f28e2d195e0a6c5f9929504bf0be471441f781e642620aec54d1c3103ce2a680f282af010c6a240f981f20fca04fc09f1c060f5c18e8e7302ae15d412f815c82af499c1eb809f070e07dc70c815710ba0fcc1f283379bea0b9e14d93090d2d055e04f869d1c3207dc1eb831d004a0e648d48223124a4dec384821d0a46131415985af0ada0f1419b82e7187a38f40ab92f0866f020419b42e7810213940d283f7032a0ffc18382930e021cb41c98df483ef0f5c08f83f31ce6027c0409267071e14ac17383f10cc612bc0fb85fd01c20acc0fe8203122a37921ebc09f07ae380a1ccc69d073200921f2cc3d14ae4d0c71e43d7813e03ca1d6c5511ce103ce2a88e2a813f092473980f3063a027c12fc5750836498429b824109ee166a04fc54d04920e1c079885d07e620e40218dff013e097c26483b902760eb47288e490fce39321d6d30926fa37b204fc0431bfe0c740ac8e730bc2198c1d6848d055e04ec04f8a4f186a38d40ab815107c9027e04f93090eaa1cbc6f6847b08b2116c1cb839512ee12e4284844b0cce1694060895901c2170a1dcc4f306a10eb61ee843485f311dc1a8425f810210641fb424b8a9639fa124c54d074103ce079815d8d3a0e641c7802481e715342ba849f049e148c021869d017a092401d8869043a0be48d48223124a097c4dc824b05ba05742d787090ada15ac246813b055e01448c685f112aa237445f894d12a2252c3338513098203cc22883b884972494159937b0a963f7c72742498a9a15d424f824f01021a7412483ad07e2092c0fb8e7301c2198c25781fd2672331409d82af12aa25442d08940875b0b9c01243a18a96381a124c081036a07dc1f88248873346a404083fd01c213940fb438f81021044600433787e203840fb42f9924a088c8d482f918810b9e04084112371092e04083f103ee06dc070892a83ef065c0c7833705cd06ee0cb88cd031d069e04080e921f603920a4c3d50d5d04c6335902280ab01540b04043809a0f9c09880eb00861b6467b80eb026f04dc95f812f231a249204ac1f707ae15dc3ae83bf0a4a069c1f783a1049613f41008095220904c668581bb07ce0524098809914262d641d68d0c83770f9c0a4813107be0eda0b7cc13283d0526021814928261b6467b414987ce052409880431a2204bc0b784b71a26284c5ac8c770aca34620b7c0830d9200940e78d0c82930f9c021853b07aa34441b0885f0d5d04c61cc813107ce010c88e81a90292349469184d302de347c23d92b282df349488e81a90bbe348a0a4c04307ce447409881a902de284c688942b00ee19ec01490dc82630e64000cd0b07ce010c0dd8a13223a05bc03f8d0d0292073c012911d1a220e140008537211e42f2000cd0d08f63454a0f84030d6a152c1c78f3d232a346c000848f099219642fd8bf7056641340a8813087f70c741a887b309c506ee50983e7008644740b783fb036220e45628071037615640148bf687f7447468843f9836220e21f9c1b505ae27a41e340cf88fa4d72026d2670099010e9338043009b00f468740439a160f9c02680eb008634743bd8d131a1a0234238847b019e2b120fbc75d002621a2021c04318ed069e1c283d710621bc2026c3e7008601340fb8d251a5a28540d38b5b18f2009c691807309aa19ec3aa9215156e347c2148d2a83ef01341f3804307e632040d4816f083a06a40fb8f2100ae284450d8f830e861ee20fbc1a907f6015c50d81f708621f841fc43fb83522d8403b8a7f03ee179c1fd8b68883b28945b5883f1aad0fce1f98d1280af01cc18884d5004e304c33b86750eaa) (ReplayFast.packedGroup 6 0x28e47f881510e5e4ccc35483fb1bcd048e04f94350049047e88e94351bbd02de05b80a5004a000488e809f008a376c18e8e7311420e040758a3b0f1a3084014829b273a4c24035807706021d540d481a11ff606d40ca84c9040d02de0228025000244746f740a5804a011439380a5039219b2052c001004a447422b40458002009488e8447004a06c40128045014a027c45083d5204614ec3fd85af0ada123c101851b1bcd011601280b7008902960128001013e0294739911d11420f54811853b103a1fec18e85af0ada123c1c0820301de06a42ef821281df139c7fd8284814b0004012911d0122011641c88a107aa18bc367853b029216bc2b68303008a07e407083c6808b07f4754820120463ea440e85f301c60294920402591b606fc02283e7004a048c6fe803f1bda047c14d93090eaa1d0c077411f87ce011401281231c0637f401f8ded0352054c083829b0a96381c98487550146047c51e8569055e3814126815108fa2adc1f188ef09f623b2091c03f033e0004009801501e644b4091854d14d2028c0c38a44824703cc4c484990a9a028c08f8a451c52012c825411f89160162077c013000e109426982c0808b01146ff804502b9017e216876e808b01146ee8275008b000401280450352047c077805f029616dc739881902ae37b40d3821d1c09017e01280ef1bf9011608f857b01de009400086110246055c0a585e10b6e20640af8ded008a381414e847926121d54397878300be116c2d383971846132c24982ea8247058c3088d3f1386270460485b7103239dc0228ea5053a11e498484db0eaa1e0c3808b2a808b15cc022863f0349047e0778025023e06a484c8dfd09a6343c0918839088a37b2091ce0115da101c76e842508ee1d0c02c81f12611047e07780250002052c0da8dfd1a1e3804702829d023e37b423c92c8823f343c702829d1072047c127849f15da0fcc15785691fbe01c47808c23024623720dace7300fe228418e86070a720e047fd85d7067a0ee40ca414ba13203be012800124ce052c07781b5035203cc73985b71032069c2a68df51c5208763828964836b052c00080f30b6e2064739857311420c740da8ffb0702191c31883f3043a09742a68df518564d14522425d8a9a38a210ec4f30089069e22683190c8e1134199808e81df052c0779267004a069a0dac21d1ce616dc2b9831d1ff60e0432393e8834f00042db88190a9a0b9c74241a588ee228418e808f1ff60a54865930909924d520a5d267004a03cc0a581a9180615340c38a4501464dec6fa81251855061e01692d7076648aa0a5c14b023e03620a5cc030a9a3884522802d066e20e457a85a90e21017e16b81b5095a3adc2479019036a017c7bf40ef81de00960128dff02ba00961f380250002061c6ee8577010237b40a5812f1c09061e13a83e7004a03620a5c29d26121bd206cc54d066d017e4f48ffa804b00042bb81f70b6e3cfa000c05f07520364000802505fa378206cc0250362017e46d800182960364012800100be00fc64b81a901d6061c6448c211bde28ec03b87e480bf0094006800101b210dca21848f040a052c01f84cd05620a04644825d0b5e017c652859f1be9017e01f8dfa8003052c06c8025007e017c07580011bb600fc08381871bf639cc0758013002a30846f78a3b09a20a6c0148a7f11420c741808381034206942bc891d26121d5410341a5800e003421182410171061e01f869e8003000469b405f804a0364140805f086e0034876820511420c745a2838109ca093c0d381a507ee061c27d850106a21baa140c025007e052c34f425f808634da0a5c0d903620092082c0431ad50366012803f01b237b4012803f033d03661f380d9029604147018dfd1bba0a6c268854b1c0e4c243aa8f73156e0e62126c29b216605ec703847708fa064602c8e04820b0f9c06c83b5029603640128c03131212642a6911b0096028c52240d9804a00fc082825f07ce009400985931e6a036423b814b0322329c6ee8e030df213548f192950a963cac14e8e0706ba181c702419184ea15442a68caf1c56135418891e3252a3cac14e835d0c0e38a206cc0131e6a10540038341001a13fc05c80b309ca0a045a2824d01b20642224c48b1e69097e012803f020a06fc12f8af50a9a2bb212fc0250296001c1a0824f04be0ac4009844b194e127c37c84d50891112e1f380250296001c1a0824f04be0ac4009854d195e05b426a831108933dbc4ab425f804a00fc08283e7004a052c0fb8163000e0d040df802504be127c700829b26121ebc3c182b3098e0344702425f8a9a4f9c14d93090eaa47549d7825e883f107c70343e58a96154470140d781ae0f92223cde10132382a1d6cecb0132399a1a3c47700b1092e0518a3c837f37942a68ddc832701dc24b415b8aa22be20a5c2991c1104160cf8dec81f3153457a40e7849639ea053c5511bf10146028854d22f5029605381b5014902a627a80b2814f08044958367014b01fc0718ea903f9016673988a1063a0bfc1c04051875a392a023c02902a24592012c059008e009470c82b11bc2056c70594111ce6052c0df869b010210dc8ff825d077e0144054810507ee029405383b909ee0c7415783470701009602c807f1082011c6f08099004a382a06bc09912bd009621b8025077d011e04f805901ae)) (q (ReplayFast.packedGroup 6 0x2eda02ec03d00ba50d45c5405d807a2e2c5c2803d0a7620741ea902306c20e6c0f6848f0d5e1fec2f981ff0406146c5c84057812a07ac02b805d014a024401380cd013205ac03a8273200a19ec372870127c64bd423b8295065207d477940cd807a50d476240918122072c53a40a580ba015c04a80f5014a033482b8098819b025402b805d019a03d401e808d012250d42a58ec90cb2316c2b481af00d601cc0d4829b02a204dc1a884f3103504de76382af091a2b8a07ac09103d6029407a809902d601d421884d11fd619648d6850b091e31c450140f5807a50d453940a5807a50d41d6405d80ae0244066803d012a029402e8a611d3a07d4742405d819a015c01e80a50122025402e80f520ae00f405280910a963a2432c831d188e15a414d8151027e4cfc09b413f9d0e0abc246847d11dd04de638876d0f9503d601387c11d1501760f58a5f14ce05ac03a84d10bc203d453f4057819a00f404a806900ae386401e806900ba387c520813715e20a6c0d7930900e6152c3c18cab1c3a259c2ba8e1723fa054c70d4137807a01b42a58e1d0cb2309c7f1889b0dca1c0470d813725e901a601e8147257e14b4111892507b2119c0a0813f00d215b4238882880af033404a8057286a37d202bd4351476052c5758dfb0536015c9848ca50d3e1e0c4b385751be603446fb81538eb62d120a5ca3b00da226c8028df70e021b942a592f51bf204de14a83ba81eb05f432c8a64819b00f404a81eb01ea0244811862f0fbe123c2138021088e03340b58075235a1fec3c98a4a819b28fc5778027053601b414680cc81eb00f404a83d520460d841f5848f037a12c420887fb01ea0abc27984ff05620a6c984890b0eaa32ac8258cb08247008440b40c7840607ea05dc413092902d601e80991789025605a8ddd017602d401e80951bb600fc6f040bb816a377405a8095170602ec0758a391bbe376c01e8de1070a031c6f18537211e19b2063c027281902ee05d8de726da192205dcddb170600f46f081371472009c05d8ca309de1254041841d1bd2196436a40bb80e61faa04ac0b502ae377c01e809514722e0c6f08de508620f54811848f054102d605d80b51a1e001c006803d039e030e0d8825e816b02ec009801502962e1c0638ded007e37fc0858109194e308c701829b00e6030c0179381035a3c0470386730e8608bc091908f1e861afc05a40c7970e057c6fe8075002600540638dff021604246538c231c060a6c061802f270206b470386731e021d0c8478f430d7e08bc05ac49f016a333a063c0751c0606d40638152836b20fc125415f80260f7c09190988297001c006803d039e06c46f88b8502be02440a5415f801a00f400381cf002619246fb829d10be37e46f893090eaa057c65281070986069e8738c2082bf003401e8007039e004c3248df700e6226c09b8a3a8177027c05d815f170e37f40c481a580ea4e740178c2326f642620c4c29b112a28f20afc03d088e02441db814ba86a057c5c281c51bdd02ee0c48b87029637b414d812f1c0a120c984872f0f060e5c1ca85c707fe0f142ff8495194e01cc44d8a3d08e2088c57680bb0add052e0c48b8704862bb403680a3025e052c51e4189807a055c0c48b8b286a2e120c4c157026e057c0d7806d0d9200f4578943515d5061e0368af082bf00f451d94351481055e01e8577109a0f541b085b70d5d025604a80ea8297226c702412390be37f205dc40b1411014e13a800101761fe49338053021606a40918077112204241fe4123800202ec3fc8c028177014c93380bb0532000408581a902120c448fc87010246300a05dc0d724ce014c00085b906ae15d405d8299029604241fe8037033e055c14d93090a9a1cbc3c18e2106b247f45228e2905f21f5205dc0d7000216e402983570aea04240859267064a02ec1fe80370296055e30987010a9a4e9c57a414b821600f43ab40bb864a32d47138afb18620a6c037823910fd014e02980d702ae00dc0a580a3180600041c4885d0b72067c2a680ba829700041c4805310ba499c06b814b10d215346fa8e2115ea1c242d4840b1d8238a20abc00101ae1f641fe4053a4ce035c029815702bd02ee05d8af482af153400087d9107230ac57a80370851014e0298c0324ce035c000814b04fe035c0ab815f8a9a29146fa829b26121cbc9a687d5068e38a20abc11d000220e412785690a9a09b42d481571489052e040814a82af054414d82af11b9014e06b800100a61f6461240538d3a014c1fe414b8aea13743024149807a4262091c0771e1e410c95d8c2a823f15442a68ef081af000401e841f016f00f41f240458aa219fa012c50120e900060128001008a0e144518001004a447406b8001008a00941c288a3016e047c0008025008a048c88e819d28523fac25f411f8002009402283851146047c05b802502470214336411f816e0004012911d008a06746f78ddf1c220a7498487550312408a05bc001004a01141c288a30e4d01160128001223a011422340a59d02026471c4045814a01140918de2808b01146f980a5808a000401280a50f1a02dc01f911d013e0d2c73980eb1476228418e83810ad200fc61080291bb6043414d939d02a20c040d0826b063a001c006835109c613ec91c80b8816f02dc0008025223a029404f80eb023e100c3c68123183e) (q (ReplayFast.packedGroup 6 0x1b407c843f222101060a380690082015c06680730752022c51b8756811701b407c4069811601a402080571bc202546ed80c5006619ec3a180a301223952051c67b075e377a04acde11bb600fc2388de300664d8c5744091885e0e34829408f80ea300a045c06900ae03640ae40698146010602b8275027e015c0348041011602fc02b8095018e109c04880570a9a02fc08583a9010613ac3ac83f701e629142ba808f07fe03d2063c057017e0104045854d012a00cc063809081db181c2da85d505fe3aca063c5b5021613ac2f68475148a37d423b848f0e61025608582f102461534591806d0195022e02b806900ae022c04a8c02816b01b45774095808202fc02b809502ba01b43e680f30b62181c2a68af5016a37d41e48f8b091e12642fc82d7185502d6245832a812b00cc0b183a90a9a03cc5228619026e26dc6a5831f012a30aa045c057180604bc020406980661f02020c13f00d2015c019808b008202466018056811702c49d54041817e015c020808b12c613ac085825d016a031c04880f2818f00cc275810b06e2031c076852b0aea11cc2a684771c42500c57a40ed810624d41af83ff1d7a01b40ad40c7853a00cc1d481eb1496352c4e4898500da3c0478290031f4e08c411a82e50e023c5c187871a816b0974275810b016a15446fc8091869e0dca045c04100ae022c0f58b8b13ba2e440768b84811701a40458057012207ac0ae83a908f203b46a58a4b130a4ac414e867d0e0607640eb8f17202a09bc191830f05ca1c6a048c05700824cbc02b8041011601a40638141010e0a741ef83a91a9637ec4d580911be6106c93084c9055e0d342468f2f12d20d542838323061e103c106820b0c01031e05a80c703d60574076c3c9053a044423c93450b82211c397872b09221c0c3b48f1705d24052063ca41139201b430140b594760a7405a84331be9022e02080bf00ae01a424a8419092a0ffc0ba84270aee020c14e8033011602d475e806d15e24aa45a985c104062be49b28aa6816b00cc0638aea811728ec52089c9276a1bd2034c25d00ad010605f808300ae0ea40208371016a0d6c157824f00d23fcc0d9805b12a62e445c68635172901a605f804100ae0ea4041835b00d202d40458a4301e22bca045c29d006602d40a580f880d302d4019829b15ee052c71140418082015c1d480bf01060d6c98b8057017e01a41d4808311be0d6c02092ef053a00b45ca8635043e093c54b81b31e02016c95389530116185c07e88c08083015c1d480bf01060d6c0208e1700ae02fc03488df0752020c1ad80411c360a74326821f049e2bc432780ed00b623044a9861701f9010602b83a9017e020c034835b02a60a740ab8041043e2bca020c06d0081055e0a98057017e01a410f8057005a0a740a588df01222bea0a9c057075202fc041835b02a61534774415380d2054c10f854d165d054e016806d0472449a063c06d00f2400c0638f0480d301a40a98a4102ae0fd45238a430122292a0abc0330a9a055c00186750dba1bfc8928a8682af01b44e84153810613bc24a923d082a291c4ee8a4313920a74019814b80da3a5a05fc0bf028f09d402b41418a9a298205fc0bf027f258c02b4137853605b4780411188f21f5207ace211e1a2bd205fc057228202fc02b40cd80ae032e7d3938680d315344f54057813e015c6ee805700d22e1a052d30b072d025614d90031e023c1481282bb056e0cb410582d480d3025402b8069034a37f204ac05700d206246fe406980d2015c04a80cd014a11c451b81090df2329c039829b01ea0a42052c09500ae0334065810b00ae025403480a5019a032c275807d02224264047c34f093a070c110850503420aa404740cb85361be4653829100e6032a088c54509123cd2066c06900ae044423880a301990446052806900ae044403e81370aea49842648ded1bfe0a6c23d921512f61d2c354867d1e1204649398f95147904de6ff8ded15ba11ec3978395078a380c21a82488223151422440b589d6042c1a240a580ae01a40528ca7087e2d12052c09500ae01a4704932900e602d405284710212044438b80f58e0219dc0178c2281971c048028a3c816b015c04a8069016a032c23880cd9bda00fc6ff40cb812a015c99480a4816b4ca470480a508e2004c79a847711b607c494a40a580e628f44458e0480d3015c576806900ae02948d4892506ca088c701826504fa496c1d040a580ae01a40368925056646a4702829d11ca400c117849f005e15d429b8c2320ba15fc2e980ca80d3015c0348aec81230a74984878301a101a602b8095147a01b444d8e051c06152c7038619098e127ca1e405780ae2e0c02b803d012201a40758a391bbe07d46f0406980ae00f46f080690122015c05282b5147237946ed8027007e11ec2a58de90cb202d46518b4512ce01f41f881a3038502d603992b4814b01a402b8ae9014a376c51c802700da37941c2867b0a961d543978de912de379c42186190812102c46940a5a04618bc1b083eb091e109c60f902f1945024602b80951bd50176811862f091e109c1284057812a015c02e8091286a02d2048c09117c22f240f5816b016a2ec43fd80a4812302d4a1a80b50122029406687fb18e22eac247911b077650943aa40cd810a1a52052c3b717662eac14e84d126121d5455b4091876e) (ReplayFast.packedGroup 6 0x7f41b28265047e204208bc03d171502fe297834880f701ec0208b7680f702f45be880900f50226038874880f72ddc5f18bb325de2f0401e8bd3007e01041c2865916922e8c0928b5500f62a8c19f80bf063a27b40ac802908f612340a8941f117a1aa433d8089022d072e2bb81ca83df08647304155842e47b40f1407b80f605520f5cc251bbe37bc0928e0a83d300f46c440cb819635ca0c1c2cb0305076e01f8d70839716ec3fc8723008106f658a806d1761062605e86d883070b448f0417f807a00040b7c5430691046e0008cf6822b027405e854f21ea23a469b4105813a040e05e935281eb01c4568405d8aa602f402e87a705dd017607a802b022a040c0988edb07aa41b45998071007a0174773410381ea0f540828209007a040c93683c1091e146c93540f58ef603d208ac3211dca50e4081c1050412040c814851a820700f43bd81051dce2a0c63482a30412054443c91330dbe1b9434486a70fd2514c08a847701123c8c0108b2c819702f4687809d1c1102666428a59190a032c513803d1aee35e40e88d71011a05bc03d817f24da507c1e2809905361aa438192270206046a0bfcc850196289c6058d79007a35dc6b889a1133e074404c829b0272514c15b82bb0d4a1a84371872b0e9607649a4845b08b208cc11b83cd079e1424390416f9ae200f46bb8c8d02fe12ac5f68d75288605bc5b640cb81d604d415a80cb1ae105fe6468c0b024a35c20bbcdbf0a9a36920a9c4391e0d04661bf8279071d012614d9273023201249134099807a11dc43d83290f96181c29c82fb06fe1e22048c03d013236c203ac075005e02420a5c5b921f9048e21b85cb0c5e2982082c0bd020903b60478a4e8103020434540e9813a02f41f340c18a8a1224076864b14d902f605e815302ee052c0bf80c0817b03040bb80bd0296480c19f812306f201f40e6801f0a8e16c430381e903de217c3ad86a310e2076c0c1803d076203a40db810c82ef05dc5384183a58e141427f8a6c82ef060c06080bd0a8e052c0e6838b031205da0c1c0bd029603042a384490d6105fe0468008829703040a58575070e02f40f583091ecd052e483850f017a151c06081730a9e217c1d4815302fe060c306847b037a1ae40a541bd8a9e21c4635417f817a151c060854f10be00f4594860d10e22aba0a9c1730a9e37d4011915901790306060868c825b151c152822703c503060b98385017a05fc11d80eb075204b400f827123ce0a542a9854f0a1e37d40e5818308f60e940a98bd117ca26fc060415380ea054c37789dc818311ec94080030cea3dac26586a11e521004900811908b212f40604183807a38620a9c07514661dc459c412d82e603ac2a781bd025a081c6fa412d8a9e00f409680711482054c6f8417f8416007c2a7817301d608340bf8de50a22072c1d281f082ff007c2a9803d02fe07ec05e8a41217e1cbc3ba81831be108360b9820b003e1f7a105c1730f92153c01e94470a22081e23d81bf15e9060e0c18e1683f700f467281cb1be107be1b28b4c83d3151c0f781e48247007c85b8547047a048c0f482250c6d07e623b839083eb11e40dfc07117b5054e20283ec829f01dc7fb40bd82e600f40a783a903d6143c2a78f671c52386429e847d10be38b45f98caf037a37d40468153017a1c6400481be83db0f5480f414f8d1a153c0de814f003e07b48f386b703920bec1a682ad1bea37940b980a10396511c1d292d5115a4f8a0f6c54f037a053c00f81c91bea37940b980a103960e940f68e231722503470d41ed839206f42a78df51bca05cc050814f003e072c1d281ed03e33884a068b8e83db385c6728cbc839f15542a787df1c95072e04683b0829f153c0a78e0e839300f40b941ad805629d20a7c54f02e600f40508de50f920d340d68af500e22f6c51d802b029d06b66f88af1035a29020e2caed00de329a0e1caf1080a382a0dfce211bea2bd435c8b8e8247007c09141bd8aaa008c2a78e031e0613ec83d41b5807e1ac20d9c04b275d06be1c38575224100e601c89fa835b101403890bf2089069601e86b0832700f45354065904201920c4c22903de3a520bec07f002d019600d82291d2a0f6c8da8fc500c9053e01e8def1bee058c1a68df1053e000c99e8bd1200614343508ca518420acc6fc935d020e053c8d9416d93222bda0b5c7071849058e1808dee82bf16cc244881720ea042427a86410dee175430384b282bb0a54351415b8046205a0abc2bf200d054e70c860d029730ac7018787171d051e1c48330828315d4066413f885e10c473d4137807200d461a4031806200ac4f5413588e203aa097caeb00da2e12091c23d03c904462bb828881ff01fc3ce40fd83261d3465440b58b5602d45c440f58a9e2a2a078c22907b6126a077c5490c45039e2a98ec280e70dec077405780e6015a053c0a701cd03661a18d7481af00f40e7408583a20212066c08306bd01ce03983d2819700f439b405380a60102063c0d7008102861ef80a0818b121419c408d807a023205fc0ff0081028e0e880408003000402040438086340a04ac577026902467898cce811f13443994057916e2d42020c0570082499a019c0750065022e2ba8638808304fc020814680d3174c1084033885e00ca020c04100ae023c0654033806619ec1c691a08083010402b80cd0752)))) (q (q (ReplayFast.packedGroup 6 0x24c0d484f5289a11cc084809b181a361401b8ff68127008408584f5100900e6244903100420ffc13680250b6a1514244803d007202f40ad810b101235d44078093019100e636980388127135c0544039804a00841ff826d0fae123c2da8489007a015404b803901b205ac15c83270dae05e201cc03d007202b478a80b2807300e40498d72816735d46128157147d02b62648473021606a426b83111aea36f46124097804216d40849176812700e404b40558912024a010c4890f16024c3eb84890a8a0e7c1e584c920ea0084231878b04da00942da803d015a12cc27b8455243a17740d480fd00aa0a54154837505b605140d580af062635ba057c7170622287a056c489079613dc53640a9885619e439f409b807a02f409b814f0351025e01b902c81270d440634025804a024c01e880900a63822012c025012600f404ac2c91b5d024e2a2803d02be001c83f4025807a03a401e855501ce122453680c1000e009203dc54d1b7d01a6538817080c335ec6bb803d08bd016e229805b01323d9a02dcd7b1aee2b5c22f801d810e016c00e8d7501b2018406f8d7080c3114c08d877b07aa01846be822d010a35ba030c77b144e11f4151817b18163b94471401d80b601846b8801d07aa1dec6bd822d11a10186229805b023601846bc840b00d235f403d8b6d1fca23c4513407b881610dca2183bf091e0f143bf861508ee0a541948f6680d301846bc840b08a6016c08d8087274611e44868397091e1ca495f94430d22289c04d8b6c80c301ec00ec01d1af9016e19f8061144e01a46b8805b081635e41028b6d00da009c3f58d7d00f718647b340698046104483d40618876044c6ba405b867e289c02d8d7900d200a40308c0a80d311eca01807b16d901866bd801d1afa025443888d080b70cfc513820516da009c473401d807a35dc23e805b091e412c3a58f291ece1a842558c0b003a01bc78e905b052a0a8c5138d5919ed016e95f9443144e2db4013806d007a35dc81187eb1ae100764d18c8d0b7e01846b8801d144e054402d81310641016e29d80870b7e00f442f81311b0235e40f686cf0c6a008c8c1811b049e0b14151805b11c1018601e8d7700f62db4034806080f700f46bb9443040a123c48b8d7880c311f4036940325b63ec2027c307032a065c0cc81ab204a0a2c023403388f6404a008c01110b9006625a88fe802300440b78019017a0e2403d803316da0e141c38441070a0e1c04b883480670e1c1c2838900f6006405e8b6d00c200cc05640118a2e004200cc385070e10e4027838900f60e141c3801101522db2008c38900f6004400c80f71e0e03941b580928153098c0308097015a20d4019c0a90066099c6d440a984ae36d204bc09701a6368a04bc433085e36d2030c263070a0e1c2208b6d070636540c2813f1069013e030804f070a0e1c0a980f7070a00441c3809703720f5a04bc38900f6004400c809384ee0982030c09700c20dd41bb82a901250186030809387760e241c18385091a0d343bc884480c30184008801901260e0419d833d01720abc27d82fe812704140278531059e182c3d14061812608ac07d801900c1024e1be8105003203ec030831b06fe090414182ab002a0e140088387012602cc27a8195035207043bc890a812704141c186510712123404f80af03c20e0c1c4834c80c30044991404f809e0ddc1bd809300c2041430580e301520bcc17b811902420e241c1838709e213cc0d183bb10261fb4422810f0f9d0486082801500221e7418d818081c7155407141198a621eb2071c04f0126182c030853101c61e9405482f705e60e1407183bb0276212440081210f89038e1c28389095d02a630583890a620e145924061871214c41c28061025a2c92030c303060a0182049c553070a024c1c4807b05be0e1425a85551c9e0afc0548856809f013c04bc553070a025a054c385071202a409e83850932381a054c3850125013e04f81dd02320e2403d8531070a004404e80a901ee038c0db82d90cc6013a054c1dd071201ec00a801101520b640d187d2815302740ee8389002a14c41c28011003219a40f5818d070203ec3ce8011034602a20c6c015002206840c6818f066a13d405c41eb871214c41c2866903ba0054008879106c6013a0f0c8451102227444c857d061907760828387071213c4158818183ba060443741dd870a1cf20c0c389070a0e1c2f14119871201ec08c826282df0e2403d826282330e2403d838500220e1c07b816f023206dc1eb4119823209820b7c38703520e241c18385020a07ac3a282b1070e0e24278838509a61cf4437412d85ee0bd40304117a4ce33f2069c4311b5102b61c48d7680f7149c1a4800080d300bc5b3400f8436438403490a480170104005821b03c1002e0b781fb00f601042a18005000e002c011801f041a082c10d90e1214a06040ee82b306ca15fc8bc812d05ba0c6c14a85d30ad6094c0b085cf015a166405a83ff0a0613d40ca800f022e123c0698ba705da2eda069cfbf17562e6c54f80d31951082e1058b86841b07ec11d807a841701040fd807b262a060618e821b03020b4c0ff416f82de0102103c01f048e1b2a0fdc5bf03e10776020823f03ba07f484581fe83c3150c0fe86b703fe07940f381e122bd07c6020821b024b04940ff41599d720f1a092c0410a86) (q (ReplayFast.packedGroup 6 0x1de01e8077002b2184704400d80ca01ec01681d100a6042c01e800d038a01dc1ef80c51bda0744029810b007a184437c8013002a031c2dc8535008200ac08e878f0536059498482030f0607fc450835923fa0acc41e8a3d1c0a147c09c4077835201dc6fe400d83a20194029802d021600f430886f900f60104015800d011a0f7c0d484d7012e062c094842705361e7c0578029147a3d14576408d80ca01ec0098015005a074406385b90a6a014c01e874703a2014c085803d0c221be406380410056047414d879f02ca47ec0148203093e07fc51e82cd071d01ee016803d03a2014c6ee4065805a00f4642402d814e00b40328d89017a3492032c02d014e01ec032402d80f6029c0168d8901523692016d441005a02343a240a9811a00b2032c065011a350405e8da480cb029c03280a91b4901ee2aa807a81a716c4015811d000e1eda03dc0a700f5019604b8065017a013204bc02b005a034c14d80d5012e0afc2aa828f0e021a9c2a787bd122a080c0338192812f074406b809700a64ae204bc57b0536042c01e81d1002600546b980c7012e16e437c82bd035214d414887010d86037c3688aec81bf3cc43c784d71c11035e06b80df007a0314369829b03a2127c57681d90dca38046fe86931dfd037e085803d194d035e0e8805300c1035601e8ded034a07440298d7081a700b401e8ddd03a2014c12d402d83a200040328d9703a2000401640ab836200ac08e85b10c0e2c92032c55500c9019e00383db20620b1c03340658a3206c46ff402b81560424015806501a61464069802b01aa153c86d40d5811a034c01580ab02121d12069c0d501560424015806501a6365c046817680cb02ac08480650056035401640658aaa02ac08481b1005637fa016c1b102ed00ae01580070fbe00fc288803f01aa35c2015c06501c6035c015803f01aa35c46b7802d1aea0af402d402d807e35c400980070059019607180d5005600fc9b7800701ae038c06a80651aea00ac009802d889e00b40e3877680cb039c015926701c6035c01580d5002600540328a27005a03a456b82590aa2360406f8d7e81d300ac06a80e301ae00fc6b88013001a044479a8d811a1211dc2a884d517e63cbc6bf815d1af9019601f8d7122ce00fc6b8801300c9039e07180d51add038e2aa802a81af00ac2aa802b01aa1c52015c0d50156041c66d803f01aa00ac0da8d928057035406b80d51ae60f9c0b3802b01ce135407140e783120a5a071c02b0622004c14d8613252a1c0423b86c31e6a3cc4a00402b81aa00ac15c8d748057038c07383e700ee004c003809d089e00ac07480ed1ca103a6003801303e6113a073c0d51ae5038e06a80d7817a35ca06ac0070156042404940c190120002055c0d5018202ac06b803d07ce202460540df8aee218a06bc0c101aa035c0558007036204ac41540d780022fd206ac0c103a2035401e845327f2014c61140d583a2000460540c18aaa153c62a81b101570304055803f01aa023461140ab8156030400380d7188a00f404940d7818200fc006800701aa035c61140d5987200f461a40c18aaa209c00380b38256014a056c453014d02a60d88d96814f0c54000409382560002039c3df010a15ec6b890cd01320362028cd7d08fa35f451387ef00850116082804501520142022c0b3008a0ea429b80930ae6026c10380ad150a1df4431811f0752029c2a883d10c05014602283a90a6e15cc039809b150a218c0284073820a083c022c10500e601142b98d730a6e0e144318974808b041403980b30a6e024c2b9809b040e086c54288630efa01140ba80ad086e0492022c5370692086c0228e351c82293471b8afd21c2049403882b3210e01fc8cd83bd21d6110c6194045961650a4022805103ea39d2022c54b008a07d473740b3820a14dc2b980df016601cc06a8a850d0a44b44af40b38d0a4a4c06f85370ae6038c5428685225a1efa056c5370ae61c8c2d980c10436473404984ef02ea12541f780b30b2207940f1800723da077c20680ac81c7041405440df820a14dc04d80a90a6e026c06a8105041d03560828d7300e607a2069cd89007e360a060c23f042a2042054d2b900e702a41c288a300e501fe01e8385077e05341e1407381523d9c007c03d0002030418a803d000203542a1819d043643840f8908700fe334c2b5859100e6055400740c9807a29dc4e98a8103ea2a32060c03d000203542a1819d0ae603040aa859b0c8e003a060c03d00020e14362819d03a60354049823f0176108487081f1214a04ac159908700fe466c1e2911f01ba03843c8830701820a4c380872d069a0e52060c2930e023cac6f8834d034e37e205dc107017300f4000824502fe060c0ff821702b102a60548d7281670f7437e40ad832a141405681010c5902b618b862d06d20db410040a98a6e026c54288a32131026e0008389012d024e1c180bb0a82024c04b84cf013602a46ba80ad0166021481540b38706150404980970152133c4ba40ad81520e0c2a08093012e010a054c38b070615cc08a409b870615040498097099e0ea40344097a11e031a049c7c910120e0c451806880ab0dd41b38eb88073008c010821b0d0a2f0c8da9161055a16bc012d1c50ad5008601c8021017a20246b74021807209b402a93f300aa00e401083ff04da00942da8489007a) (ReplayFast.packedGroup 6 0x1ac038803f1bf9006601e80211bda004468780150b7602bc056802f08ee120c38790ff007601642058ca7099237f40cd8067003200a41179135147900be01e80af0022343c056802f052a07bc51e802900061a140e58f091c02425c6fe402f802200f468780af015a05ec1a48a3c8043004401e8d0f002a00e40574015810e004405780ad007a343c01a8dfd0a3a00545c3802f008200842a48e05053e221c70385b900aa0e8c0464041807a37f46f6840500ea380a017c03d002a2e1c0178087006a37f428e8e090022343c05780ad000a006c01180b10cf628f46f687010e86013a00ac02f010e00f401a8dfd0a3a38240088d0f015e02b40208a3d0cee19ec3808743002a00140118ded009f16242e690e1194e1324159804f0525005601e80af00220052020c02f007a00d46fe8e090022343c05783890036025c65384d701120102017c03d006a37f470480111a1e02bc0568389005e00a45c38a3d0036025c65386f909ae062c020c3a31bd900d6008803d1a1e02bc0568041005e00a45c38035147901061ef8011007a343c04380af015a03146f6804100d601b40e28b8709d602fc51e8151016e381c066814b00c639cc3c78477091e023c20581ab072e47a40994041807a03146f680111a1e02bc05686770e02010404184eb017e28f40408e07009e4212040c4eb07be00f4066814b0f1e11dc9d44041807a031433b87011bda004468780ad194e1be48428e070b7206bc70089cf08ee00ec26487f2806b006c0204011815e02b401e80351bfa004428e80811bda0084702829d0116080c782914b00520acc4928a3c811702bc01e80811bda00847028011053a00d46fe851d015a07fc15990030052092a040c0af006a004401e8dfd15da10140e880c701460a6c04080a4802300f405781d1018e028c056802b002237b451e829b0102514c35286e324e6080c0ff82b30115020601e84770906064201ac0af014607440638e730b7202b401e83df0ff238240408035005637b414d93090f06022c15981ff0f46198c303809b1c0a47f43c7408b853600f46f68a3d122a04e41018483093a3812040c03d015e074406385b9015a0e240408029147a24941598fdf0116127a040c03d15da028c3fc8e0903a2031c73985b901660acc3d180811c0203143038ded03aa3812059c03d03a202cc7028619093e3f7a059c1d1007a0a744729003093e05040e240af815e00f40e48d72815f155495c40ad9856153405640398a9200e2056c03d184502ae3d787bd274502a616582d10701029e0aa853d218a009200bc3830046005a04dc5b92632051a003c0070171025e003817c809f001c0274095800e1e42047c00701fd01ee003813480ef001c0dd4069800e1e72033c0070bc90196003909280c7001c4164059800e0dba02ac00705c1012e00383b08083001c34e403f800e4b02008c007002100ee0038472802f001c00b4025842e0092004c007001100d60038470805b0ddc02a402b800e20e200cd0e907d1004e0038840801b1f243d34007805a00d40038d7d001a00ac02c84990032412a003c0130c22001c01f87df005a032c003803f0fbe00b4034800d0056114c00c91d508ee00fc05582ff065201ec6a440198056003400c8035005a012c3bb4019858600fa009c007007e1f7c01a802d00c600640098cfd01de28aa009c02d006a00fc01d8d75002610447ce4013801a00fc01a802d007635d415e8019002635f40328041005628bc9d7916f01a100ee015800d093200640168035002635f4032804121ee446c5b6874b0eca00ec03380d1145d019e0328063007e00d4016800d005604741ed80ef011e4cdc033403b80ca018c01f8035005a003401d80ef011e1b34033c071158500ee00c8035005a289a00cc02d006a004c6be800d005606cc0168035002635f40328007007e1f7c020800d0056054423e80cf0d4e1a843c0874b01a23dcc6d382bd1ae9004e003803f0fbe00d40168041001a114c015811d00ce00ec03b90b702c2004c0a8807b05be049c00c8dac80f700ac0068453023a00fc00387df005a12bc0694013801a00ac01f8067000e1f7c01680130096475423b83a70a0229b4034407780c6001c01f87df006a00b408b406780c6001c01f87df006a00b408b8007007e1f7c01a802d0056047485b80f10eee28aa032c02d000e00fc3ef80350129018e01a802d1b02018c0068035005a016c02040638056003402c8499006a00b401f82bd1aea446c3aa804b0a9a00dc03186cd1489018e01a802d068619ea02cc007007e1f7c01a802d1ae500fe016803503b6003201ac555017a010401582bf00b20194033800d006a0a6c801803f122a080c358854f001a114c015811d021a016401f8013000e01dc0918a61037a172c1ec806301f637042b64077801a00fc0758a6080cf010414d87bd00550196006803f018634ba02cc0bd000e1f7c1f380410056155400387df057e358c14d89150e021ef410186a70a9e019c5354041800e01040e7802d1add0106006803f1bb500b6056800d801a0724016400d80ca001c016800d016600f40038d73002b04ac687400d805a042c01e801303a20194029807b001a01dc00a8dfd1c12025c14d809b1c02010413d8e048083004c0e8809b00a600f4063804100561c2402c808d912628f200ac03d0029))) (q (ReplayFast.packedGroup 6 0x14f400380a705ba04ac00f82b3239a43ec84e86fd078a003c299800b03c60a5414790030e021cb400993e1072623240138a40802700440018001043600341f0869e801f510c0a191fe801700440038003000204ac00f90e10566086c0fe83e10a7a14cc09781e3052a0a3c380872d27c20e4c0c388c8800f0044007800d00060004095801f000e002c102871900ad002e00880010256007c87091cd043602d40b580fd19a602ec054844300fe49d48c683bd2335001e0038011001a000c00090e1043607f41b282b307c2473429e800b04ca16b411f86fd0ad6078c1e28fc7052a1664147900307fe1c04013872d07261bca003c01100060004669800f001a438410d82b307c214f400980070152078c93a8295210e0a3c8cd8701078a1cb4008834d072a1a7a009cc2f0a9630aa007c011001a000c000812b003e0014870821b03fa0d9415983e1239a2a1429e811d21e63ffc1bd80a702aa471401291ed04ca08148cd91810b1e21641e2800f01fa004c3798015033a176c0644015802216f42ec8477072a1cbc381829304d2487a009c0130d3d003e00180dd001e0e7400c4013805200cc010905e801b0044001800121c20acc10d83e1239a005c00680131be229043e18e1a802700440068003002e1784000812b003e4384159821b07c247341a68013148e37dc57b80290272507c0df86b50cf60c2c66f858302d9004e14f870b05c500360088003002e000410d83e10cb24384159800d18424e34616400d8022309a001c00902e60024001800d017a44e404f40038012000c006c011288d000e004854f001a37d4004854f017a00546a880150012153c07581ad0026000c36e854f01b629d200ac0130012153c05e877b07aa0ad409886bd0062027c00186dd148a232c57a40138012154c2a780bd0ef60f5400990230d7a3b5424784ab18ba29d46a882bf0d59004e1ea853b0012153c009806d002a0d4c57a4015817a027c3bd85530a9e005401587a718ba29d43de829d065d00ae2a98c610dae29da00acee514b22c9a009c0090aa6153c0098ee506c23b52009c009017a027c2a7829b07aa1dec29d801306a604c45a389eb057e02aa009c0bd013e2d043de89e4801b00240098085013a02842a7800d1d3a298414d84d104121ef42838c4d10e23a62006c3df076e0214006809d00ba3b942a780bd005a00ac38f80710dc220cc3de8aae8027153c05e8105002634dc52c80f50e3d004e05e8d6a801300bc6b88011002a36046428d77003a11ec03d8a27001235d45f28f7300d648643a580130dca1a84784801f072a046c14d8efd03ad00260088c85003a01ec5138d7708f600242ba807d039a49844bd804309921aa433e804880133214004801d802235dc00e8ad68013004400a8d811aee35e49118d751ece0264004811a802b321401a8d7500c200dc01c81bf01d600545138ad7003e012c5b690c3004e4cf485c8c8d008a35e200ac011007201840178c85006a35d400a8d7900e6046a01cc02f1ae100de030802f08f635c201ac0111aee15dc64283851ece16dc3ed885300b6010a017c02d1ae600dc6ba802f0f9202440758035008602147728051181500de01a87c902d2010c3bd83d506c20ad435e855d16da0eac7808131274500d60168d73006e360401a8d751ece186430386ce806f00b46b98545070608ec7b383d5281100d6008802d1ae600bc38f8d76805f0f7c06c83f9218500b62aa854d005a35ea00bc0110002086c542936524b607fc42182cd05a6163415388250ba6005a016c0110a9a386401780110aa215340168001043637d4715934326ca30aa017c011018100b62aa854d1af6004400091cd0f99008600881c2802b35d41c28045047606a48048d7c8023004400a401783be1b2a00ac149007a005a008c01500221f644e54011802209d200bc7d9002d006618d8094802f00446ee40158aaa4ae402980110256473414380f2802302bc00880530032005400b80af0022014c056803704362f0c14a92092005005e05780210d0a00440298015002e02b401b92bb0e0215446fc84172412086c2a1829320060c1c266829522f2079c8f08005005a0252010c017015a004401b80150ce61c9401080af00a620246f9802f00be37d2017c0af0022014c00b802f015a005495d87011bde02bc0088053239a28ec6fd80ad02564294870800506ca0acc14980470c7606ac2758068805f00e40e58dee802f004400a8021015e014c0178035239a02b4008803700063c242a88017147e19bc70640178ce61c9420290f9002e019c71040178b72005a01ac0af0022014c01780ad006e005401091cd0d0a154414c8c030ce61c940018f09080a022487c8589099229147158caf02960f240fc402f8022005401080af00a6473401785b9015e004402981af015a00dc0018f090a9a29143378e20805f02b40578011006e15440018f0900a600bc8e681af149219bc712402f802202b401b80031e1202bc02985250b6a0d242a88e2f269a292200bcebd1491005601080af002201bc00b802f01e60e2c029854d007a32bc27590e1002a018a017c02100e2300c008401780d602bc0088053005e005c0b1402f802203140cf402181f2004200ac5f30fa1004601e801515da02bc0088019803e04aa008c01100990056008803d1a1e14f400a8019007a) (q (ReplayFast.packedGroup 4 0x16095800d001211ec016800b001e007c0038005037e2ba2002c02d0016003c05e801f003a086c85290e106ca001400880071bbd00460d7820504ca15fc2d6823f04a645e2002c00f017a00b40058009003e007400983c5214a438429e8007000a003423d83950e521cac3928f29242a1164264848f0786109c84e802500222284a2180e100ee00540df8dde802b003457792d11569004600780bd005a002c004801f003a003423d8013078a0e543958f2908b2123c1e18427000e2e0c574800f017a00b4005801f003a429412a801b000e01e451c400f8002027a006c011000e3782004c009000e376c00880010236008c01687df0015002608180018022074400080090a9e000c6f24009801235ba005cddd000f002c00381f68017004400380030002473410d802d002e4d94005802321c20acc7028a3d18461f0c6f6400b8022024a003c011000600048e6821b0a7a43840fe812b06ca001400f800d000e029c16e800b002643ec00a83c30286039405a800e802b0ef421e80e100c9004e0088001043607f484e86fc801f0044005800300024384006821b03fa14f400380a70256007c15983e1239a15fc29985d303c61bf414a83c5051e400c380800f0de6009c39a400f8e5a4f84010839280170044001800121c2003410d81fd06ca) (ReplayFast.packedGroup 0 0x1013e001400180bd1add)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37406 : (runProg 6 (evenMask 217) (s37406,get4 s37406 0) p37406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h85 h89 h110 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s37406 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4204,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z988 u67 67) u115 115),(R Z6775 u119 119),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1925,Z7315,Z1925,Z1925⟩,⟨Z3075,(R (R Z7655 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z233 65),Z4596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z6867,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u10 Z2152 10),Z7404,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3335,Z7741,Z3335,Z3335⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5000,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1456 96),(R Z6984 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7496,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3560⟩,⟨⟨Z645,Z5979,Z645,Z645⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7106,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2754,(R (R Z7577 u21 21) u85 85),Z2754,Z2754⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1024 116),Z6803,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1969,(R (R Z7333 u21 21) u85 85),Z1969,Z1969⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7678 u21 21) u85 85) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z276,Z4686,Z276,Z276⟩,⟨(R u10 Z1324 10),Z6894,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2212,Z7422,Z2212,Z2212⟩,⟨Z3412,Z7769,Z3412,Z3412⟩⟩,⟨⟨Z519,Z5224,Z519,Z519⟩,⟨Z1519,Z7009,Z1519,Z1519⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7513 u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3619⟩,⟨⟨Z705,(R (R Z6403 u21 21) u85 85),Z705,Z705⟩,⟨Z1760,(R (R Z7124 u89 89) u119 119),Z1760,Z1760⟩,⟨Z2796,Z7596,Z2796,Z2796⟩,Z3875⟩⟩,⟨⟨⟨Z150,Z4438,Z150,Z150⟩,⟨Z1137,(R (R Z6822 u21 21) u85 85),Z1137,Z1137⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7351 u89 89),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u110 Z3190 110),(R Z7695 u89 89),(R u110 Z3190 110),(R u110 Z3190 110)⟩⟩,⟨⟨Z308,Z4811,Z308,Z308⟩,⟨Z1375,Z6945,Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R (R Z7440 u89 89) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3446,Z7795,Z3446,Z3446⟩⟩,⟨⟨Z554,Z5418,Z554,Z554⟩,⟨(R u96 Z1559 96),Z7060,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2554 113),Z7532,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3668⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6569,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7142,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2958,Z7615,Z2958,Z2958⟩,Z4062⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4518,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6844 u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2113,Z7375,Z2113,Z2113⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7714 u89 89) u119 119),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z346,Z4964,Z346,Z346⟩,⟨(R Z1412 u89 89),(R Z6967 u119 119),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u110 Z2328 110),Z7463,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3491,(R Z7827 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5601,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1601 96),Z7087,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 Z2671 116),Z7551,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3752⟩,⟨⟨Z930,Z6738,Z930,Z930⟩,⟨Z1873,(R Z7169 u119 119),Z1873,Z1873⟩,⟨Z2999,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2999,Z2999⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z6785,Z992,Z992⟩,⟨Z1936,Z7319,Z1936,Z1936⟩,⟨Z3082,(R (R Z7659 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z249,Z4610,Z249,Z249⟩,⟨(R u96 Z1247 96),(R Z6879 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,Z7409,Z2170,Z2170⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),Z5037,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1472,(R Z6989 u89 89),Z1472,Z1472⟩,⟨(R u48 Z2402 48),Z7500,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3577⟩,⟨⟨Z657,Z6067,Z657,Z657⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7110 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7581 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4346,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1031 116),(R Z6807 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1978,(R (R Z7338 u21 21) u85 85),Z1978,Z1978⟩,⟨Z3152,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3152,Z3152⟩⟩,⟨⟨Z286,Z4702,Z286,Z286⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6921 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2231,(R (R Z7426 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3420,Z7775,Z3420,Z3420⟩⟩,⟨⟨Z529,Z5241,Z529,Z529⟩,⟨(R u32 Z1531 32),(R Z7018 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2510 113),(R (R Z7518 u89 89) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6453 u21 21) u85 85),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,⟨Z2843,(R Z7601 u119 119),Z2843,Z2843⟩,Z3880⟩⟩,⟨⟨⟨Z161,Z4448,Z161,Z161⟩,⟨Z1141,(R (R Z6827 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u48 Z2039 48),Z7355,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u110 Z3194 110),(R Z7700 u89 89),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z320,Z4908,Z320,Z320⟩,⟨Z1385,Z6949,Z1385,Z1385⟩,⟨Z2295,Z7445,Z2295,Z2295⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩,⟨⟨(R Z562 u67 67),Z5435,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1572,Z7065,Z1572,Z1572⟩,⟨(R u113 Z2558 113),Z7537,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6719 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,(R Z7148 u119 119),Z1822,Z1822⟩,⟨(R (R Z2971 u50 50) u57 57),Z7624,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4080⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4530,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1203 32),Z6851,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2125,Z7382,Z2125,Z2125⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7723 u89 89) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z352 u67 67),Z4980,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2338,Z7471,Z2338,Z2338⟩,⟨Z3500,(R Z7843 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z622,Z5618,Z622,Z622⟩,⟨(R u96 Z1605 96),Z7093,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7561 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3760⟩,⟨⟨Z934,Z6743,Z934,Z934⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7296 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3009,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3009,Z3009⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1014 u52 52),Z6793,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u110 Z1955 110),Z7323,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3105,(R (R Z7664 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z257,Z4628,Z257,Z257⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6883,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2191,Z7413,Z2191,Z2191⟩,⟨Z3375,Z7751,Z3375,Z3375⟩⟩,⟨⟨(R u10 Z472 10),Z5089,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1485,Z6993,Z1485,Z1485⟩,⟨(R u48 Z2406 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3591⟩,⟨⟨Z667,Z6149,Z667,Z667⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7115 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2776,(R Z7586 u89 89),Z2776,Z2776⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,(R Z6814 u119 119),Z1107,Z1107⟩,⟨Z1993,(R (R Z7342 u21 21) u85 85),Z1993,Z1993⟩,⟨Z3156,(R (R Z7686 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z294,Z4732,Z294,Z294⟩,⟨(R (R Z1358 u74 74) u89 89),Z6929,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7431 u21 21) u85 85),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3427,Z7780,Z3427,Z3427⟩⟩,⟨⟨(R Z533 u9 9),Z5250,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1535 32),(R Z7032 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2518 113),Z7523,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨Z748,(R (R Z6463 u21 21) u85 85),Z748,Z748⟩,⟨(R u51 Z1775 51),(R Z7133 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2921 113),Z7605,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3976⟩⟩,⟨⟨⟨Z180,Z4462,Z180,Z180⟩,⟨(R Z1145 u85 85),(R Z6831 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2050 48),Z7361,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3206 u128 128),(R Z7704 u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z326,Z4926,Z326,Z326⟩,⟨Z1403,(R Z6955 u119 119),Z1403,Z1403⟩,⟨Z2312,Z7451,Z2312,Z2312⟩,⟨Z3458,Z7811,Z3458,Z3458⟩⟩,⟨⟨(R u10 Z567 10),Z5439,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1576 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7542 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3703⟩,⟨⟨Z883,(R Z6727 u119 119),Z883,Z883⟩,⟨(R Z1842 u52 52),(R Z7154 u119 119),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2988,(R Z7628 u119 119),Z2988,Z2988⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4546,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1218 32),Z6855,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2133,(R Z7393 u119 119),Z2133,Z2133⟩,⟨Z3319,(R (R Z7728 u89 89) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z377,Z4985,Z377,Z377⟩,⟨(R u32 Z1432 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2347 u111 111),(R Z7485 u119 119),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3528,(R Z7849 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z632,Z5634,Z632,Z632⟩,⟨(R u32 Z1632 32),Z7097,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7568 u21 21) u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3813⟩,⟨⟨(R u51 Z945 51),Z6765,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1911,(R Z7303 u119 119),Z1911,Z1911⟩,⟨Z3032,(R (R Z7645 u21 21) u85 85),Z3032,Z3032⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4276,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z6797,Z1018,Z1018⟩,⟨(R u110 Z1959 110),(R Z7328 u119 119),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3121,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z269 u2 2),Z4660,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u10 Z1313 10),(R Z6890 u89 89),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2204,Z7418,Z2204,Z2204⟩,⟨Z3385,(R Z7763 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5146,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7000,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨Z671,Z6255,Z671,Z671⟩,⟨Z1749,(R Z7119 u89 89),Z1749,Z1749⟩,⟨Z2784,Z7592,Z2784,Z2784⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4416,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1114,Z1114⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7346 u89 89),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨(R Z3181 u46 46),(R Z7690 u89 89),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z298,Z4738,Z298,Z298⟩,⟨Z1371,Z6938,Z1371,Z1371⟩,⟨(R u48 Z2247 48),(R Z7435 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3433,(R Z7791 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z541,Z5266,Z541,Z541⟩,⟨(R u96 Z1549 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7528,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3660⟩,⟨⟨Z767,(R (R Z6481 u21 21) u85 85),Z767,Z767⟩,⟨(R u51 Z1785 51),Z7137,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2933 113),Z7610,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4014⟩⟩,⟨⟨⟨Z184,Z4494,Z184,Z184⟩,⟨(R Z1172 u21 21),(R Z6836 u89 89),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7369,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3235,(R Z7709 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z335,Z4935,Z335,Z335⟩,⟨(R Z1407 u89 89),(R Z6960 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2316 u46 46),Z7456,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3465,Z7815,Z3465,Z3465⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5514,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1581 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u116 Z2666 116),Z7547,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3722⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6734,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1854 116),Z7165,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2995,Z7632,Z2995,Z2995⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z6862,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,(R Z7400 u89 89),Z2144,Z2144⟩,⟨Z3326,Z7734,Z3326,Z3326⟩⟩,⟨⟨Z382,Z4990,Z382,Z382⟩,⟨(R u96 Z1446 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7490 u89 89),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3553⟩,⟨⟨(R Z639 u9 9),Z5728,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1645 96),Z7102,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7573 u21 21) u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3830⟩,⟨⟨Z967,Z6769,Z967,Z967⟩,⟨Z1920,(R Z7309 u89 89),Z1920,Z1920⟩,⟨(R Z3049 u115 115),(R (R Z7650 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4206,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z989,Z6776,Z989,Z989⟩,⟨Z1930,(R Z7316 u119 119),Z1930,Z1930⟩,⟨(R Z3077 u52 52),(R (R (R Z7656 u21 21) u85 85) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z4600,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z6868,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u10 Z2156 10),Z7406,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3337,Z7743,Z3337,Z3337⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5001,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1457 96),(R Z6985 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7497 u119 119),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3561⟩,⟨⟨Z646,(R (R Z5981 u21 21) u85 85),Z646,Z646⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7578 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1025 116),Z6804,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u110 Z1970 110),(R (R Z7334 u21 21) u85 85),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z3132,(R (R Z7679 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z277,Z4688,Z277,Z277⟩,⟨(R u10 Z1327 10),Z6898,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2214,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2214,Z2214⟩,⟨Z3413,(R Z7772 u119 119),Z3413,Z3413⟩⟩,⟨⟨Z520,Z5235,Z520,Z520⟩,⟨(R u32 Z1521 32),(R Z7012 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2507 113),(R Z7514 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u110 Z706 110),Z6413,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1761,(R Z7125 u89 89),Z1761,Z1761⟩,⟨(R u51 Z2804 51),Z7597,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3876⟩⟩,⟨⟨⟨Z158,Z4442,Z158,Z158⟩,⟨Z1138,(R (R Z6824 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u48 Z2032 48),(R Z7352 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3191,(R Z7696 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z309,Z4826,Z309,Z309⟩,⟨Z1376,Z6946,Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R Z7441 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3447,Z7796,Z3447,Z3447⟩⟩,⟨⟨Z557,Z5432,Z557,Z557⟩,⟨(R u96 Z1560 96),Z7061,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2555 113),Z7534,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3670⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6571,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7143,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2959,Z7616,Z2959,Z2959⟩,Z4070⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4520,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6845,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2116,Z7378,Z2116,Z2116⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z7715 u89 89),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R Z347 u67 67),Z4968,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1413,Z6968,Z1413,Z1413⟩,⟨(R u110 Z2329 110),Z7465,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3493,(R Z7828 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z618,Z5602,Z618,Z618⟩,⟨(R u96 Z1602 96),Z7090,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 Z2672 116),(R Z7557 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3756⟩,⟨⟨Z931,Z6739,Z931,Z931⟩,⟨Z1880,Z7170,Z1880,Z1880⟩,⟨Z3006,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3006,Z3006⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,Z6788,Z1001,Z1001⟩,⟨Z1943,(R (R Z7320 u21 21) u85 85),Z1943,Z1943⟩,⟨(R u116 Z3087 116),(R (R Z7660 u21 21) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z251,Z4614,Z251,Z251⟩,⟨Z1255,(R Z6880 u119 119),Z1255,Z1255⟩,⟨(R u110 Z2179 110),Z7410,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3355,Z7747,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z450 65),Z5060,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1473,(R Z6990 u89 89),Z1473,Z1473⟩,⟨(R u48 Z2403 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3578⟩,⟨⟨Z660,(R (R Z6121 u21 21) u85 85),Z660,Z660⟩,⟨Z1712,(R (R Z7111 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2763,(R Z7583 u89 89),Z2763,Z2763⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1034 116),Z6809,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1988,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1988,Z1988⟩,⟨Z3153,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3153,Z3153⟩⟩,⟨⟨Z288,Z4706,Z288,Z288⟩,⟨(R Z1355 u89 89),Z6922,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2235,(R (R Z7427 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩,⟨⟨Z530,Z5242,Z530,Z530⟩,⟨(R u32 Z1532 32),Z7019,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2515 113),(R Z7519 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩,⟨⟨Z724,(R (R Z6455 u21 21) u85 85),Z724,Z724⟩,⟨Z1770,Z7129,Z1770,Z1770⟩,⟨(R Z2866 u52 52),Z7602,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4450,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1142 u85 85),(R (R Z6828 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),Z7357,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u110 Z3201 110),(R (R Z7701 u89 89) u119 119),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z322,Z4909,Z322,Z322⟩,⟨Z1394,Z6951,Z1394,Z1394⟩,⟨Z2306,Z7446,Z2306,Z2306⟩,⟨Z3454,Z7802,Z3454,Z3454⟩⟩,⟨⟨(R Z563 u67 67),Z5436,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1573 32),Z7066,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7538,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3697⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6720 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1825,Z7149,Z1825,Z1825⟩,⟨Z2976,Z7625,Z2976,Z2976⟩,Z4084⟩⟩,⟨⟨⟨Z194,Z4532,Z194,Z194⟩,⟨(R u32 Z1209 32),(R Z6852 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2128,(R Z7388 u119 119),Z2128,Z2128⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7724 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z353,Z4981,Z353,Z353⟩,⟨(R u32 Z1426 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R Z7479 u119 119),Z2339,Z2339⟩,⟨Z3510,(R Z7844 u119 119),Z3510,Z3510⟩⟩,⟨⟨Z626,Z5625,Z626,Z626⟩,⟨(R u96 Z1606 96),Z7094,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7563 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3761⟩,⟨⟨Z936,(R Z6744 u119 119),Z936,Z936⟩,⟨(R (R Z1897 u33 33) u53 53),Z7297,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3018,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3018,Z3018⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1015 u52 52),(R (R Z6794 u21 21) u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1956,Z7324,Z1956,Z1956⟩,⟨Z3108,(R (R Z7665 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z261,Z4642,Z261,Z261⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6886,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2193,Z7414,Z2193,Z2193⟩,⟨Z3378,Z7752,Z3378,Z3378⟩⟩,⟨⟨(R u10 Z478 10),Z5116,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1490 u21 21),Z6994,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2407 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3595⟩,⟨⟨Z668,Z6151,Z668,Z668⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7116 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2781,Z7588,Z2781,Z2781⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z6815,Z1108,Z1108⟩,⟨Z1996,(R Z7343 u89 89),Z1996,Z1996⟩,⟨Z3158,(R (R Z7687 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z295,Z4733,Z295,Z295⟩,⟨Z1360,Z6931,Z1360,Z1360⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7432 u21 21) u85 85),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3428,Z7781,Z3428,Z3428⟩⟩,⟨⟨(R Z534 u9 9),Z5256,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1546 96),Z7035,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2519 113),Z7524,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨Z749,(R (R Z6465 u21 21) u85 85),Z749,Z749⟩,⟨(R u51 Z1782 51),Z7134,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2924 113),Z7607,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3980⟩⟩,⟨⟨⟨Z181,Z4470,Z181,Z181⟩,⟨(R Z1146 u85 85),(R Z6832 u89 89),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2083,Z7362,Z2083,Z2083⟩,⟨Z3211,(R Z7705 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z329,Z4927,Z329,Z329⟩,⟨Z1404,Z6956,Z1404,Z1404⟩,⟨Z2313,Z7452,Z2313,Z2313⟩,⟨Z3460,(R Z7812 u119 119),Z3460,Z3460⟩⟩,⟨⟨(R u10 Z568 10),Z5441,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1578 32),(R Z7078 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7543,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3704⟩,⟨⟨Z894,Z6729,Z894,Z894⟩,⟨(R Z1843 u52 52),Z7155,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2991,(R Z7629 u119 119),Z2991,Z2991⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4548,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z6856,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2134,(R Z7394 u119 119),Z2134,Z2134⟩,⟨Z3321,(R (R Z7729 u89 89) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z378,Z4986,Z378,Z378⟩,⟨(R u96 Z1440 96),(R (R Z6977 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7487,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3536,(R Z7850 u119 119),Z3536,Z3536⟩⟩,⟨⟨Z633,Z5635,Z633,Z633⟩,⟨(R u32 Z1642 32),Z7098,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2712 113),(R (R Z7569 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3816⟩,⟨⟨(R u51 Z946 51),Z6766,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1912,Z7304,Z1912,Z1912⟩,⟨Z3035,(R (R Z7647 u21 21) u85 85),Z3035,Z3035⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1019 116),Z6798,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1960,Z7330,Z1960,Z1960⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7670 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z270 u2 2),Z4666,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u10 Z1315 10),Z6891,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2205,(R Z7419 u119 119),Z2205,Z2205⟩,⟨Z3395,(R Z7764 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5147,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7001,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨(R u10 Z676 10),(R (R Z6301 u21 21) u85 85),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1751,(R Z7120 u89 89),Z1751,Z1751⟩,⟨Z2785,(R Z7593 u119 119),Z2785,Z2785⟩,Z3872⟩⟩,⟨⟨⟨Z141,Z4426,Z141,Z141⟩,⟨(R Z1119 u21 21),(R (R Z6819 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7348 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3182 u46 46),(R Z7692 u89 89),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z299,Z4743,Z299,Z299⟩,⟨Z1372,Z6939,Z1372,Z1372⟩,⟨(R u48 Z2248 48),(R Z7436 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3434,(R Z7792 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z542,Z5267,Z542,Z542⟩,⟨(R u96 Z1556 96),(R Z7057 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7529,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3661⟩,⟨⟨(R Z771 u80 80),(R (R Z6485 u21 21) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1787 u33 33),Z7138,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2936 113),Z7611,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4024⟩⟩,⟨⟨⟨Z185,Z4506,Z185,Z185⟩,⟨(R Z1174 u21 21),(R Z6837 u89 89),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7370,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3236,(R Z7710 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z336,Z4936,Z336,Z336⟩,⟨(R Z1408 u89 89),Z6962,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2319 u46 46),(R Z7457 u119 119),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3467,Z7816,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5588,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1582 32),(R Z7084 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 Z2668 116),(R Z7548 u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3733⟩,⟨⟨Z920,Z6735,Z920,Z920⟩,⟨(R u116 Z1860 116),Z7166,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2996,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2996,Z2996⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4570,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z6864,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u10 Z2145 10),Z7401,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3327,(R Z7737 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z391,Z4992,Z391,Z391⟩,⟨(R u96 Z1450 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u110 Z2385 110) 112),Z7491,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3555⟩,⟨⟨(R Z640 u9 9),Z5733,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1648 96),(R Z7103 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2734,(R (R (R Z7574 u21 21) u85 85) u119 119),Z2734,Z2734⟩,Z3831⟩,⟨⟨(R Z984 u115 115),Z6770,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1922,Z7310,Z1922,Z1922⟩,⟨(R Z3050 u115 115),(R (R Z7651 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4210,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z6777,Z990,Z990⟩,⟨Z1931,Z7317,Z1931,Z1931⟩,⟨(R Z3078 u52 52),(R (R Z7657 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z244 u85 85),Z4602,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z6875,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u110 Z2167 110),(R Z7407 u119 119),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3339,(R Z7744 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5005,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1458 96),(R Z6987 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u110 Z2390 110) 112),Z7498,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3572⟩,⟨⟨Z647,(R (R Z5983 u21 21) u85 85),Z647,Z647⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7108 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7579 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4334,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u116 Z1028 116),Z6805,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1973 u104 104),(R (R Z7335 u21 21) u85 85),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3133,(R (R Z7680 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z284,Z4692,Z284,Z284⟩,⟨Z1348,Z6899,Z1348,Z1348⟩,⟨Z2229,(R (R Z7424 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3417,Z7773,Z3417,Z3417⟩⟩,⟨⟨Z521,Z5236,Z521,Z521⟩,⟨(R u32 Z1522 32),Z7013,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2508 113),(R Z7515 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨(R u110 Z707 110),Z6415,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1762,(R Z7126 u89 89),Z1762,Z1762⟩,⟨(R u51 Z2805 51),Z7598,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3878⟩⟩,⟨⟨⟨Z159,Z4444,Z159,Z159⟩,⟨Z1139,(R (R (R Z6825 u21 21) u85 85) u119 119),Z1139,Z1139⟩,⟨(R u48 Z2035 48),Z7353,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u110 Z3192 110),(R Z7697 u89 89),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z310,Z4831,Z310,Z310⟩,⟨Z1378,(R (R Z6947 u21 21) u85 85),Z1378,Z1378⟩,⟨(R u48 Z2260 48),(R Z7442 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3449,(R Z7799 u119 119),Z3449,Z3449⟩⟩,⟨⟨(R Z559 u67 67),Z5433,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1561 96),Z7063,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2556 113),(R Z7535 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6599,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z7145,Z1818,Z1818⟩,⟨(R (R Z2967 u50 50) u57 57),Z7617,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4072⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4524,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6846,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2121,(R Z7379 u119 119),Z2121,Z2121⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z7716 u89 89),(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R Z348 u67 67),Z4971,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z6969,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u110 Z2330 110),Z7469,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3495,(R Z7829 u119 119),Z3495,Z3495⟩⟩,⟨⟨Z620,Z5603,Z620,Z620⟩,⟨(R u96 Z1603 96),(R Z7091 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2673 116),Z7558,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3758⟩,⟨⟨Z932,Z6740,Z932,Z932⟩,⟨(R (R Z1892 u33 33) u53 53),Z7293,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z3007 51),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4232,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z6789 u119 119),Z1003,Z1003⟩,⟨(R Z1948 u46 46),(R Z7321 u89 89),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z3093 116),(R (R Z7662 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z255,Z4616,Z255,Z255⟩,⟨(R (R Z1275 u9 9) u17 17),Z6881,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7411 u21 21) u85 85),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3359,Z7749,Z3359,Z3359⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5061,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1478,(R Z6991 u89 89),Z1478,Z1478⟩,⟨(R u48 Z2404 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3579⟩,⟨⟨Z665,Z6141,Z665,Z665⟩,⟨Z1723,(R (R Z7113 u21 21) u85 85),Z1723,Z1723⟩,⟨Z2764,(R (R Z7584 u89 89) u119 119),Z2764,Z2764⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4354,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z6810,Z1036,Z1036⟩,⟨Z1989,(R (R Z7340 u21 21) u85 85),Z1989,Z1989⟩,⟨Z3154,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z291,Z4722,Z291,Z291⟩,⟨(R (R Z1356 u74 74) u89 89),Z6927,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7429 u21 21) u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3424,(R Z7778 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨(R u32 Z1533 32),Z7021,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2516 113),(R Z7521 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨Z735,(R (R Z6457 u21 21) u85 85),Z735,Z735⟩,⟨(R u51 Z1771 51),Z7130,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2879 116),Z7603,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3883⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4454,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1143 u85 85),(R Z6829 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2045 48),(R Z7358 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3202,(R Z7702 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z323,Z4923,Z323,Z323⟩,⟨Z1395,Z6952,Z1395,Z1395⟩,⟨Z2307,(R Z7449 u119 119),Z2307,Z2307⟩,⟨Z3455,(R Z7808 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R Z564 u67 67),Z5437,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1574 32),Z7068,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7539,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z7150,Z1831,Z1831⟩,⟨Z2984,Z7626,Z2984,Z2984⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z6853,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2130,Z7389,Z2130,Z2130⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7725 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z354,Z4982,Z354,Z354⟩,⟨(R u32 Z1430 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,Z7482,Z2340,Z2340⟩,⟨Z3512,(R Z7845 u119 119),Z3512,Z3512⟩⟩,⟨⟨Z627,Z5632,Z627,Z627⟩,⟨(R u96 Z1607 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7565,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3763⟩,⟨⟨Z941,Z6745,Z941,Z941⟩,⟨Z1900,Z7299,Z1900,Z1900⟩,⟨(R u51 Z3019 51),(R (R Z7643 u21 21) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4262,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,(R Z6795 u89 89),Z1016,Z1016⟩,⟨Z1957,Z7325,Z1957,Z1957⟩,⟨Z3109,(R (R Z7666 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z262,Z4652,Z262,Z262⟩,⟨Z1307,Z6888,Z1307,Z1307⟩,⟨Z2202,Z7415,Z2202,Z2202⟩,⟨Z3380,Z7753,Z3380,Z3380⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5122,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1502,(R Z6997 u119 119),Z1502,Z1502⟩,⟨(R u48 Z2408 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3613⟩,⟨⟨Z669,(R (R Z6245 u21 21) u85 85),Z669,Z669⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7117 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2782,Z7589,Z2782,Z2782⟩,Z3869⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4392,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1112,Z6816,Z1112,Z1112⟩,⟨Z2001,(R Z7344 u89 89),Z2001,Z2001⟩,⟨Z3163,(R Z7688 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z296,Z4734,Z296,Z296⟩,⟨Z1362,(R (R Z6934 u21 21) u85 85),Z1362,Z1362⟩,⟨(R Z2241 u111 111),(R (R Z7433 u21 21) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3430,(R Z7787 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R Z536 u9 9),Z5262,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1547 96),Z7054,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R u113 Z2521 113) u115 115),Z7526,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3651⟩,⟨⟨Z761,(R (R (R Z6477 u21 21) u85 85) u119 119),Z761,Z761⟩,⟨Z1783,Z7135,Z1783,Z1783⟩,⟨(R u113 Z2927 113),(R Z7608 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3988⟩⟩,⟨⟨⟨Z182,Z4478,Z182,Z182⟩,⟨Z1148,(R Z6834 u89 89),Z1148,Z1148⟩,⟨Z2084,(R Z7366 u119 119),Z2084,Z2084⟩,⟨Z3222,(R Z7707 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z330,Z4929,Z330,Z330⟩,⟨Z1405,Z6957,Z1405,Z1405⟩,⟨Z2314,Z7453,Z2314,Z2314⟩,⟨Z3462,(R Z7813 u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u10 Z569 10),Z5442,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1579 32),Z7079,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7544,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3706⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6732,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1847 116),(R Z7163 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2993,Z7630,Z2993,Z2993⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4550,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1224,(R Z6859 u119 119),Z1224,Z1224⟩,⟨Z2135,Z7398,Z2135,Z2135⟩,⟨Z3323,(R Z7730 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z379,Z4988,Z379,Z379⟩,⟨(R u96 Z1444 96),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7488,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3540,(R Z7851 u119 119),Z3540,Z3540⟩⟩,⟨⟨Z634,Z5636,Z634,Z634⟩,⟨(R u96 Z1643 96),Z7099,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2713 113),(R (R Z7570 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩,⟨⟨(R u51 Z956 51),(R (R Z6767 u21 21) u85 85),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1918,Z7307,Z1918,Z1918⟩,⟨(R Z3046 u115 115),(R (R (R Z7648 u21 21) u85 85) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,Z6801,Z1021,Z1021⟩,⟨(R u110 Z1967 110),Z7331,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z3128 u57 57),(R (R Z7671 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z272 u2 2),Z4668,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1316,Z6892,Z1316,Z1316⟩,⟨Z2209,Z7420,Z2209,Z2209⟩,⟨Z3397,(R Z7765 u119 119),Z3397,Z3397⟩⟩,⟨⟨Z512,Z5186,Z512,Z512⟩,⟨(R (R Z1517 u85 85) u89 89),Z7002,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2427,(R (R Z7511 u21 21) u85 85),Z2427,Z2427⟩,Z3617⟩,⟨⟨(R u10 Z677 10),(R (R Z6353 u21 21) u85 85),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1756,(R Z7121 u89 89),Z1756,Z1756⟩,⟨Z2786,Z7594,Z2786,Z2786⟩,Z3873⟩⟩,⟨⟨⟨Z146,Z4430,Z146,Z146⟩,⟨Z1133,(R (R Z6820 u21 21) u85 85),Z1133,Z1133⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R Z7349 u89 89) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R Z3184 u46 46),(R (R Z7693 u89 89) u119 119),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z300,Z4744,Z300,Z300⟩,⟨Z1373,Z6941,Z1373,Z1373⟩,⟨(R u48 Z2249 48),(R Z7437 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3443,(R Z7793 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z545,Z5306,Z545,Z545⟩,⟨(R u96 Z1557 96),Z7058,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7530,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3665⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z6489 u21 21) u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1796,Z7140,Z1796,Z1796⟩,⟨(R Z2942 u89 89),Z7613,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4028⟩⟩,⟨⟨⟨Z186,Z4508,Z186,Z186⟩,⟨Z1180,(R Z6838 u89 89),Z1180,Z1180⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7373 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3250,(R Z7711 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z341,Z4953,Z341,Z341⟩,⟨(R Z1409 u89 89),Z6963,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u110 Z2326 110),Z7460,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3488,(R Z7823 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5591,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1599 96),Z7085,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 Z2669 116),Z7549,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3735⟩,⟨⟨Z921,(R (R Z6736 u21 21) u85 85),Z921,Z921⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7167 u119 119),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2997,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2997,Z2997⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),(R Z6865 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u10 Z2146 10),Z7402,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3328,Z7738,Z3328,Z3328⟩⟩,⟨⟨(R Z400 u80 80),Z4994,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1451 96),(R Z6982 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7492,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3557⟩,⟨⟨(R Z643 u9 9),Z5745,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),Z7104,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2748,(R (R Z7575 u21 21) u85 85),Z2748,Z2748⟩,Z3842⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6771,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1923,Z7312,Z1923,Z1923⟩,⟨(R Z3051 u115 115),(R (R Z7652 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z6781 u21 21) u85 85),Z991,Z991⟩,⟨Z1934,Z7318,Z1934,Z1934⟩,⟨(R u116 Z3080 116),(R (R Z7658 u21 21) u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z247,Z4606,Z247,Z247⟩,⟨(R u96 Z1245 96),(R Z6878 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u110 Z2168 110),Z7408,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z443 65),Z5011,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1466,(R (R Z6988 u89 89) u119 119),Z1466,Z1466⟩,⟨(R u110 Z2399 110),Z7499,(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3575⟩,⟨⟨Z656,(R (R Z6053 u21 21) u85 85),Z656,Z656⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7109 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7580 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4342,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1030 116),(R (R Z6806 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1977,(R (R Z7336 u21 21) u85 85),Z1977,Z1977⟩,⟨Z3146,(R (R Z7681 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z285,Z4698,Z285,Z285⟩,⟨Z1351,(R (R Z6920 u21 21) u85 85),Z1351,Z1351⟩,⟨Z2230,(R (R Z7425 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3418,Z7774,Z3418,Z3418⟩⟩,⟨⟨Z522,Z5240,Z522,Z522⟩,⟨(R u32 Z1523 32),Z7014,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2509 113),(R Z7517 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩,⟨⟨(R u110 Z717 110),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1763,(R Z7127 u89 89),Z1763,Z1763⟩,⟨Z2840,Z7600,Z2840,Z2840⟩,Z3879⟩⟩,⟨⟨⟨Z160,Z4446,Z160,Z160⟩,⟨Z1140,(R (R Z6826 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u48 Z2038 48),Z7354,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3193,(R Z7698 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z315,Z4904,Z315,Z315⟩,⟨Z1380,(R Z6948 u89 89),Z1380,Z1380⟩,⟨(R u48 Z2261 48),(R Z7443 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3451,Z7800,Z3451,Z3451⟩⟩,⟨⟨(R Z560 u67 67),Z5434,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1570,(R Z7064 u119 119),Z1570,Z1570⟩,⟨(R u113 Z2557 113),Z7536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6643,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,Z7147,Z1819,Z1819⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7623 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4078⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4526,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6847,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2122,Z7380,Z2122,Z2122⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7717 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z349 u67 67),Z4979,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z6970,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u110 Z2331 110),(R Z7470 u119 119),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3496,Z7831,Z3496,Z3496⟩⟩,⟨⟨Z621,Z5610,Z621,Z621⟩,⟨(R u96 Z1604 96),Z7092,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2674 116),Z7559,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3759⟩,⟨⟨Z933,Z6741,Z933,Z933⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7295 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z3008 51),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4234,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1013 u52 52),Z6792,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1949 u46 46),Z7322,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7663 u21 21) u85 85) u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z256,Z4618,Z256,Z256⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6882,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R Z7412 u89 89),Z2189,Z2189⟩,⟨Z3372,(R Z7750 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u10 Z471 10),Z5072,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1479,Z6992,Z1479,Z1479⟩,⟨(R u48 Z2405 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩,⟨⟨Z666,Z6143,Z666,Z666⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7114 u21 21) u85 85) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2775,(R Z7585 u89 89),Z2775,Z2775⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4358,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z6813,Z1095,Z1095⟩,⟨Z1990,(R (R Z7341 u21 21) u85 85),Z1990,Z1990⟩,⟨Z3155,(R (R Z7685 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z293,Z4730,Z293,Z293⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6928 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R Z7430 u21 21) u85 85) u119 119),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3425,Z7779,Z3425,Z3425⟩⟩,⟨⟨Z532,Z5248,Z532,Z532⟩,⟨(R u32 Z1534 32),(R Z7031 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2517 113),Z7522,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩,⟨⟨Z747,(R (R Z6461 u21 21) u85 85),Z747,Z747⟩,⟨(R u51 Z1773 51),Z7132,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7604,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z3885⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4458,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1144 u85 85),(R Z6830 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2048 48),Z7359,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u110 Z3203 110),(R Z7703 u89 89),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z325,Z4924,Z325,Z325⟩,⟨Z1396,Z6954,Z1396,Z1396⟩,⟨Z2310,Z7450,Z2310,Z2310⟩,⟨Z3456,Z7809,Z3456,Z3456⟩⟩,⟨⟨Z565,Z5438,Z565,Z565⟩,⟨(R u32 Z1575 32),Z7069,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7541,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6726,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z7153,Z1833,Z1833⟩,⟨Z2985,(R Z7627 u119 119),Z2985,Z2985⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4536,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z6854,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2131,Z7390,Z2131,Z2131⟩,⟨Z3317,(R (R Z7727 u89 89) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z375,Z4984,Z375,Z375⟩,⟨(R u32 Z1431 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,(R Z7484 u119 119),Z2341,Z2341⟩,⟨Z3515,Z7847,Z3515,Z3515⟩⟩,⟨⟨Z628,Z5633,Z628,Z628⟩,⟨(R u96 Z1608 96),(R Z7096 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3764⟩,⟨⟨Z944,Z6746,Z944,Z944⟩,⟨Z1901,Z7302,Z1901,Z1901⟩,⟨Z3031,(R (R Z7644 u21 21) u85 85),Z3031,Z3031⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4270,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1017,Z6796,Z1017,Z1017⟩,⟨(R u110 Z1958 110),Z7327,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3115,(R (R Z7668 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z267,Z4654,Z267,Z267⟩,⟨(R u10 Z1310 10),(R (R Z6889 u21 21) u85 85),(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2203,Z7416,Z2203,Z2203⟩,⟨Z3384,Z7760,Z3384,Z3384⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5125,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1508,Z6999,Z1508,Z1508⟩,⟨(R u48 Z2409 48),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨Z670,Z6253,Z670,Z670⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7118 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2783,Z7590,Z2783,Z2783⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4400,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,Z6817,Z1113,Z1113⟩,⟨Z2016,(R Z7345 u89 89),Z2016,Z2016⟩,⟨(R Z3179 u46 46),(R Z7689 u89 89),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z297,Z4737,Z297,Z297⟩,⟨Z1363,(R Z6935 u89 89),Z1363,Z1363⟩,⟨(R u48 Z2243 48),(R Z7434 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3432,Z7790,Z3432,Z3432⟩⟩,⟨⟨(R Z538 u9 9),Z5263,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1548 96),Z7055,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7527 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3656⟩,⟨⟨Z764,(R (R (R Z6479 u21 21) u85 85) u119 119),Z764,Z764⟩,⟨(R u51 Z1784 51),Z7136,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u113 Z2930 113),Z7609,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3990⟩⟩,⟨⟨⟨Z183,Z4492,Z183,Z183⟩,⟨Z1167,(R (R Z6835 u89 89) u119 119),Z1167,Z1167⟩,⟨(R (R Z2105 u9 9) u33 33),Z7368,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3234,(R (R Z7708 u89 89) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z334,Z4930,Z334,Z334⟩,⟨Z1406,(R (R Z6959 u21 21) u85 85),Z1406,Z1406⟩,⟨Z2315,Z7454,Z2315,Z2315⟩,⟨Z3464,(R Z7814 u119 119),Z3464,Z3464⟩⟩,⟨⟨Z590,Z5459,Z590,Z590⟩,⟨(R u32 Z1580 32),Z7082,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 Z2665 116),Z7545,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3716⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6733,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z7164,Z1848,Z1848⟩,⟨Z2994,Z7631,Z2994,Z2994⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4564,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1229 96),Z6861,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z7399 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3325,Z7733,Z3325,Z3325⟩⟩,⟨⟨Z380,Z4989,Z380,Z380⟩,⟨(R u96 Z1445 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R Z7489 u21 21) u85 85),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3546⟩,⟨⟨Z638,Z5637,Z638,Z638⟩,⟨(R u96 Z1644 96),Z7100,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2724 113),(R (R Z7571 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3823⟩,⟨⟨(R Z957 u17 17),(R Z6768 u89 89),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1919,(R (R Z7308 u21 21) u85 85),Z1919,Z1919⟩,⟨(R Z3047 u115 115),(R (R Z7649 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1022 116),(R Z6802 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u110 Z1968 110),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7672 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z275,Z4674,Z275,Z275⟩,⟨(R u10 Z1317 10),Z6893,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2211,Z7421,Z2211,Z2211⟩,⟨Z3399,Z7766,Z3399,Z3399⟩⟩,⟨⟨Z518,Z5209,Z518,Z518⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7005 u119 119),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2460 48),(R Z7512 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3618⟩,⟨⟨(R Z695 u46 46),(R (R Z6401 u21 21) u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1759,(R Z7123 u89 89),Z1759,Z1759⟩,⟨(R u51 Z2792 51),Z7595,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3874⟩⟩,⟨⟨⟨Z149,Z4434,Z149,Z149⟩,⟨Z1134,(R (R Z6821 u21 21) u85 85),Z1134,Z1134⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7350 u89 89),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z3189,(R Z7694 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z302,Z4800,Z302,Z302⟩,⟨Z1374,Z6943,Z1374,Z1374⟩,⟨(R u48 Z2253 48),(R Z7439 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3445,Z7794,Z3445,Z3445⟩⟩,⟨⟨Z548,Z5314,Z548,Z548⟩,⟨(R u96 Z1558 96),Z7059,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2553 113),Z7531,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3666⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z6491 u21 21) u85 85),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7141 u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2946,(R Z7614 u119 119),Z2946,Z2946⟩,Z4050⟩⟩,⟨⟨⟨Z187,Z4516,Z187,Z187⟩,⟨Z1191,Z6840,Z1191,Z1191⟩,⟨Z2110,Z7374,Z2110,Z2110⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z7713 u89 89),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z342,Z4959,Z342,Z342⟩,⟨(R Z1410 u89 89),Z6966,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u110 Z2327 110),Z7461,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3489,Z7824,Z3489,Z3489⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5592,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1600 96),Z7086,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 Z2670 116),Z7550,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3739⟩,⟨⟨Z923,(R Z6737 u89 89),Z923,Z923⟩,⟨Z1871,(R Z7168 u119 119),Z1871,Z1871⟩,⟨Z2998,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2998,Z2998⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4594,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z6866,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u10 Z2151 10),Z7403,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4996,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1452 96),(R Z6983 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u110 Z2387 110) 112),Z7493,(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3559⟩,⟨⟨(R Z644 u9 9),Z5746,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1652 96),Z7105,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,(R (R Z7576 u21 21) u85 85),Z2749,Z2749⟩,Z3847⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6772,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1924,Z7313,Z1924,Z1924⟩,⟨Z3052,(R (R Z7653 u21 21) u85 85),Z3052,Z3052⟩,Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37406 ok37406)
