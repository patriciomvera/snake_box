import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41492 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3326259) (lf 127550328487972) (lf 1335435)) (node (lf 59926403915789) (lf 819754099167117364) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8043618180232095678508) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 76974940848136) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 3195235) (lf 9003056034351061729318) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 981896882039767116) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272185396) (lf 9127690248) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1269787) (lf 918823943845543952) (lf 13154222148) (lf 1269787)) (node (lf 1126004373065261210) (lf 9371864802941729341456) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 141296773971982) (lf 14564270233) (lf 14564270233)) (node (lf 68727732002875) (lf 9224254819355742208012) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319065) (lf 878304192522305566) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 9150566931048665137180) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 141302814277682) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 9003056021156922195982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109961364504713) (lf 3506497) (lf 107759387836452) (lf 109961364504713)) (node (lf 11879702671) (lf 1135006073083625524) (lf 11879702671) (lf 11879702671)) (node (lf 51132458688581) (lf 9298086849239174463532) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 693629112224530440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 13288128554) (lf 82209907429036952849072136)) (node (lf 12819292327) (lf 1144030864524427348) (lf 12819292327) (lf 12819292327)) (node (lf 14027399313) (lf 9298140910026889052236) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 9076437672385918910476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120409073885339) (lf 878296495538143256) (lf 9076843028238220197958) (lf 120409073885339)) (node (lf 12685107357) (lf 6862900447727854010392) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051466) (lf 10335821850) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9372081034555501134010) (lf 1107962482066817036) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 95668787273890) (lf 900812295390167080) (lf 95668787273890) (lf 95668787273890)) (node (lf 117111747322053) (lf 9150566932148176764958) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1157559257807093828) (lf 1810649) (lf 1810649)) (node (lf 3211535) (lf 84665751126042) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1207006484530069517) (lf 3539273) (lf 1108013059601661988) (lf 1207006484530069517)) (node (lf 7583703057) (lf 1144021519950659638) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084542638) (lf 747672308289945608) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 12147990681) (lf 3506553) (lf 891820483057057842) (lf 12147990681)) (node (lf 12416639145) (lf 1144052854756982908) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 639585916092006408) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 76973061996556) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345243) (lf 1080953530968047640) (lf 16778215532) (lf 14832345243)) (node (lf 8523341879) (lf 7527028272577902870556) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1056804) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 1098956382188896270) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 89464347826477860678582308) (lf 810742501865848876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117661167575234) (lf 9297996775047603634216) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990891) (lf 111057922768929) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 107762474844186) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171471) (lf 3424599) (lf 7453367402570055188518) (lf 1171471)) (node (lf 7717953587) (lf 927851485340483656) (lf 7717953587) (lf 7717953587)) (node (lf 14027448519) (lf 9371873831031705026614) (lf 14027448519) (lf 14027448519)) (node (lf 8255365235) (lf 882780298319118344) (lf 8255365235) (lf 8255365235))) (node (node (lf 14362787992) (lf 3473791) (lf 15570108466) (lf 14362787992)) (node (lf 67624193450035) (lf 7526983229984559317008) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 76974471331852) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 1044912086343565324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671579279) (lf 918823944650850332) (lf 10671579279) (lf 10671579279)) (node (lf 516129) (lf 8043618171436002656284) (lf 516129) (lf 516129)) (node (lf 6376087583) (lf 141300398063658) (lf 6376087583) (lf 6376087583)) (node (lf 17114816735) (lf 107761669537806) (lf 17114816735) (lf 17114816735))) (node (node (lf 32438747504683) (lf 1135001675037114412) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 7600842279266732589100) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 17249026170) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326245) (lf 137449289236506) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 22541666230281) (lf 3473717) (lf 108856349179940) (lf 22541666230281)) (node (lf 103365905588364) (lf 918833290969448500) (lf 103365905588364) (lf 103365905588364)) (node (lf 1486246157188956235) (lf 9150485875051465343020) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266891) (lf 639585916293333000) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837190414786698) (lf 3342691) (lf 108856349179946) (lf 927837190414786698)) (node (lf 1499191) (lf 1144026466477916236) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 7600977402648716738632) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028069) (lf 1044909887589253128) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959660571) (lf 963859940119330832) (lf 1044942872938086468) (lf 3959660571)) (node (lf 4094124085) (lf 6346382606463792283672) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 141296774512654) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243630651) (lf 909804097791148044) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 160531650773029) (lf 954852741804097566) (lf 160531650773029) (lf 160531650773029)) (node (lf 1450145) (lf 9372026939125384740892) (lf 1450145) (lf 1450145)) (node (lf 1056863) (lf 137447141163041) (lf 1056863) (lf 1056863)) (node (lf 3482023) (lf 1125977980356362254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 108858899480612) (lf 9597722763)) (node (lf 12819226767) (lf 837769597188259894) (lf 12819226767) (lf 12819226767)) (node (lf 51132458688525) (lf 9371900847131911159852) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314407980) (lf 747672307484622856) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697059469) (lf 3195253) (lf 111057922768938) (lf 114908697059469)) (node (lf 1515577) (lf 1135024764781297750) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 9372026971011221946454) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440377431) (lf 7305604284502109274124) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 837756402579759242) (lf 819744752580083736) (lf 134153975529546) (lf 837756402579759242)) (node (lf 16980091061) (lf 9297870665461944008728) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867820175514) (lf 91262015537185) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2072701) (lf 693632411296284686) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 927833893154439208) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026932878649893058) (lf 9372026940224896368670) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1777873) (lf 13288128545) (lf 1777873) (lf 1777873)) (node (lf 3408145) (lf 84669643440154) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112709673787531) (lf 3293515) (lf 882796790993469478) (lf 112709673787531)) (node (lf 16174686383) (lf 927843788759089210) (lf 16174686383) (lf 16174686383)) (node (lf 936861435992506508) (lf 9371783757939645825076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577380161132188991536) (lf 91268592222216) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12080873624) (lf 3244411) (lf 107759387836466) (lf 12080873624)) (node (lf 12416622745) (lf 6346364587667236257808) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822150) (lf 1157532865501102088) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050661371822262) (lf 747674507313201164) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14832345229) (lf 1144003925751349272) (lf 1099005860212736104) (lf 14832345229)) (node (lf 12819325111) (lf 6862963500321660567580) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 17247862820) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 9224119712466432475150) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104984289447) (lf 900814494413422636) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 7822338313941447966760) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 1157562556744679498) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 108861986488346) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863667727) (lf 3391835) (lf 9076680881059448520742) (lf 43433863667727)) (node (lf 7718002739) (lf 963880284506996808) (lf 7718002739) (lf 7718002739)) (node (lf 13893198023) (lf 8043681238323460374586) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 1044909887320375304) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056276323049480) (lf 878285499884830736) (lf 16778215474) (lf 1261056276323049480)) (node (lf 32439015923739) (lf 8043537100045640073232) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 882794047046451212) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 882782497342373900) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 981874339434151964) (lf 122606218076303) (lf 122606218076303)) (node (lf 466993) (lf 9371783744745506291740) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 2105386) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099733975230) (lf 108861181181966) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1342130966965370923) (lf 837765199141748782) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912455598217) (lf 7600869300864496861228) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 141303619682412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 91262283989028) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1188989885655154697) (lf 3391803) (lf 7248166948) (lf 1188989885655154697)) (node (lf 26941189349415) (lf 954862087988478004) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634058124478226456770) (lf 7822338316140471222316) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 7231763262812585050120) (lf 1925323) (lf 1925323))) (node (node (lf 9346855575561) (lf 3178861) (lf 7248166954) (lf 9346855575561)) (node (lf 65425170161715) (lf 1117005968225271886) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448525) (lf 8855365006862502707272) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205941) (lf 639588115316588556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107160603) (lf 1134996725959720976) (lf 9224471022924181962820) (lf 6107160603)) (node (lf 4094074925) (lf 7526974227183351070744) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 141297579229210) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140459) (lf 9396125708) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1368103) (lf 1116982328389730334) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8043618172535514284062) (lf 1614019) (lf 1614019)) (node (lf 729121) (lf 1157536168062566468) (lf 729121) (lf 729121)) (node (lf 3178761) (lf 84669643391002) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624270987) (lf 3342661) (lf 1126010965704917028) (lf 13624270987)) (node (lf 3288719401) (lf 954863187500105782) (lf 3288719401) (lf 3288719401)) (node (lf 51132458639373) (lf 9372026947921477763116) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175161551) (lf 891787497707962376) (lf 16175161551) (lf 16175161551))) (node (node (lf 97316510998665) (lf 3252619) (lf 16375513130) (lf 97316510998665)) (node (lf 8120639543) (lf 1135026963804553306) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 9372063002007264231514) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975260759) (lf 747674506507878412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 981886983952621706) (lf 918823944382414872) (lf 1098989367538319434) (lf 981886983952621706)) (node (lf 9298010295745849426076) (lf 8043618169236979400728) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 17247322148) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 9076491716680959082510) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663433) (lf 981877088682983464) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 8043555127638289121320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289)) (node (lf 3522833) (lf 891797393312727066) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112710479126669) (lf 3359055) (lf 91266713206822) (lf 112710479126669)) (node (lf 11879653521) (lf 981891933633462330) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 9371864822732938641460) (lf 1695823) (lf 1695823)) (node (lf 16175145169) (lf 9224119709167897591816) (lf 16175145169) (lf 16175145169))) (node (node (lf 14228553884) (lf 3441021) (lf 13288128562) (lf 14228553884)) (node (lf 16711622809) (lf 6346382602065745772560) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9127862280) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 8560036924712169029644) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 783715955829489692) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 6715398554930970476572) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 141298384584742) (lf 16980353229) (lf 16980353229)) (node (lf 69827243728991) (lf 1044913185855193102) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 128104984289417) (lf 927836092177694764) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 9371873823335123632168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 16375513121) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 909811794372542490) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1216014783430770703) (lf 3375457) (lf 111061815083046) (lf 1216014783430770703)) (node (lf 33538661834789) (lf 1117002669690388552) (lf 33538661834789) (lf 33538661834789)) (node (lf 14966972615) (lf 9298077849736501100602) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867123) (lf 8560172030501967134728) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253513) (lf 756694357259911184) (lf 1126034055449444402) (lf 1253513)) (node (lf 94905178124558541550665770) (lf 7527055287578597376016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384981) (lf 17248124940) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 76973062111244) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 1144003926019784732) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 141303619682346) (lf 14967070927) (lf 14967070927)) (node (lf 1056889) (lf 111060204470286) (lf 1056889) (lf 1056889))) (node (node (lf 59926672416811) (lf 927837191689322542) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 9297969755648862617644) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 5239505895649074839560) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 1044926379994693668) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 110511187435657) (lf 3375425) (lf 891820483057057828) (lf 110511187435657)) (node (lf 11142112670088899674126) (lf 981891933230809140) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 8634058124478159274122) (lf 9298077842039919706156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 8559928836122088685576) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361898505) (lf 3375473) (lf 909834881834975274) (lf 44531361898505)) (node (lf 11437512784544570728498) (lf 981901277938794580) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027432137) (lf 9372026963314640552008) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 78074720927756) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 102815008792731) (lf 734173610880778264) (lf 134153707094086) (lf 102815008792731)) (node (lf 8389107757) (lf 6198817661073102192664) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 909811792090505242) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578857179) (lf 1044912086612508684) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 161631833489447) (lf 783718705078321192) (lf 161631833489447) (lf 161631833489447)) (node (lf 46734412161093) (lf 9371783745845017919518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 17248583748) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 747682203894595610) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143965709) (lf 3260743) (lf 16509747236) (lf 42333143965709)) (node (lf 3288702993) (lf 1116992774085738550) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 9371756733043346669614) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114456239) (lf 74774038741000) (lf 17114456239) (lf 17114456239))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 1099005860212703274) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 1144046257687216240) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 141300398063649) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086666477846582) (lf 891789696731217932) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 85837127663781805736280076) (lf 954852741401444376) (lf 135255500439656) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 8043492070646436053020) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 141300532297764) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 891790796242845710) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338833158153) (lf 1134999476013858856) (lf 31338833158153) (lf 31338833158153)) (node (lf 179226167328839) (lf 9371756729744811786280) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925349) (lf 13556596769) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 1098962979258777626) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918820095555379338) (lf 3391829) (lf 1044926379994791974) (lf 918820095555379338)) (node (lf 32439284441139) (lf 1135014320964337722) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423588720623630) (lf 9372026952319524274228) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1990771) (lf 909801896485928968) (lf 1990771) (lf 1990771))) (node (node (lf 14429905055) (lf 3359103) (lf 13556596786) (lf 14429905055)) (node (lf 33539064422427) (lf 9371648630159615164432) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568621101254) (lf 693631310643806220) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 113643749955257345633878072) (lf 882782497342308364) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551960966121102983182) (lf 878301993364799516) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 17114325167) (lf 7600869292068403839004) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1044926379994693665) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 1044913185855258638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1044931881915957384) (lf 981879287706239020) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455614661) (lf 9372026945722454507560) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 16509747233) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 127553684439066) (lf 3195173) (lf 3195173)))) (node (node (node (lf 96217938927759) (lf 3490145) (lf 134151559610406) (lf 96217938927759)) (node (lf 64325524299813) (lf 927853684363739212) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 8855419042361449857082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 891787500258377736) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563877001) (lf 819744752043212816) (lf 111063828348996) (lf 14563877001)) (node (lf 138001528610971) (lf 7600896307069098344464) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 1157559254048997388) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 7453367388276404027404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 810737553727979550) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 8043735265026314502172) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 409633) (lf 17114587351) (lf 17114587351)) (node (lf 2105593) (lf 134149948997646) (lf 2105593) (lf 2105593))) (node (node (lf 59927477723179) (lf 1080959579020197934) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 7527109346167288709164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621449384) (lf 630578717978099720) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326251) (lf 107756703268900) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1597579) (lf 3375413) (lf 7248101412) (lf 1597579)) (node (lf 103365905588364) (lf 837768497676632116) (lf 103365905588364) (lf 103365905588364)) (node (lf 50033081294923) (lf 8855274919476792344620) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255283307) (lf 8559919828922833928200) (lf 8255283307) (lf 8255283307))) (node (node (lf 113811198828687) (lf 3228003) (lf 9076843010646034153510) (lf 113811198828687)) (node (lf 16443187381) (lf 1080976071694614604) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 9372026955618059157562) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781667380) (lf 134149546344456) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080612379) (lf 918841536031588368) (lf 134153572876356) (lf 2080612379)) (node (lf 137451571470490) (lf 8043708236831480463376) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711884953) (lf 9529729038) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 108861046964236) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 900809546275553310) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 9298140883638609985564) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 17247862834) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 9076842997451894620174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438246537) (lf 3522881) (lf 1098986069003108388) (lf 109962438246537)) (node (lf 105015105872015) (lf 1135014320561684532) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 9371873825534146887724) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 7305604282303086018568) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 108858899480618) (lf 82209907429036952849055752)) (node (lf 16577454263) (lf 981902377450422358) (lf 16577454263) (lf 16577454263)) (node (lf 16174948497) (lf 9372026965513663807564) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 693631310845132812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 102815008776331) (lf 783715955561054232) (lf 1126008766681940038) (lf 102815008776331)) (node (lf 16980091067) (lf 7379409281792660979736) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253801626) (lf 17248239642) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 9372081034554964132026) (lf 1125976880844734476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100066833784994) (lf 900827139132686376) (lf 100066833784994) (lf 100066833784994)) (node (lf 125908377215173) (lf 9298140884738121613342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 1157560357318737988) (lf 1810641) (lf 1810641)) (node (lf 3244303) (lf 882790193923702810) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006484530167821) (lf 3162443) (lf 134148204101668) (lf 1207006484530167821)) (node (lf 11879702701) (lf 900822190994817082) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 7527109350565335220276) (lf 121509793800333) (lf 121509793800333)) (node (lf 139653681889454) (lf 7231871349203642138632) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 14295474329) (lf 3539321) (lf 909834881834975282) (lf 14295474329)) (node (lf 12416639129) (lf 1144052856904466556) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 74769206878216) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775308983) (lf 1098955282677268492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386186381) (lf 1116982327987077144) (lf 135256305746036) (lf 103914386186381)) (node (lf 4228243487) (lf 7600815248872875294748) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 2105380) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245757) (lf 7453232281387094294542) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 89464347826477860678582280) (lf 878300894926897196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661570228418) (lf 9371783751342576058408) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925315) (lf 141300801044554) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 882790196608270362) (lf 3440925) (lf 3440925)))) (node (node (node (lf 25840603766799) (lf 3473751) (lf 107763280150566) (lf 25840603766799)) (node (lf 3959873587) (lf 954873083104755784) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 9371927874227233570870) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896947) (lf 891787497708077064) (lf 7986896947) (lf 7986896947))) (node (node (lf 14362787998) (lf 3506559) (lf 884786) (lf 14362787998)) (node (lf 34638576050203) (lf 7822131135164449013776) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 141296639754252) (lf 5973401625) (lf 5973401625)) (node (lf 136905775456441) (lf 76973062045708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095707) (lf 927831143905607708) (lf 12819095707) (lf 12819095707)) (node (lf 1056831) (lf 8855274910680699322396) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 141300532297770) (lf 6376054863) (lf 6376054863)) (node (lf 17114816703) (lf 882783599538503694) (lf 17114816703) (lf 17114816703))) (node (node (lf 1342104577880981547) (lf 1144008874291871788) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614601) (lf 9371729710346070769708) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 141302814310504) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162407) (lf 1098962979259252762) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 40133852274697) (lf 3359031) (lf 111055640870948) (lf 40133852274697)) (node (lf 12617883788) (lf 918841538447507508) (lf 12617883788) (lf 12617883788)) (node (lf 1486246157188972619) (lf 9298059827641410191404) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255266859) (lf 6124958618387998687240) (lf 8255266859) (lf 8255266859))) (node (node (lf 927837191354318991) (lf 3178857) (lf 111055640870954) (lf 927837191354318991)) (node (lf 31339772796967) (lf 963883580894396494) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 8855355999663247949896) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 9003056017858387312648) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 981874338628845584) (lf 9076843027138708570180) (lf 6107144219)) (node (lf 4094124077) (lf 6420169582758764707864) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 1157559254183215118) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243499579) (lf 9002920912068589207564) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160532187643941) (lf 963859941058854942) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105521) (lf 7527046288075924013086) (lf 2105521) (lf 2105521)) (node (lf 778273) (lf 891820483057057825) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 84665214205978) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 3227973) (lf 13556596772) (lf 10403029131)) (node (lf 855780697969049742) (lf 900819991971561526) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551710733) (lf 9371909854331165917228) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749316948012) (lf 74769609555976) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 97316511015049) (lf 3277173) (lf 1098989367538040874) (lf 97316511015049)) (node (lf 3825655861) (lf 1144031964036055126) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 9150666044325327929434) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511255) (lf 84671790792716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981871590655615114) (lf 837759151089598488) (lf 135253487173706) (lf 981871590655615114)) (node (lf 12684992669) (lf 9371657641756916432920) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 141298384551972) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084845) (lf 7453178238191565750286) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174565) (lf 954855490918711336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 6862963506918730334248) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105561) (lf 13288874054) (lf 2105561) (lf 2105561)) (node (lf 3440913) (lf 1098962979258712090) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112710479093899) (lf 3342667) (lf 891803990382428198) (lf 112710479093899)) (node (lf 11879686313) (lf 954865386523361338) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769868) (lf 8855337974269622157364) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161132188794928) (lf 8560036922513145774088) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14228357272) (lf 3375485) (lf 1098986069003108402) (lf 14228357272)) (node (lf 16711622837) (lf 6420151563962208682000) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1157533965012746248) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117028513516011702) (lf 7231871351402665394188) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14832607389) (lf 734173611149213724) (lf 1108013059601694824) (lf 14832607389)) (node (lf 12819325103) (lf 7527046286976412385308) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 137449758998564) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606779068) (lf 891790796242894862) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 101716168335497) (lf 900827139401121836) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 8043699242826365239336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1089999767986520226) (lf 17248878696) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3359007) (lf 8560181047596826542106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1215997190170869775) (lf 3440987) (lf 108862791794726) (lf 1215997190170869775)) (node (lf 11289920815357227335731) (lf 981894680869027912) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 113813078204559) (lf 7600977394952135344186) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 74774038855688) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056277933719577) (lf 734172510832263184) (lf 127550597431346) (lf 1261056277933719577)) (node (lf 67623924949035) (lf 6862963493724590800912) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901705) (lf 1157532865769537548) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 891789696731332620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122608365592731) (lf 1080953531236483100) (lf 122608365592731) (lf 122608365592731)) (node (lf 466977) (lf 7600977378459460927516) (lf 466977) (lf 466977)) (node (lf 6375989279) (lf 141302814277674) (lf 6375989279) (lf 6375989279)) (node (lf 2105473) (lf 8560181040999756775438) (lf 2105473) (lf 2105473))) (node (node (lf 1417261) (lf 900815593925050414) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7822230229749414133804) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 141304022384748) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 91262820859940) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1188989886728896521) (lf 3506491) (lf 134148203626532) (lf 1188989886728896521)) (node (lf 34637770743847) (lf 954870335466537012) (lf 34637770743847) (lf 34637770743847)) (node (lf 8043708269824413548682) (lf 8043699245025388494892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 7305550239107557474312) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854093) (lf 3244397) (lf 134148203626538) (lf 26939175854093)) (node (lf 65424633258023) (lf 1135020366734786638) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 9298140907827865796680) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 6124958620587021942796) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738740763) (lf 1144003925214478352) (lf 111063962566726) (lf 50031738740763)) (node (lf 4094074909) (lf 7600761203478323494936) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 141297579278362) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140443) (lf 134149814779916) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30239724216359) (lf 1134996726899245086) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 8855274911780210950174) (lf 1630403) (lf 1630403)) (node (lf 663585) (lf 13153894433) (lf 663585) (lf 663585)) (node (lf 3211529) (lf 1098962979258662938) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624369291) (lf 3162439) (lf 15570108452) (lf 13624369291)) (node (lf 3288719377) (lf 963870386754863158) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 9298276000423524368428) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734799) (lf 909801896485879816) (lf 17114734799) (lf 17114734799))) (node (node (lf 114908697043081) (lf 3277175) (lf 16509747242) (lf 114908697043081)) (node (lf 3825639465) (lf 1144034163059310682) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 9298276037806919712880) (lf 14564368581) (lf 14564368581)) (node (lf 65428660084791) (lf 76968632811532) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 918841536568459288) (lf 1126010965705195594) (lf 1286173)) (node (lf 1564735) (lf 9372026936926361485336) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 3355738145) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 747675606019506190) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338833174537) (lf 981891932425502760) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762757857351) (lf 9371720700947792756776) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 141300532609094) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375385) (lf 909811792090644506) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552868493) (lf 3408207) (lf 1125991174495354918) (lf 112711552868493)) (node (lf 16174686377) (lf 1080966176089964602) (lf 16174686377) (lf 16174686377)) (node (lf 44535523139655) (lf 8043708256622689763380) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145137) (lf 74770146476040) (lf 16175145137) (lf 16175145137))) (node (node (lf 12282224793) (lf 3473789) (lf 1044943972181000242) (lf 12282224793)) (node (lf 9150418326558640242840) (lf 6641530507245635469328) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967038151) (lf 1044909887320236040) (lf 14967038151) (lf 14967038151)) (node (lf 66528440393833) (lf 747674511205515276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 810737553593761820) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 6862972507520915324956) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1157532867514368038) (lf 14832738461) (lf 14832738461)) (node (lf 69827243728959) (lf 78072573673486) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 128105521160329) (lf 954857689941966892) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 8043735271623384268840) (lf 57729259970569) (lf 57729259970569)) (node (lf 134155989721284) (lf 16375881844) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490079) (lf 9002920919765170602010) (lf 3490079) (lf 3490079)))) (node (node (node (lf 87420906365067) (lf 3408225) (lf 909818391442309158) (lf 87420906365067)) (node (lf 64325524299827) (lf 1135017068199903304) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609439662223) (lf 9371864826031473524794) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329415253) (lf 882780301003620360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1515673) (lf 774708755769425936) (lf 108864805060676) (lf 1515673)) (node (lf 94905178124558541550665754) (lf 8043591143241168617488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1157552656979132428) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 1098955282677383180) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 756694358199435294) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 9371864809538799108124) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 141304022384682) (lf 17114587355) (lf 17114587355)) (node (lf 1056881) (lf 909805197302775822) (lf 1056881) (lf 1056881))) (node (node (lf 33538124898341) (lf 954858789453594670) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906121) (lf 6863008545114027376684) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 630578717038575624) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195179) (lf 91266713174052) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 110512261177481) (lf 3408193) (lf 909834881834975268) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 1080962877555081268) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 639585921125171208) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 82208726765350394861289480) (lf 3408241) (lf 13153894442) (lf 82208726765350394861289480)) (node (lf 11437512784544570728486) (lf 1080980469741125716) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948557) (lf 8043735291414593568844) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 8559928838321111941132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120407194837147) (lf 878288798956634136) (lf 135253218738246) (lf 120407194837147)) (node (lf 8389107741) (lf 6346391613663047041048) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 1157536165243994138) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578791643) (lf 9003056020057410568204) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 161631833538599) (lf 810740302842593320) (lf 161631833538599) (lf 161631833538599)) (node (lf 178125984563269) (lf 7600977379558972555294) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 1157552660737228868) (lf 1827025) (lf 1827025)) (node (lf 3244301) (lf 91269800181786) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42334217707533) (lf 3293511) (lf 16778215460) (lf 42334217707533)) (node (lf 7583703085) (lf 1135007172595253302) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 9371765740242601426990) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084772046) (lf 1107960283042971656) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 1108013059601661994) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 1144046259834699888) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 141300800765985) (lf 16443482325) (lf 16443482325)) (node (lf 13798705064518622036022) (lf 909804095509135372) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020239958028) (lf 963859940656201752) (lf 137454523727976) (lf 10478164998020239958028)) (node (lf 8523341883) (lf 9297870667660967264284) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 141300800765988) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 9529753614) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112224777) (lf 1144006675268616232) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 7527109343968265453608) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 13557309514) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1107970178647736346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918828891648401546) (lf 3424597) (lf 91266713272358) (lf 918828891648401546)) (node (lf 3691421747) (lf 1144016570873266234) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588720590862) (lf 8043618185729653817398) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7986913395) (lf 9127149576) (lf 7986913395) (lf 7986913395))) (node (node (lf 12215107736) (lf 3383707) (lf 1044946171204288562) (lf 12215107736)) (node (lf 67624059232299) (lf 6346391609265000529936) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 1157509776025010188) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 891789696731267084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613844549658) (lf 837759151358033948) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325151) (lf 8043591149838238384156) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1157552658723962918) (lf 6376087639) (lf 6376087639)) (node (lf 14093889002893577273406) (lf 78072573739022) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1044936279962468488) (lf 981891932693938220) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 9372062974519473537064) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 16510099574) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 10335649818) (lf 3227941) (lf 3227941)))) (node (node (node (lf 113810124972175) (lf 3514795) (lf 135251071254566) (lf 113810124972175)) (node (lf 11363464596172608782372) (lf 954875282128011340) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 111059801817096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14564139161) (lf 837759150552727568) (lf 9002920942854914785348) (lf 14564139161)) (node (lf 104466222637210) (lf 8043618164838932889616) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 1157560353560641548) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 107761535320076) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 878300893987373086) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 9298113862040845713436) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 1318962) (lf 14967038111) (lf 14967038111)) (node (lf 2105585) (lf 135249460641806) (lf 2105585) (lf 2105585))) (node (node (lf 59926403964941) (lf 1116988376039227438) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 7600896322462261133356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 7231754255613330292744) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359023) (lf 108856349114404) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 13020446858) (lf 3391797) (lf 134148203560996) (lf 13020446858)) (node (lf 12617908397) (lf 900818892459933748) (lf 12617908397) (lf 12617908397)) (node (lf 58829174317131) (lf 7527172396562072010796) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742795) (lf 630578721870413832) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206245908618) (lf 3260771) (lf 1125991174495895590) (lf 783713206245908618)) (node (lf 16443220149) (lf 1117004868713644108) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 9298276008120105762874) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 135249057988616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 32437673631771) (lf 927831143100301328) (lf 135253084520516) (lf 32437673631771)) (node (lf 137451705688218) (lf 9372026932528314974224) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 9530515470) (lf 1794139) (lf 1794139)) (node (lf 69827243696219) (lf 891789699281633292) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1368227) (lf 918823944785068062) (lf 1368227) (lf 1368227)) (node (lf 1515681) (lf 9371927859933582409756) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 141303619682354) (lf 778329) (lf 778329)) (node (lf 3416479) (lf 9224416950041839468558) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109962438312073) (lf 3547567) (lf 13288128548) (lf 109962438312073)) (node (lf 12819226791) (lf 1144013272338382900) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 9150539918246993887276) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 84671522357256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 3539313) (lf 1126008766681628714) (lf 79724190736521)) (node (lf 16577388711) (lf 1080981569252753494) (lf 16577388711) (lf 16577388711)) (node (lf 8855378520966094717072) (lf 9372081008709192351820) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040562678857908) (lf 693631311247785996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194820747) (lf 878297595049787416) (lf 127556905664586) (lf 120407194820747)) (node (lf 12685058221) (lf 8043492068447412797464) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051418) (lf 141297579819034) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9298289549712696230074) (lf 9076897039547911536652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100067236438178) (lf 918826693899681832) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377247941) (lf 9371927861033094037534) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105565) (lf 1157562556342026308) (lf 2105565) (lf 2105565)) (node (lf 3293455) (lf 891797393312661530) (lf 3293455) (lf 3293455)))) (node (node (node (lf 86321394720907) (lf 3195211) (lf 137447141638180) (lf 86321394720907)) (node (lf 11879702697) (lf 900827140340645946) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769924) (lf 7600896326860307644468) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 14295670937) (lf 3187075) (lf 13153894450) (lf 14295670937)) (node (lf 16711622839) (lf 5756068777307456864272) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 747672307484598280) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310192311) (lf 1107962482066227212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121506572230797) (lf 1134996726496591896) (lf 137455329034356) (lf 121506572230797)) (node (lf 8523341871) (lf 8043537106642709839900) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 141302814277668) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 91268994875406) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 89464347826477860678565896) (lf 819749701120606252) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 9371846801737359360040) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1157559258209747018) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9002893898167406329882) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43432789811215) (lf 3539287) (lf 8560172046994641551398) (lf 43432789811215)) (node (lf 63225878470707) (lf 954873085252239432) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448463) (lf 9372026953419035902006) (lf 14027448463) (lf 14027448463)) (node (lf 8255332403) (lf 909801896485994504) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 3539327) (lf 16375513138) (lf 1253401)) (node (lf 67624193450027) (lf 8043492064049366286352) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 76969169657868) (lf 5973385289) (lf 5973385289)) (node (lf 136905775325369) (lf 1098955282677317644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966579355) (lf 954852741669879836) (lf 14966579355) (lf 14966579355)) (node (lf 499761) (lf 9150422815860589019164) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 344097) (lf 8523604055) (lf 8523604055)) (node (lf 17114783967) (lf 9002893891570336563214) (lf 17114783967) (lf 17114783967))) (node (node (lf 1342130966160048171) (lf 1144021519279570988) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128106595147913) (lf 6862999537914772619308) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 1108013059601661985) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211559) (lf 1125984577426128922) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 40134926016521) (lf 3424567) (lf 409636) (lf 40134926016521)) (node (lf 103365905588364) (lf 927840490224205876) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410416455883) (lf 9371846803936382615596) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 639585916695986184) (lf 7181262891) (lf 7181262891))) (node (node (lf 927837191354310794) (lf 3211625) (lf 409642) (lf 927837191354310794)) (node (lf 65424767508519) (lf 981897979403911246) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 9150503904843137646664) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 9076842994153359736840) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738724379) (lf 1080953530431176720) (lf 1098986069003436100) (lf 50031738724379)) (node (lf 4094124061) (lf 6862891440528599253016) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 1157562552718147598) (lf 67626072629275) (lf 67626072629275)) (node (lf 67627146502203) (lf 9224281840953506480140) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 160532187676709) (lf 981874339568369694) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105505) (lf 8043564129339985739806) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 891820487016497220) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 84665751076890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3260741) (lf 111057922768932) (lf 13624254603)) (node (lf 1450033) (lf 918834390481076278) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 9298140892434703007788) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845393964) (lf 74770146426888) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 114908697059465) (lf 3342709) (lf 15570108458) (lf 114908697059465)) (node (lf 3825655849) (lf 1080983768276009050) (lf 3825655849) (lf 3825655849)) (node (lf 1531287651155116117) (lf 9298239996915272777818) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69827109511223) (lf 693631315676971020) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952629915) (lf 878304192119652376) (lf 137452510462026) (lf 981886983952629915)) (node (lf 16980091053) (lf 7822176175558769311768) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 2818867233) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 84671925010446) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 22542605918217) (lf 954870334661230632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276964839618) (lf 7527046293573482151976) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1777825) (lf 13288611910) (lf 1777825) (lf 1777825)) (node (lf 3457297) (lf 1125984577425588250) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112711552835723) (lf 3391821) (lf 909818389160345638) (lf 112711552835723)) (node (lf 11879686289) (lf 963872585778118714) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 7600977391653600460852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161131920359472) (lf 747672312182259720) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313417880) (lf 3391869) (lf 1107993268392067122) (lf 116560313417880)) (node (lf 12416524441) (lf 6862873421732043227152) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 9127075848) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371592886) (lf 7453232280287582666764) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121508719730829) (lf 756694358065217564) (lf 1126034055449444460) (lf 121508719730829)) (node (lf 12819325087) (lf 8043555121041219354652) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 141304022384676) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609204125884) (lf 909805195020812302) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 128105521160359) (lf 918828892922937388) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 9371864816135868874792) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1319020) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 9224263834251578359834) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1216014782356914191) (lf 3539291) (lf 891803992932794406) (lf 1216014782356914191)) (node (lf 1482805) (lf 1080973872671359048) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 8043699252721969889338) (lf 14966972619) (lf 14966972619)) (node (lf 137455464251635) (lf 1107960283043086344) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 10330573028833030774792) (lf 734173610343907344) (lf 1108013059601662002) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 7527046280379342618640) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 1157533965281181708) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 909804095509250060) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579343) (lf 1116982328255512604) (lf 14966579343) (lf 14966579343)) (node (lf 401441) (lf 7822338307344378200092) (lf 401441) (lf 401441)) (node (lf 8523603999) (lf 10805411882) (lf 8523603999) (lf 8523603999)) (node (lf 1056895) (lf 891790798793261070) (lf 1056895) (lf 1056895))) (node (node (lf 26941055131685) (lf 900827139535339566) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 8043591158634331406380) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 1157560360539963508) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424553) (lf 882796790993436708) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1188989886728962057) (lf 3522875) (lf 135247849472036) (lf 1188989886728962057)) (node (lf 25841409253391) (lf 963869287243235380) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 8855355984270085161004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 7453124191697502322696) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898509) (lf 3342701) (lf 135247849472042) (lf 44531361898509)) (node (lf 65425170161703) (lf 1144027565989544014) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948559) (lf 9371927884122838220872) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461493) (lf 639588115719241740) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107389979) (lf 734172511369134104) (lf 127556637229126) (lf 6107389979)) (node (lf 8389107765) (lf 7895909108658213191704) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 84671052791834) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140411) (lf 135249326424076) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324087980348211239) (lf 1144003926154002462) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663171) (lf 9150422816960100646942) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 13154656324) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293449) (lf 1125984577425539098) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155085) (lf 3211591) (lf 884772) (lf 1155085)) (node (lf 7583703087) (lf 981884785264377910) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 9372080991117006307372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734767) (lf 9127100424) (lf 17114734767) (lf 17114734767))) (node (node (lf 114910844559497) (lf 3309943) (lf 16778215466) (lf 114910844559497)) (node (lf 3825639449) (lf 1117024659922944112) (lf 3825639449) (lf 3825639449)) (node (lf 16443449557) (lf 9372063014101892137072) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 76969169682444) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020867438799962124) (lf 927831143637172248) (lf 15570141288) (lf 10478020867438799962124)) (node (lf 4228341815) (lf 9372062965723380514840) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 8657453092) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 78068144439310) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 1080956280485314600) (lf 57727112241161) (lf 57727112241161)) (node (lf 179225630408775) (lf 8043564134837543878696) (lf 179225630408775) (lf 179225630408775)) (node (lf 942187) (lf 1157559257941311558) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 10335174682) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552966797) (lf 3457359) (lf 909818389160411174) (lf 112711552966797)) (node (lf 16174686353) (lf 1116994973108994106) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9371873829932193398836) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174948529) (lf 882780298319052808) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708441) (lf 3506557) (lf 1107994367903711282) (lf 14429708441)) (node (lf 1531963) (lf 6862891436130552741904) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 1157552656710696968) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445950812216) (lf 9076545758776975998988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52231030431771) (lf 878300893853155356) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 9371729701549977747484) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 11141390374) (lf 16980353181) (lf 16980353181)) (node (lf 14093889002893577470046) (lf 909805195020877838) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 828759099802173576) (lf 954870334929666092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 99135754527527676485877768) (lf 9298140890235679752232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 16375619700) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 9076707896060143026202) (lf 3522847) (lf 3522847)))) (node (node (node (lf 96216999387275) (lf 3440993) (lf 127554489745446) (lf 96216999387275)) (node (lf 64324987412517) (lf 1144024267454660680) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893165199) (lf 8043708259921224646714) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1777817) (lf 783715955024183312) (lf 8560181070686570725444) (lf 1777817)) (node (lf 94905178124558541550600218) (lf 8855247882485865283600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 76973061971980) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1107962482066341900) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 774708756708950046) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 8043708243428550230044) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 107756703334433) (lf 14967070879) (lf 14967070879)) (node (lf 2105599) (lf 127552879132686) (lf 2105599) (lf 2105599))) (node (node (lf 24741897609229) (lf 963865988708352046) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 7600878308063751618604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 6124949611188743929864) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244331) (lf 1098969576328445988) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 110512261243017) (lf 3440961) (lf 13153894436) (lf 110512261243017)) (node (lf 97318524477583) (lf 1080971125033140276) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 8043708252224643252268) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564993069) (lf 9002650693891923230728) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 107759387836458) (lf 82209907356971112272592904)) (node (lf 12416639143) (lf 1117009266760155220) (lf 12416639143) (lf 12416639143)) (node (lf 14027432081) (lf 9298113888429124780108) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 639588120148426764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 102814874558603) (lf 756694357796782104) (lf 137452242026566) (lf 102814874558603)) (node (lf 12685107381) (lf 6420178589958019465240) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 10335035418) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578660539) (lf 9076842996352382992396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 819747502097350696) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 8043708244528061857822) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 107759387836449) (lf 2105567) (lf 2105567)) (node (lf 3293453) (lf 9076545766473557393434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 127550597431332) (lf 42334217805837)) (node (lf 3288670225) (lf 1135014320695902262) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 8043618181331607306286) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084772014) (lf 1125974681820889096) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 134148204101674) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 1135043456478969976) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 137449759055994) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086116386258998) (lf 9395535884) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10537361549) (lf 981874339165716504) (lf 16375513196) (lf 10537361549)) (node (lf 4228309039) (lf 9371657643955939688476) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 294945) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 1044913185855143950) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727649128457) (lf 1144021519011135528) (lf 57727649128457) (lf 57727649128457)) (node (lf 963883583378350274) (lf 7600896320263237877800) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1876163) (lf 13557047370) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1125984577425653786) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453707914) (lf 3539285) (lf 1098969576328544294) (lf 918828892453707914)) (node (lf 63225610018867) (lf 918844286085726280) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858300615) (lf 9371783759039157452854) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 1044909887320309768) (lf 8255348851) (lf 8255348851))) (node (node (lf 14362591384) (lf 3408255) (lf 111057922768946) (lf 14362591384)) (node (lf 67624059232283) (lf 6641539514444890226704) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401685) (lf 76968230133772) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 909804095509184524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572614550798350) (lf 878304192388087836) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 7527109337371195686940) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 141298385125414) (lf 6376087631) (lf 6376087631)) (node (lf 14093889002893308837950) (lf 1098956382189010958) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8560118009301034123400) (lf 1080958479508570156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 6862972516317008347180) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 16509837430) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 134150754304026) (lf 3260709) (lf 3260709)))) (node (node (node (lf 113811198713999) (lf 3539297) (lf 137450094542886) (lf 113811198713999)) (node (lf 93091568025198314593337380) (lf 963882481382768716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 9298140900131284402234) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681428) (lf 8560199052099731406856) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12416393353) (lf 900809545336029200) (lf 9224281871739832057924) (lf 12416393353)) (node (lf 137451705696443) (lf 7600977371862391160848) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 1157562552583929868) (lf 14564368537) (lf 14564368537)) (node (lf 68727732068443) (lf 882782500026875916) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1319071) (lf 819744752982736926) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 8043744272225569259548) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 1056818) (lf 17114587343) (lf 17114587343)) (node (lf 3219847) (lf 137448483930126) (lf 3219847) (lf 3219847))) (node (node (lf 59926672416805) (lf 1135002774548742190) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 7822257251347178405932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 7305541231908302716936) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457327) (lf 111055640805412) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1122313) (lf 3424565) (lf 137447141097508) (lf 1122313)) (node (lf 11812577420) (lf 900827139937992756) (lf 11812577420) (lf 11812577420)) (node (lf 1486246156383649867) (lf 8855337969871575646252) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7315742763) (lf 9076428662987640897544) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764490) (lf 3309923) (lf 107756703334442) (lf 927828394321764490)) (node (lf 134153036562613) (lf 1135019267223158860) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 9372062984415078187066) (lf 7583965261) (lf 7583965261)) (node (lf 134706483601589) (lf 137448081276936) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50029859676187) (lf 954852740864573456) (lf 137452107808836) (lf 50029859676187)) (node (lf 1548349) (lf 5829873772398985314328) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 1157552657113350158) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243696187) (lf 111060070252556) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 29140078370853) (lf 927831144039825438) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 9298239962830412316700) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 141303753916466) (lf 778321) (lf 778321)) (node (lf 3449251) (lf 1098956382189486094) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652559497) (lf 3178821) (lf 1044943972181000228) (lf 900812294652559497)) (node (lf 11745419407) (lf 1144021519816441908) (lf 11745419407) (lf 11745419407)) (node (lf 59929625469003) (lf 9298113870836938735660) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 8559982879317617229832) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 97316511015053) (lf 3178869) (lf 13556596778) (lf 97316511015053)) (node (lf 1107989974287311014) (lf 1117010366271782998) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 693631311784656908) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 810737553325326360) (lf 13556875338) (lf 120409073901723)) (node (lf 12685058205) (lf 8855148807692109463576) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1157559254988521498) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372076526007534436538) (lf 693632410759413774) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1384489) (lf 918841537642201128) (lf 1384489) (lf 1384489)) (node (lf 954875284611965122) (lf 9298239963929923944478) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810593) (lf 909835981346619425) (lf 1810593) (lf 1810593)) (node (lf 3326223) (lf 10335109146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 95117487743115) (lf 3244363) (lf 91262820892710) (lf 95117487743115)) (node (lf 11879702673) (lf 918836589504331834) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 8043618184630142189620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161132188991568) (lf 7453232278088559411208) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14295670941) (lf 3219847) (lf 1044942872669356082) (lf 14295670941)) (node (lf 12416622761) (lf 5829855753602429288464) (lf 12416622761) (lf 12416622761)) (node (lf 1540295950055702615) (lf 747672313591545864) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1144050661371822294) (lf 1125976880844144652) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12684861581) (lf 1135014318682636312) (lf 137455463252086) (lf 12684861581)) (node (lf 8523341855) (lf 6641602571436743295004) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 7248052257) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 8560036925811680657422) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 97318121824393) (lf 837764099630121004) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 7600977385056530694184) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1157560357721391178) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 9224254827052323602458) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863553039) (lf 3359067) (lf 882796793678037030) (lf 43433863553039)) (node (lf 7717969971) (lf 963880282359513160) (lf 7717969971) (lf 7717969971)) (node (lf 122609439695047) (lf 9372080996614564446262) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 9127215112) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038684137005064) (lf 734170311808974864) (lf 16509747250) (lf 1261038684137005064)) (node (lf 67624193450011) (lf 9297870661063897497616) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 76974471397388) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238713) (lf 1125976880844193804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 963859940924637212) (lf 105014032031887) (lf 105014032031887)) (node (lf 499745) (lf 9297996768450533867548) (lf 499745) (lf 499745)) (node (lf 6376054815) (lf 1318954) (lf 6376054815) (lf 6376054815)) (node (lf 17114783935) (lf 7453376396575170412558) (lf 17114783935) (lf 17114783935))) (node (node (lf 1342130966965354539) (lf 810743601377476654) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107132035269) (lf 7527082324569524437036) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 1157562558757945448) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 9224470999834437779482) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 40134926082057) (lf 3359035) (lf 127550328553508) (lf 40134926082057)) (node (lf 1433647) (lf 927848737702264884) (lf 1433647) (lf 1433647)) (node (lf 120410282221707) (lf 7600977387255553949740) (lf 120410282221707) (lf 120410282221707)) (node (lf 2056427) (lf 639585917232857096) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 3309929) (lf 127550328553514) (lf 1187857)) (node (lf 34638307680295) (lf 1080977171206242382) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 9298077857433082495048) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 9224416946743304585224) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959676955) (lf 1116982327450206224) (lf 1126007667170312260) (lf 3959676955)) (node (lf 8389107771) (lf 7379400274593406222360) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 84664811528218) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114248065300118170422165562) (lf 127552744914956) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1315079681447624741) (lf 1080953531370700830) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 7600896314765679738910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761889) (lf 1157533969039278148) (lf 761889) (lf 761889)) (node (lf 3383707) (lf 10335059994) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403045515) (lf 3293509) (lf 1107996566926999588) (lf 10403045515)) (node (lf 3288719405) (lf 927841589735833654) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162573) (lf 9371927868729675431980) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734827) (lf 882780298319003656) (lf 17114734827) (lf 17114734827))) (node (node (lf 114910844559503) (lf 3211639) (lf 884778) (lf 114910844559503)) (node (lf 3825655833) (lf 1117012565295038554) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 9298276025712291807322) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440148023) (lf 9224065668171392303116) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983818403978) (lf 900809545872900120) (lf 9076843030437243453514) (lf 981886983818403978)) (node (lf 16980091037) (lf 7527046284777389129752) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 8657387556) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019293) (lf 693632415188598798) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 57727112241189) (lf 963862690173468712) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7600833269868454576168) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 17248600134) (lf 2105553) (lf 2105553)) (node (lf 3490065) (lf 882790193923768346) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293082253) (lf 3457357) (lf 11140415526) (lf 95118293082253)) (node (lf 16174686381) (lf 981886984287633466) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989720716) (lf 8043699249423435006004) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 111225898279994892218925104) (lf 9002758780282980319240) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14228553880) (lf 3416479) (lf 1126007667169984562) (lf 14228553880)) (node (lf 16711622825) (lf 6198808649475800924176) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 10805641224) (lf 16577667287) (lf 16577667287)) (node (lf 1144050111280234678) (lf 91268860657676) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8117414157133615939724) (lf 774708756574732316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 91270269976614) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 9529802766) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402121) (lf 918841537910636588) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 8043708250025619996712) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 2105452) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 111061009776666) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1216014783430656015) (lf 3318163) (lf 9076689888258703278118) (lf 1216014783430656015)) (node (lf 31339638579237) (lf 1080973874818842696) (lf 31339638579237) (lf 31339638579237)) (node (lf 13893197967) (lf 8855355991966666555450) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 107761266884616) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 878288798419763216) (lf 137447141638194) (lf 10330573028833030774792)) (node (lf 67623924883483) (lf 9371720687753653223440) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 10805673996) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 9395650572) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966841503) (lf 1134996726765027356) (lf 14966841503) (lf 14966841503)) (node (lf 96718788214909369626001440) (lf 8043699236229295472668) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 17247862826) (lf 14967070935) (lf 14967070935)) (node (lf 1056893) (lf 9076689875064563744782) (lf 1056893) (lf 1056893))) (node (node (lf 26941055131661) (lf 918829992434565166) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 9150395803058917769260) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1157562559563251828) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522857) (lf 11140382756) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 92919001391241) (lf 3350935) (lf 137447141163044) (lf 92919001391241)) (node (lf 34637770743823) (lf 981883685752750132) (lf 34637770743823) (lf 34637770743823)) (node (lf 8634058123378647646346) (lf 9150503889449974857772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722712141) (lf 78074452492296) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 26939175854089) (lf 3285391) (lf 137447141163050) (lf 26939175854089)) (node (lf 93696104730989123407855654) (lf 963886879429279828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448465) (lf 9298239987019668127816) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 639588116256112652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421711769739) (lf 878287699444989976) (lf 13288439878) (lf 87421711769739)) (node (lf 4094009373) (lf 8043483061248158040088) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 1157532866709061658) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 137448349712396) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631296618535) (lf 774711505823563816) (lf 161631296618535) (lf 161631296618535)) (node (lf 1613893) (lf 9297996769550045495326) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 13154394180) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 747682203357724698) (lf 3326217) (lf 3326217)))) (node (node (node (lf 24740957921293) (lf 3227975) (lf 16375513124) (lf 24740957921293)) (node (lf 3288703017) (lf 1080963977066709046) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 8043591159733843034158) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 1044909887320260616) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 127550597431338) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 1135039058432458864) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 9372081028500401651824) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086666477846614) (lf 882782497342259212) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10478164998020239958042) (lf 927848735823216664) (lf 134155988795496) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 6862900449926877265948) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 17247387684) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419804) (lf 882783596853886990) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940786647049) (lf 1116985077504344104) (lf 26940786647049) (lf 26940786647049)) (node (lf 179226167279687) (lf 9371729708147047514152) (lf 179226167279687) (lf 179226167279687)) (node (lf 23757471850) (lf 1157562556476244038) (lf 23757471850) (lf 23757471850)) (node (lf 3424537) (lf 84669643505690) (lf 3424537) (lf 3424537)))) (node (node (node (lf 774704907479523466) (lf 3539279) (lf 11140481062) (lf 774704907479523466)) (node (lf 8855234388183685070992) (lf 1135009371618508858) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534031) (lf 9371927873127721943092) (lf 52232104534031) (lf 52232104534031)) (node (lf 1153054011328954544) (lf 891787497708011528) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429905049) (lf 3539325) (lf 1126008766681628722) (lf 14429905049)) (node (lf 33539064487979) (lf 8043483056850111528976) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577650887) (lf 1107960283781840904) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445145505848) (lf 76969169731596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10551816850933027127310) (lf 819744752848519196) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819226783) (lf 7527082315773431414812) (lf 12819226783) (lf 12819226783)) (node (lf 9298154428528259072156) (lf 17248337958) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14093889002893577470014) (lf 9529868302) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1044936280432255142) (lf 963864889196724268) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 99135754527527676485861384) (lf 9371927866530652176424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 17248977012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 9224281848650087874586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 113809185431691) (lf 3473761) (lf 11140956198) (lf 113809185431691)) (node (lf 64325255864357) (lf 1144024269602144328) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966972559) (lf 8043735281518988918842) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393353) (lf 810737552788455440) (lf 891820485607211076) (lf 12416393353)) (node (lf 138001394393243) (lf 7527109330774125920272) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 141296640294924) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979507) (lf 1125976880844259340) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270365) (lf 783715955963707422) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9371873816738053865500) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 111055640870945) (lf 14967038159) (lf 14967038159)) (node (lf 2105597) (lf 9530343438) (lf 2105597) (lf 2105597))) (node (node (lf 59926403964965) (lf 981880387217866798) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 9371765739143089799212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621449416) (lf 630578717441228808) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309867) (lf 3355787300) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 92369178460297) (lf 3473729) (lf 1044942872669356068) (lf 92369178460297)) (node (lf 11879702695) (lf 1116991674574110772) (lf 11879702695) (lf 11879702695)) (node (lf 59928820162635) (lf 8855364991469339918380) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 9224011622776840503304) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 1126007667169984554) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 1135023665269669972) (lf 16577405111) (lf 16577405111)) (node (lf 16174948553) (lf 8855419052257054507084) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 9002650696090946486284) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120407060603019) (lf 774708756306296856) (lf 1044943972449714246) (lf 120407060603019)) (node (lf 12685107373) (lf 6641539518842936737816) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 10805788698) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034555501134042) (lf 1098955282677858316) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 819750800968704162) (lf 837761900606865448) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 178126521466949) (lf 8855419026968287068190) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 141300398391364) (lf 1826977) (lf 1826977)) (node (lf 3326221) (lf 9224119719063502241818) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1206988891270283277) (lf 3457353) (lf 1099005860212703268) (lf 1206988891270283277)) (node (lf 7583703081) (lf 1144014371850010678) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 9371864819434403758126) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957100495022) (lf 747672307753074696) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 417819) (lf 3473785) (lf 137447141638186) (lf 417819)) (node (lf 12416639157) (lf 1144050655733727352) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 1157502079175065608) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 1044912086343516172) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861595) (lf 981891931351760920) (lf 16509747308) (lf 12684861595)) (node (lf 4228309023) (lf 6346436651858344083484) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1318948) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792886373586534460) (lf 78072573624334) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89462576903014139050622984) (lf 783720904101576748) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113263121064130) (lf 8043618178033072422952) (lf 113263121064130) (lf 113263121064130)) (node (lf 1876131) (lf 17248632906) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 7453367395972985421850) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918828892453732493) (lf 3359063) (lf 1107976775717503014) (lf 918828892453732493)) (node (lf 3959857203) (lf 918844288233209928) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 9371864823832450269238) (lf 14027448523) (lf 14027448523)) (node (lf 7852679219) (lf 1125974681820938248) (lf 7852679219) (lf 7852679219))) (node (node (lf 117659959279768) (lf 3441023) (lf 1126010965704917042) (lf 117659959279768)) (node (lf 34638576115755) (lf 6862900443329807499280) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 141296639705100) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554745) (lf 9395585036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613844549646) (lf 900809546141335580) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 516145) (lf 7600896313666168111132) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 1157562554328760358) (lf 8523604059) (lf 8523604059)) (node (lf 17114816759) (lf 1125977980355887118) (lf 17114816759) (lf 17114816759))) (node (node (lf 1044936280432255112) (lf 1116987276527599660) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 110514274869385) (lf 7527055302971760164908) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098120) (lf 17248993398) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309861) (lf 135250265948186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 96217938911371) (lf 3162467) (lf 1044926380263669798) (lf 96217938911371)) (node (lf 11363716799950966136882) (lf 981896879892283468) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 9371927876426256826426) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681396) (lf 127552476479496) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14563877001) (lf 900827137522073616) (lf 127556503011396) (lf 14563877001)) (node (lf 1126004373065261210) (lf 8043699229632225706000) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 141296773922830) (lf 16711885001) (lf 16711885001)) (node (lf 68727732068411) (lf 9002893890470824935436) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1319069) (lf 837759151492251678) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 8855419025868775440412) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 2105394) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 1044913186124136462) (lf 3252619) (lf 3252619))) (node (node (lf 33538124849165) (lf 1144009973803499566) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 7896044227642150830124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 7453115184498247565320) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522863) (lf 344100) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p41492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f691e836ea41f1dec3ba85af241e19023c3c1790f0d49fe3db88bd0f551e2e0bc88c10f1649fa952c7770eea1dec65b8779196a19d433b8ca7018a3162405c8db10154a8e9038138a5430af436a80ef253f230494ec87b0f754a6e11a864ea53300c4002528b8ef61dd4113863ca5070c6c09d52618cee4982632d28318ca363c1e88d9a978b1dec3ba8bc50bae4a2a5e2c77b0eea2f1464c5297814a11e23d6c7b7117a21d23c4c7890f594a563c6886c8f97236c3e5478f8b2a21c43c787cb02b522be46388aea5271de43ba84d70d8d4a1607880e0a4df0e44937528398ca0f4c9414ca58ef61ddc3ba8ca5250a32da948cca3251f373c946c7770eea4a3430f8623199230d2946c77b0eee1dd465b8cc919494a2e2ee8bd89b8f0e2c1c381de9b47368c2118dc6978b17645e252898d3a4a1e063869aa50b188c61a4ca58ef61dd46525283879a36c2652c61f0c4a30c2651c77b0eee1dd46518ca51b9e18846648c1aa5031dec3bc85af0b560fdc2fb526f897a49ba93fc7bb01d549f6929839aa4f70fbc1d45279873e494e929818aa4ef1dec3bc81cf0bf149d63ba8777194a1dec651838b0702083460d86211a9147c60bb91f0a4e70a0440287b4a4e316bc1c6838b003602f28aec28f23a533562db915d080d332e1cd92530311227e3c4889e99930e2c1c0820498cf1dec3bc85f9003a17da632cccb19920f2c66a483f917e1a96450883e8d3f1a942dd869e8fdf1e343f74a418eea1dec632877718ce290462f861f1b9d49be2e883ac948329046e7526d805a0012520c7770eea319c3bd8c650c422fdc51f8a4107160e040268208a4d700cc002478781461eac3c387b701d901360268004a4d30e74933d17b106549962868dbea4c70904247864ea4c30c5439f525f9172233646788cca4bb45840f3525b873e496641892578fc2063292ad1bd0331494e3ef882f90de20ba3dec78d0f7949461cd88278b6e209c927c8c510fd35266b78cf703ea3522926c60f0e45492e0178130a49300a409e81610255486e3bd87790eea486c31d5247a46a34928c4c4252311491621281f501222bb28d6c19700261f8c3c8c8c50f211fae3f591ad076d490e01780048afb1dd42be85b2a4830d340918170a47f17c43795217a42a485a91ec8bb10390f0e1c983c2a44f1264913523ba40e04ea907c59d0eea483a91cc11d000948de2e783aca46b00ac02d5203a4061652919c595240612ba917c595245e1d62918c59523b248be46c8870a42705fc2a49212a45b47fc8ed522b82fe0c841a4838ea2ab0e0c1b99154a453090c104522787420fda912c02b0009484e2b885b299d70e4424985712442484c2d9840d09f20eb232bc77b093e195a674cce919d60e3a911c77b0cad48862a185450759487e2068478a43b206c1b7515f8b6e457c0f2521b8b821b1a909c493242616ca90cc40d0895485e0d281d487570e441d551ffa3fe0dba90ac18503a9484e1ed8478a4230e4c002520f88f2184431e520d8056015a905c66b0d8d2cd63b68771166948263c6887c97b71db43b88bda91771e1c45d52078b2a1f04467887284f70cd413d520582fe154c02a814ea40721cc42cc8cf10b121e63c588790b2948062cc8478a3ff206446cc8db11b147ee206852284f70c24155825906de47ec13d4805919e20128fec28106de47ee40288cf103547e627f86f0a3ef0bb484351f58b9e0eaa8f9c5f50de5352e6a58d4d071d47c609d82810f86201e45e8806a3df19ac2e551ed864a0a1a8f5c32504960e3a8f4c49907420ffa6a8c7c706de1e2c4104d4f9a9e35441c751e786920bea8f2c407230f461c0f351e388aa43ca8cac5b7232a065a8f0c0710f4620da8ebc31b23ad477e03887e70f4722c43d1475d8eda15943ae51dd8ebe1b3a407c8db101d0ef61c983bca3b71db42b4875ca3b31db43ae51d78ede15041b7813b1036475646787c0a3a71dcc32691d186de227c450881ea39f1dbc3b98628919322c446451cd8b2a219c46d887090bf236c42f485191b621428e5c62923931fc4448c8c51121471e8c38408a35319742db5169a3520ed241dc86f10751dfe3bf9168a38b083c0f451c3842a07a28e0c197237f062c8ded1930fc51fe607880ca8f071e0c3fc51bb8ff20e6c3c18830a37318348dbc40b236b461c0f451b3a3020ed26efc6631bbd46c63c187eaa35f1fac1dc91ad8f0620f23d0c8c70f41469622a91a4a3571dec3bc85f70bf20f140d383b5032e46a641d886f0fd1469e2ce8522a34b18148c6d18d0b6d211e4588846a347348c05f8d7e8fc31e0c3f051a1872a10f41d6519f83ee46760c6919ba3261fc28ccc195232f16dc8cac7e5118e22028c9c8c50fad1e664628798a32318143c0c781081145768ae8846a31f00a4044518d910e462e8c2840aa31310248bed17d0735461e3fb918590de21223c0c8490b6e1e04443477d8efa1f940ca51838772460641a8844a2ff10241cf917d908645ee4628826a2f300a48bbc0a5011145d63f9877d0fca065a8b9c5c50b8645c60148004a2df108c1cf516da2b607a28b5c881106b231c41a51698fea079a8b3c5b722be07a28b2c8b10fe9458e44185b6a2c316dc8afc7f522bb22c4441515b8fe6456646387e4a2af197c6bf5155830a08aa8a9c48b047e176c3265151833a075a8a7c3bb07e9) (ReplayFast.packedGroup 6 0x6bc8cc47f586de209441147e585261f5c3fa85b71102231c3f292f105d23e3c424819aa2ef0584043484985aa16dc443886f1092220446387e5042a3cec8bb850525b94be623a83c2a2ef085479d802f041e1024205842b08a23af40cc81b522ee38d2441c029014a016a391c60f0e461ca4314887f8c8a18f23fad0330faf07dc2db888310fe22c446287f50fae4bde0f392f584be0632979c1af03314bc614992ef8b6e220444180bf118e22c43f287f50332066c0f391c3036a06bc1078f3b206a38d47c7802f03f6058475e80a501094ae601792b8a5db4bb48a3866521cd4bb6331866121d14bae211839aa50349dc94047fb91b61fea974c8350fb14b9e9278188a5cb21fc2db52e3a4ce0eda970c6651afd49a693483b4a5bf499c1cd4c838eee1dd464152dd82c2492a96dc7770eea147c335871ea5671de43ba86c90d8e0a2426092b28f4f205c3d351dfa3be066a3d2c86f0f494b666b18d6b0796358296bc6d30d75218e42a88a110c54b560da81989167225c45952d3a2c2470a968c8350fe54b3e0fb81e6a59b108c8c852cb831a493e2db924f0fad49969328d22a5931de43ba8093196217645eb52c78ef61ddc0498cad0df631e28b4d16903354b16413839ea5871824286840aa353220c8d4418f835e063a960c451041e190295fc83b07711c260b080e28e031c04384804c910b22142db52bda32e066295dc6fb0df246da95cc16101194ade16a9166a56b114420552b3a35e066a444c8890b6d4ac644085b69b0f13041dc4c718cc219946c347078e161c0c02646ff8e0e1bfc0264c6d8eee328c63886f918d9345e2118d16a3cb18348f24099880202642868afca55f0f2c1cd51c7a38e07a2952cbf90e16304a04cc0991a4930b660086fb18592bf667e842b1bd52bc65788afd00d22b8294fcca1193e1884609516b8b6e45ac1da5295991e30143108c8a81df05dc15c80eea523093405c52838af2136293dc0fd019d0fee251825501750fe61fc85a907f549d6197874aa43f124490f51d1893215142d9464d8ee619328d1c4a10171371e11a864a9a8b1a5c2a6874899b70c6c39e4cbf8b9e49ea65bc4f30aee124c2d94cb58bde17c401144358732121421a4ca982ee0c3408681368fab056c28792950fa9329e27180ea827705ec01c853f027532960bb8317006e04ea64cc76f0a7219ec39f47ad857a13bc2ca87ad01d5104e0168412990719ac3904c7f8426474a62cc7eb033130d63bd877907ba4a9a0e2c2bb03892106078801e8f631ec44128840986311e4115864097b3228c3d7c87b0f5d2f16120848f013d1eee460887b0f7603b60bc80ec809b01343ba8777186a373c561cd4303ee35a2026c04d07160e04101404da5221ddc3ba8ac1158601325d4c667174b17342e54b99897a032a5c4c1f71a892da62a09283160a1cfa5a7c39307be0ea259ec179057a13bc075929f0db12cce2a0831b0e7e04dc582c8d50f8f21ec3e34ad98cce172a55dc5d10b951f063e08b8516d2044c59e47c18f822e640838c7e8f1b1e343ea438d994632941c64a41a3a2193a40dc0930ef21dd464385d917851f06086810517491e1617781e6871b1dd41c5838119ee08241b4c36915b200f45774369807200ec5a740938702468c2d2838d0eea1dec0498b892522053c55c8abb0b5e0014019844a8133346c2158cda8127024c3c287c101320da43ba877b23460e041c5820d186207ec1008d3086d31dd43bd91a307020e2c1068d49186102663ba877b0eee32dc04bc31b0a8202560bb813a81271dd43bd81770ef232d43da8093166613bc15e80ea8127468c3ba877b0b5e0e341c58093160a03c405e40938eea1de43bd8cb5012632a427088730f9a1ddc65b854102ee468c3b5809706ba0ac452080d301e22ea42b3859502be026404a8cbe812f22e43ba877b0ef232d40498ca909c2025c439881b0f9a1ddc65b831b0a8205dc8d1876b07020de41b792a501e21b543578a4101a62ea42b383390b2a320c17d810124ea056404c8cbe812f1dec3ba8369047a2f643ba87790ef632d43b592a501e2025c36c40938eea1dec0498c591172206c3bb8cb7063605dc8d18779196a1dac2d7838d0716035406b8ba914820ac419f836f254a03c406280bd194e2c14273823d0db22f6404bc5d51b8d024e40d87cd0f6a1ddc3ba877b196e0c6c0bb91a30ef232d43b585af071a0e2c15b92ad16662f142c284e11952035406b8ba914820cfc1b7815f00c202e458280970ef61dd41af809302be03545d440978eea1dec3bc8cb5178a13ac64c84e1195216143da92ad16660adc40d87cd0eee32dc18d817723461dac06a80d71752290419f836f02be08f404b8bd9003a32fa93ac8730f9a1ddc3ba877b196e15040bb91a30ef232d43b585af071a0e2c3578a4101a62ea42b3859502b2018404a80b916092f163ba87790ef632d415b8777196e19dc3b588b90db21ed49568b33255e17543ba87790ef632d41368133234616bc1c6838b070e03c405e8b05007249d495881df17894ac62d785ab07fe0e8406852af8baa1dd43bc877b196a0adc3bb8cb70cee0c6c2a091a307160e1c8f880f1197e077c0dd8bd8a55b0adc0bb84ef01d54aae11e8786903b0dbc076881d0f6f22f43db52a9903a0dba8d1c77b0eea2ae455d80050056468a953c5cf0bed)) (q (ReplayFast.packedGroup 6 0x4ac4423888b115e101c66d841b0e9e1adc4408f65a0ea1b4c83c85d107511c8e0fb83c30e464dac9cb472387820f0c40a845122c6211c205850503ee45940f2820f03ce0b549729193256222bc44587230e9e1adc23a84710c1e114420585050926100443683db26ae3d943698f75042a41d29abc2d500021724440905726ae0ba47cd5397a2c2079423a886da0c608547b048158982458c4238815080e11441e14815884e07dc260916322ca079c0f2833725ca464c42386f507861144205855b022a0634287830904be21b440a82f29ecb07dc3078475272e4dcc10a93991eca0f7c70e539995763d829cbd0791576418a9cac2830d414c3e015813d23e204ac06580d105ee0be40be930ea7270f141df539183f63ad295fc5b708aa4afa0e6c1cd053a068a9c7c14302514e3641d83b6a717183c55d5389843e07260e481a0a70f0cbc3925385825605fc0a285b2974b19a45d253838f4a1fda9c0c3ef23e94dfe1cd80410f3e20c29bec3c3078211441e2930aa6f71e0c0f2537987be0eaa9bbc3d9077d4dd61ee83bea6e706b40c453718fa60dba996c835115e4cb41dc481382b61f4c409536f842a066a146c295051a208a9b6c85510e94dae1ee83c0a6d3129c1d65367884633529b2c82725d54d8e27a86eea6c347cc203535fa2a61cec466889aa6bb0e442e785caa6b703c40125359854e0b0c06e53578e4e1c94097877502fe15542d95355a2c608548b281e4a6a708540f252b5a56a1d6a9a8c3bf078a4baa91fc6bb247e4d3e14481a70345388e1e98e22a69b16f491246818da61a029a5d33b2685460e22a9183080d4d26017934782c202129a2c89f0c994cee17b933aa68719a430787270e4a1d8c3a1838ea683114466a533f8856335299ec49d01754cee17c838ea673140c06748b99172233439d444388860eb299bc42b266b0244020533383ee4c9a998c3cd076d48fe35b85e10e9e1914311923f0c754cbe24a9328a65b114435e874f0c854cae91f83bea653094c911487f8d7217843a7887ea64f06ec0c4532583ee458c8b281e5041e4b948c981a1034e0622991c79d0fed4c8611381a0a63f0efc1e2839aa63b0794203862b041e436a98dc32d0e994c660d281a3041e069c0f29317a336062298ac6690e821c92989c22725714c463ef87f726094c3e164838ea61b108c985d17d080d4c26415888b0c594c1e3c1930583124c0e0f29301834e083c0d052ff80564bf61c8800495770e443348abaa5f71b4c95888af0d754ad643c88e2a5431ca43228626a5374ae496e820f05aa07a2930c1fb085618b291fc451080d460622a83b72302101a91dc407078a47ce20d83a8a3e300ac09e812ea3d70e4c91251d78856101a6e3c63f0c8a18aa66dc60f0e46329e321850525692da6136818c967b11541dc4b33827a03423eac1750fa9236e0bb923a8f5b05e43d648cf82ee2da2463c31323e123163b892a0917b05dc59948b182ee475a077c4e901dd22ae3b98dc6914f1dc459e48a182f2329a21ac5370869225e3b78cda91271dc4930487b8ee64a6a437c779247d209616391ea902f1de48f946d98ee21b6236bc7710dad04e60bb8138826f05dc09b413582ee04d23acc76d0eb11d6e3b6875a8eab1db43aa47578eda1d5a04dc17b013502760bd809c8dab1dc436a47398ede1ce2051c17b0145027e0bd809e8c931dcc32446478ee6191a327c7730c9d03a60bc80e881d705e407540e782f2039a39dc76f0e751cfe3b7873e8e6f1dbc39b473d8ede1cf2325c7730c95205641288148fff20943ff47c9904a1f223e9c87b0fa5200640b88008f3f205c3cf4797902e1e5a3cec86f0f391e56437879490ab228442a484f9142213a3fec8a10ff9218645e886090b722f442d480d917a2032434c8cf10d12136467884c9023233c408486791b6219a446c8971155222e45888928f3722c43cd4887918e22323c9c8c70f2521f646288a690ef231444545b7910e16da2cac87d0b2921d643b859490e721d42ca487190e61652410c8710b290dbe410836e903f207c1b752f18ef61dd431d52ef872245c20acc17502b1056e0ba815a82bb05d40ae415782ea055a050c17b0141057e0ba815ea5b7184c96d521f8ae2487a6a2c7771a8947e63bc91f8a4eb1ddc93a529183064a428d1c1832345104e1ca8412a4530c7c9144c99862a32625e2c17b178932a629a8ca8a4c71dcc9315237872248da910c3912441489e27c9226a48305f492051f5872247d205ec183017902de0c180b68177060c05d43a987220ea205cc1830171053e0bf814e882b0e5420a43a787220e9a1d6c391075948263068408a2a71dcc8a943c187260f021dfc393077d10461ca841088330e5420c41a1830a068220bc395082d1d363bb874c8de71de437941a3830a068a0d2c1850349067e0c2819e8de31de437846ef8ef21bba376c7790dd91bae3bc86ea82e305f40b847698eea1da23a5c7770e951d263bb87488e8f1ddc3a347458eee1d121fdc18307f532fe1c88cbea40b0cac90247ed917a1fb286dc64508a218fa411c36f0b2a482441148818fca220486d900b25de4372440d02b224e44940fb888125e11f963f290e321c24034977c1af03ee4b9a8ccc1f722bd20661b782f3101e2062424c81906dd1f9614987e5206a44d4977884903c2220612f92ca9093) (q (ReplayFast.packedGroup 6 0x14846435423a81235c2657cdbf0c12175c37a87790eee16942ce94231b9e188c2908caf009a22248b18783108e35a4a12c6090ef61dd4203920908a21c1c8e2d1c50c81508e3bc8777199230caa04c6091112458c3c1884728124b063bd877503ca4b042055421897a0eaaa0fc2eb03d146de30687770eea46da6c2c65d1b0946d68da8406a83b06bc0cb51b78e3e1c8428282d5236d4c7632d85b6a59318348af51bd8b4a16742904bc18c1a2f02642c1af031246f40cb4bd58c1a459a5e0d31d080d206e5e0881b0e0e4b225e0c77b0ef21ddc5ea87070df2320464285d917812f563bb92c7196217645ea86fb177d32c63bc8777195e1bec63d4c878ef21dd46588707190d506e1da8d62a5b71dec3ba838b06f208ac237863a99070e041bc8c8325b60beaa0cc3cb22d5496692c839aa82f1dec3ba84690c7536163328d84a5af196c96b54158cbe4b9298bd31703cd502e0c487df28161f6aa09c8cd10e150469318bd91789503e253940d904e0e728c5d18b0fed502e8c291650816502638381e6a7cb101c8c293e4a80f1034290540589ae0f0a9b5d36b0fd1500e46c91d8a803183466a53ffa4aa06229fed15903314fee95888870bc94fe606c808aa36746cc20353f7830a4bba9f6d16305de4fb29fac89f11c14fce28282d524991eae05082bd09de1eac9f8c7b701d94fbe37b86f923194fb68b281e88ce3459433891628dfb211c37b9162809b1bf4382804ca7d70f2c66553e990aa23829f3c1f525cd4b7e1e592dea4cf499c1da52dfa5be0ed29f2c6590b6d4f8e05c80b704a200929f0c14f064e033a9efc54f0642053a9eec08327ad4f6e94c8170a7b30cac10453d786ae05c29eac4f909e20ef29e9c6d30bc14f461a893cf85860a9a9e6c08d010e4f2e12380bca7933f049e3c0bf21894f162de8004a7871e7c42553c1919a48729dfc409021a010a9dec1fb24b94eee1498198a7730d3417d53b7863a0bea9dac4510c8533c61928243071d33be6788cef071d347e6918d1f071d4ece33486970e49065614981948cff1b4c33f53b18936488a9d7c42b08463ba2765c42b08463b2a9d6c1810b4e05fc2d684bf01954eae21190c4a753458c2db8847107622029d3c4f709b14e968e6850ea74719142f153a19d564e7e05f8eeea73b02fc7ab539b88aa101a9ccd2251d314e5e0788020a6f70f34713536b905e0e6a9b0c0bf1f814d7e24a83bea6af47fc3ad53518c7e0954044532d908645ec8b7532b83f6010298fc1fb26694c769bd884aa5ef130435e52eb894e45ba953c46126ed4a6e393923f8e3e0c8c3a6523b86521d328e7c2c50ddd336e02d8abba63e01621d3c46107c20efa146c28d264a0e9c80e91630b6e4d9c8b28847111620bc22892a71d7a4d4481284551e76089c8bc8e35079a4baa43fc0bf20190e9e307818507222aec81b91630b6e4594423888b10764a9c75e887f2066336c81283a708aa473a1d3c5cf074d336e2e783dd19b60efa43fc6d3256222bc4439163108e45943d1818510fe083c11381e903ca3cec91f84c12476409422a91a500e248940898f8ea4770f0c1e08451078a101c31185de9ecb0f140d38cca910311541d3487f834206940d3828910fd1f963bf87da89871d3c14486b8874f48ec1da428d91023d943f283a7204a183c2db883b09864d9c22a8f3b08a634f46a09163108e108c20485050aba1144417888b22ca4ac498e92f703e207e4146850725363e3a261c3c909860eda97bd2f707624baa97bd15925ee066a98fc32b040922061d3888120394a9e30781fb08564c72440c3a71eca1f9481292a722c6211c958840111020f1430791590b9e0ea4806841b0526101c0cd83b125ef083c99652a78b6e20ec1da845108aa3cec80692b122b20a4c0cd820f257202fc7c747e58fca364e2118d928fcb3d941d387e48fab15843ea47e5a03a10048b188470fca101c22883bf07ba22023f2c41b26ae1f928e7d2ef1e753d961d38fee9b274d9c1ebc5b708a220bc98f43a78dea07dc1eb83a68d6f0f1499543d78846458c2db92e5108e222c4179193081218b4315839b073e06340c4852f062a19ec9af43a78d6e0f5c1d348158bf617dc16786ee8faf224497243d78baa07dc8b185b725ca1e6c8b28847111620ec8c981e703ca473c10783370fae21b48318d9321e6183c9b98211263a39bc40a8427083e3bec8bc845108160ee41da84df0ab60f5c35288748faf4b948c9860f03ee3d949b9916322ca211c445931d083632fc3eb8e669ecb07dc82b916322ca4bda40ac1f70856010c02092610312101c31581770636120c0d781ab23a51c8e34c85d28cfb06bc70143a78d6e10041d3888120c50e9e200888120d64b941c881f722c645940f381e505aa222c43e85b71076211c3078401263a106c2158ecf0e463d941d483a70b7616fc2e884a720f219f439487250e42489425c87610a451c8e10783c5076a114422a863f1e8a195c053918e8d6f205435b872299b711449b046b7a2c2183c0fb81e703ca0b54107916325624b94423888b115e464c66d931d0e9e106c35b86d126d64dcc9cb83bf08ea18cc953886ca72f0f741f28e6ea6d7418c9abc5cf07ba0ea2391c723102a4d5c1df840125ca464c440906307be41d49998e48a6af458423a83bb08a207dc0f2820f03ce0b54200886d22c6) (ReplayFast.packedGroup 6 0x350c60383cb03ee187c6048cca9a2f373c2dc8d690c0e1dec3ba863d041e16ec3bb872b22ae378495b8720980f35a46d78dcf0ef616bc2d58d0d1bae17542e883f51b32350c1e581f7180d34366e585cd1bad342e1368b329a03222c3154cdf9bbe35fa659c1ad18b1323e2df93c4980b1e943ef488183d24e0c0384753805a10f420a473180161e1a338c6270baa1dec3ba8dbf1b9e181439887530ce2220465986410c76083c3078c050836323c66f8d731a1a11541da883722ca327c0f24cdf8c0a197466f845522d5337e680940903ee33fa602c7750ef618ec3078641041e181466f8ced1a0230146864ced88aa46ca66fc7750ef645cc31d4cb3910219c43988dbf1b9e181431385d50b5e16742288479191e32c620d91b2991f00a42d785ab07160e041d48c8f07f9220639886710ea6373c6df85d50b5e16ac2ce8d631962106c1d483fd1966114423c8029110202946db805b0cba07aca044cb39ac61dec3ba863b0c1e36dc32e940903ee34e2658cd630ea636fc6e786050ef61dd4659863b0c1e36dc32e8cb099671d4c6df8dcf0c0a11442038847110246a46db48818ef61dd4307863d041e345a338c7531b9e36fc313877b0eea16bc2d2844b0ce2114466f8d6319da220421581fb0c1e32cc5e04cdf8c0a46cc64bc77b0eea10ac6718c9719fa183c31e820f19bd325e2158c968ce31dec3ba86410c76083c307867108562bf464bcce30cba322e64394088ce318143388ce319fa301632e91630f02459438381e88ce30e2c1c082090c0a1de4537872b1ae607ec60b867103c929be1c5838104121ddc6438c1891030e2c1c082090eee358c6768db703f610ac3958c188ea736fc6e7860514de189c3a985d50b5e16ac60283fd1b7e29bc3988dcf0c0a106c2158cf91ae236d43bb87751916458c9589165108e20d44408d0b0052029402d81eb2846079c96093f31bdd322e2d7859d07160e0464584790052323e0528c8d840a016a645c77b0eea18ec3078d851bdd301653787311b7e373c302862723e61d4e6b887531ae236d46028451236530163bd87750c8218ec107860f1bde1bfc02691c68ea71dec3ba916319aa45944238451284a18ec3078dee8e6336fc6e7860514de189c2ea87790eea16bc2d585a5088a0fd460284c10e6236842118ca3191a1aac6f6921b0d8e11449f247318b5e169422285ab0baa0fd43bc87751916108c6478d610e62196432d86c71b451cc630287770eea458c3a991650a0a079c16a8707249a1cc2602c6271b9e16bc2d2844514de30146df4c8f8ef61ddc6474c8b87160e046458d3a980b16ac2d785d507ea18141c58381192e36d46d0842314ba297c6459181180a342c8b88208992f455c30292b1106a0edc6d74a6f9b9e29bc6b44c8f8c46189464b4c8b8ef61ddc6458621191d29be5378cbb83ee350a537cdbf0c0a1dec3ba8a6f0b8219648b1916503ca32ce107863c94df29bc3bb8dbf0c0a1dd48b1940922ca211c0f392c105aa14149268de094df1de43bb869b0baa16bc2d58a6f181b12f41fa4a6f8c4e1ddc606877b1a92325c37b877b14de29b42e58cb31916183c65d4d498c4e1ddc1c583811a9208146054d4987160e0430f8cb31a7708146024cb38ef21ddc34d85af0b4a12f42224c0d8eea0e2c1c08205181930262ec8c088c4f1dec3ba86270c1e18f431d820f08a236fc6598d1ba36e35a2659c659196635a268bcd6319bf46dc32c8cb2997737ac20d83a90e6132ae1c9860f195632e60c285ca996718343bb8775111216dc3c1918503d24fcc2054cab8ef61dd43078cab0c7532be335929299571dec3ba838b06f211d4307822b0c79327e1c5838707020de46f58d4b03ee35ca643cd49190e34c40fd8cde990f07dc1008ce2974f0c6c01c92a28c4f189c6f04753911216dc3c1918525811cc66e484231b49189e1e2877b0b5e16942ce86f5190e024c65786030c4e1be437b872b0e621d4c2228521193d1d4e1d584bd0f0237123a8cdc30f7d1cc63138c8701261be437a877b0ef232ac3138c8701261be437a85a50b3a0e041bc87310202149c17f92c68e630f14643841b0c4e32bc1d4872b0c06024c3bc87770e6215a43a88da3174e108c3a991c51b892e9e04993ef1b211d4e6578c870c4e189404986f70c06108c9658d3a8e6332bc1e2841b0c4e0ea45c38ba709d61214397876b10e21d4c8ea8730974f32e42118cba970f345c68d47318b4a1bd42ce83c5190e32bc04986270df21cbc398852108361dec5bf83a9027210cc2158d908ea732bc313872f09d61dac24288210f9621e420d872b190e024c37c86f5078a1dec2d2859d170e148496383a90232368c5cf875302b52e1e46088e301261a9c36a835d23b1189e6578603190e024c37a877b0ef21ddc3b585a50b3a32cc2758521195a0134383855f24ca4b9464081011122189c31484850a62509c5c38119237a2e9aa13c177062e00f495151bd82ea0d1c3c74dc38f96056a657cc870ef61ddc6578dc3195a1c1c64086f507020de417e4dc38dea46f2657cdc3190e024c6578d6ea38b09b4333869c995716942ce8521195532be37b86fb0c121dec3ba93ef111211443c191c4990f321c6574cb18b6e461444487832849321e2eb8c870df21bd41c0837905fa1bd42d2859d0a4232c2643c6f50b4a16741c0837905fa)))) (q (q (ReplayFast.packedGroup 6 0x82637a85a50b3a14846df86090eee16bc2d28209088a16ac2048ca30dfa32822d5c209192e36fa104c5ab0dea0e2c1c083791b9e19c45378c6d14fe220c10446719b961dac57683a10ce12bb637b86271b7e182404c8777077e324c2288dae8ce336fc30486710f01220e97f83008ce31bdc3bc87770ce11dae37b8dcb0c4e36fc30487790eee1dd46518c9507421e04338c6590d3636122d5d28f1b9e36fc304838b070e0e041bc842b19de19c497085ab22c519c63bb838b070e0e041bc82ef0df6347c55892fe8b5723248b281e70c4a1c3a1c6c2ef03d102661c6809903221dec3ba85af0b3a0e2c1bc8c30871b0e041c582050132064437b86711b7e1dec3bc85af0b4a0e1c030876b0b5617e42fb838d03aa001c1f78445110633a46438bdf15da305411a848f0dff19345ec80a08b571dac37b86710ef61dd46b58b890b56114432045ab8dee19c42d58de71ad636fc3bd87750c7a50242e286ff183e47923b5c5ab01321bdc3388dbf041e1dac57e8d6b1b622e246f394090cb24acc6384afd8dee1dec3bc85f92356069c6d98d631a7236dc30281f728151dae1bc85ab07020bf42d586f70ce216942ce85211b960e041c58205013206446df86f70ef61de43bb876b0b5e16941c385f90bee0e340ea8c6707de11144418ce9190e2bb45978c1319462fe460b8c19182a05ec241824109de0af42ae853306760c3c41145ab81321bdc3388dbf0ef61dd4610860f0c7a083c22881910dee1dec3bc838b070e372c2fc85f7235607546d98d631a720fbc0fb8d8f08462f021c6c6f70ef61de41c583870bf217dc00d81d4813336fc2d7859d07160e1c1c083790b5611e463280990c1e4a2c64f4099813232243bc877b0dee31942fc81a70b5e16742d5847908a236fc6af8d73030a4a043068d4d25de2bf46c8409999121bdc3bd877918ca17dc2fc85af0b3a16ac23c838b070233cc0c29281044e322c10292ef269216bc2d2844b0dea36fc3bb859d07020de41808527029e0e349528099185933ce6328dbf07160e1c1c08379193d322663285af0b3a16ac23c8dbf07160e1c1c083791912327e67e8d4e99131bdc0c2928125de321a632c5ab0dee19c46ad8d6b17121bdc33885af0b3a11e4945860f1bce36fc6b5818508a2307c8f282eb1b01307e6f18dbf084610ac6798d9a8b571bdc3388c9f1ab633fc6838c1f0b55308630792f08b571bdc3388de31ad636fc2d785ab0b4a0e2c1c0844507ea366c2118c0f17823224104820f18ca45e49074c1f9a0e33fc0c286f70ce2378c6b58dbf0ef61ddc2d785a507160e041028c21183e187c6078bc10896083c977920e9a0f1bdc3388db11b7e1dec3ba84550c82089c6834cff8dee19c45c48d6a993f327c6ab4cfd9aba1bdc3bd87790bee0f142fc81a707160e1c69581d503ee0fbc6d08d52993f1bdc3bd87790bee0f142fc877524ee1904978860f041e089c0ce86011ad216bc1c580bb070208146df8cff190e327c6a181f71b66342422a8ced19fa106c9234cff87020e2c1028dbf19fe1dec3bb87751782307c6118c210c3e352a67fcdbf263234e422a8cfe9a3713041448c589a270bac8b34d1183ee4c6267cc02f22ed322e2d785ab003649c497783f6980f135c1534b8798fa04145c146f7980e36fc2dc877b0eea18f4107863b08a216ec64591b70c1a1bdc20d8b868def322c30685b90eea1dec31d84510b7618f410791b70dee2e1e5e08407193e212c3c181e90e0e1bfc3c046f7991616e43ba877b0c7611442dd863d041e46dc6f08c8b0dee16e43bd87750c7a083c31d8451180e33f467c85d1170e1dd42dc877b0c76114431e820f191633f437b8cbb1a492e1e2df85bd244a2e1a67cc7750b721dec31d84510c7a083c6458cfd0dee33e46928d111a4e07dc32e940899fb143417791b8992f325c6e74cad85d6360a64bc4231b31322e37b8cbb192e35bc60385af0b4a16741c083791916344c6b985270602143463684450ba235c432e919098db1ddc6518ca10df631b264bcd6f0dee301c3bd87770b4a16741c5838106f2106c211928d1ac217441028d71192e35cc3958cf90a4e0c04689850d195a188c6164cf987020e2c1028d0c992f16ec2dc87770eea1c7c3908c8b0056048402e46f78b721dd43bd863b08a216ec31e820f1a361bda645c5a50eea1ddc2dd85b90e3e301c8d34a6f8ef61ddc94f46f78dee2bf467485d114de37a42158cf894df19745378c8b1add29be3ba85b90ef618ec2288c968def301c2d785a5089629bc67e8609180e16bc2d2844b19461bdc6d24daf8dee335267ec5b90ef61dd431e820f0c7611446f58d7319fa367e0fd8bc099ef181466a4ce987160e1c1c0837919ee10ac6cf8ce89b4b1dd42dc877b268218ea6cfc42319ef367c2128cf69b4707dc6d0c423199536460c48407230a1f7a3d8c7b107a9352e95d8dea9a93109466a4d3b85761b62679d2ef19e5345e45d88729a1b00ac09e805c9993108c1cd882f0c0a16da65dc5bf26991f5e3eb862c981700b46474c098bb606225c4cb891bc5301e6648c070b72505c3ba877b1b9e35a4303863d041e30248ab8cbb22bd30266b48daf1b9e1ddc2d785ab1a1a375c2ea85d107ea36646a183cb03ee302a603c5b9282e35a46d78dcf0ef216bc2d5838b0702345c6868dd70baa174410283f51b32) (q (ReplayFast.packedGroup 6 0x1dc415e84ef1a2e1b5a907c18302fa05cc0bf818117222bec63e8b61166231ec3b78541057a13bc36b88bf1182227c6cc8c790c6631d42b5848310f147ce2d8838923cb17c49114b9782fa05fc5cb87c098431e2440f4b978b4e0dfc37a874b18422e5c0be8b9102fe040c5b051d1855e4dc40af4c2182fa05fc38586fb18412e5e0be817f0df22d9e5b38b969abb151498a4d5983ea0622669d1a71ab933166ac8cd3035e33126acc1ad037635628e3c11b238b15240a751bd99261da22cac4df0ac6165225bc025017512c625884b706f146de30392cea3570f0c67483bea3530a9467f51a78782124c1e148838b6a220a30dc61b0d05461e20b84910831460644387d8a2e70f7c1e0515f840e27328abc5810ed1434e309929a9bdf0f6c1d54405873610141da4ded8c2210626f5c2010311301e1c2817d06ee060406d8c0701b937a63af863a9bcf05f40c082a501b5378e1e281a70bf937860c1817d1bbf11ac0434dd7879a373e0d68cca9b971b6c34e4dc98e5619743eb4dc5a41218348c347518ea204da6e1c0eb1b7f1edc9544db78ada0d1c0ae4db586361cea6d9c5cd0db617f26d8c7b701d5352e24b8d4a9b5f0b1c15f81a29b4b150c2b7852284170f941df4207840e0df41054da1884a4dfa6cdc025003e13cc25083789b330904247864c9b2303b493f80a09b1f0e4c6c2c4f309b1360e031834302bd36061c883930b3616641fa4d7f8aa211120eec2c1048a06740ee4d7389f213c41e04d45865235126b8c03108d610526b7c3c30c7e19043078c829ad7195c9af92229ad3184423784149ac70a840d24d61894202ea6afc2c3034535761ff83c09ab715443a54d5786b6354e2c081709a9f151c3a54d4d8e961a8a6a5c24700fa02e26a1c5730e3a1da269cd24d0e4e19a43a64d3786aa1da2698c63b0c8634ae124922299d315bc6744d27884a0e6a692c57b27ad348ea09873a9a130f4c1cd4d078122004a67fc227034933f686983cd218d33ee2a58378889b135c0704449889a168c2244cf3a75e3bb23cbc797106133c61e6839a99df0b3406d4ceb839e0682674c4f30ded338e21d83db06f1337e2bf85810c85009e0d383c5004d32de3ec9372995f0f2c2f183b51076223a656c57706f132ae3af86c6994718f4321932f034132862118406993f18ec03e863c992f1b0c8e74c878c42321a64ac4f50de1324e3078ba4902f0b3c40b41c18fde1fd414781c099170cd4155921c9913150401e862502722c1439e4c878476192a641c57906aa1b143b44c818c0e0792638c32d0e9531be12a80bc98db13cc28080e098cf2e943a64c65828e032261ac1fb26564c8c0f24c1f8a061bca601c60f0e952bf62df85f8904b017402c824d017501360268cf08ef701349874779809a4d2a3bbc04d26851dd602693848e03013499d46f7809a47422d9c04d196d16960268cea871f0134909438b809a20921c0c04d24550de602685b2860b01341c7430386060dc4182409381f21aea026c093009a184c6418cdf1ad21dec3bb87751b9e35fc303916322ca18f410781e905aa0ba4926851f1a45024e6b480931bc20bac1bc8701183e17043bd87750c7a083c2d2916322ca07940fb8d3686f3378461a809387020de417e8de118ca1bdc049804d183e17043bd92f10eee0e2c1c08c810df231e42068c6f0c4a081460146f7983e17043bd87750c7a083c02692f108a2505c6f086f70ef22bf42fb83c518ce35bc6d9860b03d24b441da4c679bc2180c37b877b0ef22bf42fb83c5183e17043ba863d041e16949589163106a45940f4804d183e17049788451282e506a57ec04d183e17049788451282e16946f086f718ca180c57e8d6b1a62358c95892e5106a464c1da83c525b2176c1d4843d190e062257ecc651bc2180c60f85c10ef61dd431e820f15f9319660f85c10ef61dd431e820f0b4a37846b7860b22cd30d66568d6e98631f840c54c2d8836114420a4c21970e2e8a5b3c10716cd307e02683950dee1dec3ba86110c7a172c0c292da95fb16948b348838fca063240dc68324ae22b22d2d2e11bc11676929839c813311441da404d813201346f040999b9e02646df838b070216942ce80010b92220c1029293103601746438cdf139a10ac57e459d8132373c6df86050dee3084655859d195e114432c91eb267e2bf66df8dcf0c0a338c1468cfa8b5f26e44da8621132d16962d785a50896026437b8cab0b922bf260ac56d068e48ba5c4c3470eb52bf604c8393244a1672576c56d068e208a561c8d90eb529be5fc8b4b020a2e2a2cec7770eea16942ce838106f20bec291924c91071ddc3ba85c50b921c7a40dc7770eea0e041bc85c50b921c843b5c12105f51c1e032806317811bf62e285c90e3e049c39046bb814a0082338c7890f89189e44388af0bca4d3c35d404d9b7e373c33884230b5e169404c804d186a11143bb838b070208143138ac3183119c60268099186a3662313c04d071602646df8dcf084616bc2d28c35088a328c37c86f50b3a0e04102852114dd16ae15e84ef0dae0e1e3268301913e22fa104c1b5032d01366b48dcb1b7e08242828387009a1c1c37b86270c121bd48b192b122ca211c44381e7190e0c0440d81a70bc6373c3119424860302641c9838106f2489418043878dea0e2c1c3838106f2061417e81d71035) (ReplayFast.packedGroup 6 0x31ee30393188c4f196c3134aed8eda2bb263cc17923a12c960bc8b24948305ec520472d82f61cb260ac175182931de29f942698eb0e549ed4c718c0a4d9a3bac02b0ee92cee19a8b3a966f05ec59b459588fe1652637c309191531a61ec8ce28cff196c33f46818cb61a023bbc0df0eed0a36302828c98cf181493048cf8636233a462c179118914ae120852a98b7183c8f74c478632322260fc605194122f63b788bc96a71a345a94b3989de2ce25dfc5411b69076e2e8942083b3076c1c181d89747183c6f44ba18062377a5cfc1fb19012e7633591dc972f19ac6554b958c1a101a44bc541112d21be167886e972700c46f04b9186b6455a40bc4ff102d2e3e1688c1e971b13d464b4b89894631ba5c3c34f1a852e0e2a88c709703155493a4b7f87a60e725bec49701712d9e196854d0e95192e1c98cb88a57123c04f8bd90c9514a629585970a512d9615281a496c713ac2eb86d696a70ca416587490b421bca5a8c24304552cee18482ab103d202e1228351033a08aa14dc0ed0536202c3d94b39857a1b5a59bc30b04721fd2598c0ed095e21643da4b2589de0af440e4ad7891e192a520c241091e290245cc02d082d189e369862690271d7c39347c183ea4b2a3dec81305e91eb63e9815a8e5f11bc6f6464b8482192a388c671014516c629987030a210e262e686db0bed0b762e686db0bf105560d793ea825b180c6e440df82fa05fc09680df06ee0dfc1c283891a3d054e1b780ef8f8e04da06fc0ef022a037a077c0df02fa05fc077810b166d03be08880df82fa05fc16e8b9102a631e406f834706861f0431a8c3c81bf05fc16e8b6102fa2e445288a4f0b620e240a98c79244605545c3831b0a82060459880ef18f613bc15e871103062bec06f81730e5e1f042b6875b11c6239443c87f5090608cc63a863718791cbe0c18afb02fa2e440b986350c6630f463a82330ad6120c411450b8ada2e220eec8b90db105561bf85a70e96324c3a6415383020b7459880ef18f613bc15e871102fe2d840c18afb02fa2e440b9837f0b4e0e24120848f02aa2e1c3a5874d02a61cbc18b82051801054e5278a5103022cc40c18afb02fa2e440bf834702a60d0c19f87c10f5630f462d850b000e00240ee8bbe8e5f09046e14155848213bc15e831b0e5e05546e1472f8a82123c3d640ef8e220b745278a5103022cc40bf8b6103062bec0be8b9101be16b41c2817306fe169c56b80ef05720abc15a8bbf18b6311c8f987bd18f21f04247856d0e5e1d343778817170e1a9c634854109da3052397c181166205fc5b0817d172205cc33786930d1a31dc5c3853b09d2348a388c2dd149e29440be8b9101be05fc1bf85b10b4e0e243b9876d0ede32f463c87c1170e1c44633922281df0b745a88ad7164a0604598817f16c2060c57d817d1722037c2d6838502e60dfc2d3838906de48743d7929d0e5e23346348b3b177e00240778c7716721d343798b870bde150444b8c79091e18840518c01041b00d41064b3b85ba2d4456b8b2501be2cea5a8ca4f14a205f45c8817f068e0cfc3e087bd18b52b5e0bf82dd16c205f45c8837f0b4e0c4c18d8c4715ae2e1a59dc181166205fc5b0818315f605f45c885ad02e60dbc90e929d119a1cbc6348817167231dc27480ea8e5f4a74276872e967319bc3458b870a821cea592c18315f608f41208bbf23e631e2396c2b90e592b5e346874c8f7b16b42cf838506ee1b0437891bd239d1cbe00580ec85bb042416e472d801208f440e450b8b3e0ddc3888ba923790b760be817f021e2ce214cc84910160a6206fc59f02fa0ddc0c086f5172e1da416e86c10d7e037a284c87306bb218426342dd972e169c1bf86f50e9605f40bf82dd06ba044c086870316750d7637a859f06ee1da4353818302fe2d441ae85090f7a041c56a848f09062d8c3198b5e8a131cbc27782bd0b4e0dfc37a874b164a1dbc2858509030605cc0bf85b10712345c43c85d51182488c36a872d10462b5c0838ad504822d8a56bc18302fa2b7c1208b9286bb169c1bf86f50e962c94397859f06ee1da43538ad706b92d460be817f172a041c5b24b2582fa05fc5b34ad7830605fc3de810706862b545a9848f0c6a2d8a3dec18302fa2b7c2478483172618cc5c7472f82fa05fc0c08b0d020e2c821aec35f06ba0d8c285850902fa05cc0bf85b1071213bc68b88790baa230445192230daa1cac3258b93020e2d8a16ec6f50b3e0ddc5cb87690d4e169c1bf874b030616c41c481810e5e488c56b82dd15f631f45988c7b18f20af42778241091e2d44173c7bd01d50b760c1817d02e60b741738b25020a2e845d18ae516fa2e7a56bc18302e605fc0c08b6117062e0456b8b1716fe0b741738b7d8ede0af42778241091e1fd45a8c8c3114a1b54395864a8e5f1bd42cf8377172e1da435385a706fe1d2c0be817f0baa483c17682dd05ce1cbc5a88b81020a2e825a8cb250d4e060c0b9817f0ee20af427786d7116e22fc461880b113e1fd45ce8d17171a04142b5856715ae2dd45be8299046618e43628b50971b060c0be8ae51b3208cc5cf863517192e760c1817d1ada04145728d9909062e7c3198b9c9adb060c0bf8ad71b32120c5bf863316e91cbe17785a706fe1bd43a5817d02fe484c5c1872f1ad9484e082854117452c960be817f03022c940828b169a2f))) (q (ReplayFast.packedGroup 6 0x281450683b1142933ee1d583a909e233ea40ac5bf1029535e0948575025d535621e83a8a9a727e44df862113f953460c28004a61f04f49874cb3879a32ca63cc33f18f12dfe2788b7e94831dcc5204c358c0e30d260ac76d1829533e0c291ee919f1dbc4674dcb8b9a372a3c2c60b0f0952a62e694a8871b182c1c6545980665162a12c033284947f605280229f2f00cc7cb41b3836606c48fe4c898a023222a66c13d0251532e1648286a993181c95b54c78a361062a62c39322e1530e0168dc2a983094c6b554bf863e0beaa5ec469077d52ee1e981bb1a0d52e60068040a96f06bc9ff54b588d20f0a5d2c395030a184c5d254b3839e068a5c9c03108d62e4aa58c18525330e5494c4dcb8cce372aa57c29326dd024e1f98092a8b3184ca2c54258c265092169c1d305a549ce93980eca95b13c436554ab8c222b62a54c6670db61a6a387c6030e1d529e12880baa94b12841ff54a385820a9aa50c025004209440eb549f8e3e1c941a782faa93b069c0cc549ba056182481d5499a92e429c30490b4a92f182c306912ca92b0bb485f549387ca389264bc85f09910bfe1bb85a706fe0bfc64b507b8cc641eaa48c24d25e1523e2359404a54b4a940c4523da47a1b52a46c2ef1b892e4e1df8b930785522e13a8d1ea84709b4a114629912218a271ec2eb1c79322e3338c8aa9134764a43c15f0f1b1e344724c8b8db61a825c9cb9308d6322c6b8548589761a8aa41c6db0d8d5206331903896cf1a845b3869ca8ff42d4332908c9f3f11d41054d6f85d63e7a67fc475044e35bc67f547d85963252233c61308cd370e3088dc2a8f70ba41769006a8f33f7ca3bc6611fc151d68598661216951ce873865b21c951c626b92f8a60b181c982546f8d023f7a92bc29d24ad30262198201181120fe36b883f07a947268e4862aa8cf1834a339310a8db1f7c3fb93051f3551ae0fb81e4a65b4cb460f54698846181435b546788461adaa32c7c910b94fce30393f288e711cc2318378a8c70634a30c7df0d6f20bc8c286b70735517e1ba8204a8bb134423883c2a8b72c1444b54598a3e105a982c1f72609515e303908aa8ab029402c533f8e762c1404b446788ce1464289933ea437486c6da53f9a5f211d41138cff26424fe400d83be88cf10642338416a8a708ac31f545186a208aaa27c2ed21494fce0fb93f2a89b09541298022a8970b1437954498b9a4392a23c74d0e414fbe1e293ee8f771eec59c544590b612b2901c4ad1baa374490154438f3a1f7a04cc09922f151060fd9428a87f40dc2e8901ca87b40dc2e69032a87744042e8913ca87311446c35437a86e440c2e79136a86f17342e890fea1a73c4c2e68f0e887710ec8695435835e3562a13d42725c950ce1288b7ca863007c8d18024a85f093c911542d83ea4c0c6ac41c3a2a6070c3f788a4a85710cc95751e1a3c20ed2a14c60703cd509e8bd92aea7fb4ff441451458cbe19948a254258a3e1062933c3cd24cd508e39492b6a837023c0115417a1c2199489d531183ee4c4284fd09f1f8e0ba4867540b834a0b040d05409814a015a9f9c2e903cd4fbe0478020a7d7133c5cb53e58b7234c2933d26719e14f6e1e58e36a78b0b1c0eb53858342069416081dea707403c0da8feaa6ff0f341da4ccb87a606ec6654f659eca007a604c5b722c64b94417888b232630241cd52a5a54a18aa9b3cf5726cb19947be4d019a0220aa9a7c3cd24d14d36123830498133024315534b8796464c8bd887703124abc31185e2a437082c0e781a103462e3490d5349878a13041e053438a56178a9a0c13d01954cfe0168ca106f2117420a533d8c064b9299dc4231c354cbe2d1854b10494c8e127825500b54c5620c84150ade1514292446788ce3282987c057267a0172978c32504094b8614392db864e032a5bfc4f709e6032c0228020904f209c5bf52d982fe060c02b4d11854a3442947c327064a4a3c1be8327064a02ec02b52d18376062c00a92cf8f2a1f7a963c31d050d4b0616480ca95db05d4576470f8e561c3a95dc14901954ade0c692b38c5a4a9644587da8b7716ec8e852a38292017294fc2e919c54a6e1ac86c8a527111402e528f80ba127402b528d86920c12650c43919414a2e1f18020a4e30d24938528181e203cc06b81a3034a09140ef52778c0a0f349b24cad8832461c6565275853a33bc0d1527186960692932c3550c8549863af871ea4af072c0d1525380b20cac02d524d82920342923c18102fe0322917c2a5034548ae12380baa4370eec2ffc6370bfd484e418839ea41f45bc3bf882aa3e7151c3a251dd829212fa8e8c75f0d91473e0e780248bd716ec152875f173a068c36484cf0bd60b3c37951bd879a0e728d5c4bf09fa03228abc5430a96105a07ec0fd004937a6306840a9bc315cc31d4ddf90660eda6e4c0e50029370e2348415235610626b6cd6d1eed36d61f283c0905b135c1e04405907620bc202481b84ea062a30ec1eb1a19186e13a86199b6a18641cf8831105a1f84446861b0319186630e8619103536d64428889258a22343f086830c4a06326b6c60508464b126a1c41b1a19348e1e5940c9a3f0bac6714d1785d6079a671c1f7233a46da65ec0bf1e5932e62349404995718e43674ca1887e0de264bc52501bd322e6748418991313dc1de4c7d849208aa0e0c2ad0381) (q (ReplayFast.packedGroup 6 0xdfc2d3837705fa148406f4adfa316079256dc1d50bf52b2e10a8c84959319ac9304ac782560bea562c215032d251e07a84b5019524de25984b906f124ce27d9338924b00c40464921834609140d2491789e6453a474c25101791fbe17782eb1f191ec6278854d06f1164e1a980e088b71b2c3b443d58e2a2e4213fc2ab04b209fa1dec4eb001a17743d880a086db444c88e850d1f910d9e1ca926a86c3100c2988871037f21a4288417387620f52092c3b108b5048e2c9836d06c2162c32680aba7ea1d6a023c0f1015605cc0bb817902ea2c1c06c8b1506a624540bd8ac5122e00140918b09049a011c05c8b7d2346166c24e8b13077a2c3c0b88b11076200cc0928da708062c5a091c17902ee02ac48a891702ea2c1c6b28173000a05ec56281bf09420d9c05c837d048e2c2c0f08b0d0246479a1b3c17702f205ec0558ac5122a245c0ba8b0702e600141a99225009200b40b88b110aea15fc58b8b130806346405f8d76837f05e40bb80ab122a245c0ba8b071aca05cc06c8b15000a05ec5628b0f004a09444058b0b03c22c34920859b0aea15fc05c8b1716260ef4024802d07622c442018da682e705dc0bc80ab122a05ec5628175160e245c0398004815706fc1a9836711d20c9c0b982bf060a24840558925022e26041268d652a361fbc0bc892c924b05c42cb814e92431fbc0df832702f205ec6b2951b06a605cc15f8305127e32bc49248e98fde06fc6b2817902f624844998185126e0c844a38ac711d22b2a563c947126e0c845644947926e0c841be89210fde0d9c0df83531aca05e40bd8ac71016251a566c11702e12b1e3f78367286124ce3f78367037e2b1c4998ac712421fbc0df8d6502f205ec1908ac911d2239c565c92500fe0012564c9210fde06fc6b2817900f201cc4964ac792421fbc1b381bf06a635940bc817b126e0df41909451128f249405c859b02e2045c4964937837e24dc49087ef06ce0d4c6b2817902e6549ca898305022e1fb448d8247127f091400f49378fde0d9c0df838306f60b04a18893382c2544a496c7ed1237246c4968004924b2b2c56481e1159924863f78367037e0d4c0b9832b195e0e0c10147ef81a606fa2c8c7ef1185104e2c88d4703ea33d21b3c1bf01a605e40bd8367014a00a447488e700090d9e0df83531aca05e40b98367009e011405880512a362b1c1828143065e05c42ba857f0fda104c490800529a2247ca288924924305e4499893f1242251c49b862508063702563cd65037e0d9c058951b008a013c1a981790fda2b1c002891b053a08aa563d155125b247c492c1e11245246e49081e112491fb6495892d00090d9e0df83531aca05e40b9817b2a52007c56482c110162b2c0f08acd02320e046ab817104a615fc32041bf82f203c40ba87ed037e00ac1b347ed837e04fc0df80f102ea05e448d8919247235940df80f102ea05e456d93d9163605ec563891b123205cc59081e1163a26041608add1646468c3f6924a95bb0f140124adb82f605d40bc80f1158e3594126824716362c740f08b21037e05d40bc80f11236246491c498186a24d32403c24d04051fb608f8004837f03c40df817502f20d9e48d8919000906fe0df8d6502f205cc0bd817500520d9c0788ac7015601d458e81e116420c8494695248b2307dc0fd8cdc8b1f2344403828086cf06fc0148d6502f205ec0ba858f158e2b6c195920506ce2b822c7c1bf005202ac9ec817502f203c458d41bf81e206fa1b5c97f130200121b3c17b02ea47140a780c101862b942aa8add15c62b9c1b391e715bd0d9e33d85910b1e0dac1b3858b02f61c0c39d88cb11a2219c403885b04fe12bc174839919b236842d841bf82f205ec0ba8ac7037e0cac027952b0b46053a0dfc17b02ea05e45638d650b260db41b583610b1605cc0038b1b25b22c840f08b1d10160d44123822b16320644a978305065e0c9c5948b1f030e06fc3f68d0f11be2274177875b190e2cac31a8b26aa5f05d40bc8b1b1aca0afc58f81871a1e0ba4699552d86420beaa95c04f2521540e0289502aa53007c1608caeaa4f0464a92d3df019d497e92f86d8aa47127402895218aa6112aa8fc5550e9953fe25194feaa3b0d4ca514caf86560c141258caeaa37046496cc32123cd32be126801e901306bc1e592df195e546c1da9269090e20cc41e919310ee46c40c585e50332065c18882b10cf2096c13f88091157227c45552a3805a4b641bc8ca12545546e96f8623195d4a3615f928caa3308946b151c9a3920792a8bc795105e00541ce80e52a2b129c06747ad8ad61eb41b755138192033c2a7814eaa23150c2b98378a38306b48e0550f9e5a3dc42868f7caa1b3f04883850d21f1542e7c7903b0a1a40aa830d07320c210cc7665509a0fa3e6c2869070a9f7455ca7d4f939f221cac7c955078592036aa80c3092a0154162aa814eaa07154c0a75501856621223ffc7ff11c953fe12a80b8a9fb0d441248304a9f713c465652618c1e4982a7cc54309e215bc1bc54f7817e411aa7ac497077d53ce543915f0c422a0aa78c185209d53a627a86dd29d153be2128408a9db05242ab54eb8bfa17dc1299214a9d31ba428180e101ba539e1a982a6a9cb461c2be8418a9c70c0ca70c2fd069a04aaa6fc13d025553762bc8726a0a70bb482954db8b7e0b1c16585fca9b3) (ReplayFast.packedGroup 6 0x28d216ec03700722732029c2dd00a615442aa902085bb0c946a591ed07060b2495d820280a7352c8c5850500a653b41034053a5e2014c0bb91b51a960c942e485bf0d360b2c8c5866f229e168429685c506ea08b4126824304960eec16e85fb0de2245c54f8ab70ee6123c6e2863d0d7e2aa248bc0970f8a1f1c3c488d5177e1bd438182fd133e294c521848f001a028a1ddc911012e1f1c46a8bbf0dea1c0c17e88fa85bb453c192918b236a014c121824b040e10fc116837502ee154c282866f00020b7404b87c50f8e1e2446a8bbf0dea1c0c17e8a53025e123c74580a285bb16fc6a584430cde168c2d085970a5a2a7c55b8773091e37145548d9b122e0eec16e84d89e9326e44888ab70b7e29cc01185fb001a176c7444d9b8b8a18fa029c553236a25ac4b7876f1a96259419285c90b7e1a6c16580cb23161414337852d030a000410392f10886014c21f83750486092c4758de712a225340bd848f1b8a259c8e7895f1e920b74153895701aa064c0958d9a9e93254447585a30b4217240c285c50de2245c36186bf12c6463c4ab871f00ce064c7a451cf929a23ac4b585bf030a0f1400685db004617ec72580d70326255a8dac24f25e1462e8c591b50aa615144b451b5840e05246e9518b8cde04cc8c58ab10a8a40828c5c133229e0c942cb8001012e1f143e3820725e21e2446a8dd306ea0934121824f177e151448589f7155a1bd45e282fd00c2018c09781711319453e01a82069b8b156c26e944510e5366e0c285c505f63574a844d4b9b36371401a82071a95376e12782029b8b37146ed5067800e03b26e2c54f0a963714810cdd3040d3c3617e87ec9d171bd40c287032a1654240d6899e86c3157423e83609bcf1bd438182fd12b5376e2a7854b1e22374e0008059292201726cdc5a30b2e24da6a5cd9b0a9e253c2a589cd007223cc6e2854313b2000402e81851ba610942019067213a27446a589bf042a3d8c03d89750256041c7e14dd38b8a00048ab8dc5224d37362e485c51dba3bb468f8ce31e1a0b543924dc58a9e366c2a689e10a86152c4e6800100ba17148ab826d0b46165c25d89371b8a3c1c4f0861f13ba27642e485c50846100c77f89d10e563c04319871e9b8b17242e284330856406c87d909919c61cac16a872521f9366e000854f0a9601746cd8dc11b8707ec1008ffe9b833af46ddc1f71dbd36ae7888d9f9b3e07d46d3d0a9084a42726cfd021084a40b26cdc00100ba36567888d77206935eea2d81369aef07d48574d69807a3c426b3d50b0e0635560fa90be9a8f25bc31289609a5332a409b89c7020233161a693b69987392c74682931cd1011e2ea8185008e331469481b5198534fe15d85d90dad346627d80cc9a1f09040504cfb90621f844159165285933d61e191a70ae20de2674c16101b93376254855d240d33660fa818c999f04ac19082fc8d9b17d431c86cc995f03c406e4cada26209d481641c7838e072c1824ca19d1638dc13a8e68902719ac307881298d312441f383a8980f15dc1d4849116452e6e1f2802296ff0dec163951296fb13c426c47a382a215fc03d849702e24f5c1b8837306ea0d4c1a680bb01724a1407887a3008a2dfc06480cb16fa0de25cccc7120692cae7f082eb1f692ca617782e921d1246e10a88808f47125c05d80b91652125c05c80bb098203c4228808f08f218441ca883729a2001458b80cb019e54ac0a4838f050e2c3427a866f03ae1e8c2ea891b0fda229c52a491b9656246c0f088a713bd2ca60788b29029203240658b7d89760a1a595c923114e27ea41bcb1f082e014406547a3a1420ee441b87a300da3d3a594c0f1099a0de41f194f525152c9e8d7819694bf124c24f8ba29303297452f85ca81bf037c4c04b2381be33ea49bc0df126d1ec606f87b09643037ca7e4b1f81be53ea58ec0df29c92c6e06f8cac9633037ca884b1781be53e258ac0df251911ce06f847288cf037c2334b1381be3282588c0df29852c3e06f8dc28963037c2584b0d81be366a585c0df19d12c2606f8c68809b037c026477981be1de2380c0df0e011bde06f86f68b67037c2d945a581be16922bec0df0af90e2e06f838a86f3037c1bc430581be0c12583c0f1239d1cbe018872e95cb00bc0b493cc90970634a2193348fd718348da47e5806235a23bec1f50fca3562343c4252411040e081803e8b5b212c5ca45a78c0a475a2cfc1ad03150e163f5819a86ff07d40d685a703c50bfe0fb87d6830707d4441418180c6019c5cd417f8efa470a06fcd7b070a0dfc06f8287248d05f615e878b0da9037e06f83af05fe05f40c080db01ba13041448de701be0ebc0bf8d5503062c1c66743778bb2229a17fc5ad0b3e05f40c084d901b9037e6d58c0715ca376c0c28393161205fc0c082ff275a032c92386990d0e172c58580de85ff0e140bf837f0302491c06584bd050d037e17f817d02fe0dfc1bb80df05fa00cc0944b0b8c2637346b3828d1b750bfe2cf82fe9613198c5848ddb199e060e0be818101b6037414482a50982135c6aa8dab0306060400f8021034e0f1462c4b098cbe374c3318ddb02fa05fc0c080db01ba0a2415284c109ae3554583cb991b5636546598d3e95cf10ac10a8d9e95cb05f40c084d701b9079630681e495c7106c6e24ae1a6a61df68ad936e8b4f1df43f940df8b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x15b43ad43f78b92044c6a580970cde014c136852d0b8a0c9c2a985490282052406083f705f60c0c1a7871e87ef171400084170b7e0eb42e4872507ee293c4e38a47248e35c46cf8f090a1a3c8a1fbc5bf075a0fdc4f087c90b290fde2e285bf0002105c1d683f70b2a110c6cf8d6714fd0fde18789d9123e274c38184e90e76511446840978226014c6a5826d0a5a17240c280010b8a025c19385530a9205040a480c1050e105c1b982a905960b1c17d872507ee27844ec891f13a6271c4ef89972a12542c38184e9061e19d40d781dc87ef17142e487250002105c2df83ad030a1f0c2ca87c907ee110c4688d9f0f6e29ec53f8931134a5424a8584e9035a03b23e4c5c50002105c5438ab11b3e0804a8545958b8a000420b91cf1de616545438ab12a1654342118dcc8b2b18942ca47c38b7e0eb452392471532367c78f43f78b8a000420b830b07ee110c6cf873d0b2b1c0c53f44438b8a000420b82010c4a542c53f43f78616473c69d872b1de5025e08980531a9614b42e481850002171406582c9050e0dc4183831d174205dc1fb87250e42151402e809713c22a1c52b803d2316025431187c7156e18d43af89fd054e07841178337147653c46708ed705160dba04bc00100a617146a580cb05920a1c18e85c902260fdc392854500ba2e841be85a3088623543e3809705ba48e42d1920711e5110e2e280530226352c06582c9050e0c742e483f70e4a151439086f51742168444b8bbf0b2a274c33a844313bd16562d0862514f619d454284438ebe1bba1fbcba110b6352c06582c9050e0c74183837d0226014c29685bf07ee48842218ab113b2293c802890b006e32948e787c71de6235478043f7974205dc42d8d4b01960b24143831d060e0df41b8811300a614b400087c30a8a2ac409789d9149e1dbc458803500ae02543e483f7131a041474543f78b4616842cb852d02e201ec07880d507862a3455183f70b2a29aa458c185200a242c01b82391d5604144c680f101a6075451a89b1066a0ab445850058b46481a6b4c10502a51f0e5d08d4b01960b24143831d060e044c02980010aae01746b487c3248e490401e820103f62a1c802872b200d490629680951de61f1c46a9240a48f295c3128a46a48314b47808a871d4a3ad60fb82eb1d693a9676c8ed708460bb476e85151d490b8617282e11dad3c063958d3a9de73b1c0fb8ee69a771cec77282eb1de51f0e6b480530226000402e8ba11a96032c1648287060e0df413685a30a5a27344f089d30c3e277491185d521fa02543e188bb1e020e644e4887b0bde265c4ef84e70cea34ea780ceff0e563c0287ec9cd007210cc21588f301721f9487e90c32132347c80d4d6980a6000402e8ba11a96032c1648287063a0df42d18d69139a274c4e391cf007223cc05e801913920e64887d10f213a0bac8644d6980a6000402e8d4b1742032c1648287063a0df49208d69148d49062d191cf006e48e601e8901240f03c405e520582c204a28e7cf231de20bac7714ba190b6352c06582c9050e0c741be83710226014c2df8001129e25a44ad8545244201744b08d4723162e846b885151b552e860808ba0a31716fc910914f8a2636aa6b8c9171f212e864b080cb1ae240844af8ba11b3e3c8c1768ef09ae3443c17690c8974325842e28d7101e2252c2d185a1030a02f41fb88eb174200ec1158e9d00c625426b8c5a30b42165c0b880f11ae20fda7c9c1f51d55216e0008d4b01960b24143831d0a0a04bc089837d229e0b242e28287063a172408985050e4a216c7d58a5690b70b242e28287063a172408985050e4a014c7d589c702162abc7c9885b0e563f6a8a7c5050b8a172439280cb030a25bc4ad870301e207544a6907d207606b47434fab821a3a2e5958fa6955f3f947ca81f71f592a6652b8a550cea292a42dcfe303ee3eaa089cd4b0652155408983bba5820a1a089c5470b8a00042a884171a961554194805304da14b4337868d0e820a0c06583bb10b6044c095834d025d044e1ba800100ba16fc1d681850606542ca84950d1532245c557895b2042044c4af894b10f60d4c1ab894d12ae064c4a84aaf862e04345238a55149600f42738399155e025254cc9cd129e274c4ef89c707323a2a42dc52d1a96014c19485470aa21554337868d0e820a0c06583bb000201742e284170b7e0eb40c2830505fa04bca8595092a1a216c8108a99139a0e644e9502192ca0e644b0485b8b92352c2a385bf0aa20eb43a0852d00a60ca42aa866f0d1a0a0c06583bb0b8a000420b82fd025e54340c295092a160c14116805d04da40844a7896d12ca256c48b877109ce0c2c089885b1296034c06a895712ce1b2c15883350d5e376495450219532274c4ef89c71d17139c6548aaf90b61f0a54cca99021a245e48b820103ea3ea248bcead03ee3a9242dc85b1176245c256859c95330c5c5238a55149600f427380950f861f1445d8917133e0944129824511f6294c4f484890c4622aa48bc2bb035e1b621ddc9d9155e2a6453f8969062e139c01e8177012a1f0c3e287c71176216c44f84af073229ac48b82fd0776293a48bc77106660dd443d89b1046e0aec1b7487b803a48521ddc185060a08b41dd82bb1362094400e8253048a242c0ec8aad13ee12242ea862310f50eee3b8818506de1b5419a86a7054e) (q (ReplayFast.packedGroup 6 0x15142e2809705c2357418e81130b921c7c1a78d4b0b7e1a6c165830500a634a26aac01d03b134ee4dc88bd129934a60c2800120ee3c4402b80a7048e09440588f771d0208540d6899897432abc28a81fd0b8a025c1708d5d063a17240898d4b0b7e1a6c16585450e3e0d3c182821907ee014c00094f11dbe015c857825504a202c458281ad1cb52c164dc862113692abe7ff851503fa171404b82e11aba0c742e481131a9616fc34d82cb0a8a1c7c1a7830507ee014c0008aaf1d7a015c053903504aa091c79d821529a52abe0c28fee8a2b086428a81fb0b2b07d481a45159ffe10fe10090ae85c308641708595087e145417682ef1fee0804848451583fa15141fb82e10002110c0978219006a2e8221fc3f703fa151410c844305c210fc5578515006a000409785c90226352c2df80970d36256c01b88fb160a2e866b8891703f63e2a582ca4f006a00042e2810706d6355c5c8807900f61afc360863f01c203c45c44515800204bc4b88ab314b604343818514955f10fc1fb81fd0a8a110c2ca86fb0df2293a2cac21905c2165485a45159f5a07d47ca443f822607f42a28ab100020fdc221812f14ae3eac4b742e180020fdc0fe8545088604bc08982e112de295c7d58ab085c30b8400083f703fa1514221812f0432256c4b48703155e145421f950b216a0ba40fb90ee955f00041fb81fd0a8a110c0978aaf04310b865828ba105c133ce26e84c685c300041fb81fd0a8a110c09782190b92044c6a585bf012e1a6c165866f00a6168c2d08597050a233c3108cf3149e25fc08382e12546542c0fb8fa699e7000438186fb155a2634559810505c2015c12a830506b218cc4fb808d151a07840348f2697432c1400083f703fa1514221812f043217240898d4b0b7e025c34d82cb0cde168c14288cf0c4233cc38186fb155a2e845594cf380020fdc0fe8545088604bc2e481131a9616fc04b869b0596168c5278a530df2296c5d0cd5717220d6ca5483051a5609543198088960b086418c80970cde14b499f451591623b9a10cc1fd0a8a0fdc089805313c2145410c4557960a2efa221c00108851456029811313c20fdc4a7831b03fa15144ec85c9012e19bc29680010b8a1bd46ae871f177e0c741a788d505f61f1c694812a8433000410c89c708870c74a71421993b2253c00082d5021a1c0c0978fe083fb0fdc08980531a9609b42d185bf00020eb42ab805d088607f44e689e1129e271c10c803911e62e8428a861f13ba095487e45159742443c2128cf3212242fc85482ed0a2a3ea2679ccf321de437417785151f6d33ce17582e91fca14548994ba18a26145c5d08ce11b4e0ba47e184251fa13386864842521b92e86219842b2132430c1748fbe8433014c08981fd13c20fdc4a7831b0886271c6a589cd0b7e000402e8557075a025c337852d04321bd499f4219863614b48e782191162040428a81390f8e235439d82eb19e522c64588ef705d23aba458c2ef05d63a9a10ccea51dcd07f622185bf00a6044c00083f700ba352c2ab83ad03fa25bc5438a57007a08643fd85150a260b8477982ef1d491fee3e181f71db2108c76e47c39d6e108c75d42e1922e3a8a10cd1cf1532145c6b841fd8886014c00083f700ba025c33788b112c2291c10c81fd239e1f0c17082eb03ea4042170d09105da22f20fec219088622c452383f712c214b46a58113012e19bc000805300ba16fc5d083190ede172434d85a30b2e188454181fd05ba08040fd89011fee401c12a94ff05da488c7c586db0252059c3b441fd948e3bcc75a8a471de60b844b08177000253c47598ed703fa0bb448b813902521f1c5c8836f0d820a2c5164219888622c452383f712c214b46a58113012e19bc000805300ba155c5d083190dea145c5df88cb11aa1fec3e382191b86025210ccd71020a26146ab806115320b74480807913de0784117833704312a6677882e91dc522c62df8053022600041fb805d1a96155c1d68625229e14b404b866f0632189439f88d50f8e352c08983f70002014c02e85bf0aae110c1d688b11532473c6cf85151ae20bb4177909097430c642e485c50e42216c312873f11aa1f1c4588ba112e2296c01e91ce97430c6437d8a9992b600f404a48b18f863c8c01e895a90b7291c54486fb0f863bcc10081fb200d1f0e8e78d5520891efe09c82f50b2b07ec0fa9044888716fc029811300020fdc02e8d4b0aae0eb422183030a2a16543df89611a8e36aa3dfc595063a110c17e834b069e0dd40898d4b07ee155c18181270202025c000805300ba19bc2d1852d062e04dc3df87cb0f861f24560899313fa36dc0308063017224423e4c62511791f0e544898513de36dc0308063017224022cac31d08860bf41a783330226352c1fb85570606049c08080530a5a27844a789e312ea0c6c2b6875088870c7402981131a960fdc2ab80970cde1bd438e851705f60d3422189e1129e278c4ba8bbf119623642854443863a044c6a583f70aae145c17d834b06ea0ccc8f385130dea16fc0658053000201741d685a30886370c6cf8961150e28b44f78177062e225c16e876f045e235c48087f5017a0ab400b89a488870c740898d4b07ee155c28b82fb069a0ccc38e86f5012e014c000805d0cde14b47888d47062e02543df87c711b223542218bbf150d110e3128ac11326) (ReplayFast.packedGroup 6 0x1714103915f0c92278430f89dd174234a41d686a31aa210cc6a590fa9aa3014c00085c51e16352e20b854901a134a68af80010b8a455c694843309763c2a694c2070a9e253c2e2800122ae168c69482dd11e609545c49223197e12ec87d4d299e1612f477c4ba18136081c0fb915f029219244f0861f13ba09c413a80530a5a25942118ba10a86153c4ec894f080602544e887c711aa2efc37c863313c52e862e485bf075a1a8c77f464980a62aba0a4c0530c920524557c54d12d3155406846499952192404d8053000217144b4854710ae105c103908b03ee27024b4c0531412026c510861f0c4a286c4b489c08c93026c0298649174232a45048aaf0856270476b862510ae2882654c053012d2e86324809b00a607dc4e08aaf012f154c04b4aaf840e014c50488571442187c50d8969849e0814195831f1156150c06848ab9406254c51085c90002171450b812f0e4a04343818fbc8c93026c2df86491156259476b81f722be4ebc25c83ac92cb0804215915e9157192442b81488c8f143432348578002155402e8059065a2aba324c5510291191e1778a4e8293026c02985c90b7e00042e286470d4603440a485530a92081c1d684170c924ebc86184331dd919265438a7b139a19ec0fb90928c8f1924323477f83ee108c8b78a8714fe20ac381877e8c93152c2e2800122ae026c2d18597097624dc872872b150e4eac86c46478136423430381f70a8617140009157094e168c2cb85c9126e43a486c90c50e4a0b54907409b8136086432484bb0c8d192604d821900a617242df80d10aaa1a8c323d09104ea42f210cc0530b7e00042e2821901a205242a9854914120eb420b8da71dc5086602980010a9615342a785431412254c08582191382017401e8ee28217285c4a98a210b9200042e28a030e4a04bc08687031f59026e04d85530b8a00042a484170b92153c2df83ad00a61554351810b02921922085c09b00a6052410388931381026e02980d10c8e042c029809b0002152c2a188570432270402e889383ea3c4242bca171442172400085c514061c94097810d0e063f9210cc5c90b8a0c7c654871f069e0862077c0ef11a91cfe18f82028137014c064810b00a617242df94850136014c2d185970002171406891570a9624dc39f86498c9209d4656910d1e3e07d4212915e8e7f0b34000805d00b2092c00b92148c933bc40fa8ce122bd191e04d80530a5a254c323810b12de19242ea85f10be625b44af84eb0e7d192604d86470216215c2a1896900a6254c4b783150c92094c296818503ae07641b982a9059e0b340038de712da245439e84ef27e2234242bc96f04a6014c4a985a10a5a17242df81850d4625944378c9912da234415b84e70f6e1cfc2ea81d703b20b3400380ed12291926129805312a614b40c2837b03ae17542f885f312da257c275873f0c9225ba39fc2b7112619dc92f464780a6254c085896f062a25ac04d852d030a00042e280d122ae152c2a1896110ae25a4243837d06f648540eb8cbf0baa191c44d88cd0e7a1cfc381827512b6338418f8ba090af014c4a9810b12de0c544b5809b0a5a032406884bb059a150c4b488571952256c38190ef04ea453242bc961090e25bc2e485c50dea1c9438f873d069e234c18282451156254204dc053013619262a680d085c30cb4089c24f0409042e2a681128137014c29680010b8a07f408991570a96150c08582d505c228844a9899b1412285c18d8177035206ac0d681af0c920c0c654810102560c7c0a8805d138252640fa8f090272100c3e2891b141a1e2404d8e9d00f623da324c05314421dbc29685c90b8a1bd438f873d11a6235c44f87f50426279c31a86491435086617d810104310b8608581130a86152c2e2800122ae07f429682e1035206ac0d781871a2a27844a789cd13b205dc42b89d913c217242e289e30e3e1be418190ef020209d445e4857862a1dbc2968d2913ba18d431989bf13a20854109855d08fa100c3fa885708b134a618a84870c92474c44d8213119a26fc39f863904ea274420190dc9a2b000418f820700b22abe126820485c317242e289b9129a0c541708aaf17420c7c65486f50e3e1cf41a788d505f61f1c080813899530004a714ba1800201747784aaf806a07d4171c207132d042e089854303fa014c2e480010b8a1c94097810b133626e44a6899f136204343818fbd05c309d4170410b8002150c2e285c90e4a152c02981a90356042c02e82e3030e2abc4e342e3940627040fa91ce821706ac0d4854300a614b40858a2112a6280c18d8ba105be0b8a085c54b0a8606a40d58001025e2abc52b895b149e291c18a8ca904ea3ed4085895a995305dc3b785a30a5a000439f88cf117a235c01a8039020e1fd447d836b04264a4403c89e8955f00042a1812f0b8a1724392852d06120b8c13a82e905d612ec7f342e3800204bc2e285c90e4a0b8c557876f174225a4381873d1b124f025d0c76f02ee487446691d5112e0bbc09b4aaf92de2ac40bb810d195234546a8451588fa100c22c42e385c60b947de43f787ca20b2170c9b9129a34ec467810105d200d40fa899f132e0c7c17d8375040508660298a0914420c6c29686f5188e225c4e088d5040e1f1c01a813883fb061483b411380a6034204bc54b01a1014e5578219174207dc28a83f703fa))) (q (ReplayFast.packedGroup 6 0x2447c885b191a3f0e24c83fd1f560f0a42dc8f700a6061410188f3030e4e0c12c88fb05f60bf4a12885b12021264225485b91e6061432b890d0c4640f40da8ff28b631dac58c8ef90dbe1b9c37485c90002171416782cb058a0b44154837b07060dcc06780c9097a1a2c1ff859b0932105406d820501ce016c3d99513238e219c08081190e4a1da42d888731fa6216c7e18a2f141a0964524485b939a216c5434fc388063f0a7e9ca35142e09645274fc3830a418473e8e63835e38ca2d8c9a9137226944d8899f080616c23b5c5bf28421daa72fce610796398a661c185198538f60d78e4307963912718ce3127b638ba439cfc31c591dae0bc8b191df21b7c37386e90cde0b3c16582c505a20aa41bd838306e6033c064868b201e1dac8028e3d1456281453988fd0ede08f472f88731485397e13d82591f8538f6802805306f2032406783bf0b921714276900720363f4c0a780351ff21c9471e88fb1492120c9554e3d9fce397c71e81af1c4d397e17682e91cbd3f4e2e485c5027a080c7e9851d0e49406e064887385f6046406d476b82f226744cd89a9134226e447884ed08fe1dbc18a800b01da1ed43db880510e609fc299899f0ed626c2807c3bf201d405e4d489a1076226ba802c009001e23f258ccef90dbe1b9c37482cf05960b14168837b07060dcc06780c9097a1a2ca5283bf200a2c64807c59b09b2038258cd4a50b92171405e813d009e0bec7e9872516321c82802c0c91252249c48e8001077e24bc803900504b202f43f6813d05f540262bc871ea00f3f4467e8fc2a00b25140c284a3093a2504498861f0bb6452c875829320fd3fe658b80e09fa70bf47e98a011336280c502800f1c7a3f0c7f381af05263a327f3c18529e20bac7284fc3830a3f0a7e9cfc5133a26844cf825919fa398473183cb1cd133f667e83d107a643027e8ce2d20120f448074fc5830a3f144e38a291486061c0078e2d1f8f38ec1498e289f8b06147e28fbd001e09644e4818727053f160c28e3d030e271412c8fc39c8206bc7344e3d9c5638f47164fbf9332061c4df4fbd933a003c5154fab80a63b941bc4f958af61362793c9d10762275a785c95f12ce0ec44b14f01861a04143a84eff80fa455277cc2d1059e1ba41628053004a007c2508ef306f12f96186831706262f92779cee501c13b9e0c388c69dcb15ec06d4d5d830a0b046ae4ed984a6014c0c284f7059a0de432881d69d6f0614a51478d82b61e343ac4eb58ace15b45554eaf8cf20adc36a4ea583ee2f026f3c349279d373600083030696333a6d5c5790c85369e63e863a9b131f8c8ac91931ae3062c13092b09acf03d41bc4d5d86aa0a9a6a8c4251301352e122822a9a53014c1e083bf0aee11841bc4ca9830a171406e80e317420b0c93282a69743061406e93d101c52abe0c2800700160024502899b0bea07624b4c4890a7a027c39e88cd0f51254e248805a9157061400381ad03b2266a42bc49700b1192655e8a9f0cf22882083c001149e041c1b545938b7e126424d85f681ff03fc065454f87f208642a78e2f1c620f2c296454f830a08640da8fed07a614b653885d914d908664da89b70bae26820a4c24b2429042e54883b114e1026e2c98170812f0c8c17e40538b8a014c2a5809b021600042a7805d22ae025c0a482191ffa400c2158dc322bd08660a48097206a014c25c809b02161714000805322ae152c04b81fb139a10cc215901a8293025c00080530a96153c04d810b00ba3af2085c0530a9e152c68a409b8b8a000402991570a9e15342a180970b9204bc392809b149e1fbc3bf8ff705da3e2a029c05312d2014c06885bf012e154c1d6901d0216025c81a410b8a9217140008553082e025c81585c90b7e154c02986a30216025c2118a8714f619ec81b410b812e014c2df80010b8a192429682190216154c2a4854f14120eb420b8ff908463ff2085c05301a2192429680530a860524085452d812e014c2e480010b8a14b42a98549082e285c0a0814b293e542a296c0530a5a03423f7c7ef0eff405ca3d8f948a5b025c02985c9000217142a1854f0292280c455812f0e4a0ba41758f948293014c51080530a9e254c2a58a09012e000468a89c100ba189401e8ec08137172400085c5025e1c94a85409780a6172400085c501360524296877f012e07dc4e0820710ae150c2a5854f22ae282402c824d040a0c7c501812f0e4a0ba41758fd7084612e47e34857813614b4029877f012e07dc4e08d29040d1dfe296809b00a616fc00085c50aa2151c2a688571412105c1d68207138208043fd40978a5a014c3bf809714111dfe029852d1442026c30f8625143627041278207040a0cac18f810b0a8634a2296c1490136014c2e485bf04ea14b43bf864919522abc3518d2912ca3b92557c52d029209d425d90b08eff014c557852d029209d402980010b8a32a43bf91571a951dfe02985c90b7e5214855452d80a6025c5d08d291aa2026c5d08857006a181c0a4827104ea14b42e480010b8a129c2a1854f00ba01641268205063e1c946ae84230efe2a1c99f89609abb12ec000854f0a8604bc0a48275097244443238fc49aa32e840a48275000217146a885430a9e455c02e8059049a081418f812f097602fc7e94d51974234a6029924c9743026c0fb814904ea014c2e485bf0002) (q (ReplayFast.packedGroup 6 0x1d3c2e28001082a061457688fb12022c6417d81191253100c02c906091af128416882c5059e083439685a900aa0614000837b06e61bac4a28a5f04b20bf447d80090fd9216e16882c5059e083439685a900aa06141bd837311a21bac4a2825910b523462df86510bf5216e42d800f200a290c2518ba305f9216e000892f0fda003417e88e709462e8a40ec2d1058a0b3c106872d0b5201540c280010b8a0dec1b985b10c7e190c37589450946127c3af8259200a3c323dac935001e2982396c9291f7a002425088f88b170b1416880e10b1616a42cd80550d7e1bac1d384d88dbf28dca0888f88b631714328863e8b17015410685c90b7e061400085c506f60e0c14c8ca110e6162c0d7863b0946126c24f8d6b040a10541d4805b1c6638c47178d511be5162e72782751c510a662e286510c75083602a82cf05960b14168899b041a0a0437582990b16115a14cc281041a0b3c02a85bf058a0b4439685a9092612542fd86ea841b0a6416782d1123a0b14154837b07061b942d8872d092e124c24a849108f6007c47889a1136a0c3c2768241041916c637282cb00aa014c2df82c505a2033c07086bf0dce036c2bd83790936127c1d484be85330b3c168891d02f20b2c4cd82c5133a0aa41bd837308ae16244d485b10d4e1b8c36f84a10932127c47889a5136a09043b986e70d7e26bc27187b5133e096419a830905311ed617d82fd0e3a040437a836113611b9e2e2863a8dbf24742c489a902f226742df83bf134213b400588f1094612744da89a507521dcc67e8259133e0bec17e81010dea0d844d8812701b516c616782d1123a115c2c482810596266c16280550dd6162e2ea891d02f226742e2837b06e6194431f89b5102a455406d87730942058447882fb048236644cf889f1675115e16882c501c20a0416882c51f550a0616882c509ea038202ac053059e0b1416886e900aa0a0448e84570b62162624b849311e211ce00589a088af0b3c1688281123a01543748053058a162c1bc847b092e115c24984ed1341115e14082cf11e20b4448e80551df20aa41bd8383092a12444da8241041a0c3e4d289b511e2000402d89970076188c702428185021d3c02a8ef90dbe1b9c37480530b9200042e282cf05960b14168837b07060dcc187872d0b36125c249849108ae038406d80cf01921a2c26c820508e6016c0b891c702321c7c7e2420d841a1e1a187c0531402249c2d88497092612548028a050b12286a140c0551df21b7c37386e9059e0b2c16282d105520c3c39684970926125422b8281200a281450d858914011cb602985b186f2162e2bf80da85031ba402a84931a520a022c4c5db19850a063738ef905520b4416282cb059e1ba436f8055061e125c2498457200a21cc2df8491075206142c28271050229d451f8e3d198516160c28e3b1c5238c41498a2a88af0154248849705a2216c49842818dbe015431c85bf092612441d48495092e3be4373866f058a0aa4140805509261b7c37484e309da4a0c5334281a00a03b43da87b9100a227c14084571456454c51b4457a00a06146618e3d035e23f44f58cc7067a1cb2187c0530b7e267448e899b137605e42be8639092e124c23084950922266447889a1136a0ea419e823309da002c71887731986397c138881c80ab3be436f86e70cde0b3c16582c505a20aa41b980550ab2160c2c285b1061e266c4d485690aba26ec4d88769170e1c4c37a899f13720c2439d8db111a10c3e374805300aa15641bc858b0b12160c36f866f05960b14154837308ae280450685690ac615745128a15142e1da45c387130dea280c5108335061e1cec26c88d7077e1fd4250823d11ed115e1b982a905a20b1416582cf0cde1b9c36f8ef900aa16c437480530ab20de41bd8c8d151a15a422b4a8d90e628bc12c8a4901920bec0908119151a15844c344578dce3be416282cf0dbe015437480530ab20de41b982a905a20b2c33785b1191a21cc2c38585000217141bd83830aba3f0c25084991632105411e878701da00d43dc82030f120284030845700ce45547df8e329f87015416286df0dd2014c2ac837905a2403a646c185001e00244a28aed0ad2157458c84a11f7a29d45358259170e290a58cc8f91226242c12c8b8711f52bb653084a1120925169c181ad037641622d8c58b0b12160c2ac8185000224a4493891d126a15a42ae8949127a1da45c387130dea1fb44a28259066a0c24439873b2706235c0db87f480ab0b2c168837b07062c642d8885b12622bb448f820300aa0322585c00d125d2bb616885b11632239c42d8931059e24741658927058a24a477c86df0dce1ba42e485bf030a061c57686a323d20efc497800d1f8e3f42576c2d105962bb242dc2d1059e2474165892710b62bb634580ce90b7239c1bd8383128a1dac102891e8ed7106c00081eb030e00ec312805b1d8116c658c8ef90dbe1b9c3748185059e0b2c16282d105520dec1c1876b0b6226744cd89a911e2120c42d8203132e0c4411c8aed134a00ec067868b137218947698ef105263c82576c05309320de41ff83fd07420f0c4d58b0b0af615e427489b112e626ec2978aec90b70b3c2d88b19058a1dac77c86e70dd20b4442d8fc31349216e000837b0706106c64645b18b621dac58c8ef90dce1ba400082cb058a0b441bd838306e6) (ReplayFast.packedGroup 6 0x6ec9a58dde8b7317447e08cbb1df5047e34785d1017e047c7e08f8f086608046658e2501e23e9c303901b1f364c4467d879d07364fbc020411f8d1e17442df85b9203a1a54737811f06ce10ac87c469584024c9c8c98695083610ac87c909928b2441a34ac201264e1f6c8b287df0f3a4cd40208f61011e00bc0b08085041e320484d45b98866047c34a8dc3086600d43478c0b098216e434c8e3507a60e6c414882b106a1e6c1db9335204a2e4c79d4699999635dc1e283cb297a39d234ac433006a1a3c82e8dc30d2a406c6658e491cf635dc72d931107961adc73a46958b7e16f48158e3507a636840488691a4863cea08fc0350ba216fc2de800501e20d9c22482071b86047605f86910d321a5460880cb023e047408b8c190a72304c5fc8b8b0e060ce43ea469181922f9c08e825f17f11a3e2e685d10cde16fc05f8fd921fe40cc65d90d30402373c21980f106ce11241038b2f114e305c3478691019d373e2e690330cde02fc7ec8cbb21a608042e890ff1cfe42fc6e783c5079a44541df8469078a17342e890ff079a44541df84512066080482e91250d6e101c3ef884303121e64a5c50bf8b9a174487f866f0b7e16f4219922521a5373e2e690330ba243fc1cd8dcf105620c483a91650fc24c1485650ab80ce004a851d2251d794266332933c9aef3804219839b24b220ac12f91652852396a605cd772026428c05f8d77213217342e885bf0b723f047ec8f8f18163aac2198ccb1c4a32bc942929906a605c42bf85750b2e166c2278410a14702fc6bb909921463e3c1008c0b1d55428e8098d76a1333f6c809c033191d35de80991271aee418630690ae9aef404c89380bf1fb6173489a90350cde50ec2df85bd1aee4894788842526fa445c1e5942704c249626bbd013017e3f6c81a8cbb1aee3c42809c5d10b7e16f405f905d202640747e090f920c208049128efaa0c302fc7e085bf0b7a489477d842b20c21f7c0c682610b6d41862df85bd230a101c22892430786478c7b0501b835e52dc80d8188a0bb181482cc607214d404e05f9013084610cc7e7902f99763c1a80dd19304ce4b92809c5bf0b7a02fc809902f073620c48bd87e120364df47e7902b244a3c1c100925904c24b9280dc5cd204a445480d9333214140be2e683c5078244541e9901b8b7e16f473a8fc9000a03c4657811701961a6406450138b9a16fc2de80bf20260f341e58e7f1fb2449400280f1195e490c08b8f7501961154253932ca02717341cd882b108e406c8098406a0374494815942704d2098467190a6a0270e6c41588470b9a02fc20484550a0a406c7ec90131ee9406e05f94270cca0984331901b1fc23f7c5cb86891591406e8098f3b0b7e16f492c82012731404e2df85bd2485403e0568086a01710ac09650058c860f0c3a792f69ac3091c6b04ff983c2400269ac5651a693fae12982c10609343e20a84110066343a7e2c55f0eda05dc1868fc48e23329401b87109fa7094c8f24fd18ebe183c31e4fc7820a04da092c47f02493f1638593569f8715b403494888fff47643ff821a9f7b0b340ea41398a820c6c09c4fab805600a40b84f91867e15ac0af4f8b80160abc27680ec9e1b091c05c4ef986b21da276dc4f306f13ae61c891ab01a12f666cc8bd9155d3abe2bf857701b93a8e00191769b6f16d48c14db189ca0e6491943eb87d647d26c8d22502e10ade15b86d89ad71a2c37948db8072236a2f3c5e7244522863db88a09aa30cbc0644d358d561d62699c68b0ddd343e2ba81709937245c7518f8b03f63e42496c37b12592de664d8b7916da14bc5b74b798a6214dc5bc4c9b8a7614fc29a8c9a998f139c7574ca18ab61422646c54b170f12641bc4b198a060b4437741258ac60492585c3b109912bb635f9362955f123c6874a8d955e2a3485182011db52abe8148eb903f63fea546c1f703ea3c12510c4912431285e24682b50e6124f6248838e925b0df40ea4929863a0d2c1824927a7ca0eb246bc18b073a09b4a8a485b83f6319c40ec70303cd0b160cd915b03c90a0624b88e880ab0b141688ef300a906c627f849306f101560d8805500a616fc16582d105020de424984910752014c25f80ce8e5b401458588e68dff17143b2863a8dd708fc11b89dc88af000449641b18362115a2c5c4d10785083647187d31b6d06c610682cb05a2162c0d88927155e003c47b84a11409162e16882cf04f616a4106805500a616fc165858b0dd6281437f84a3093a286c2fd83a91412176c7388399097e284237fc2d105960b3c13d858b124e1bac50284ed058a280423d820d055223dc396823d22aa01846c846eb85a20b2c167827b0b160b1450085a908f6083402a85c50942127c47b8a1b047a1cb437f863b0baa1bac35f80e08e5b23dc50681850002279c044819300ce382a37fd15500c21bfa13dc01f094200920d8c20d00aa00042e282cf058a0b441bd83730e5a2074107915510b60f142508499093e021c20a863b11ae1b8c1f38929035a06c413d893d205e0a4c805493d84b640547fb90130c1a196c8b3427b84b234cc69a827a925317140008415030a53c4494825920ba417c7f590550cb6061c96449298b8a000420a81851252002457688fb1202285c17d812720aa100c48549298b8a000420a8185126a1fb449882fb024e0464494893c942f)))) (q (q (ReplayFast.packedGroup 6 0x3f622cecf8f03161f7c2ce83c51fb651a4a5e8fce8b3b3e3c0c587d90f2616fc2de859d094e16ec63a8e24808b0a7408b811d0b7e16f405f8fdd1f1e3e6c13a8619094e01147e4850903161f643c991590b76389466483c518eb00540728c749993045c05f882d03320a4c7ef4c75991e3e3c2df80cf01960c9c1438373057e036c070857b18ea3eac7e78eab19923e9a2ddc00501e2033c0658327050e0dcc16382bf003e4a1406d84d300e605c2284c1af035a377ca498fd8808b0a7408b811d017e3f747c78f9b0c3212ac25484a704ea348468e85bf0b7a16ec28481a7035a389400280f11fb6032c00f8c11008a3aaa284c29d03161f643ef883522b220bc0cc82930a11377e0d381ad26b638922ddc3c50b7514261db83b50736158c23e85088b770f2c1e68fd91c4a03c401280cf0196074c2dd4619822e047405f8fdd04ea197c14e86191fb5375612d818a9ba3069c6e1c0f1116936b614993fe8c37197c30d429d822e02fc14e8dad0b9e3f626d0c1ad1b4136b608b9360853b045c05f829d1f1d1c3e32f870e853b02fc08b829d1fb522d6012801f09420fd214ec0bf023a045c7ee811d017e045c32f8275053919fe94085e1a5c2033a2ddc327050d0e8e14484c101ae4b5c01288b5078a4e3214ec5d50ba616ec7ef85e1034e06ec712829d035e3e6a14ec0f1191e06840d1829d004a007c1d183e900ea091c06f80cb028e02e22f0c18b0fb21f748c98887111a4b949e986150cfd16ee2dd8f9b054a068c0d3818b23264b9430185eb1fc116ee0d7818b0fb2464c8ac888725ca50740cc8603041e0a247f085bb1fa21b4432285e09b5306bc6d0c293083d35de2198201256d2e4e0fa8d168f37062c348d1810bc9107e92a818a874b181c9de4117874a04742df85bd20261a4420f811704c209d489492251e2610946d0913c887f07d492e4117883e1a441d28117087e2e4ca3487df0f36063221fc425199210fc3ef86b719bb1814857443f887e0632664c4250c1a07d4a31473386fa0e0c1434117883e1a4480983a5072e04742df85bd244a3c1c3998e7b01e2001492190a703ea06343ef882f022e129c6b984bf073a168c1e28cc8822f03c406580cf027e045c1438c2d857e036a399d127040210cc608818d078a1f7c1df879d266a11d47b8441f8d22404c08e87332252197c20f4733874a1ccc2118425172716fc2de92251e211cce348811d0e6609a4130865f227a338c8584735879a06b493e47338b7e16f43999117185a418466a47338d220e9408e85bf0b7a181439992cd18e24b94962855d08a6464c8bd852f07360f249018275031a08040fb92251dbd1cce3028691074a04742df85bd017e36b46d48b93223248947818201031a4adc3ef87350e661e744179185008601048b791d7081204dc2418cdc8d23404c1d28d77287a197c8158dc3204a40d42df85bd18e211543484dcf88aa31c26e1cdcf074a10946e14dcf8b7e16f48514dc39aee50f432f83a5206a368630283d69b27135c81c4d778baa0e941cb811d0ba533ee3028d9287af0f5c66a4ced81e233269f18020997741648934c2d88aa490c7bb4c198c0a108ca134c17884633b2609c4d726f930462198c10877704f4599928f077530461009258981720ec41783b5185a0e6a5c9d02504ea446259ece3504ea3a0a1d2c5bf0b7a49ac1d247c18f2620d41e890ab076910ee28f94590ebe10ea1d2c3a5023a44a432f902b083f449c13a905d2596449c8158201205d101e0dd83d103161f6441a8793110e0edc00a80130bc6179427082bd01d62b5c44f87b8874b101c1d29100880f0e9408e85bf227a40d432f827525fe3c44857860d0f810e962038c0b17260e943ed91650fbe46143ce91930c0a04742df841f167a47ac6098f131dbe304432f81f726a60a3476785eb1e29304e3028201085601048eb933500ce114464083bf07be396a608cf171e26522c76f4b3d823a505488c441fa32616fc2de92430c0a047420f440797260e948c98605023a16fc2de84072486107ea0a8f78880f2e4c1d287df230a181422a8407083e109c20587d9106a464c08e80bf25ca2cf41da86650cbe156c26f850f1baa37448e64c0b97260e948c98605023a5054881470f8e561c3c12f868297272e4c2df85bd248650fc8128f3b0cbe47ac75e8fff03f610ac30292e5111233dc3cc87830082019c6404b938b7e16f4921943f1e76197c5c5842b21452e2e22a8cf6874b04745c5826d04ea440c2e7811d226e2e4c06880c9074a03c4741932703d608046868f129727181408e813d027e3c4c100901b264e062483c8e83034e495c0d09519043e0c125c5c18d04021e6e0fb8cbb1dbd1a5610092ca8d1f0f2c97192ae8b734f84065411d981613042e6866f0b7e16f405f811d287644d47ed8cbb1e2216e488b83cb076e20cc8bd92af084a49ac89345b9823a302c05f8fdb19763c44337943b09ae44fc33185b90d32449a2dcc4250b72418435b45b9a0c216da08fc4f70195047605f811f023a3aac7c78c0b0b721a3c26085bf0b7a00148b8802d1e5a41747e78fa70846460c0fb8fc920361adca36411d817e302c08f85b90d1e17442df85bd19763af434a8e01000a03c41b384491e0e081c76f842303ee047234ac4c107a61a5478184d71e2a198c6648f070d3300cc587469587a6) (q (ReplayFast.packedGroup 6 0xe842dc43e9817e10247e08f8f07b60a74284807f1f92022c022883d1fbe198c1f684a7097a24dc7ee83e90d02389445681bb18610fb61e283ad0196106c24c855327c20de421e805107da3f6c7e78e250b7633dc8e08f2d08a23e6c113918e8a1302fc284429d878a02fc02284091f82175407280f501e20ff4712849925a20eb413a829c907b02fc7c784091f8203841528f9b035e50743f19193031614261368275019e0a7625e8fdc80ff02fc7c783db1f92022c2048fc10722175402284c10a120f1427983b7107220f445991b1283a3e6c0c28005108e13645b282a525020a7406d807f02e1211e27984c10baa165c2cd84d507fa3f7c0788ee505124b5c7ee84bd075a032c387c04b27c1142626080bf07b63f242048fc1008a0ea40ed83ab1fba129c32f82750a122c8c26a857b1fbe1a044548835115e0edc96b83d10512389434ac0f101b5142621b84411f9e3aac7ed86050d290f6e05f804508123f041ed870f099a134c1df83c507be0f64712893706f20eb42a9850901951c3e1e183db817e10247e0804508e2130c1e283d9126e0eb41ed83790aa60f7c0658e250a13039407a92d106f209b42a980d089870ea41d58491126d022e05f804508123f04107808b1f92130c1d483ad169e0f141ec84a7097a389449b8fdd09a63e3c13a850925a23f7c07294050d7315fc06e44c3817e10247e0808b1f92083c26184a7074212f44168fdd1fbe3e3c284c0bf04ea1a0445687e10316069c28481a11f35130e05f804508123f040458fc9075637bc9bc83c507b238942618fdd0d72154c1bc84d31f1e09d496880e501c2033c15f85e0898702fc02284091f82022c7e493791c4a0eac1e284c30d730344065826d01ca4b447c744c3817e10247e0804501163f241d583d91bde154c1bc84d31f1e130c06080dd0afe0f0a261c0bf008a10247e0808b1f924de471281bb07560f1406780e5002a1e5444785e50da21a8434f86691701022e05f8fa7017e130c796820f08123f041c885d501163f3c01880050b8a1f942378437011218fc2cec2552445022e10780bf09863cb42ce84091f820114306808b0cca198c32f8fe11fbe3f7425e83ad083646cc307875f2769022e306859d017e0ebc2048fc1008a4ac497288350f2622bc43e83b5076e1144260870f011603c41f483ed195e05b449b8379075a154c065408b8e1e02fc712808b02da1ae4047801303763e3a35cc0bf08123f042ea918f01123aac00086b9126e0ff42d080f50b711ae605f84091f820e440228499093e0eb432084a7097a1d3c7ee88471fbe1b4c340825b0d71211e62d88468e1f02fc2048fc1072201141d481db07563f7425385df1c4a022c0b68937088212747ed8eab01120e94000825f1656316ca37408b8116037404780e50021177e0788caf004205b405689368b3b02fc2048fc1008a0f141e881db075638947ee80f10cbe00847d380ad126e05b406d8caf0512130426a85771fbe249496b8fcf1166183444244c3817e3f6c05f84091f821c3c2618061008a2e2c7e785df0b391c3e10780bf0cc63f7c5b28f9b042a3e9a2efc3c507a253541d48e25086e33b22cec4c3017e10247e0859d2562222441a879f076a114403386110ea63aac9958fa6898702fc2048fc10722011420d83a9075a0f1425384bd1fba197c1d185bb1f9e167495892e522c620d444388af10fa23241da84511f4e184410a84111f361414261870f1fc116ee22a860522d510262048611017e16ec7e483cb18ea11441da8833107a464c8d88c131f36177c7c74c13817e16ec7e48c7508a20f2c1da8835182610241ca8045299e3f7c33192b11f4e323e3038fda98eb304c05f85bb1f920f2c2048395008a31d495788291062456444388af0fc23e3c2ef84c31f35177e97981af1ba9130e0c285cb0cb219a47ee94cf1fbe1b4c2ef85e50c8a069c31d84c3034531d605f8409083610540168eab08663f6a609c0bf0b7610247f086651f923f8463a8451182531d61e583b5106a4ac43058fa698273f847e48fa71656182c92e9427083610547c7802d1f2516ee2048395017e01145888b0f0c223aac00085cb1f4e19642dd88479fc22cac305925d03ea3e3a2ddc0bf081211a4a028fdf077e0f140228b0f00020e5430885cb296a134c26684c10cd23f742dd88290736106c20885130e320de424f863a8f371f646b846278cca344a204c0bf08123f3a2ddc8af017e4b5c31382931f35102605f8fdb017e108c30285bb0cb219943318fe11fbe304c7e4868f255e4b7c260882b08a2211c204860f0ebe2e745d185050e4e1c7c321829f06462c8230ccc6d19a516ee05f8c1919f63f222cec6071f4d0e8e05f8fda85430a24a4e429d9ac60a841ab80da822f045c08ec3cb26f5045e7118fca808b011414e8117023a02fc7ee8f8f0cbe09d42ce8fc907463e3c1cb85bf0b7a3f6c2e985bb079a2c1c71245bb98223aac0028fa7005a07dc7e7842324b10e8e1d185ed1fb606841078fa70c0e46621d1c3c51fba0e5c2df85bd07f2001407883a301b60694942857b00fe4f5a1d1cfd91f920e5c1528fdf0da60e8c0d3879a874703c40d0801f116a0e8c03a8599013632ba2cecf8f0b3a069c0d181a10b760f147ed8c111d56323c0168fcf0bff519c7d345bb834e0efc1e080d7171a009471281bb0bfe) (ReplayFast.packedGroup 6 0x14c1bc80550de251743b28d6b0ab20fd440686370ae211b4222832f0d4e061402a884f05c2014c00085c524461d2c69c837504aa4c8c37a82fb0046040446d8acf109a2b4447089d914fe242c3e18a6a95a30614531886913a52b3e46e87cd0eaa26544ff8d83122523862978aee8f87061c01d87c30869236e4dd8bc9136225cc4cc83450fa9231e7df818712ea278c1f689d090d3061c3ff484f84a6075a406c5c51a61104e23f876d0ad2104a3ffc7bf1c620f4c1e690268f7f38bc80f81b51fd91d761cc853716611d1e04d80dc8d1337cc7018dfb035e0f2c6fa864b1bf91a163b693568c6313942768b2c8c5f140c16886f08bcf1db41a285651045144624285371b61104e29b84e510ea213c21a43ed868a3f0a1b4c1ad035e3972066cff51c9e06ec840405f819a0df41c1805f0de616843a6405f80be1a143448c5a819b017c34285e718b5017e3428b5300be199c5c780cd06f60cbc68c86f2819b2e3c5a987490a9a1554066429786821d720cfc3ed098d017e02f922306fa1d1a02fcb530d0a1a9c33786890d16488c7e985cb06ea08b41be824f049209546ad8b811a9e18bca55863100be067c3b6829706d22f7c5f38b4b175a303c1a2817706260acc916436996f21a9c20982fd06d21442209cb7916de313c5e588c715fd0da620983688a23310c5dd8b5d118e2bda209c76d06761c2c8ed88dd11b2475440887bf1682104c5ab4369978e2dac6268c6b05660cec7e2429780be2de435382fd052e1444406840306d22be46228b5f0ffe2ef21b4c4030abe1db419d870b23b2237446c91d510221efc1b4841316b11efe185810d0f7d2036376803d00762b545698acf0e16061c8184511901a144419d8345187914463b691db11ba14448ea8b61194a2bea406cb0316ea314c5e787ff80762d52288c8e10f12236423e87ff08262d14574851117691ffe23e8b5b15e630dc288c03d00ce027a209c1872a02104c69642978eda1a9c14b8b4d18022fb45d88c1d02ee0cec2b494032a010a5e353855f11b61b0c2888ad1052d14465758bfb17e62eac5ee80670682064c3ff42978abe0cec38591d911ba237c434880d0a22100c5f48baf17c22fd4159819304b20a5a46dc55f0eda236c19d870b15a2476446e8aef90d2143a46dcbff15d62d245fe84dd09122f9446d4ad18abe1c2c0868b47167e2b440bd8ac286d32d142018b42833f017c5bc819f0d862bbc17e836895df2f345b98b0118a10da61b48aef17661bb45bb8403170a2d545eb46ed8dda3b725d9cc4918ae30e462a81e117652c065808c1b118f0acc0c38037118d2bbe5778c2f185630a4611817b0912100c6de8dc496ef2ddc5e88b5585663b9a376cf0903ee3aea0cfc19f05fa1bb402f8b5518ba317c6318bf718c230ec0f083691767100c76e4b5580be2d545e68bb317862edc1b4825903c23b5a5aac05f16f22d546398c1b187e09640f081871fed2d56155836916aa064c7648eb1177209640c38c0096ab2f8c7738b5497733b347588403030e308a376c05f1772314462b8c41187231541b4819308063b32342d0ab17a61bc437685a10d0a172c911837d18052f4e1c1922295871db419d8ac32a012f265e485310a6e2f4a5e4cbcb0a5e2f2285fc76d0aca1ad491850ab8d12179c1c186eca1471c5c6a7509985961a341435061868e1d622abc5570271097612e82651105395e72b83971c5653c40c28e5d03b20fe40d783cb134141660d7841ea05f104458b83c2a03711749bb5013827a0322388c2390e212cc62748b309f970dcc1bd82fc9f57124c25080869993173c1e083bf18d2173c664408b811645ca7c9c55306f122a624b88a88b23183c5d18643049251420e2c5dd09d60adc2c881c49ac7381c3318df88447088c6b14f0d8ade149a73ac92906ae04a2112c22519460d540d24c178c0a305a711d2b928721c226f7c50d214d377e21591829bab16a49004049839e01226b8c5751ac2149429480310106151420a4d618aea4f5a689c02902c2344c1828701271d344e0148221014e0212687c30904b231bc40882f299ef08dc188836e81d70abc0754ced847215043884cd380323582233c02d08cd2c5618e8b14974f1dbc23e8ba6993315c424883788b1f19ec2c78c98999315dc5914b4f8b9e36d49c08b4f041613c42a5857718d20de263ac6db0cce322c2a6869c98630e4c2e54c1389f652b2024c1a107220fbc65f8023093a534403a80491e19301632d828c97170dc41be822a924b10cc0fd862c876b11541da48c9872a49b2374c6690dd212d49ca48ad886633c2454c07d2455223e12281d506e608aa442c65b0da64fea423c1f503c920f615f82a706e20a1a340c29325a91856331865f2285177e96780128b771024a0e8261237d14261338261083d10260d78407a5624b948ac91931baa06621f6c86111bd0fa602a829f0d950f6e212930a853b024461a416f8782022e26984c3077d01fe04580bf008a10247e08f8f07b63f2403f816f03b60eac7ee84a70cbe09d41f48e2501e20a721f4c3d10376062c3ec87dd2326221c44692e50bc61a0c30a8406853b177c657802500423cb40a881a7011e062c602806a82df01fc05f8f8f07b63f2404584091f8217541e2829d07d2165c2cd859907fa32bc0a8857f02da05bc79691e108aa3f3c30887531a1e))) (q (ReplayFast.packedGroup 6 0x2a5428e81210dee0de44b88a7508f6150426f83b110df325c4104869930a2a243c6ceb5068e1e32312c6230c4a2ada209c41313dd1f260c289b514da27744348a1a8e6f2a2c4c38a9509be305229fc65115f5104e4cc89e7137e23d43b589fc821b1bd490585c50b921c8436783490e3e21c4086873701ba140c0c28001082619bca41853f05f60df457d9223092a128c04385908a7f014c2df81010a3a04841bc8a5f234e0ea43e4441380aa17142e487210e3e21c428180530de621bc963853f06fa2bec32885ef06f2298c4e48a73140a15c4190895f007a189433d841290df015437980530b7e12fc1d483e7126e17bc2b886fe8f9332bc1fc89c914e61f244af453f80aa0a1c29f473780aa17242df85c5130226144e68a871d6a0c6453b866f102e4b1c39b453f85f6048406843cf882a148a086c5bf078a0ea42e2920b00aa1724390871f0d9e0d2443880dd0a061a9c02980010dea0f3c08686db14d20c141c08b1515f60c1c02e886f12de1cdc24283990a7e12fc4c48c1515410f3e2df83c50752482c02a85c50b921c8436780dd0a060f3c3798a69162a0e042818053097e034257dc053030a3f445d1822b0ae22a7e232837894d316fc32985fb048a3f421e7c5c50b921c8438f86cf069221c406e86a729060f3a438d4bf024234521e7c66f078a0f042df83a90b8a172439086f510e23ad453b8a6909be2aa44eb862521ee0f3c8844a7795122a1c1a3850b11ba238c46687d3177e056c4b081012a5929a653485370a7a14fc0618a9e90e316fc1e283a912ea264c4c58995130a189426f85651b3a21c2086d20b0b921b3c02a85c50e420d2406e85030de619bc1e283c10d4e061400086f5021a0c140eb8381162a0c1c18f805d0e6e14fc4b78a6912ea252c4c98a8d007a18941e58f1894d312140ba8eb5182a278c560862510e125be1e283c10792137c54689d68a7f14f429f896e8e6f261454489a5141227340ba8eb5068e0acc11b8684821b482c2e486cf00aa1714390834901ba140c379866f0b7e0f141d4871f00a6000437a837d05f60404a2c851d02420de423d86551fa23454123824500b6043448089a5001a2bca086c3c50046043457c8f4914d222f475a88eb12ce14f43b78a770e6d2be62e485bf0b8a10cc3fd8689001a23ca086c9b9132e189469d4107820e0434082898c95ef465c9794af3950e2734676896095df1dcc3b88ab48e2316fc1d68ae9204214fc242839913a61c444834ae9830a1ffc57481bb035a4192574c18515a639c2467d4e906f1104e0bb88cf153e29cc5498a8708262b0256ac35906961c82569ce3d1c612b46246848f09063242327c23f0c9d2a061a482a694ef233434649638a5e37121f6c97112a20fb44b14a69932622f44a54a658ada521c3ab4a458ada1442438c76f090a14f443888cd0e6d1a360bd84df0d191c460068710944f15142b78378941713fc1fa4a078ffe38f472549ed8ade038a4f2c5450ae247ea4eac00f13971efc73881af1c851e2e59c84ef0f1526f6a5492a107111b36416940509ae0a945b286cd245d26b674881fb1e7d269e75480bf1dd525ee3608d36920700c458741c38bb6070a470c59b0c22238247fc21522ea4d4a477c13d2419235e3c8919322f6005407288d687bb0f7466445eb8bd6316a46dc201266d21760fb81e48ec3237c43084c8852f1ad414b42e7856a12b4173885c8eab16642d094068d1b123443845e78822105401985248b3b16742f385390a762dc22f3c59d16da150464e459d8a6e14f429f8b7a8aab0bdc390448987260e5403d8478859701e4692405f859624cc2ce83230aaa165c3a585550ab2017c1c8854d26520e4c1fa859d072a35fc165942f0b861bd43b087171a56488c69881a119be08b41c182550aee1bc401186a70d1a122446d8a648913008c0d085c70b7a170c4bd8755139626044d189ed11fe29dc5348311056605ec24484dd0bcd1d5627288ef0eaa1214246890292f714dc2978a8091df0e441c989bd10d227923aac76d0eaa305447188ef0e8305ec43c468d940e284c5058a2712f6139424285371829155602f839106f215542a682cb01a1167602f8395072235fc165942f0726000c34683f5265215344ea8ad30b3a0de42a385550e8204bc69592232a1a068412a8a191366276c01181870f7d167602f83910d1a4ca41c983f5134e167401149a78d1a2b4c337805f072a0e446bf854d13aa4ca4522839321fe269c5688e30934f15641c88e6f07220e4c0dd83d1135a269c6c58d8d0a212b4e02f83910d1a15341658b8f019d1536345854d097d27563469329148a017c1c9839107ea0b2ca178ad313aa488c12482550342008c3ff49d595a627540c38a130732282a4eac9d50732273a569c9ad0732269a568c39107260f441e99018959f000ca6b4a4580be0e4c1c8868d07ea0b2c5038a452652268c911824f049209544e581a113da008c0c381e11ff23fa40da8e2a91b70e441c989d510d226b2346c93305970b2c34686f30b4248ea02fc05f0f870ca484c405f80be015402985c912661bc46b58379019e1d943e1857b01a61b3a3e1c05512661bc402983791ad603443b28559019e1bcc33785c528ba236c1fa87c31422289450289790eda05d42888a09088a23862368d3091b7014c1bc945d0b7e0eac07883fc8f87) (q (ReplayFast.packedGroup 6 0x3ad4137833b174203740718289058604ec0c282a706e20dd41088205085a423487181f7201910b64f186ab13bd08462e285c90e42061437a87c321c60814846900d20ae07dc30389e3138e26fc4e086b104222b0c95e43ed8d561abc51f435d957e1ad451c4177878213fc0bb433b867603d406e433b808e2e8404a89f515560d1c75a80530dea0cec03480631516242424b83790a1615c44718aa30fa604440ad433b95560d1c75a86f5290e142a186c2c7258d09be13780e2856b128c31d426f808e0ad484a818520be025437a8ba101ba0b0c09d82a706660c34087826e861b061406e82c3054e0ccc09d8eb500023eec3c6815b0252296c3e680c11022289418482f2856b011c0868095008e1bd400080bf1fbe1e340948a5b01ba097c0608a2484df296c4f4821514c906ce13782710d09067e1a58b8b05f505de0298cf4812b02544c489951316159402385c90b8a1bd45d080e301ba25dc16184fd068a04ec3908d3313221aac270819f1a69025602385c90b8a05dc04a810d0e4d05de02385c90b8a0434390413b830a2a02086c18501ba379c0714095931613744ca876d0aca000437a871706d60cec08689910d5634d446e88df11c6475442c88bb198e25e406e832900a60b240608287129619bc0bb830d0a7621e404a84af08f600d42168397089e2612086c99500021c5c1b5833b0eda262c023818500aa1f0c4bc8309021a1ad44be82a7174203741b8837512ee2c64337820512ea07846b280f129e201540c281d512e6061c099c1b31c55043637a899513161594000871706d60cec3ac88e309ba1db402380dd0a060d7465440478b92000437a86a70d9e482c08680470266262c4ca85650eda04ec4c484dd056a1c5c1b5833b0eb2238c2c3835d8ae2014c64c8379130a11ec24b85370e8223b215ac4dd132a15942e485c50dea1c9c4c6832306920bec29781010a1e0d74435413b826626544c58565008e043490585c90d9e1a9c00085c502761c9c191834905f604ac06180dc827713ec3b687c312f2014c00086f50e2e15c464c836b06f2261419d8309092a125c3ac898f11da2374472824102f647543fa813b056a252c06189188267011c086920b00aa172436786a700a61bd41f680dd0a0616442c681330ae206c41bc849508be1bdc550852302021e3237bc0dd0a0601542df8d6b0bf632bc122921482671a9c2e486cf24160154086804707da0d4406e85030b22163400085c50dea1c9c19182fb020204ac3c681328b230d4402985c90b8a1bd423d83790ae21c9c19182fb01be2c84080878d1572123c489458d8b921b3c905805507da0d440ba810d0d4e171437a858d0e4e0c8c17d8b2102021e345558ab31572163e26e852f0ee632822c6d20b01ba140c75a8175008e043435380530dea1c5c2b88c9906f2125422f852302021e344348aab14b62ae429b84dd06721dcc3c743ed808e482c08685c900a616fc0c285c507da1d0c191872701ba15c42818b8f03620de424a85fb01e224b21f6c047021a0fb490545878a0603721f6c0531fa212542c3805e8267030c550412387322ba2023d20b021a01542e486cf0b8a011c39383230c862c845d140478b921b3c151810d0e2e482c3e180550b921b3c35381850dea04cc0238eb502461644353800114b62a54512897113760cbc5d182e11642278c4ff808d118e01a40f08f348247011c086920b0b921b3c37a83ed12e20cbc09143ed9d6a172436786a700a606141a3906111c61f4c0af806110160fb41978caf03b2161e36d874c808f482c08687c300aa172436786a700021bd41b5898b132a252c4bc833b0aca0cbc3ac830511b2011c4b981239fd62e8a023c22d0eda0ceca80817b008e048c4768255131d04ce2e486cf2416037408687170f861a9c00086f5026605dc2c3858d0eda1cdc2b286f706d60cec3ac88d90b1e034237bc6a7030a1bd42c8458f8a0601543458d6b018a205c2f7897912e6263c11f95008b1b043438b8aab132a296c2b38339061a04142c7858d0ea1163e38b8a5b020a0ce4555856702b61f3c43086a7098d161e2c38aab132a296c54a8a750ace0ce408283b109be056c26488610f9d161e2c387370b1e290c37b89828e6f262c52686f7820a1e322c7c00109be163c1b5898706760ec43b087588b1f137c3c69061020a237c52488611615043690585c90d9e1a9c02985c50dea1c8438f834901ba140c0868c990786163c43786f70b0e21ec39b8a731552264c54984df07621d84830487b9296259c2c38f0b12be418426f876090df0484a9645878b06161a39bc58f00a617142e4871f24161b3c390834901ba140c0868c9907861a9c37a85410dee21bc2c3c5870aca15a439b8a6690df482c2e285c90e421c7c367834901ba140c086805319320f0c37b854102ee163c3b686a7030a1bd44378591868e418447187d302be01842c8486f9316261c43789828def014c64c80550b9216fc24c86f70a3a0bec18e887b0de6282c1d086a290f717bc5d1458f80a617142e4871f24161b3c02a872106920374281810d19320f0c3538aab132a2b0454a856702ea1dbc4b782fb297e0df4183831d0642278c51289710a8221bc53a849910f626ec159818714d2163c55083a1097e520c5054a698c422ae42f793b090df137c1d8847f10dd25be3b780531932) (ReplayFast.packedGroup 6 0x171437788150bf21d4424981ef848a18fa09cc00100ba194408080470f1a175423d86f5098a04e40f7896111d6253c6a382f283df155c5df82dd11a64d144864139820219442ea85a90dea08b41af8365060a1c043a8833105221bbc349859d0e76232c46988d5101e227c3e382f50f9a04e416e81ef11e51f364b58d9911d51e362e284970e6e01e431f471180020f54389812e8b2319442d485bf030a171458c88150bf2124c447863e898b2adc4888a870f1a2782179c03b1e2109fe19a827f04b2200c40782f28523295c523895b188e271a11fca2f151e292450681c38ee60cd46874095830a011c1ad82a70b52000437880951aae040407081c3092a126c251849f0caa213c1828701027e04bc02c8713040e0cc4062859d047e2a9c4878a91150a25b455e859102f6158c5d3423f8046469c23d8771052213ac11f84c50e22240211fc9af135226944a6823f132d0a46533859105211316006871115e50a465308a5d12be272411fc56318ed070e0c2804706b60a9c04a80e11aae04042d486f1234e11ec37a8aef047e1cdc0e18a37156a243415886af09c205ec148863904562d44547824513ba158c4da84c514da1264541836118ee2ab408d896a898b13841d8800d0bba20fa148c5a90de22ad40c285c50c7e27e42498a6d052226d40c985dd21050a460c2829083871cdc2d486f1030a0a9c2e284c51472243c3e6863f13f61244249878f14e2070c4db824b03ad070e1208193055a070a3e6c90f030a18e41158b51048a26dc3c7849914e2042c01185db001a39da3c7c9df121e2a1491a878d8076188c7884737830a171424b858d0c7d13162d486f1030a0a9c26285d90bae1cdc357878d052208623c6c1850b8a124c24c863f04562d441228997246a23c44d2803b0c463c8239bc185133a355451544c58b521bc45778185054e11ec2df85c50e6e23e40bd8d99113a227c45d878d0c7e124424983a9145a28ac26282bb05222672262c4e100a61b6436b866f097e28c429b839910ea131487a478d89c206141158b8b16a209144e2899d05761b6433782871402061c819473789c2061415886af1f06420c85d86d7042a22fc44f8d990c9a23d4116822a847f2bbc070818514662a9c11f89af052303c40ec423f85622a9423d85c50bb208fc32682910c7e27d424984970326299c48481c3801a070a148c89b119a22940238d5706b606141158b51048e275c4848291149a0a5619a8b368523011c37a871502322aa44b38621112d02562d486f1030a011c1ad82a7234e11ec0308465015e075c18283070eb2083c31a80790f1a0a545198aa7135e2a9448482b1012a17643e6817b05210a56577847b030a1cdc40b8a3915222ad448782ad0ac608fc0bd878f0d660a54148d1d317b20a444a2429582f608fc1568a9108f600042e285db14e2126420a8a8510c2207c19a8291052a0614a788bd520a921863c48855113e027c22c842b15ad1e3e0c2878f10c2417c05f8f9c90c305ec11f82ad035e06d480a8aaf10b30a3c610478f830a1e3a40bc47b10b2205c5178861151d216615d818511f2243435785d9047e3794841915d21d9205e23d8817093221645158a6d10c31abc3e64859847a0ec41de47cd830a1f3240bc1850002171420a8859145a205c541485982f6158c270859b08f6014c3de8523030a28d455688178d5e1f362ec878fa10641040d68bd88e6f2bbc23d86f5133a26dc4d489b511e21384357856302f61e3c24c89a50e6e26e43de871313611ef628a853126d91e3e4d08219076244823c6c161008d1d860038bd88eb3119400085c50112128c31f40af88ca000411080af01111d4632885bf030a17e42fb83f103a903be5df854101dd1d060c28001048a0754807822a8e6f14f43b9861f28261cf238bc71712ee019c476471780d2019447a45f180aa06142f8884e8def128c24f8022816b17143b183050caa02d431f849300451ac60008085092e0232342c00d0d11164627084df14e11636123822a8b0f0f344d0442d830a5282023c04701c606141aa80dd05861d7c153426f86d238ac0da9000842316fc2fe849f15f906ce0c281b3036a06ec79941b3830a3cf40d68f46826717242df8327250e0a1a04ac231047e27d431a8aa4808f06cc04a813315560d1c1088eb5008e1bd407180dd058604ec2c38a4c836702540998aab068e09bc1088eb5008e17242e294f1052628cc06e82c302761c8452681b304be28520d9c185058604ec526883d01821a5c4b38a970a763c02099c26f0422025475a80470b9206142e286f5085a038c5d080dd058604ec153872106660dc41ba858d16321f0c337820502663ffc0d989e71f7e32bc90a41b38366280c4e0830b017e1ef20d9c1b304be271a0d9c175045e06ca099d4f102ea06144f18a25062232bc0ea89bb030e34bc099458d81ba014c2e485bf0b1a030406186a10e991636257800102523e9c08289710d5625b2257ca5b0d562952216c21104de025475a80470b9206142e286f51742038c06e82c302760a9c390833306e20dd4102842d095e16343e185871405163625781750b0e27a44e3822f0622142c34288e305661f4c4cf8d83242a005c47d458785d2056c3e988e30eb512be52d89ff03c2278a216c42d06761aac52d81e113fd0cee52a81e113f50846023809502ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c2df81850b8a00e4030822b0c7e124439e4039812a015401c837b07060c2410289de8613025402a8039156a0c24023835b06020ef454283190932164c6cc8a710d52454c10c43bd8076188c2954039812a0c241de88a30f5e155c3b580610eee011c232841b113e0154577835b060204e41bd838308f6000401c84c5006a016c5e281eb0b39131620d817b00a6080c3a684c50a7a21d42b189d1151e00ec5e2477786f60e0c5528bc5006a00ec10189d68073138427784e7154a24ec54b8bc5006a00e401d80c30406253a3b5c5570836011c1ad8301027202541c185a900a616fc0c285c5045618fc39ec493075212fc39cc0f301c21c4615f80ce8aaf0ef41848095008e0d6c180837b07060c642ab82051399155e45187af1132214402a847b0b8a124424c85930c7e455403087110d52155c4d746a9830a1aa2388c37b070608f404f80a1006a003410189c88633226c46688a30f5e0c24023835b060204e404a805506f611ec02981850b8a1bd411c8319092212642c9863f22aa018404f80a1006a00dc00381d902c2053c4a6800d12bd1abe533800d135d155e4d48125134114ce08c8724863307ac02980011506016c3a68a870c420c6444b873d12c214cc8e38a7e877b0c24023835b060204e404a837b0706014c1de8aa51b322b5c2eb8a67040a1d3424c89d70c4a29f21dec309008e0d6c1808139012a0dec1c18557077a08144ee89cd1b3212642eb89c8877b0dec23d805304720ef46cc8c870bae1d34543849914e50ef602a847b030a171454184910932164c31f8a8f14da45541d88061077a26d4354c2cd004207622abc309012a011c1ad830102720dec1c1847b00a6061400086f508361aa40f582390076155c02d88d30e9a1e24312809f15ae3b8c7698061042a08ac4fc46a986f60e0c029859d15ae187c102874d13c116761bd8383040a27722abc41b00a600040f5803b00b61d343128ad71dc63b0455b81f30a7a1cf21eac9dd0c3e2782184c095008e0d6c180813906f60e0c37a8309040a23ca184c055121e24341bd847b00a60c243a689108613188418c8c871136233439c88970cee19d447588f7018e241a180c4a30f1904e604a805506f6469c2df80010b8a04e424a849b093e18d4089841500b60ea404482b705e2275c53e8a8b13ea00ec03387fb1d390bc62e28001082a0bc44e489df13a226fc79380671ede3db47a586a91ecd0bc62df83a90b8a000420a85c9151a16744c083b114f10ade48488f3120a23f414ac3b1151904e6337809500aa0aa41bd838308f6081409c8909121a243c47984e1047609f42ec88f105821daa13ec3870db104e604a837b0706155c1028713008e0f5402a8aef0cde0aa42df86f5027217542fc82c1059a0b1c3888295154a29344eb8a3304fa285214ac4e10db222fc460889f253a366451b80eb128104e604a804706b604e437a837b07060814178817b00aa2bbc15482b70e2213841808295146e294c4ee8a1b0d5e0c2419a823924790a5617882a900aa1c442708aef08f609043bb86af0daa22fc461889f0c9a2b5c2eb880313820a545014803848205ec40189c706120cd43fa480384fa188c3e6ca470932290a3bbc99d0ed70b34070471195de28e455a8a5513be09f450f4301860228dc52989dd14360964357818720290ade1bd8383040a1714000918700aa0b04161827b056e2ad44da89dd143625040c380090e210ade16182c106f60e0c1028055055209043b58301143e29544ef8309030e0ada180c4e10bb20c0436c476b84f601541c1847b030a17144db89b1123a13842ad876b061e1eac248806128a51dae0bd805515de11ec2e2876a856f0b04161827b02f61714000918700aa2bbc154847b056e26dc4d8891d09c2156c388876b8b12002c31f89a91342455424c80610f7a2692388ce3b1c6638ac71c86a98d520a3215bc2b71286138c0049272856f13842ec82b706030c046cc42f182f6015457782a908f62a9c5528a4d13ae09041858711142a09f451982c1058626bc13d893b0bb2061c0048e3684fb0c2c120817b066a096459d8c6f113e20144088ad704fa07dc178471180aa2a9c15482bf058e28cc4d783350ddf17648e94557812a01542e485bf0d3a04e615f82c901c102562cd804706b6014c2e485bf030a000437a82a7012a1754328878d052219bc09c8d5701c2119405783050ea20c1c3a185570fca12942fa82850d46148c061877700b252fc26286ef120223ac482890b11e6100c01e86ec8ddf1bbc6cc889b119a1ce45df861f12c11bbe54189b513ba1dac50d45578b7e061424c85fb01e2075209cc047012a0d6c32881850b7e171409c8491093218fc2fd824502c208aa09cc047012a0d6c328878d000204e411f830506560164103423f8486092c2d8849311a104e6a2c8101008e0254148835b0ca21e3437a92350272046c08c87790b7e1944148866f06b61e340c282a708f608b405780e1018208fc63480c306ca05ec0e185570b3b00ec3fd8f10847f030c11f836591f223dc47d827f861209fa11fd1a708f605ec11f81c30aae00ec1b245578aae275a0e1ca2d1506291c0e18a088aaf27744ec89cd13a61dcc2988dc486cb2a3437684551d3104e60238095052219bc1ad871102710bce32885bf0bf217dc12284930b610a4632885a90b7e) (q (ReplayFast.packedGroup 6 0xec3fd82dc8477155c4d4409581b200e2023c463077d00e60298185008e00e404a823b06f21a9428184fb01c20d4c36e82a68d4b00e4029823b06f202540238b970d49230e17d8321063a032245fc5bf030a48540ec82530bed227628186c101c1226e27d86dd8dba178244cc915123e00dc473489782f605e4473486b865e14ca434c001049a090c04445558e8615523dac0010b8a08849a8478b8a5e328239cc4fb01951a96239854f81ea0382239c18529cd0d86353850307da0d7211dc0470b9217142ba85810f161c7c1a6832302ca0bea04ac23b012a00e4023805301f609f60b28378847702541bd8039008e014c9dc878b01f60de20e2c72d11e211cc48e4127830a33f44a289a0821713e4067409590d6049c04a810a82e728e451a8a2d0ee20d84517412786f600e402380530b7e049c401874d27721ba43c58378821700e402a85bf0706042c91185fd008e014c2c0837909f21ce2085c86b06f60e0c102805506e600e402380530b921714085874d024e14cc2c093b9029e05c41bc80e10e4a00d409c873909b635cc27c84b31aba0afc29187e500a214b4478891d132e266c4d08239142d042e04a886900aa2bf4337837b070608142e485bf0d42153c1e18897004a08ec40286eb00aa0aa4085827d038a1b645528a6d151e250445f800f08fe1a940b9427d89c213ac533410b87862a9c53889430216003c73b41c584fa298450689d10f6a061c0e2427d8552120413e423b80aa0aa448e89a9132e26dc4da8219090208ec277827c912f00e427c8c0c8a9f16fc01c804700a615fc37483788a5b009457e872d1cfe2bf40c2854f1c7a14b243dc07b096d21c631289a490d7038415f80c88f1717242e285750b021c9a04ac2c101c100e60238053000200e43c584950936128c24f886b10e20dec02a812702261d3402d883f007a025443ac2c70191025601091a7030a084404a872d0cfb37d433e8df290e31e2c32a85c5092a00e4023887110f61d0c43a487b8f16195424d85c50002125420a80390b36014c2e4889690e321ac2e28039008e172443887210e3e0d34963886f019121c6029874d24763542435c78b0936128c01c804700a621ac43d887105c21d34197803d0ca2126c00084a300b6127c24a91a70b9206144278b8f0dee025436383ed06ba3c7470381bb1d8921c643d886b0f16195424f84a30936125401c91a7008e172400085c50e421c7c1a68701258e21bc438829900b200f40698b8f134e1b3c1ae94d91dea3b1413a8f2490f721ac3c586550b8a000424d8495082a00e42cd80530b9221ec44bc7210e3e1c04291487b90d61e2c32a8039008e1d0c2e2849510eb0c141ab864290d71e2c24f84a30936125401c91a7008e014c2e4818500020e0c1bd805505860b3410286c706ba084402d8095024e1d3441f803d1d8a3b540d78f1c824f0dec1b985c90b8a1c8438f812705f521a615f80e0852b0a5449a478b808e00e41de878a8a570dc4a2f403d8a5600f44e6483f80a617242e28803029e1d0c1908720902f1f0c06448038b92171408d81190e4d1e3e24980210002016c0c281d90b121cb43c7876a877b01548d385a902a217242df81850002171431e863b08ca117c107835708a21244249849704562d4402d82450bf6008c37886cf01a61624396876b077a1e3e71b8e0312ca3a221dec72d0b7e0ea40c283bd15a629b22c4c493092e008c2c4891c877b000402d85c90b7e17142ed88fd1302272454691e107791e2e01c859b008e17242df81850b8a1b1c3c583ed06ba18f431d846508be0d5c2488493092e08ac5a893d7075217dc1228023102a0864401878f15692056000805b217641047468f1d225e3e0c922910a90234ba40c443ed830a0d4c9e7435d87da0d74553478b807217143c584970c751e2e2e480390d8e011c3c5878d01c10fb61f68aab0d5a28ca3c6c3531d6d1e2e01c85c50f16124c31d478b84f600e43c5878d100b200c55a85db14e1200e2ec85dd14d91e3601c827b0f161cb457e8e7e8f172bf42e486c7137626dc47889af123a08644d086ab00163a3201cc75f00711dde15e878a8ed7061473e8e631c8d16262488589061d1cf62ec85aa852b24ec4978295123d1abe5488935151e26a415d85d90f15155e4db88f1123a26944d884ef0aad1a3624c81db08911a1600487aa8c4b26d431189968b3b3ab416e8a99133d00f6295803d129d164e7b98f63084a3a72295c593006e14aa2c9c8eb007625822abc17b06c1048e2df83ad120223f409189068a6717242e2811b0a6514f62df841b030a0ea42fd80230a7a29b45158a7313d6187c0c9907f1c9a06ec7f9453d830a2ba429e8557121a27e451b800d0326281a2abc5db0c3e447c1e68e888a7b061455b8911147627f42ed800d0326392a295c03d120113160d380230b7e17ec1d485c90b8a0b741ea92950d0a24021eac62507a90b760c28ed31d8206b4702403d85ba00f4479431993ae0c644e842f1840e0bc454943e9830a094400b81d4863327242b1868c8613253c7858a8c85e32aa44f0829514e504e62e483e8812b26bc4cb89a9052a268201cc04706b6469c000809506f601541808039092a126c24f86510c6a044c354808900b61bdc15b82f1154e29f453389af13ae1abc2ee803b1c0500e6023835b060204e404a83830b52) (ReplayFast.packedGroup 6 0xc9c063808900aa13d423187c306f23314390835b1aae02bc18240898386061401081ef047607640e2800b064e09b404a85c90b7e00041d5808906e60dd41ad828702661b2441f87290a56016c9d88173133a086466141738b0a21ca044c5bf03860eac0c2802103de08ec0ec81c500160c9c1368095007215ec02985c9000217140448803198a053c0b887210e4e00d4030872902e60de426d852d10e619f4170880d13ca016a296c1c5123a268447880e9091a49fc04e41738e5216fc1d58185004207640e281730d1a19f44d086310a591a36000849b05c2016a33ec185004207640e28585900a1a4a044c1c3007215ec0448d290cf905ce0c281d910e639a44d0821926be397a044c5bf03860eac0c2802103de08ec0ec81c504da1724044869b0e521c4c0b98e6b1cc221cc7298e2d03ee26844d5860707324ada11dc5bf29b653aa0b9c08909b616a400581ef064e09b40e18021112e025401c857b00a6061400085c50dea076434683050d261a943af8633077e1ed420c858502e21114080813d02e608eca788e431c9a41ec7238ecb1c8a181ca1346a5900a14b2349ce5d1c6e39c474486071aee4a7c701813d1c4d14b60c281d9123a26744db8219057a14b2346c5bf0dd114b601b8e4a811316a400581ef064e070c04a803900a61ccc91d828725e214cc16394db029e488c04484cd0a5a16ba11dc293035e335c11d4625830a3a4c74b82931d4102262bd8001006a04f40b884cf00c2189431980888c4b0084312872d100a330c36f41ef83de033a1bbc5f70d5107be00581ef065e014c3a6803900021714005837702362c7c2bd81ef0f6213c440181c30d1604f4103868d087212541df867d8ebe136221cc0210b7e06142fb84a503b21624402878e86ef002c0f7832f007215ec2e480010b8a0d94a8280cf0f620ddc1ad87271b4a10e4295805a86ef07bc005832f00a61d3401c857b03de033c3d881c302e2011c27880950b921a2c8e884d883df002c0e18021007215ec02985c90b7e06142e28533019e13c41bc81ef0d3a01541b287211aae1afc05786f103aa23421b2c34d118507be01c857b00a613c41bc85330b9216fc2e281ef0e3e1c941ad88c283df13c433e400b81920004005805700b2014c0f78377263507be8da80390af6014c0c285c506ca1bf41ad80cb09e20de424881ef11950d9601c85c90b8a331439087251aae07bc58b80ca83df124443492f08017070c01c857b00a617242df85c50016032466281ef0b7213c41bc83650e4a19f66d284bf086e0ea21b2c053019248ec0f7c0c906ee00e42bd800b019233140e1802103de02542e485bf0002171439087251aae0d9433e869b162e369424a849b082919f602984f506f218d43ac43658b7e17ec1b286bf28f90c5e2df818500aa13d456d86f2811318d404441ef80a6061416388bf03aa1ccc34985b88017002c23180c88017070c010809503de002c43a88be85c70614a788e2903ea37d201bc2930f75002e0108897136e26744d0891d11e225343b882bd001612341718185062e08e401b80a31bea21646fc41ef838600842df81a70e5a17f40f7867d0d4a17744af88fd006e081c4e446a5921e25b401b820713bd19f60e180210b7e069c2fe872d03de025472e8e3703ea19f410389c48cfb070c01085bf034e17f439680950b9247446614625830a00842df85f703b226744d0891d11e208644da926311464a747c54365830a00842df85f703b2081c1b289a1123a265c4788219129a002c01b8e0286cb081c2df85f70042061439686eb10e607bc44c88051c96397474481fb13be27244ee89c509160a4c2d541ef830a19f20e1c1c3007207bc06a80c88387235435281ef0072035402985c90b8a033c0e1814f27be4e1a0e1c03901aa07bc35280cf11aa15ec02984f306f2127c3128aef112e171400085b30932105404a81850dea04040b1816110d6046429982070e9a19bc25e8365174618fc7ca822b048a0f8c116823b118e070c1a988cc91ab1a940f7803901aa171400080530b6615ec279837909321054064811b1b4a4f82465cb510c7d1a9600080390af6014c27983790932016c02c832b0b6614ac1028869027a05c2312c0550072014c2bd84f306f2189435f86f10d2f0e9c6c24625807215ec02984f306f2127c2d986e68aaf37dc6b18e051c0e0a346ff41ef800200e42bd805309e60de424c85b303de127c2e2855700b6035420a862508c71f0c02a80390dfa118c57645578a56081c97888690aae05c20f7c1ef007215ec02984f306f212642d980010d2e016c29592f110d205c234bc1ef007203542e2800100a616cc2bd84f306f2126420a849f0c4b18ec1ad803900a617242e285b9118636949d9923b0e490dde34b80ca83df00e406a85c500a616cc2bd84f306f2127c0c28377161a0fc416381ef03ad0dde01c857b00a613cc1bc849f0b6617140b08163030a0ddc399945286ef09b401c80d50b8a000402985b30af613cc1bc8499082a127c0c2866f0aae081c3528d8507b20f840ec88c711962334312890f11e20ddc48648cd93be265c1bb89dc91972a145418377134918960c281d9040e0d4c312803b1e423b047698ef11b523c62463c207123e2474498835311cd1a9601c80530af613cc52f83788aaf04f46e944638d261f0c29980ca86a7))) (q (ReplayFast.packedGroup 6 0x2e2c3a6820f00b60cb4346871f0eae16bc0d680cc8eaf3c7c8988f87221a491485e472d8002016c4e989ab120e0d4c53d471f9ffe1a34761902320863d04048843318691a3633d8648865b005c1878b3d10e507be005803900a607bc196837d0d1a1d341b280b48d4b15dc2bc863a8d1b0cb41c181ef0072166c2d488d11a521bcc352432d83de00e4029832d09ee34a4346863106f223445c786a58d4a136237ec0230dee02b439b468d80720cb427b80530b8a1bf418287630e3e0de42bb868c8e3f1d8c2e286df06961c5e31e84950c851bf6079832c8dbf014c2e485c5288d1a962e491d08bbb002c01c80010ade1772346c1130cfb0d2c321432d83de0cb2318c3650646044a11fc32f047d07be01c80530b92171431883730ec60d441a487210c7a190c089849503dd18c601c80d7019e00e427885bf171a17f406b8631019110e624b8491092a10e2318c0390c62014c33e86c5047e0cbc3a6467d8072171426c92830b3615dc6984631899a34a22eecac7022516362b6815e8a7b00e42e481850b8a1ccc15f883d162a0a1c36283290e410cb600580da80c725d403188f2823f13cc2508378822700e42e485c50ade537207fc001011a0174a7f82cb007a189205ac379011313dc06d4017801600e402985c9000217141038089049a013c00b85b309e612841bc856f0af20d94393812b065a0bec8f3834b011a02ec00c80da802f002c07f8113004a005c05a842c81ff081c04481130166029401c80530b8a13dc1bc857706ca1634170863e802f081c0448113016616fc027803900a603fc2fd85f7002e13d41bc881706c903fe1038089022600e4059805305c20d941bc804f09e203fa089c113011222a42c682070152013c01c80530b92171429e82e10c6a0d9438f8379162e047a29ec207011202a4027803900a6171464f85790a79044e0448113040e0224027800b0072014c00086b1011a15dc29ec379024713c408f4113849a17141fd80bb092e18fa05ac2c101b5022600580010112083c0428039016a13cc27b80210b7e16a427a81130bfa07140918219285e052210cce5d042a3862091c039016a13dc2798021022607142df84f50bfa06147258149007202d427985bf09ea13dc01081130bfa16a4a174089807202d427984f7004213d400585bf030a000404481130bba17f40e281231c9505264028218811300e405a84f309ee008427a800b0002044c2ee8089024705242c288050c6e021c2c640898bba00e405a84f709e6008408981c50b7e13d42fe853d0b3216a459184f109b6081c01a81eb001613040008e710c6219f4030808708de11d431b8e7d1cee2f04593841b083a108c04481228cfb090c01c80b509ee002c0c2945101b518c60e288f513d627ec4918999047a123415d87868bbb00e405a84f30b7e13d427b8021022617f4005800108a2021c2c689990e2e161404e458d8b9206142e28b5115aa1d8c170863a8b0b27ac4fd85dd133114f627984f7004216642df85a9164613d4089853d0bfa07142288e55077e395a29ec4f309ee008427a85bf022617f40e28e5d02920da471541499352266431b8218822713cc27a85bf030a07640a485f706f6044a299c60d15bd02d605a82e1001600e4029818500021714295852d16a218fc31e8fd10b6634a4941452d810e11dc54f44cb8a161d5c4c886ad12f90c5670d8f7f07a63d8a05ac20700a600041b28379016a126c9918aba816b014c1b283790016061400085c50a5602d42488087119508fe2e485c50e3e21bc39040b580160004103836500b20cac1028243010a092c1c1822d0a56014c1bc8035007206142e286f5047e18fc31e8fd10b66118405a82a7192a04cc06d80c3062a048c1e7853d130a018c4f7431592e623c44cc89b9134a26d44cd8063062a187c4b4446389960de221acb23088d0f3e402809c86cb00e42e485c50ade4022165c717130e241403189f083df0de43d884f70bc1029e4bf88fb00c627a204ec1b31c31002e1b2800b00a600e42bd809d014e07bc25083bf0b5253fc5d184d8814f0d9404e80a7001600e42bd805300020f3c1bc849d086a017408d82ca886b002c0278039079e15ec005805306f2035424e8dd301910f3e053803909e213dc1e7811b01950f3e01c8365013a002c165c5c50596355c321436580161e8c02980390af6002c04e849706f2029c28f8364814f002c01c857b00a6029c24b837909e213dc0658053007215ec005809d014e125c0f783790b8a014445c8365899a37520f7c37909ee07ba053c0a7001600e42bd805306ca1bf41ad83cf06020de21e7c0a706ca00e429980d509e2032a1b2c09d06ca002c38a80a7079e47c4a7f43cf86ca0274005835b0386366a1b2c5c50b921c9c005809d069a070c0b941ef817202dc1288b0c838706142c640a7813a00e42bd85c90b8a05c46ab834d0e4d027601c800b013a070c0f780a706ca0d6c27b84f100a6032c0678147060a0a0c91d436583de00e42bd809d09ee13c4005807b00a6172400085c5019614cc1b28051079e1c920f7c039013a014c27b84f102c216e20e1c00b00f6171403c864282e71714321409d801601e401c857b00a61d641bc400b8072035400540959d823bc413a8f1e81130274a0887a914da2a6c541884d0869002e01c857b00a617242e2800b03de) (q (ReplayFast.packedGroup 6 0x148c17d859d041a041c4ba806513a1041e64d87fb020e2582106c901041a23ca15dc0630b362e8c053803883c3030406186a080c7011c03180ff002e00e426080530b6615dc1bc85bf09220ea424a85fb092e008c000805b08a2118422f81e1132e272447989dd139a2ba400685db15f23a220f0c5bf0bf6008c000805b151a0aec0f094f106d2400c7fe8eb305eb18146ef42bb8b7e17ec011800100b606144d088f1061e2c9c04883d11da1078654685bf0752078452e835311f907860c28ae90ffe0f341e581f51c05011e07f80170072014c2df8001008e16cc2bb8379092e1254248805b004617ec1d4846108be11940f0420d8c462432023c00b0072014c0c280010b8a011c106849b06f2289c2bc8113057608fc58d834b2a460924296822a841b011c01c80530b8a1a945d183790932029e1df84d8808f002c01c805300021714053852d041a1a945d18379023e011c26c420d8002002c053808d0452014c29687b500721bd4251863506f215642b781130c620bec182810100aa0832053c0ff0072014c0c285c5014e0de408986a5047e0b8e1a58c7c814f005c2e28001082a002c029818508f60b8c5d1863b0c7e1d8c8aa8b8b038608ac153805b045a029c14c897513a223cc4ee89cd138a15ac4308625067e1f4401e815d0202053a14cc29913590b8e2e28001082a16fc37b849f094619441df83a900b6078605381e1013a0a660f781f71d3902760c28997139202740d98ad2818b000402d8999137e27bc1a988f480c703fc00b800b0072014c2e485bf0002171410780630532023411f86430c7e0de43af86f7093e128c24d8651077e0ea402d841501890a66031820f01fe00e4029857706f2014c01c85b30b7e12441d484950bf6125c01180170002016c00586b10b921714230845f1fa2031605381e1018a164c18a8980818b029c00b818503ee03144cb8e15035a3d0a0f0cf37135a3ce470483cd139103160538017030a07dc4b289971d2606b42ab40a79e6a3d347a989651d29018e10780ff002e002c01c84c100a616fc00085c500c208fc1bc829108a216cc2308497092a124422f802311a2016c031863d1fa20ea4546874f014e53c41dc883911660314093ce571ca903162df83a900460714093862f0292205414986630d79029e005801700c6008c10780b50b9216fc10a81e105c6029c0e287150c5e1a6c062869c8523171431f84a3059508fe2bb8daa83df07d41008f52837f0f341e58bd8820b198c14640ff801600e402981850002171407f81050aee0de415a8497092a18f444785b3272d041607f800b0072014c00085c50dea190c31d82450be204141bc85590ade044c31882bb05ea0d2c17d83051a620184296810103a606fc474805103dd04162e2863b0c86014c0c28001056a0a648aa884e81ff002c01c80530af21d8c3af8d5d06f203fc31c8cef0e8103fe02980390af20de40c285c501fe18fc2d8849f09461aa442740ff80a600e42bc83790ebe118494140cd82ea05e448c40b5816a03fc11f80cd0016014c1488105065a1d341b2423f86e208fa148c0530e9a00e427b84f101fe03342e485c50e420c3406740ff819a002c3af8d5d19de00e43af80cd1aba15e4005808901fd077634686490cea287a07fc053030a17141bc829101fe19540ec824503ba18fa196c053000217141bc82b50e2e0bd60c282f4856b119415a852c85eb0d2c6a542bb807217142bb86310cfa177205ac0cd016a0c3401c812301920bd4066800b0072014c2bc87630ebe0aec1bc42f58002005c06682cd07d2015c029803902460b242df82f5065a15bc58b8ed9097e297c5d18a2107510cb602985c90b8a48fa17ac00100a6002c01c8123019a0b341f4852d059217242e2923f030a2c5c078859103b10b2606580d105924b1a05ac039016a048c082c5c50b921c9c08980cd0016014c0c283790dbe0dc41be837b020a14fc0eb40b58016044c066803900a61d8c3af8eb7016a0aee02981850b8a04141c18655048a0a4431f81d903bb16cc0abc0f10859041675b8cef01ff061414881d6819b005c005803900a617242e286f5019a1ccc29e832d06c60a1c9638371060e0c9c19487210ebe2bb406d84f7018a0de4082898912e626444be899309ce14e433a82ad01fe07742ec898e820b11ec0008129057603fc0ab8997136e267c4a689b9160a26ac08286751fc5055e19f817505ea0ab420181570dd61bbc4ee415782ea08dc40f884906de227c3e5880f0f8e055c2ec864c82af25ac0ab8a5281ff18cc31a849b01fd100e0ba82f512da277c54e8a55157a08dc29c8d6885eb1dbc3b88abc82af04140c2815b02ae0bd42c1806103c23f1c1158950857705d44e28a39133a28a44ab8a31046e1dc415d83390a7635a21b1c0cd0a7a002ca83432d80a648ec1b2420d837e07be4c28a89041a142a066c053019a0d94318874c837f06fc0f7815d0fa21f4c42a88e30eb62a5428a8ab2837f261c4c685310a2a100c0df885283df05d41b18347067e2a5455f8ab3147e11f43de82c309de2522066c0170002014c01c81ef023e13cc1bc849900b617142d9841514be361495383e3019a27044cd88f706a62822066c01700a600e40f7811f09e60de424c85c5000216cc20a849f14be361495383e3097e1cb40058fab0c7e45540c293630522) (ReplayFast.packedGroup 6 0x15046bd473780621f94397846f0a8a4ae4046816d0a491cc6303872d83ee4c5a03bd35b077e16fc908939700ee50ca390c8d70fc51c7e0d7821523291bbe0cd84510ddd1c5e12880208e2b197430592e480e703c49cb802504a201cc0eb8373058e2b3406446ef841e4ae203ac025003e01d412391a28ddb18148b7842326111bae30592d28dd3182c14986df85d605fa36cc66325c91af60fb860725cd1aa60058c5a8d2f12a41e4839c8d274c04423468d841e211a33ec42528c23562072c0e501b9040e0fa809126e608543ec87df0f421e74081806a8cf713dc513467989be42fa33ac02f0119199e7a982eb1eb5196e7c4912308aa44ca29bc2c10a6d071e0e381a08c9b465c9b7463180565332317c3d31a0d189602b805903d62b8a311c1a519560f0a2fcc02f1e75177621e87e48b3b11b41bc45918b221674612867b1865167633c8677184d16465f88bef0cea2faa2c6c2cd1abd1626874850d21b1160e197951e8aaf108c8b7839b094e0f144de454d89ae501465780f10a7f15fc04d453d8ca617e2055c0ab15ad14ee24f85ef00bd14de122819d03a914560dd818a887719ac21d451186ea39d226ec4dd0f15142e30391c885370abc14d44e98cb64bea21cc4930871139e24a858889c70d1c53242e789d20b9a265c2b319ed128630586268913166c57241dd894e0772179c2f30ea103be18d80ee88fb181ca35408b87be022a206c6071249100e1ca94aa86df0d1c2c6436589f615321b1c75504750d4e2bf8488866f126c6bf40eb89c603aa196c66729050ca62e68c74862b13ec699430d89f635aa185c5cd19150bee23a83be85eb0c8c851423b8a8a326211cc4f9191907e6303931083c307dc63d41138db6199c2e6869b0652322a07fc6cb0af21b22066c20704962aea00dc4a10036529a05ad299072a0014010802d27c5018e0fb87df0fee06240c681e719020acc118827504f20cdc40c404789ea0de201cc4a1016d005e1009372801f0d5c1a880da8017002c03180b50b9200e402384f50b7e13c434d87290d42166427985a9164613dc3748123002e22a445f81c5001d005e2df842d0c6e17da007c26d047622fc69581490d2639a2005c0630072011c27a85bf002e166427985a9164613dc26d80530002171400589bf13f6248c4f582bd001e27bc222844f081a00d441b88f5091a08e4398400f8072011c278800b13e614dc27989eb073213dc49184f513f60af405a866f0b7e1ba45988007001e22fc4cc400b80c602d42e48039008e13d42df84f10d361d0c00584f7019a1a8400b859909e616a459184db0cde014c37a80ff058e22fc0918007004210b412885d50bee0c14319833303c207c4089834903f227344c28a851512291c117850b0ee20bea0fcc1f914ea2afc17a8aa083f31db40fc8983139229c4521850b045e0bee15e830b23fd07e60fc899113120bd615e875c83f31db42b6850b0a22237c54e88bb057a1b620f8c0cd123224bc49c8b351292291449841e180a2113a089c11301da1ecc94e88d91182132c36c8abe82270abc15e8a3881ff00e402384f50b7e13cc2fe84f70b52002c07f922301b60e0c1ba8039008e13d40c293eb054d03fe01c804709ea16fc2e480b509e21a8427b800b030a171431e8fd10ec6036c15f82a680c702d42e48039008e13d42df84f10d361ca435080170b3213dc00580530b8a018c07f80610226078458683fb0c7d078608980390016005c02380b509ea16fc2e484f10d421a6c394874300c617141638251060a1d8c32141138072011c0058017016a13d42df85c909e21a8434d87290e86018c07f806122aa037c0444107a8d6466c0c540ff8072002c00b8047016a166427a85bf0b9213c4350869b0e521d0c03184f30b5213dc2e280ff0bee17f4a6d8253060a1d8c3218b21011103fe13685bf1646130402980ff161a0b1c21640ff877e061400081d901fe02341078d2b15de05240838e8920fe470481e4107830a07641df8107132e27244e9891f15d21ffc1cc800f2992395a083c3bf030a041c8138e371fe2400480f81f903e20f344c18a61125e0e142b58c78820f07dca7891c11cb903fe0c281d907f602740a48f511efe07dc79e406389e60efc2cc85bf0b522c8c27b84f5030a00040438021047607640e280630596027470d8e0d03ee3822031c18509e613d411d81d904da16642df85a9164634ac0a48e690d26048a023c017001600e426085bf0002171407f804700c6041c0f084150226128c37b849f00b60efc1d482e3151a0bd417d8d9f0dda0b7422a89a885f729e44c2806512010bd654685c50002105415d820103f60bd47fe42e392ea274403288f2857717140008415151a1fec376829188aa29e2089c107008e018401c80530b8a0de4089823f041b061417141e1820e018c023806101fe02d4005803900a616fc0c280010b8a126c5138379163615e41b281131afe20340f083fb05c60b2a0f0d38107de1a2c2fe41078072014c2e281070d4a0de2083c0ff020e03c413d410780c6166c15d8ba300721a5c15d818500c62e8c023806100160a448aa85c50c761d8c15380b50b9216fc8fc80db03c2018c2cd803917460aec24c8d85254e011c03085c50c761d8c39b818500160a445c5801701fe000408381290e3a04aa083c03d0002016c2e2841500a6)))) (q (q (ReplayFast.packedGroup 6 0x7ec6e0444f830a07621f1c1f711fd0f862688462872f320c5c880da83df1b4c34841a3899a0de20c0c60d042a4dbc0bf91df0fd20ce48c28de9172a14c43ea402d93961efc22781bb20c9006e2348611030210441df94b509e6006c2a584668037006c2f18cb928ea11a40c08ded077e52d42798611082212641e2841b006600b41f1801b075e32e426984670b2e0f842a985510c8a17bc33f81a3072e1a7c13681ee8bc70f8c2348181077e0f1430884110036106c1cd882f0cfe16da2e9c20f22cd103e82b80bf1f350ffe2f994c0853b10cc08341a38cfe0e5c0d190af1dbe1c4c14e41a38cfe068c39d81f5053a3f6c3c287f123262da40684397a06a3af47ff871903f6179a14ec4330bcd068e33f8f171e263c44755872b0e26472c3c24181830211a458783bf00020f8c1cb801b0c220e5465c85970cda172c2f485d28303240c00d83e3161e00b40c094b508d200cc2b785250b4618446988c83053a355c103867f0a92103c0d183ff0bc640cc03f900c8bc70c0c38985e308662fe45378e8a8bc73a647678f0f0e3e3b7a1ffc01b19724bb20d1c90300360f8c5878181296a11a4019856f0a4a168c3088d311906355c1cb83bf09e60ffc0d1801d01b50a7633f91411eee3c4489a90e3206a42bc332871f03ea4c6483b418180362c3c01983e3296a15bc29285470a86152423483bf078a103c01680010c22240c1ca820b175200e42cb86450bde1a7c136867f0196035414e820f0746178c2f381e303022bc22f1c4330e463bba1d1c3a321c50a762f1829d07461c8e21987548e3340d42198ebc853b18bc14e81ef1d791c4e1008dba8d4b42d439590b08cff19fc8a0860b215d19fe30186072169179e680839a8b2f006c23486110c7e18ec3528ef88b231da4115864287c711a430883e30822006c20a94b50ade179c2a185a3006632e49e484690c221044a5a856f077e006c38989271df21da431f83750cad0f8e23483e30785144e2b98d3087c7106c00d84690c22240c1df8b0f1972134c588849907c600cc84d91011ec2441c77d8fc10c1607ec17794290fee1fc43ce8891263e144c73743e187c234c228cd09f0a320bbc1758fae8a3347dc7d14513841634c477c8dc687c71c4c584857911c10f8677c87690c7e0dd49d843d9817e42320a5c1f50b21041e8dd8b9e803711a40a589030c220efc20885130a3252d42798379093e18ec3b1863f00360f641f094251a4a0e5400587190b96165c2348611082a0efc20885130a3252d42798379093e18ec31f802d07c60e5400587190b96083c1ec83c504da041c48180450bc73bbc84690e308660a722cbc21f24ea0c1414287230cfd113e0d687be874f06d42f142099ca6383c10a8e408297052c20d801b08d2509448183bf0786134c266846716220824584855301960efc1e180d7078a09b49e4862f0eae083c0d281ef1e7608547f741efa4b207dc4494107a0c6426c737901d220206b408341e385323a540f78f34829711a458883bf296a13cc24c83df0412052c1bc85530ff1052e2cb844e803711a40f1837106fa0dec1d380cf01a232240a5801b08cf0efc1e184d3170d006e2348c890c22240c2088519077e52d41bc849f14be18fc31d80d704561c6400d81a2874f0dec23494250c22129c9ea8467077e0e9c1048411205e150c1ec83e314be12fc8fc87430c5e4f2423483bf078a0e7402288310fc24384733900d2666438a317c62f211908261df83a10f0d078e3ae84690c220efc0f1901b074240ba0f1c75d08d24f5423383a7296a0efc1e294252a26129c005861112060e543c38411205e150c24f80f1097e18fc3378669041e172c940878b073a20a4415879322b245940f182090c5f02fc7d34209a11e394c104904683c718bc14c8c8103c63d6c1748f2e8c5f1e3c31780451d4e2e7c7db478fa0ee2e7c23e8eb08c5f02fc8708e671dde40340d7862e8f1750dc03f90c48f0f0efc24c8786874f11a43088713074e40bc3c3c54b089d1d7623494250c22033c0688c8908ce053c8e285530821041e30381068eaf0a749d04755817e3aaa14ec29d03ea496214ed0351e760a7471a46a58c221a94a5a473ba23a43a45878033017e3f8238dc2a525d91c4e23493748bdb085410445398fee1fc43ce889100822f6431544e983ea1f8498343658796302a198c1f5084a0674423430d910a4d24274430b8616508ca54419d8fee1fc43ce882f232601041cd800d031102f601280bc81df0b441b2830d07ce173c1d440a7857a03b200dc01b0b7a0d64113871d0e260914182819d014e03bc06d40a7833a18e4389801b0b7a0d64113871d0ae6091418280f501e203bc07180a70bda077a077c1851ac2046c91282070661006e113871b0ae606740c285cb0c961cec6b0811b0a2e006c3378eb88037089c0ce85730e36192c0c285cb0e76358408d81010e3a1c4c37a801b12ba03bc52c401b848a0d641828713033a15cc38d864b030a172c1138635072a1bd431c801b0a72148a39dc0db274e038a291c0d1029604fc2914539872a150c5be852301c6040408d827f147a03bc4ac401b872a283c00d8a1d144614e42a18b7d0a46038c080811b01de255229cca23060e284c29c873b11a6227c64389c30656034200dc48108fe120c625801b15e91d0e33487430d391d4612291508e9b) (q (ReplayFast.packedGroup 6 0x194228800b0b9216fc0c2820f1716455431c86370c3e11c42338265015617042bb80e30512202c06f916917420f1436385fb00462e3c08b81db0a3102ae132800b08ce019431b86390eae17242df85c5092e124c248811d12020ea453f89851512260454185190c8e0ce42b081bf0efe3eb47eb80ab03ee1c1a132c05f001606146b794f0823b002c20d85bf00ca124c1d48519092e11ec23386370c72083c228805f023a19ec132833501c613041dc8b27106a069c4688023022e4ac4535898314da23f453a870d0c2e1584055467b92fa28fc51a916902ea0ce42b0876d0e1614c41e492b4823b0194249820f08a20a241a8880b22d21bf4468811c88e311c423085c08c8f017c17587048c3f06140328637001618e45c587570606014c000836b149e296c52981750ac20d1c37b8531090e187c33d88fb01561be432346f780160c0c0328757149e083c3c38451148e12442e085770dce1c1407187eb05123f5c795860b02fd19ee31c8a5b030a45545c5849719a6037c2e08a43145215dc33c8a4c8c3f002c029861f0c8f1d2c52b45c180a60de423c84f70a020f020b9c00b00a600042e2859b0a4a461a032c05f017e0194034c00b1d15019600085c500ca10640b980650002171420c80690ae6190a0b9c00b0e3101a62e2800100ca106420a88030f7618ec034849b0cf501a600085c500ca10646b0817280cb002c029864700ca149c3a1857300d205ce3c780e280d30194029800b0a4e15cc0b940658002002c181864706d6292440180530b8213dc032857906f21d044f4806900a613dc1bc85bf030a171431f8ed90b62126c24f899f0dee06cc1d483bf14862b4c70c47418af200041b58a490016455431a8ef906b2294c35f81c30e822954108880d11f50196401800b06062924000864706d615ac2e28a5b02e60d1c3c7863b1452201447187d300c920160058303149e017c0c291d905265422032d15500160c0c1b7806511f6334c1fd83e926b5170632380e30b821e3c0b945c1900a002c1818a49149a293c1e1836d0762290c401864701c60b0c000836b0b7e06143608a550b822e2c66994511642202c47d853d14a620364cf8065036617645ec45c1900a200c00583031492293452783c306da0ec4521850100a6171431f87650b812016401864701c60b0c0c28ba1054e0d540b9464780160c0c3f78a4f10061c146ab8a5b1492172406a80d3078629343678a2906da1ad44028647228d201679884551fa9191e323912a900717143e387fb8fca190a3f7c00b00a615d429347e5830a17140078da68f8f002c6ab87bf81ba320c06d47a98c861e3e0c285c517164554590863a8f0f02fc02f47438016014c78647059f4e37bc00590b48dcf002c294805f06060614a8494f1149e0ba46b7405f8016014c2e2870500be083c3fd87a90c85195e00587ee82ef16fc2fb8185004207640a481c51cd1017e00587050f8e002c38280530dce002c181805f0f7e1c1432b81770e8600042e284150f0e12643c78a0b0bde18ea3c7c43d040e271c3c78ff7272240423c7c78b2122080476b478b83ee07d4778478780be002c1818a49149a1c1432b817714860ec4868473b840e271a32bc00b0e0a014c3d4800b0606017c52687050e861cec02985c90d8e12bc7dd9095071a1fcc3fb9159105e195c373c5710a49195e0c2905f202a293400085c5082a0f0c524841b21aa0ec40cb941d14860e6c0d690ed219a39b41d0938080bf1c142e487bf0fca1fec3c785751006017c18ac6c71741017e3c7859b0e0a1cec00586e70492195c3c3805f23e62e0436d83148f0f0f0c00583030f161e1a32bc5ef0cad1e2e0058467100a1bec3c58aa8900b2aac1d88a74862b01543e1831501a1200e3fd85c50f7e190a3fdc00b0e0a1fbe2b887188fcb1c1400587c780a615bc29247bf8e0a1eee00580530f5315cc292439993de27cc1cc89ea8f1f002c382871980a61492382c73b00160c0c3828a4f0f1e1c623aec18725791c6600583030e0a293c3ae87430b8a000420b84190e7606147d08f990e3227645c18ab10df62acc31c89f708de0854794470580160c0c39d87430b8a000420b8419211a1ea43dd820f0c72296c38286f914ae2e0c4e387bf1f1a07dc7db47bf8c164fb23ddc7a90e8642342e280010832002c181818513d2415c10a846f1ead1ea63a1908d0b8a000420b84190e76002c0c2875d0e161c0c1778f990e321ea431c846f1e5208544fe8b83137d1ea60058ac11706278a38cc00b03ee1c623c7c2ef21191d5e00580530ae2149a3a1c73b00160c0c29487430eae3ed23a1c00b0e851e2e005830314ae29cc1d884668f0f292454a86fb15251d0e29487428ec7014c2df83ab075a13cc5c3475d80161fbc7fb47578c8e42323aac50d1f691d0e39d800b06063ecc84582ef0b12293a39dc00b21d11c8e21581fb0c0a06243ef93170f3a46149df47198e321c8ca4a8fa88e470bac1748fe48e33424487782ef1f6d1b4e0fa88fe8d231b1ca2586ce8bd311f48cd93328bcf392473f81af1c69178e26b80e28b83127c1bc44118c22104422f859c8b2f170431f45959c2a391c10a8e588aa3127491544d19efa1cac7bc446788ce4224a278fa488cf134423382ef21ad13467d882eb1f9911a624c83f488cf0bb417490a488c7118c2ca8f1088c7) (ReplayFast.packedGroup 6 0xdc2e486d10d8e1d9452684e100ca1a9c007806100a6000414f821b148605e40b680dd1f5614041bc4179845a06142e289e90c7e08c44cf85f303ad05b6007800b060618d403c8a53048223ea032c0370d4e002c181800102da296c64186c1149a29540df80d30fda0a7c03286390c6a292452984810b5617542ec8751133d019615e81790ee2138401b87670eca1a9c007800b0606014c4f4875906f2019452487b50ac60c1418385250e6e293c3738705098e084c3fa88648437158c1d8812510c61322032c1790ee200dc353800f00160c0c237863300f61d5c52988fb149e123c03284dd148613e452541bf80160c0c01b816d14b61b0452a8c83149a1384007876500a606fc06e821b0eb2359a10dc0370d4e003c0058303000218e431a8a49010e294c1f48481133e34fc2ec8386837f0004005830306d600dc0b68a5b0d8229546418a4d0d4e003c03082a905860b043f6899f037e0d0c4f486390c6a292452984810e7906fe2b3815f11421f3a0b6c0370d4e003c030800b06061724000874f01da1b1c06c836b0ada06fa076c00f00160c0c01b86a700c200043618a4d0aca03b40b6836b037f0d1ca4440ed801e4be40058303149a1d3c02980010b8a1494527872f06da03b41bc8465056a0ef4524849f0762290a076c05501da00da04dc74f006e1a9c007800b0606014c2e2820f068a1d64321846f08ee1d5c1bc8a4f0abe476446f88bb01360154076c5031135026e0058303001e11bc3ab8a4f00a611dc1bc8475006e1a9c2e485bf0002295436385b309ee2c8c52187ed2a1a0db41e58b38806f003c02f800b0606014c2e2809b1722296c01b89e919be1d64321834506f211bc03d84db0eae23ec527817b046603b451480d908e629341548055057e542c52a84af02e6280a076c00b0606026c5c88a5b0b8a00dc321800f08de1d5c527855f13d201ec47d823302f6014c66f875906f2136c1a2863d0eda017c0c280ed05260a2c0c991d9133e237c47285f104a622ec3fa8a550dae1b542ea827303ae0b1c50140ed8016026c5c885c5006e190c007846f0dcd00de00583030136003c0418a4900f223ec2418061000200dc1f684730f1a1fb402a899f14aa08f4342403780160c0c04d800f010629245c88a5b00c2014c51480ed037e0de46368a43006e293414b93e9024900de005830301362e4452d83410002035401b87ec837f002c181809b1722296c1a0800f0106292403c88fb090605ec2b485c50c761db40308001093e126c5218415148e1fbc52785310f7a19e42768a4d01aa24aa076c09b02da003a04dc00b0606026c52d80ed1df215e45d040ed80160c0c04d8a5b00020dac007805313d2023404286b108de11dc319857d0eae34dc3b48a5309b6293c1b98375046a15840058303145227a41a1800f00c2017c000815f0f9e1f443db87fd04360a2c0c9899f07d2485c83387ec81370004005830306d6003c03080530b8a1d3c2b68347037e026c1b787cf0fa21f4c3db87fd11c61d6c13289e9011a1ac431e846f08ee1d5c1bc8a4f0df2295c17089c7045e086c0768a4d01ba140c25740ed80a6003c23b837909b6002c181846f0eae293c23a8a290b7e000426080d70b6613d43f68b2314aa542c1b682bd01da32cca8642658002002c181836b001e01840c281bf013628a41b787cf0f6e1f4c1a3876d02ea0d445d08221054e3adc06b837b00aa0afc4cf87ed14aa280c27780a709964ab400489c712b623ec027820281370004005830306d60d1c2b6874f001e018402985c50d6a1ab41b78a4d14aa1f4c27a88e3013614b415a807d06f215bc6f68804837f0004005830306d60d1c2b6800f00c252220b9c77104ea09c491e411d830a4d6204dc05300020234358857706f100de02f800b0606061426d84cd099e13c427a84f30ec6295452186ad0136446c88282af079a0f2c01b409b853641a41e6906e80d3199437540658916175c2d5400f80d201940df809b02e60c54032857700d2099406d817106ea0dcc02985b3001e1f1c2e2837910f613d408e863c862b01942bb806904ca036c0b8837506e6014c2d9800f242e1e8c0104265813605cc032857700a6003c03487c70b8a0de426784f10c7a1c4404d85c5000201942bb80530016149420b837909ea16cc0c282a706e20dd408e95030245068e8d78198823b01a42df8185004207542fe9222801f026c034806500a606148aa845f001e11b40b8837901ba036c055c4cf054d026e03480650156026c2cd93d701ba45540c2800f01b62d4415386c30871026e03280530346019403486b900ca02ac31c8069023a026c5d040ab80d2019402980ab034606fe29f80dc834715dc0d18478823b014c2e4847907c21b1c0d883c0815701a43e38065092a171431e406980ca1714034857f1aae4f5c05585c1092a18f2055c0691aae1724032857f01aa034c367878700a6117c1bc83611fbd01a63c3806501560474034845f08a2014c32b859d0b8a000420b841b0b7e13dc27e850107820eac7d28fa301f2499c710411d8156019402985c90c72117c236837909ee140c18a40698f0e0474034800b060606144f482151f3504763c38f2c8157019400583030eae045c527950f023a02ac0058303022e27a410a86e6823b002c18180650eae045c3828a4e822f1e1c03440ab8f0e))) (q (ReplayFast.packedGroup 6 0x95404a85a90216052c012815703a6488a0abc0950296042c012805101460954007815702c6058431983052866050c0ad812301c105760ee816d1421056e2e480d90d8e1e320abc18500a2028c12a810b029600940eb85d5012a001c26d800f0016000406e80db09e2133c6418eb702760ccc0988363019e003c0808185107a19bc0f880e9114e1ecc55f89910f9615b40ad414b8146014404a800f07f62e2467484f12681029e16088be814702540858185029613dc27880210146076445f94db019d028e04a814b00a218cc08584f70042133427885bf180e136c0c285fd038a18dc06792db0bce07142df85fd004226844db891d11e226644dd8bdb1c62029c2468233068a1ee45928789014600d40ff8ddb132d052e02880950b52042c2e485bf00f6037407086330d8e1e3423985fd17a504362df85fd1cfe06142c28209021a382471482151c5504362df85fd0782002c0c2810d15a606bc7f38a42821b26bc4db891d133626ec13a86ab02f901ee07a809480a3025407a807b00a2042c228800f19d203740a8814a80f7042c0868051004605242df85f7012a13dc0ab4051812a002c0ae805109ee133c1cb405182ba02542cc800b00a234dc5c880e280a3042c1e0800b021a02542d4800f0b92000436582a300f6375407a8025096e037405b837d049a0bf40e0921f00a204ba0e0c00f0002171420b811b00b901ee2cc800f0016014c000807b08de1484667813082bb171464f80950b8a070407c815c8383042c04a810d01f616fc2fb85c5085a0576454863c81f716a41c180fb096d04362df810b0bee025400581850b8a076407c8021085a3bfc16080db01c2133c5c8863c812b042c228800f0016014c2e485bf012a05440b1816102ca0de424a8491092e0ea40a580d501a60f0422d86cb06ba057416685bf0216014c007809502ca0de424a85f708a205440b08497029612441d480d50782172406986cb02c6002c22d835d021a05762df85f7030a052401190412106442c8908e8d035a161a0a5c5bf0bee002c0c2802102ee113c0a481c51c963a3c72e8e190432182c1758880812b042c029809500be04941bc8495092e057407981c0812b042c00780530b7e000404a812502520de424a84970bee04340e0813f0295070601181490b7e17dc0abc1c51cfd052e0858053012a04941bc8001001e04a42df84950bee04340a48131127a002c2e480c10c62030c3508749040e026c8a48f19207a052c85b410d8216055c45f40958216002c02985bf030a02542bb8379092a124424b85f7021a075c090c37506fa0bf2086c5bf0bee003c00585c50292008c086832102420bf46e6834f0c790436005800100b2043418f873f06ea0bf2086c00100b2061401e8e031da23afc78c81ad10e10256085800b00a617242df81850002038c1a4813b05fa06fc363837d06420c7c191857d0c661a74248849705e6016401e81d70136131404a899a8217003c02985c90b66124c085857d06f21b1c0b2810d0249042e2808c6d09f2002c2e485bf02160afc96d828701962e0494441bf801605e618e82fc82171404085416d83ba192433b8a9c82bf09bca78415d80aa16fc24a849706ed01a61758068824b003c00085710afe04c208bc4231d1103b65168a0922be2a0c48082ab0622290204dc3d529e501f622e852080f3115c46280658676277a02fc00b1f95003e08b800e806f038436e8472801f003c00580530b9200dc032807d0eca1d9c02f875906f2133c44e845a80bf00dc03e87670eca002c18180651452003c030805f00a6172400085c50c7218d41108a530ee6026c22d8055060a0c1c076889d02da01e41bc88fb02f604940ae899f055a207c147815f0bb6290c24c84150dcd057e02f800b06060194514800f044200dc03e87670eca172404d845b00aa0c1418381250c6a294c3b980ed02da01e447d817b00c205744cf82ad103e0a3ca788d99114622943d781c1178a00d40fa873a82bb06140eb92150baa1d82092c00b0606003c076807911f6014c01b807d0eca172403287670136116c44e837902da18e45248a4d0ac618d4529848100c2215443081250f9903b6005830300fa18e4524809b149a158c01b87650b9201943b3845b1452003c030805300020dac19f815f0fa221540928a4309fe3eac1bc409b80160c0c03e8639149218d452984810ee600dc3b2806514521a9c007806100a6000435f8a550562026c1b5808702ea15ac19f811f14862d8c27588b7118221443e5887908b2057420085070a4e293a04dc00b06060194514803700fa1afc52a82b10c72292431a8a530902083c3b286a7001e018402f8053000217140b6807901aa149498a88fb112e1fb43d58a4f0dce13bca85828f02e6470203ec00b0606019451480370d4e003c2e480010b8a296c36786c90eda026c1a0805513d208841148305060e01f403c80d5010623ec3f68a490c76476c2f8899f112e0abc472823d0fe901f6005830314b6026c4f480650b9200dc36486cf09ea28a41a086a7001e0184029800106d614b42b6807d23b2292447187d31f21019601b86a7001e01840058303000201941af80ed14aa05e464180d914b60dac2b6948881db00dc00583030d8203b452d417980ca00dc00583030b921b4436381790c7218cc4f4823514a505e600583031492) (q (ReplayFast.packedGroup 6 0x17142f783ef01b205a433a8de11b990366032805309fe0de40858037001603640be82fc81b3014c000837d06420c7c94991a2806f003c00080d90262014c13e80d900ca13d427d800f000204c402a803681b30194007805301b2046c2ba80ec81b3014c03280bd81ba011e2b78046814f0594007407d869e190a027c32b009e201a032c07b001e17242df807d00ca046c053869b019e30b42f040b78ade3b6a053c00f00fa019408d8b1701b9025e00581851c1a37c47078e091c3e382c70c81f5035e182c175931680f3014400780b7279619d2032c097001e01f409f807b0016014c2e485bf000204c406c8b910b020d6c1bc84cf2512038409c83050bc213e40328717014d0196028800f012e0004098800b01b22e441ad8581017a50140298379099e172403d807d0b7e4a2409c85e109f204f409f85c5083224dc223820705e20a54a4c84a7060a04cc26d86a7030a14f401280b7056e071409380e90f72227c07d8d2b082601e40328209228a04343958e1f042a3942086ce731a4639e207dc051061e05243e4809b15a2193a05ec00b01b2003c04b8001026216041ad805306f22e442e28051083201f409e813f00f617242df87b5060a080c07d86cb182613cc067843529b60b1c58680bd038a488c0a4809b1d1103ee007807d027a04fc028800b01b2025c00081310b020d6c3da8203060a018402983790b7e320c16082bf0786033c49b84f9004a17f405e81c524460adc0a48bd90f910366007809725ba01442e287fa812f003c03e813f0016046417e834901b501f6007800b00a6032404b8379015606fc221816b00f902ae007800129ad025e06580c9030a048c25a84b3012e20f42a740978e6613e42cc84a704da0144007800b00a617242df8185000217143538c13162a0afc094812f050e47b429081611716105431f841b244617542fe81a700ca3ffc93c909a80cb115c3bb806480f7003c0058053000201ec0b68097015603641bc876901f604a408680c91a8a032a086c5c909ee034c36540fb80162e0206cc5810ae606c2055c051001e014c2e280ab01b215ec1bc84f702c21fea06cc0d90156003c02981650a9e0de206cc0ab02da025c03d8051001e002c02980d906f60b0416182bf03821d240ee816502c21f941bc84b109b613e401280fb038a04320eec57b0f6103662e48185054e036436341c18016014c2e485bf06f60afc3508748815705b404b807b001e002c02985c90b7e06140008129065e1d240ee837903821ec435081f1057e02aa0f8c089038317240e041dd82da06c403d85c90ade0706363811d01c5025e00580968363003c0058001025604c419782fc82fb0d24779416d80a6002c1b8874a82b7003c00080c1025204ac58a89ec80f7002c029807b0e95052e00781650016061400082fd054e27b4098412580a21bfa085c051001e00042e294c6818f01440078001014705a4043407d8ade037203dc07b001e014c0c28001065e0c8c094812f0aea233a03dc7c3001e002c02980010e920cbc1918129025e15d4499837880a301f403d80a300a2205c06380a3029601f403d805100aa003c02981850b8a081c295810b06f213d467480dd01c22d4423986c10dc250bc31e410b814600042488856818f031c051814b00fa01ec028805301db1ce41bc40c7814601f403d805100aa1144007800b030a12542488497246a008401e809b098a3c8c8e78ee31da6139c30580ed242a037406d83750d863ada051c05100a6028c2bb84f506f2118402980a30aee014427a8379092212542df807d180e003c005813d024a031c5c082070136042c25f8dcb09b10496007813d00fa01ec02980a30aee014427a83790922125402a85e1019e1f0c103809b02160e2426c410b80fa01ec24b8021030a113c0e284e701af393471c81af1d11028e03e807b00a2015400780530002171406e80e102ca046c23980a3230e226c1bc40a380a2015403e807b001e037407084730d82059467483c108f212541de407d80a2014c2d980a3036101ee000807b01aa003c092812b0252014c02885030aee0de4248849700b2125406b80550016345417a803d01361314078815b00fa042a0adc00f0202000406882c9037e19bc1ba8511242e34ea092c00b1702014402a80c100f6014c281857706f212542df85c90b8a03c406186a3171e0c5c57685fb048a18f2051c12501460c840a5407b81e201ea0abc9c5138e273412c8ce0807723dc4e0803b141101ee1e080510a06014c085807b0f8603040a58379092a124424b8dd3040e00f404d8f108297003c000814a82170144281800f00a60004061810b06f2052e0b285710255042e253805108a2002c02985bf0002166c24a8491092e130c02c8207007a042c04d868b0e89042e7028efd269e3c12076c15102c2246c74e407b801e002c02985c90b7e034409f8d4d00f5028e007800b02ca0494071834905f902564d889ab11e226d44d7817b0b1d01ee028800f01a204fc281800b00a6000458c807b01c60a8c17e812502620de422f852080f701445c785d500a6003c068813f00161d2458c8b330b9216fc1d58503000217140b0816501a6046408d83790d9e2c7424a8491092e18e42fd80cd013602540fe807b215d02562df83ab001627a41cc910e80f7084c10a859301d9014603d80510146) (ReplayFast.packedGroup 6 0x3a2478c907f207a02440d691ac806f014400580190b36171431d863f001a003c2df81850932127467c8021111e17ec0e2803d01c20a244bd814902ee00dc7258e8f1cba182c36f403d80321274006849900a2003c67c85c50c7e0614010888f038a16fc2fd863b0016166c77c86bf029239fa01dc00d00161efa006c0f1001a00642cd8051001e002c02980010b8a00ec251849b010e1054290813102560834190807d05f900ee01d800d0032166c028800f0016014c00085c50c7e00f467c849d082a1484023403d80a2171431d800b0c7e0d6400c859b0ed21afc00780530b9216fc0c2800103864554115888f16a20bcc06c88ef026204a429080c1018610543508499170205240ae8f1b1f0240fc85c81f505c500ee00680190b360144007800b00a6061400085c501c600ec7d58499093e105431f945101b21484098403b801a038c01d82c300a20f0c00c8185000219542518fbd010e5144165818528a216fc00c849b0752128c02880010b8a16c43218355060a494c10381e3013900ee00680e305860a2400c80510786166c007800b00a617242df81850002171402a863b0c7e0a8c4bd853705e6052401d945117162d440e1803701b223bc17181290182030c35083ab0e921f24178815d0c42452201dc0510b8a18fc1078019001e061400080af19f20c1424e80a9027e04a4095922905ea0b5404d903d1d123c6485b837f20fd00de0a4805107860f3c80b8f6a801b0064007816101a6058c06a80f1006e0df406c865500aa0064028800f0016014c2e481850b8a1a9c36583010c7e083c4478b5111de003424c874b013600ec7c481e30cce271a01dc5c50002014420a800f11de0f0c005803b025e00f42828f091e0a473c7718455237100ee2e285bf0002014420a800f11de0f0c00c847b0182030c08d83ad012a0b7401d8157030e2a346cf82912059003600788ef00a20f0c00c847b0b7e17ec5c7866f03b6013c06080c302361f2404a877300be05ec00689d913a6258c4eb405f82be003c08088fd11f623e447b900705d609fa006c15f00a20f0c2e485bf030a17140bd805f001a1ffc0fa868880bf006423d8a6714d61374531404f80a216fc2fd83c3001e04040058053030a1d2c18482b705e20c6c3b788bd0a8216bc09b815f23aa0c640fb86210ffe29b201bc0f100a203541e1800f02c6034c0b0801908f604042e48185000217147de822b006e1b2c09c8305060218fc2d88307027e127c24d8b8f03b61054929866f050a081c15b80d1061200f4062823301de04d417887c523aa1dbc45e85410f120c6415d809e806f003c0b0805e803301440278019001e014c00085c500ca00dc1bc80a701c604c42b987a8806f03d401b4065806e014c6b380d900f2013c0328139006e029c071815b0702034203cc04f00a2006401b800f00a6061400085c509fa0de406180a7015604ac07180d90ae651443214065806e014c032837506fa0e0c0a58d6680cb013c00c80510b8a017c5d080e30c860d5408e405f80a2003c00581850b8a05940b1859080ab014400585c50c7e18ec5c88ba0809f00dc028800f0016014c00085c509ee0de42bd856f0af204c46e68642803300dc028800f0016014c000801909ee0de42bd856f0cea011e6e68130803300dc028800f00a600041e180470a020de40b480c70cea006412384890e122e8409c80df02b618c409e80d1063e489c02e4047806e01ec028800f00a6000402f804700aa140c1bc8559015605a406381310cea0fa42b98ba100a2003c33a804f00c2172435386cf01be0c1c19380b90ede03a40768065130629d452186fb09c5011e02f803700a2003c02985c90002011c36586c705864b740b092b919f215cc09480df06f2050c07c8078808f01440078001017a011c0b3808c808f02f41a88046817b00dc02382c308e6047202fc05f00a200dc007800b00a617240b092b91742373436385731acd017e06c805f00c200dc03d8051001e040400580530a060de42ac810b02d217c433a834b0c6a24a417e8307063e011c09d86a701721dbc07480ed00ca28144c18a75134202f44e440ed80a2003c0808a95130e28344d480bd13a103a6007810113162aac50a89d7135e02f60ba8159068e0acc11b9370817301445498a731552019626f821a808f1c240074037801e014c0328037017a17c4023810b06f213d4674404780ca015401b80d9001e014c00080b909ea011c1bc857b02560e0477940b9817a01940c28055006e03640eb85f5017200dc1a680dc817300dc06c818500ca015405e81d5004202e400582fd037e319206cc00b024102f601b806500a602f41bc84f509f603740078119019502f601b806500aa03b401b806500a2003c0058053014e036433a80bd1b99036605380d9004a00dc0288125041a0fec0e282cb1c2d0366032805100a613fc1bc80d901d217bc37f80fa82170144007800b000217140b480870cea37342b98c9e81f7014c03284ff06f200dc02a80ed82763bca074c05309fe0de402a80510de2162c1fe40d980a6019427f8379006e015403d8051003e036437886f30b16282c074817d001617242df800105fa06fc1be8321063e1a8c8d183a100b903a6032805309fe0de406c80a7006e0144007800b0b8a19d42898dcc81b3014c03284ff06f200dc028800f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x8a013c027278d00de0fb8036843739fc70081df1cb5009e013939d043202fc77781032119086605f8e66804f0f649ce821504321e7405f90e31dde03c4303843326560a741f1808f004d08663fb821508fa02fc8714211842a11f2106c1af0413181c1f14203887a1d4c45c85cf0b4a0ea20ffc0bf21c23bbc7ab81df211907f68598e5b0cc602520f8c0bf21a1077e0fa8aca8387070c79641dd84c2099c82c41c98c1a16dc41d92e510ee464c3c881bb07a24ccc00993e7076a4d0a0e2c42b2411070e0a58eaa8383198c149864c837f0cfc3ea41b388aa029a061c58d03bd029e2e884bd03b60eb41e28cb080fb029c061807d1f9e48bc5b281a7041e3e9c0b58f8f036618347f0941f0fe2464c03f8fd90172206c7ee41b39f1e0a940f08fb682d70e44077816a83632d9415294050bc615fc9ee40a7814e3f7a063c5d103b612f40b68005075a12641fe85a101ea1c3c4a340a79f1e029c7d38fcf018e51dc59591631fb645948db417d843a07220abc1cf19d6486c1f2820b0b9a18dc2fd40d985f633fc1ff932080a70f9402940c381b23f0403e8f8f01863f3c0d88fe10c1205d40ab817d1f9106c67e786f51f4e3f6c6908d1d024e018c7ee417da5ca16dc8c9922f034e073c0c58e2504da0f34a8b4173808a04ca0abc5ff1fb501f603e8f9a82370e442e881568233456441a875f0c1e06640cb8289041e2e74a1c8642822706bc1e88515002a0e9c2f284ef046a05ca03ec07d018504363c194288173043425e81131ab652a203ec0b900fa3f3c08c8f8f1fc205d43048fdb25ca22248c987831f4e07dc0769373083632fc71241198b9e0e4435440b99f82046c7e780c701723f647ed81750b6e3064a348fc881733f3c08d80c700fa3e3c7ed842302323f247da81750b6e4b944179193112233c41cd85571c4a0f147ee8275017104667ed80c71f6a05d408c817d1fb904668b181190b6d061610092b3031105f613a92e52326167c1fb8e2482ef01fc7ec41759fc219947da400180024bba05ac001016905b600092fc82d700042f54167800236420b1c0010805057e000929882bb00041b3415b800253120acc00123dd055e0008ad8829f00049ae414b800245c20a4c00125fd050e0009242827700048f5413980022ea209ac001244904ce00085ca824f07dc08e411b8236030a092c3cb255e4b7c4148451110e4e8c5d1411b80fa3f3c08d8fc11f1e3f740928fc91fba3f6c2118fb50cbe09d430d8735094e38948c885050ff2160c56441259f9e3f6c7da865f19f5018e2118063105e46148b7839b183e482425484ab08fe15749d2411b80fa3f3c7e08f8f02363e9a08ec4230c0a0c2c25386ed24b61ca41368dca8237025c7e48fdb084618142e686db0cd607dc18584a70ebe2e5c8b786c9098220a4144805e8233222c417855680fb3e6c03e8fde822f1e4c6e4410d897a48da085c3c503b503ee1ef80668103106c65f407d81b2029c7c7807d1f9e51dc7f08fd91f6a18240d7808080fb3f3ca3b8fe11f6a1824149807d257a38940d383ef26b503b630485b7230a03b490440ef80024e2a06cc0d91f8103b60fb881d0fad03a61e5840481bf09b4a8b40d9814e3f3c7c780c728f23f847d38fdb01af108c0fb92cd0fae1c0c92e40c78c1218347d640c58eba09aa061cfd900fe3ed205ec18928d21f7a053cfdf1f9e3ed433180a68173062c057c1a726b502ae14986632579029e7d3828d1fb502760008c9280c71814031409b841e401204bc0010726324a04ac1ad01030a4c95e407d835a4af203dc1ad1b4501e606d8d2501c101ce07081a71b910036096872b08364da43414005800217441c880f1000a12f41d687f9019e0c9c0064017a49e005a027c001009e4842033d39726b6019c12882c103ad019e0009211250a1a54269807280cb09b463240518002014202fc83522b20edc6f1819880ab4ba42cf4053804a2c642fe40518b9a30c2027c4d7280a15340408cae809700049084047854a52ca01ec3cb182d00ee00088c8806f181c9aa401989fa13e4010400f8ab633ca006c5530096053a004c00500030064028800f0b7e06140068009093e128c24d83bf0752008467c865103b2071401d8037007a00044d088f11352019c70983cb1c21000601e80190012128c006849f004201440078cf90002171424d8415030a19440ec81c5007600dc2ca85bf07520efc0168ad314c223f452e8067267500f601d803700320024251800d093e0614010865103b20714028800f19f20864725403b80a2003c00c8009094633e400686350fc900de00c80090946003424f8185004219440ec81c5000201442e2849b082a16fc1d483bf124626644f789eb13aa1dac569811680170bac92e4009801a00642cd8051001e002c02981850002171431d863f041e3be41ac86a7280a00ec01b8161060210548aa8b8b04562d4425282fd048a48d41e2827b0e96026c01e80e10d7e084429083f9025e1d8c09984bd0d5e196c023800901ae0c3a004c18500122a3422a907321ba40b465688aa8013247c4798009132d011e04b81e30cce06cc5d5403d8032166c005828912f6084401e809703c606cc4cb403d830a00f488f902920da2a34642403d801652640c2803d008e53c482d86272109011e0cd91690fc611548c9902d1e1250d4854403d830a) (q (ReplayFast.packedGroup 6 0x42bc389810a817b009c05e90f882a700bc28e8169025502f60f8805300c600bc01380bd02a606fc78341539b7236f40a941bf827a02944778059035707ac20d80f1037d054e08081f502c203c4657869509820a249ff81a7035606a49ad801f078a023c1db83851066084c3cc9193008200fc0c684310626054a10cc4a71a1507c60298063005e012c013911281cf056c77740ad88a23a8a031c063004e01f402980bf21b2423430680011dde02b473381ad0c1e053c32c93e6815b32fc9c080ad0a96112a056c0ad07e24e5a031c063004e01f407393c707b209ac05f8e6700f70f3403d90e283c74c740eec83b26fd039e013807d278e009c03e805304d6001c2ea8061017e42346be8d790c1a03c4871842303ee06fc7778449040e1c8c29c8b2f035606a442e81e701ce084c16c8dbe837f02947b286ba8217112410389ce81031854a3940638216020403180530726009c03e809d043206b405f908d0c1a056ca3881119dde51cc9f3410b804e07c403e4081804e01f405f90d11f3e014a031c02700fa02fc14a405589820f141504053837e009c02a80531e9e3dc43068f7503ba1022029c05500a6018c2e783910d523dea031c055037e3d3c331802705623dc202ac1bf004e044437a805500c6098c10d406380aa014c1c881bf00c60114040829303c5020601390a7215a4bcc82c87e904ea20ec1da810b2161018e02a8053072206fc01385cf03c6429c22a86630d4e42bc3028cd5010207f202ac053037e009c088807d00aa018c0138045046e0e44354913903be052478a4237842a198ca5787e722ca08dc30688470e3e0a447874237851e08da031c3dd0479015602981bf00aa018c1c8804503c71aa48594063852642b482c827501de42c202ac05307ba4282029c0531ec2078c02a8027037e014c7b880630cc60acc3068f751ef606bc08c879a8567197c3318f7b1ef2049c7bb40638c1a10247ba81110dea341468182b11ef63ddc0fb8063023a3de2158c28d1eed0a6e0fa827184d2098444141e380a63d84013811100fa014c0f1813b1ed1078e02a8027037e014c7b8860d1ed209c40f18e99084a0984a3142719d3218340fa842528c6097c92e42118c1a22242db879f0fc220bc8c2827080ab3d3c029c1bf004e044437a80550436098c0298055004e044403e81bf0436084409d90f2842306fc08886f504c60842148c13b22290846013811100fa0854148821105361fdc136882f25d62cca148c13b222d0a3e09d911280ab426c0298027022201f405e828f08aa01541368b33094e49a41e6809680ab015404bc0971cb5015602a937e812f04f43fc84a7012e108c857428f8276428205ec027214d014e0df80270222014c05e8237051e183410a8f0f035e16ea147c21503be211c3fb87f10f3a20bc8c2919304e243fa11bcf0703be449205ec053037e009c08886f5046e3c1c05e826388aa0604306821504ce098c8b340bd804e014c11b8f071df63c0c1008e01035a118c05e8f10846f014c10a81bf02221bd40fa82370c1a07943f987f70fe21e848ac879d105e46148c994af04e20a4422a939b033637a40388429051e1f52148d10521e650142288ae7220108de0df8027043708dc893420184160f949cb943326b5014e76f81bf004e011402990a682b3012c88a4067872605646d6910480a7014c84d8067052242b2033c425032242b4850822d0726086c03386a9078a4dac1324053a13606fc0298455084a499c0df8e5b01e2025c25380cf0402178439981d328610806857820118e20474157c6632165025e1cf921324d220a48d883c5106a361c1504053a1420e4c04b90b104ea1aa485982931b42107c0298e5a85434d6c150928484e307d42128687031a010c1cf839b0a5e09d4138813709ca519425641bf837e3d5a155c60f0ebe329c40941bf837e423410690e2837f438414a811105563d5c37a845521c6423410a81be85573d5c14a8027022201f486890e3211a08440fb82ab0fe2464c9b98e66837f08440fb8ea50fe60b1429984270f4206fc03842ab969e08443fb8393041604d4228946915ce3ba2154c45503010a6e8cf885c852f124423c4295804e43620f4c60d03d10a460d784550796202440883b484f7075ca18427386fa1ccca894111a73a02fc13d802704d61154846810f842a09cc3d08071021e04448dc42738c1a1fcc422827323850996856908d04ca42ca13fc60f029d09ee9ce802704f6040413f80bf21c60834870427fa11a01fc856427b83e209ac1ec8215017e438c10881f70fe2464c0c49373034e399c306820b17361144047806f0f421fcc42281e904e704546f4426f832206b42f3426b817e4362132c1af2775014e0d38052845b52ec3cb8d08804f009c116825382ba3e3a120c01b2049009e0af803b004d08f688b823783ee08da118c3950269009e0ae802704623ed430983951d563cb40fa804502b23f7c1498c8f15c108de3038ae104ce4d52118c0271f4d08be3038888834703d467480db09820a240d140b587de03c465f8437016908b605f80272019024e0498e6f09660faa00cc0a5003108a632f8f78804f00ec013421d835a0f34390819683ff069c56e402782be009a081c3650fbd009e0ff939d07b2009c9cf8103017e399c10a8101197e0fbc20d83a30c0e30d4369808f034e) (ReplayFast.packedGroup 6 0x426c106c88927ce1e0c349401d905a48bc152801d089906c680e90391d7a198c0d541a587261aa2027c26b009e02fc87183df201a0bec7ab8b4f21c242340d2820d20ad069602780bf0116438c84681010ba22d3c87081b10c0a43948738081034a0a34594427ba30a169a00cc019000e40ca027c04f05f60f147cf93f9017e4314870908d20ae1834073918900321622139c1170d6e069c3fb868d0341099601485450a925152131c60d19b908f632f914520f2001c81b4233842a0e32027c233017e162411e900d20ae3d5c1318101009d098e874860925da4634228820b21c21c7c846423d846602fc9e381010362162497692cd21c508ce11983f70466040411e9033003206c47f7423d8466001c11e80bf20ad08f608081b0846708cc10e825b000e08f411b9467055e423212dd0390cc6403211ed07b20ad08de8718663227d0566139827b02b250c2119d3c7017e33ec871421da20a198c862421b800e407210cc2ef0ef906962e981a48427182c0da40d78c16035a0fec075034107c6302860d2139076622883c50155071e182821f038d06d6175843e835710941eb41a5834a068414481a7061906663068609212d06560fb87df0fee0624980885c830300ac987415b86e614420acc2cd16fd049618d874c8217125c1a940eb8c12216a074c11722c21a4a06bc4e9111102b630680d6815745f45ca409f8c0a40d200cc0071ffe001c0558f3b201a006405f80ad013e40e2056c6f509ae50145ce845105120602055c0070032027c054d4712071027e003900d00ff198c029c28d2069006600380191ffd012e01e90348033001c8069025003240741e5860d00963cec22a82152832099c8b4404b8032001c806860d00a64074812802700fe40e433180bf284e01f404f804a80ff0064003900d0c1a014c812901d0796175403f81610d2a32bc14484c1099e374462c4053800e409480e83cb0baa06440ec8e3507f206d44d181ab015640e2025c0070032407481285d51d7a1094a1392af0d1e20a435991590152066200cc007201a40940038fff0722001c01386f5008a1aa481c8293017e01f404982a91e75001e00c8007009642b200cc0070096009c892802701d603a405f807d00a600bc1d78007009605b487f81f11e1e02b409e81a704de1fe400c8dc281d3014c074802f000e012c0ac40e981d6026e0138118800f009c074809b222606bc0758053000e39ec078810b21f20f2c092816119d2346c34a412580fe03aa085c391028601fa003c02701d2026c8898053035e012c0c8800707a20764135807d005e05b41fc89a30285026e029802701d203ac0ad8f07214e06bca1a87d922b222bc085860f08ea0a4c331809b0329046605f807c81d3014c0d780eb0096009c0d181fd017e01f4017816d2136046485982650526198c3f480e9257904661e581af023204943ec8829084a062c1ce82191dbd07f60d190a103fa056c14994b70e2642ba0bbc0bf02ed07f685094712165068e0d781978c1a014208ec1f505d24c5a085d12b023251c488940a9834e02a2075c0eb0096014c846810b1dde009c86c90e1035e423400090c50796368c871410b804e436402590e1035e014ca1a81f50fb252dc64288350512083c711807d0e46438a07ec42321c503ae14a804b00a6438486881af28e20bec87383c5211a183444290e501de438c6d190c4815303c46e1935b0b4213cc27c8ce90b71027e20d8168812700bc0b6407b835e4f9a031c1d301f9012e0298063005e05b40254067835a014628484068097014c0318027012601ec05481ad009643e484d860d00a243cc0568efb03ea4f9c13393fe80a3056c77d81f50c1e0114033404b835a018c080805300c2009c02580510c1a047408583cd03e21e6c41a879322b24dfc9988015002606640cb845301d608cc93f809e823b18340d6805302b6045c6c493bb28e23c5208bc60d0cf9042e0d6805300c6042c78181610c620b543989116821718340d683311ab21df410787df05aa097c8c28da1034501460d6802f00a242841e6811d1dbe042c20d8735073609b44148117202504761e681ad084a1cd41cd825b27f901460ad80512162197c05eccfb215d014633480510c0242bc0fe87130239012e0d6802f214e012c8898213017a3c1a109c1f51bae06fe2199126815339bc01781011cf6396c0f88e01027a054c0b0863102560b5428285170c4a02a41bc812301ea33a20d5c0450d5101ee03d90c4815b18340b08631015a0b54107916d032d01ee0498053004e06ac733908d00f643620d5ce67035a4364846860d21a2056c33e8eee83470aac88d410b835a04f4686805903d6023c2ef9372817b087410780ad827a054c01781612572021409584510152145c0d18378812f130414487088127014c0318007012e02b477d813d012602940858168815b014c031802f012e02f484d8009004e00d40fa80ad2201042e01781610ff2152c29640ad8856042a04bc0bd00a6018c01780090202009c04b80ad03e206ac23181bf1e2107c614d8210837f108c08540ad812e02f40298063015a3bbc0d5c0a502d206ac47740ad80a6018c01780ad001105a6017813d28a902b6013803503ea10940854097817a014c031802f0012012c00390a102d23b7c05280ad012d05a60318053005e00240138035084a))) (q (ReplayFast.packedGroup 6 0x4fe08e813f08c602fc15c807c827f4c840d3811d0c1e4c5c16a82e900fa00bc0b0813f02510b1602994b12642069c89586630d7a449a029d4b1235240ac08e90392902014a049c09302310af627484250b590aee6668cd110410a06307866b0ebe053c6514251983e46140fc413fa642089c0178161010a0944a05813f0c620c1414081cf04490ad6182870105690ae6113940b2a32344a15bc14b1ddd0ad609f812e852306340fa8f0f0a2a3802081c103264d05ce3348172821b07dc086822e8433423400990a682fb44b400990e8823b0adc0be94b100fa0a442948303023a052c15a82b90575047699081a7023a0f6410c939e823b42d478b811d21d10aee84690a705da143452842b985de294405f8588856f05f4a58887f00f90ad605f90e885670bbc98b4291a9625262139d11d225a3a1c1e683da841b08348064223a11a3bbc0fa826b26321c6c44441d9836a3c0a0bec0d902fa0acc0ec417d8502089c139940b02fa05841488223262618c41828363063e3432159c161054a1a520ecc02f00120e540b081d88503089c0b08280855f03442a18eb8839716346d781cb004a49ec27c88b4855315c42444281805e19d404282810341076614881d9195d0a860d386bc8523058401792dd02560c8493882fc851f029400f4273a642089c017938504a24d1a138c83104d73bbc274908c84cf4514874865d21c908ee87090c521c650ac777421da1c2509c862421182620e04095420d802640aa07dc82f1159030e1e680fa80f30a945b2922f1242030c03c41e981f2133c67441d98ade14842d084d8837b00cca684073854a01cc91741b1893a08ec67c40c78286031a0d5c0bf01d23e3a0d1c6652075065e38a872b0c51055e0198008806300c400440fb981616da074c03302d902f641684d7054a1862035c15100d502a6228808f19f1027e29085490251019e3328e868027019c7ff82111d7a004c1ee901d084a027c81c81571059027e033809f0027004c033840101d238d41088ebd1ffe183407d9033003202a481d82a10fce0bac80e916502da470c2fc401380ce3fbc00986cd2072027e33182111d7a0f7404f901c8027019c7f7840101d202f40099039054a48bc49080c30899004e20080e900ce38d41088ebd01f605b40178f3b012201140b783c520663ffc69e8d410202198c30685b711121e543d287830022004c15c81a7037a068410781e900de01ac16b82df0f5902f60338fef04223af47ff860d203a06c40d584d7054a196431140a98bda1a040548f3a80cf03ec20080e9017a08343068197029207640d1806707ba39fa0ecce491d9e07d41ee907503764c5c13493e6832f083405e80fb03b2084410e81ad032d087630690631d9e10940fa819d03ce097ca314211827603ea0ecc101080203a41c981d91cde1994108826a841b02f48278401000e526407480671cb502f607d80bd041a08740a4846304e10876306813b08c64c641398267054a0872139c28f1df5083613980bd01f60a441ee820c84f709ec0ca420d8292083214ac14901263a62106c60d25ca08348c98f1126663c3a148c0bd0c1a03ec1c9829128ce04d41068efa802b00541738514852302f407d83932202099c09a8f1084e702f430680fb080203a413986631d0a34447404273880203a4306813b041a3802135c1351c0102f607d80bd0cbe198ca3f90b1216609ac077909a84d742bc20080e91cb6108c13586cd215909ae1c98ccb026a1c4a05ec263017a0f7405e840101d2396c07d8393215a06ec022814925ca3b7c0b7879102860f146838f4e83b339240038e8681f7100408c40bd817a426a03bc01d21b2013e03b80fb009d055e0ec9404809f007403b804f00fa0e4c09a90c5201a3bbc003842521d2182484681f50566438435b87f726a63e7c7ab4077809e01f40ab814900ed099e212860d04e5055e00e9057218a0074806908d0117519c871401d84ce007203bc3df00ee022a00ec0e9009e3f3c00e8157072640ac0038135225a525c78382eb0efa06bc8928f9f1b6a3dc426b81c12255055e07490a6803b03a487c907102ae0074895415781d2013c7e7902b214e055c8928393026a3c1c33191270c0e302207dcb4f032203ea074c0e904cf0114045417f84d2099c0bf41a5826a05da074c26b0c1a0694074804f05220a54157842505420ad481d903305d6082c22887eb042a0aa215ac21125da505c8a283e51b66069c08b42a1856640ec33282a0856706bc08b42af9d7a3c5c1558f0f1b6a3e7c26b8e990dd23c52155c66508110a5600380191d7a36d4105842508a22e544229159052a0aa67cf8f3a852b52bc6c94291809e0e4c09a807c84d70e4c0d28291026a09ac76f949928fe06aa148c04f00f909ae074821b800e3ffa0d2c0e9034a086c84d910703220e4c0a1886d0941086e10d80e8834b013c7e040e9808a03a4135829505220aa40d2907d0cca0e4c09a8ecf0543109415042a9872604d4767842520f60a8630685b7280220bc22893931a4d0a56074904e852303a40278f9a84d703a483141f183ea079a074c01d008a07c41c9804f00fa04d413580e91d7a027e04f81aa84d71964976860f0c9503a60f8804f00fa098c13580e9072604d4135828fa8ce3c42135c393026a06ac76f41f1809e01f480e801d03e208741c981351df6) (q (ReplayFast.packedGroup 6 0xfc0078011002a024404980ab225a199406c80d71e0d02ae01983950cfe02ac33282eb01f6184408680c3220103ee0868e808157441c7438135228203ec78b40938722011407491271cf644b468f81bb03b612f41d6813504da44941f3952101a1024601f8015001e0044077817321f2449c73d860703760f348928d1127120734a8c912b060a1de433182850a3a503c29140738c0e024a01fc015001e004472d803f214e11540489499014e01cc84d409181de426c66e807383b242ba01fc033007605b476f909b007e51fc308867f018500fe5d29459215a106c116400f802a004407e800f1ee208a470b8f7904ea3d3c30681c91eea4e2401f81eb03020a6201fc18d2632464c15286d91ef5003e0088015007e024422a810504ea197c092860d033a06840ee83cd03c602ac20d8421083a003c3ef861d0319003e1e6883b0f2a20bc8c283b30d2e46f46f484c10ab6003c039885f1bb2377441041dd84a23a020d0c60d08aa06841e681d907b63c420d0c60d057a38020cec60d1cde072487f9389031607ac0fa81811df5062e98c818d054a464c36c9104824b09d422a909b024a396c0ee87df031a062c0f581a71a1a23bc2a881a0824b115472d83cd024a0f6c76f41258c0a0ed4419917b1a4e3c42082c015012200fc7419103216218340ec913c812300fc07e8011002a43e4853809103f2449a048ce7b105e46f42538091105e3c1c4569126812300ac1dd403f802a03f40088223008a0a4401f865f050101be037806d042e1f5201fc65f04ea0e440808e7b026a3c1c0fa8091020a06740c6841b0fbe1f743f083ad0f3a2234253803f0d0608bc0924291808a44a40d282818c1a4ea2111c391002204d400a80fd214e11548578edf017a396a082c60b0209078698c82a50cd906760fa884a81fb057400840799c3a386ca458e1e802300447da80111eae005407e819d002201e473390d90c1a115405390c503b2438a03cc0fd033a00441ca8e6700763bbc0fa861100f20a0486281e121c22e94874860b04450a0607790e925da182c99283a28407182c30390ee81fb004407e8f5683b311541e6930c81fb004410181d9033a005473390d9218a11541e680fd0155045608a810c840707640ce8011002a4364306845504061624133918c8407438c86c90e5180a05ac87341e1a9764b3c99341bb83764ccc2f487c10fb107660088f5700220674733803b1dde024487181f521ca181c0f082a50102439c98e83a50f3a042401f41bfa19e027486341b58c0642420ced08d002332f4008811882670114072c395016f18440994011802a004405f8fc1033a3e9c05b817700762e94755817501ae3f8205bcfdd04ea00ec7558c111fb500e63058b92802306d405f801103b612f42e891a10072245c10381771f4e3aac5d2809106062cac57540119fba3e9c13a804502ee00ec755809103ea06343ec87df0f261e7499a841b246e0ea425c84b3078a0f9c2088011126e15d405b80e4836b02fc71241a5a28a05ac30a419d9c4a0f347e04079827201e20cac6631ef5061622a92c2802b005481280150036083200ed34129962cca00ac015003a434209fc611040504165c981f5233902f62d393c311b5007605e8015020a02fc03e9113223a182400e90a1027e447417580f1202609b46719116827f19940ec401d802a041488e80bd222602fc03e90a1003a3c0c06cc135005604f406c91f1159e14842d185451049036693882fd063e0df40c0401d8c12007205ec0150521022e305801d8cca06d200ac185003a005400d83dd218a022c86c4015830a007408280d90c1604fc01d807721c2436473381bb032a43141e980bd21ce4bb444283d70b6e222441384210f2a1f8400a419580ee399c0dd860b029201f4177872d21c504fe0c280d9003a006c03b90e121b23bbc73381bb027e438a0c2c01d2119036608290e9003b06141c98105003600740be860b032a004c73d80bf00fa0f7409a80d91e0e07d45c981bf033906560c28105003605f4175860b003a0e4c0098e7b224a06ec98b81f5034a3c1a082c195020a40320cac10521a20414140819521c64314a338224850303bc1628401032a0414140808b01b10a0614083dd21c10a0620080771cce0b2c87185e9041e0a02165d0e701020a3487142c5820a089600d90d88397072c11281c682df19a42aa410582de4094162816f032a444c88b810503c20a9488d4173872a184c0b942c582de0a461ca80bf037a3f220f7cb3309fa404a0b7c16f0036004c7b8416f872606540b7801b003a004c06c820d1cf6449c0fc80bf0f3a01f409a8f0708664c7a0b7c19507260b14009801b041a39ec077912904ea02fc022807d07ba1aa40b78149224a44ac1e28291037607ba164c60521c50b1600d8076857302fc7e44227850a31920cad0a1030b006c10c40bd8d9a02f209fc60d032a1cb42159185030a1c0c90440fb81f607e208ec3c5160d044677681f526064f9a005c1f70015036687c80132189014e06c8052812707dc3164053a962014c8d4908d21b218348069321034e047430782270126431415c90e281274c840d393f701de0442029d4b100a642848d490a7044e42cc3318093213642bc1318423183216dc856882f19d633c472d4053a352014ca5882c50c1a04fa15cc60d03ee094421190db2549) (ReplayFast.packedGroup 6 0x86403b949907ba0194040817d002209bc0098189262e1f7c3ed82eb230a459444590d91dde03ac0e24081a9320f74032801303ee01dc137817d02920acc03e4013a24e004c871407f9cba42dc00b8ee080cb0e4400c803100c901d61c880c680cb40ec00c83911ffe050c0a5807d2a1614a4103846305de0c0c60040538c160aaa027c5a90361012e2ee813e8093002c7f740478802013a005c053001500f62a2852502ba1482006c65d0019006679d803d20560064120403d80324094200820c8033002c01e8fef008e19a4013902b08aa006413f901d009240d412d8c70809319a4013902b003209fc80e84550ebe0cb481a84c118e2108c6db40479fde40340d1804b203a012481d8045008d012e81d804b2056526c0d9404b8ba2011e0b190390dd23ffa01ec00b007a011c7f780272056115480e903518e208f48064047807a002c7f78027205600642e7827f0cb201d201ed00d00163fbc81d80691ffd00ce22a918c802b19749d4400b802a002c8064015802a002c79d4015801600cc023803d03460054024d02b08aa2e62023c00b017e094a01ec00b007a4072019c015001600f40248033205640747ff860d009640e481a81d9008e38d2025c07f1ffd00ce05f8f8f2a320734019851f27120ad2024c03d002a002c0248659203a04cc0254049801640cc00a800b007a012480e902b1ffe11543069418809740cc025902a80930054005803d02ee5094a2c84510836407496f9032807b002c032803d29360e4400a80811ffe04d40d185b7230a0124175846324b9020601e811880cb002c07780650cbe40da024cec7206201248224065802a0194005804500eb0a047ff4065801640ac01ec00b0355003e3328f16801700f47ab807500ca00f4007801500164d947be8f4f05d6182c0408f750ba633aa040c60b05d6509c06b841b24ba187474c400b80ea003c01e815d1ee2002c0238f4f032a0ac47bd400b80ea00f4005800f002a0ebc049819504521d7c0404093802a00f4032807502ba3dd47b88c191eed0206307816f039501d601e8f5700ea0462032c03d00163d82024c4550b4d00f6005800f002a00f40248065218a438c84690d908aa0942032c5b5218a438c84681f700763bbc2198065039e33ac135820f10622254083850b073e10341e286450ce651242fd406584e208ea024c03d0016003c00a8049218a438c6e790d880934314871803f211a00ec7778433043a073c675820f053a30d41e2941a807b0054005800f00ca198c02480bf04c209a403e8081007a338c0c18883224e02f478881eb08aa350c96f403da14e42bc01e80aa81034404671909a80930e540de804880cb0054005800f0102024c04e80a700c902f689a8047227d02ae85680472165029e22a9419256231c441a9135023a0ed2032c4552202426c0fb80f12a3209ec92b818b038e019477d409d8126429c893810d1a2207dc89586d923264bd2049c263197502060ae8075801e01261ca817729a200ec0e78ceb01e201d2005c00b1eae01240058015012616d404081b321b1024e024865901ca1744040c26702d60202024c093001600540248149013a029c22a8cd521c610ac77740a7a2c64594088908a813b0b24a2b90dc8127002c00a804900fa4364871908d022a4692024c00b001e0e4401d803f29a23bbc84693e7034e03c40fe403fa1c6181c846400b807e01247bb86051e9e07dc98c82a5032a3dec005828d1ef9012601f801504c6115402293a9014e069201fc391009204d401f40918cca44b2024c03f001e00440ae9127214e417498c80f12a32495c15281c722560df433182a1286100fe007804902ed00463898d94801f003c7ab803f002a003c0088e6721c618140ec90c48023003c86c8093007e003c00a8011006602748628e6721c602443088395211a06ec870813925da030a04ec3950dea0274a12945908a2106c05592df21c102ae73090c9037e06ec8434093802a0044007803f1cce02ac86c8611012600cc13380910185024e1338d75219e43248658603210e06ec049803b1dd102ae86c8015284a5164228841b24ce431201fc015001e00fc05580ef08aa066405340ab8022003c0ae90d88123080c0da9096807f003c01f8e67002a11541c8801121c602f409a8eee80df07d4776403f801e004401f80e921b900fe01f800f002a01bc86c90e90c22180c84681f703760244870409383ee043435e812d032e0b6c17281b9036e10bc8e9406f801e01bc008409183c2053a037c0e91cc900fe00780111cce423487290e321b2181ca2c843b083610f48738eef263a1e7498f400f812200fc0088015001e3d3c70b80ab1ec249dc7bb400f812200fc007801101de01bc306936522c645947be803905290246037803f001e004400a80911ee2385c7b0803b01263a649b282131ef9024e0198ba50c263ddc7ba81f70205024601f801101d23dc2037cf4f007f0054008803f0122183422a8401075e01bc04980d905d6199430685b7021a20ec880937f1d010366883827301b23c5a049c015001e00fc049809080df0054008800f007e024404986f5020201bc055c26104d2060c67188831e2208dc0f58b65043e0602037c60d08aa335444485b7257e46343d3883b0ab614c41da850f00de137c242886702f60aec410937f1b2d024e30681b28123)))) (q (q (ReplayFast.packedGroup 6 0xa40b08cf900f614b4232806f84ca1dd2035d04d0c0a4142032c005220d012e1ab86948067182c019888905260bac3c18801018a345a023cffb000e4292020c60720ed00fe0ae840e8067182c00d402f819a016a00dc01b044a403404b802f000e43a405690e2805f006c112801b201a025c0178f57075e011c0d6820921c500be00392ed291e0ebc86c8047035a045c073401ba1a2025c806802f003600cc01d916322ca3bbc7ab81f526a500ce0af801b803643640198f57013a01f2019c033005601ac7ab4033807e4d54019806e807f3d540208e968037001c01f801b00f2052a00dc04b03d6006c97291930b6e010c733404b8052497416a813d240900fe030803f0f16012c03e403f8f16001c01f925c8097458c8b2800724ba1e14458804121bd00be025803b009600bc8068007012e01940388175060614a42c490e905de29440a5406580e6001c00692ed00ca438a038d00d012e012c038807383ee438a038c00725da05840388e67014a025403d81e9013633e2038c073196d01962118127013205547ac404b805e4034003809700963bbc032936703be505c1ca8659012101960af804b800e0034777842503ea0554a0b92ed024e438a017d00d005e028401d839502be055c8b19165000e012c03281f526aa3d7c03a8f28805f436404b900d014200bc003807100f2052c7ab809d1f6901e6294830300fa162487482ef14a101c697291930b6e010c733802b027a01ac7ab92e52326458c8b2809300f207ac0c4819303c900be8b19165000e01c486f8eed03ea07c49aa878505aa3d540178fce80e3001c01980411dee02b47784033a56245648b191650b6e46143d2883b042a4d5422a8033076a4e6c8e1936f158a211c0f981ed00e214c42b083c9078e0cd41568ce719ca208a050d00d000e099a04ec455021d01ae09e916322ca16dc3d2821526aa470c0f582d500ae18c4047806a808706b41e680df0b3d0106972919322c645942db91850f3a07d49f38d49084a010402194ef03e24dcc0c681a908a602840848535062619c409b409b88ca1dd204cc21508aa3a9204bc00521890256294826500f61482049d2b1257a20d48ac81a7033647f410783c5013102462e680b681030d4494d405f8982017a03fc3cd182d01ce41a8073012e4cc203dc02b014a11dc0514047a1a2011c73340798052502203bcedf084a429a03ac60b05de197492e4073906a4564377937e80cb3bdc74b82331d4d012e025909280ab0d4434a4053a1a2199488e404ba1e23d741198fb8807f0b540174037827a00aca7091f0805f4b740178161240a0504290856f195e0aa2018c69900ed006e05288ee802b4ac48ac85b710764afc02a83b48027058406d4005800a001c0c880130c1e403411e811b2901004e00983910296001400a801307223bbc871908d007e006c01890d8803722243c1944105aa2e7c107860f22c6222c0fd842b0f025004633862b0a0a114439486450b2e1c9200ac3910026050c04d800480270014008c0070031003604890d8800b00548578011002a51fc032800d0026428400d867f1aca00dc02580e90009012e0c8815f01d203c40ac4037911246c4972887723261e441b4807f232a4af46f5833d1dae37dc9dd828b0225006e01d800c80230054a3f8065001a006c33f908d1dbe004497280172326396c0c683ef04ea076c858401b846218ba00ac01b00960054032401b80ca0034025805300e6174425e91a102be08bc3c187e1006e181c0fb801b00f62bdc0c7810d04b23a5a039c15f045e1e0c3f080370c0e07dc01d801b00f6063c74f82751d2d006e00d81f11d35014e13392ed0ba2058a025c04b016a0032025c05300e60034032867f1d024b948c9804a80a7003403280b500a601ce13380b925d9014e30381f7072200dc11787e126e6014c05c803100e5014e1c8803100f2383a025d37300960042006c053215e0034029949928fe16dc8c292e52326004c0328391216a428485690a7035e37ac76f814b1e9e04d40c28fa680a701940099499001a00541c881f7010212f40ed926f078a106c0299417035e082403a866521b23d5c0a181750eaa523203ac0751ef9014e0fb92e511120bfc8c988770f061ca4029913b01da4492040c1f704ce4b9401b9193010201ec57b818f021a096415b8f56810344ec870948b226d014e0d7818f0bca09b4368869e80373e141758f58802b44d48718053228100360068065002a0fbc0ed9381094e51fca4c92e510fa42bc84686a5216209d43414015801a42bc006947f0b9e52640098065072242848538e5b2752005c7a7814b1dbd003600d800d07de076c13385cf2932004c032839111121e0c89e90e3224e450488b801500723ddc0a58f10803700341f781db04ce32fc20d949900ca0e440fb822f25ca1e0c448801b028601f49f9878521d100360329499001a02e4937841b25da020489f90e3012a3a02040d2ed11121e0c972919303ee4dcc74380ed1cf501ce97692e5232607dc01b93731c2d0036a4c801300ca099c006801125ca464c9b980731d0100361c8814b04ce0032039ce011d063a1c8058e7a803700dc2688072801b173c00691271eee4ea488b400d91121e0c972887d2326173c2ea81f7006e4dcc70e8e1f198238540cb812d001a2174243823504f209dc63f40138036) (q (ReplayFast.packedGroup 6 0x7c202ac00902fd014e00481c080a3002402840178012005a025c009081100be004917e804b002444440238012102a010c00903cd007e0018134803b052c001c00b0722171c00185c3072a00a4029804b00c6018400e86430c760924115945106ae02041a586cf0112135400f872715aa151c19b853b06f202cc017401f80060e5400f809f0a51007e0018131081d0076078804b00420a7c025875f0ece00841bd82fd01260074012801f01621d9403180610b8e000c365811f01b6355c1028145025e151402e4021803a009400f80b100961d943b38003060a089c0a38c65019647b411c805c803b012c3b3801f016200843b2806300c2008c362801d0e8d008e0258767003e02c4010806300c2036c6ab801d803a0e2c80940218b86014c02a863f00c60184005884f05820b1c04180da803f170c02980550c7e012c00583910b8e0e4c011849f00b6008400f83f51416213c27982c10d95008e2e1805300aa18fc025876700160e440018395289a01bc011830503ae494c3288445029a152c02b838b01a1016e2e1805300aa18fc025876507220e4c001849f0a020fd43298cdb093e0de400182390aa6015c102832501a1015602587650ece018c030800b000608ac122824300aa02c4011805700b6140424c8f9280c7012c02980290016000c7a280a522f2021c67c806300a645e41108003014a021c00585c30c7601ac03c80d3051e00840eb406b8b86014c31d80a50006021c025800b0b8e1b3c36480d5012232d4427828e80c70e5403e85c30ebe0c0c6b8950914a201ac82b404b8132012c02985c301e2018c02a863f0ca601ec1ad83550d2901ee078800b072601ec01283f32506038465782a7057e020e8098d5680f7002c1c981d3012a0c1494181470245008601085f3003d01560058359045602c449f404b8016014c2e186430c760924a28804b0455014e014800b081e014c1c985c3072a015405980b1014a042c23c823f0ae201ec07b8eae80f7000c03d405580a6000c9a380530726000c2e18395027a015402c8cdf052d01ee10880e280df008c1668020805f00bc0114055827a0e4c1ca809b0ae20154059929680ab0e4c0018059010a487a029c00b07220e54041805508ee1194029816900de111202ac00b0106015411580b107260e546ea8019001618e401485c70006170c1158b51048a025c4778057003e008c1f8819f071e0304393807a81070e4c001839506ae042c041857f16a2254c23c406f8b4201ba04dc00329bd01ee1ca85292a1201ea029c0290016103a014c0090052006c846402980a6026c0148395023100a60f480288137014c04cc0a500160e4c00180f1051e1aec04a84f31f2a1364757808680a70e441ca80190022014c97680f1013202fc03e9341094e027404d8d6d1ec1026e00492ed01e202741c8839301360054879409b801203c404d409d80120e441ca90f9013750340ff80508133004497683951eae43640048393002a4342031c00b01e2018c04a80991dca360416080210162075a04cc00b0726363c5be8021019e02c49e24095a50a5474657406381e20e441c98dc3004a166427984f926821d1a029c00b0722171c1c9805306e20dcc1ba82a300c60a1c9428695099e0d6c36486db03ae370a031c0530546018c005805306e60dd404a81d70722171c1c985bd0132026c35040998016014c1b9837503ae0a8c1c885c70726304c6e1409580a60dc400880951b960ca43a5409580a60a8c031c3910b8e03c406780c918264772029c099012a027404c8053060a0c9405040538022171c001829f01ee024c01382c701c203fc0b884c1161a0514029805d02f215140974053858e00941e281eb04da004400c818d00120e4c3ec9193106a4b941db8052803b171c04e80a1060a0a7c04980270506018c07f8171003a08e468640a181e20e44001839506f6089c0a385e100ae028402e409d81e23194182829f01260b4a04ac095013a0e441ca80f1268223bc68680a18166152c222409d8132002c1c88393013a028414f80f103ae1d1c2cc88b48143171c0718d530d9d027604c80a2812b026404a809d0142028e26a84cf02e203c40058391072622d406d829f03ad02862e380f10e8e03742cc85810d21027604a81eb0132004400583910b8e0e4c0018395013a0c140eb832b063e04a4567812f0a42168437988b501a60354365409d8722004413385c707260a7c07b80930d96133c45a81a700124b9c00c409581320e442e38393013a0c1414f80f701261b2c07f80db099e05c404a88b4813b0264008800b0722171c1c985bd06f60c940eb8b67013753a46e14099816202641258840813302c41be80990022000c02d80570aa6028404e81d10136008a050c3950b3203e42678521006e1d1a04ec0b10006016c1c8839308d24e5a04dc39100060e5412b805b00ae127c2a9844481330e440018395013202c412182450046016c02b85530932111204cc00b0455025e1c88393000602c4121802308d2016a04ac2c72025024e1c88393059e0b4437286e31169024616782d1051d01ee50c89b3030e276a03cc2c305820a3a03ac0090b6d01ce004925080e30024958406b85d2414a023c047209501061269346804f0afca834009801219fc10d860d000e009c815400980160104035839529ee3e5c0044029814a) (ReplayFast.packedGroup 5 0x1d484d803b0086396a01dc0151e9e057c0058033211a001ca3f909b006e01dc03983c5015e014200ac00b0066001c01b8061211a51fc05f80511f4e06bc0d690ad1cb608040ae8041002a429a01bc03b000204648464033a09e00cc01f90708067415c019803705363b3a019d0570802011c08c80350065011e7679077004e08ba020c00b20d640948508009000e0104781808b223901068688001057100f6004908c800b001482740278fc21e0c66c825f00ad007e01d801f216a009c03e40378002103a019c0011d9d00be3308032801f003c777402d80d20022015c0671ccd009e05f800880470154004401b801608f2008c0530011000e0d680508003008c59980111a1a007c4778027005604f400d812b00de000c31881210176152c1bc851b00021112011c027000600440378d0d11de04f401580230a8a0d8c1bc85750c6205e41ba815b003e023405d402780060044686859903de00f4011c00323e20c7401b4003802201bc68680030a8a14741bc8023126e01e2011c0111a1a000c28f806f0a8a1112001c02b027a04ac00d81490005006e008806f1a1a2ccc0f7854b04f9000e015813d02560044477924900061dec1238255026a170c085863e800747c417c82f7005604f4095801100de34342a58003050e12d41bc84450afe5092001c0111a1a152c1c18283030212fc001859902cd0046295801b003207ac005813d0056007c09d802702a20594020837d06f60c7c947805d03aa47c40f784a7265e14141bc816d026a00ec2de8521002241c47a2906b08aa008c42288430f42464c0368189011e016420d849b244e00bc2fd802c80830104005804d004e006c5a8813d050e0c144a38063049e0594589813b008e11e41bc8545009e00da023c5a30922013c023404d804e059400f800b00362d4409e802b1666404c0f7932f01e60de4182813500c6093c2e184910c7d011e2908036804f007c005801b16a204f4015863102560b5418f82fd0a0a147c38e85170a3a0044838802703de0de4035904e804f18c418f802700830e0c10240278036002c318831f05fa00447a2802b027a04ac28f90710a3a145c37a850505aa04ec00f8287060a251c031824d06f218942209051008e38fc03f9048803700ac00d832502c2009c182804d0081013e307863e80372ccc00d84bb03de404c09e802b240a0584079831f05fa04ac380815300c6013c1bc401b82c2006a03cc0f5268101be477849d1a1901ae31283fb092e1902031c13d005601641268d0c80bb051c3fc928f01a1016e8c2879d08564cac05485a68037052c09e82af01350026004801a802b002400a40578012))) (q (ReplayFast.packedGroup 3 0x240058015000e004c41880250036199400781f504ba01440118065296e069c9b294171b66057c1e28d270019004e00a8007001200140058017004e014405f8f17001e06bc755803101e200b40388f0f0082004c74c4017808a0052003c00b000e002200ac03d0017002c01980098092001400480152056005c00280bf1f1e3af400c8463206a016c03a87f704d2008200bc005001202fc0008f8e802b057c00c4013802633a414486c300bd00167ff800b000a002c0198007211a51fc00a804b215900560058033000e51fc00a8f4f006e3b7c01d8041043211ac10590af002e396a01dc00b0066001ca3f80250fc2) (q (ReplayFast.packedGroup 2 0x1e0038e87001e3c5a006c001000e0014005800d005a00448a3400d800e0004004800b000a3df40178f7a8007000400392ec8003002400580150006001c00a8005001200340158e87017e38940128783000200e4700400d8016001400a800d006a00a4007802d026a02fc0e1400f800e007c005400d800a) (ReplayFast.packedGroup 0 0xc00a800900160014000800d004a014401381ad000e00bc742801d1e29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41492 : (runProg 6 (evenMask 217) (s41492,get4 s41492 0) p41492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h82 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41492 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R (R Z7506 u82 82) u85 85),(R u65 Z29 65)⟩,⟨Z1114,Z4422,Z1114,Z1114⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨Z2681,(R (R Z6724 u41 41) u105 105),Z2681,Z2681⟩⟩,⟨⟨Z341,Z3767,Z7620,Z341⟩,⟨(R Z1333 u10 10),Z4604,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z5748,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2970 u50 50),(R (R (R Z6864 u41 41) u105 105) u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z618,Z4014,(R (R (R Z7749 u41 41) u105 105) u118 118),Z618⟩,⟨(R Z1516 u85 85),Z4875,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6124 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3114,Z7000,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4212,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5184,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z6512 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3618,(R (R Z7526 u82 82) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨(R u119 Z1184 119),Z4462,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1929,Z5486,Z1929,Z1929⟩,⟨Z2749,(R Z6781 u85 85),Z2749,Z2749⟩⟩,⟨⟨Z378,Z3830,(R (R (R Z7653 u41 41) u85 85) u105 105),Z378⟩,⟨(R u75 Z1403 75),Z4670,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2074 112),Z5809,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,Z6899,Z2996,Z2996⟩⟩,⟨⟨Z654,Z4064,Z7785,Z654⟩,⟨(R u96 Z1548 96),Z4926,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u105 105),(R (R Z6323 u41 41) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3153,(R Z7029 u118 118),Z3153,Z3153⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4274,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z6560,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3384,(R (R Z7423 u85 85) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3660,(R Z7555 u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z4512,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z5597,Z1963,Z1963⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6807 u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u74 Z497 74),Z3863,(R Z7688 u89 89),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z4730,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z5957,Z2189,Z2189⟩,⟨Z3032,(R (R Z6954 u82 82) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z704 74),Z4106,(R (R (R Z7826 u41 41) u105 105) u118 118),(R u74 Z704 74)⟩,⟨(R u32 Z1579 32),Z5079,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6375 u41 41) u82 82) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3190,(R Z7092 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z1011,Z4318,Z1011,Z1011⟩,⟨(R (R Z1815 u67 67) u115 115),Z5371,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2515 113),(R Z6609 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R (R Z7446 u41 41) u105 105),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z300,Z3719,Z7589,Z300⟩,⟨(R u9 Z1264 9),Z4558,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u119 Z2009 119),Z5686,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2904 49),(R Z6829 u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3884,(R (R (R Z7712 u41 41) u89 89) u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1479,Z4775,Z1479,Z1479⟩,⟨(R u48 Z2248 48),(R Z6055 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3086,(R Z6976 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z761 75),Z4154,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1630 32),Z5143,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2405 48),(R Z6456 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u119 Z3251 119),(R (R Z7130 u41 41) u105 105),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1044,Z4362,Z1044,Z1044⟩,⟨Z1850,Z5423,Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6652 u41 41) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3496,(R (R Z7473 u41 41) u105 105),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3568,(R (R Z7513 u82 82) u89 89),Z158⟩,⟨(R (R Z1145 u85 85) u118 118),Z4434,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5470,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),(R Z6734 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3774,(R (R Z7634 u85 85) u89 89),(R Z349 u67 67)⟩,⟨Z1360,Z4618,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5753,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2983,(R Z6869 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u9 Z624 9),Z4026,(R Z7754 u118 118),(R u9 Z624 9)⟩,⟨(R u32 Z1520 32),Z4906,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,(R Z6152 u118 118),Z2305,Z2305⟩,⟨Z3120,(R Z7011 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4226,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5189,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2459 48),(R Z6529 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3335,(R Z7166 u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3633,(R (R Z7534 u82 82) u118 118),(R u65 Z221 65)⟩,⟨(R u119 Z1194 119),Z4470,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1933,Z5493,Z1933,Z1933⟩,⟨(R Z2756 u50 50),(R Z6793 u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z383,Z3843,(R (R Z7662 u85 85) u118 118),Z383⟩,⟨Z1413,Z4686,Z1413,Z1413⟩,⟨Z2150,Z5859,Z2150,Z2150⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨(R Z665 u73 73),Z4074,(R (R Z7800 u41 41) u105 105),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),Z4935,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u105 105),(R Z6349 u82 82),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3158,(R Z7071 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z990,Z4282,Z990,Z990⟩,⟨(R Z1761 u66 66),Z5309,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2481 112),(R (R Z6573 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3393,(R (R Z7429 u85 85) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z277,Z3668,(R Z7568 u85 85),Z277⟩,⟨(R u96 Z1236 96),Z4522,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1973 u118 118),Z5607,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2862 u55 55),(R (R Z6811 u41 41) u105 105),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3869,(R (R Z7692 u89 89) u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z4736,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2214 u11 11),Z5992,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3047 u115 115),(R Z6960 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z715 74),Z4118,(R Z7834 u118 118),(R u74 Z715 74)⟩,⟨(R u96 Z1599 96),Z5091,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R (R Z6384 u82 82) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,Z7106,Z3207,Z3207⟩⟩,⟨⟨Z1022,Z4330,Z1022,Z1022⟩,⟨Z1820,Z5383,Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6628,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,(R (R Z7454 u41 41) u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z320,Z3735,Z7595,Z320⟩,⟨(R u9 Z1273 9),Z4568,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u119 Z2015 119),Z5712,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2924 113),(R Z6833 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3976,(R (R (R Z7717 u41 41) u89 89) u105 105),(R (R Z587 u10 10) u11 11)⟩,⟨Z1483,Z4794,Z1483,Z1483⟩,⟨(R u48 Z2255 48),Z6062,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3094,(R Z6982 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z765,Z4170,Z765,Z765⟩,⟨(R u32 Z1636 32),Z5147,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6468 u41 41) u85 85) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3260,(R (R Z7138 u41 41) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4378,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1857,Z5435,Z1857,Z1857⟩,⟨Z2666,(R Z6680 u118 118),Z2666,Z2666⟩,⟨Z3505,(R (R Z7489 u82 82) u85 85),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3591,(R (R (R Z7517 u82 82) u89 89) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨Z1149,Z4442,Z1149,Z1149⟩,⟨Z1918,Z5474,Z1918,Z1918⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6738,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z354,Z3810,(R (R (R Z7638 u85 85) u89 89) u118 118),Z354⟩,⟨Z1373,Z4638,Z1373,Z1373⟩,⟨(R u112 Z2058 112),Z5764,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2987,(R Z6887 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z631 9),Z4042,Z7767,(R u9 Z631 9)⟩,⟨(R u32 Z1530 32),Z4912,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,(R Z6296 u82 82),Z2319,Z2319⟩,⟨Z3133,(R (R (R Z7017 u41 41) u105 105) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z936,Z4242,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5263,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2467 48),Z6540,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3351,(R (R Z7406 u82 82) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3641,(R Z7545 u82 82),(R u65 Z233 65)⟩,⟨(R u32 Z1206 32),Z4486,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1942,Z5505,Z1942,Z1942⟩,⟨(R u119 Z2816 119),(R Z6797 u82 82),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z391,Z3854,(R (R (R Z7670 u41 41) u85 85) u105 105),Z391⟩,⟨(R u32 Z1420 32),Z4702,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z5867,Z2176,Z2176⟩,⟨Z3011,(R Z6946 u82 82),Z3011,Z3011⟩⟩,⟨⟨(R Z670 u73 73),Z4086,(R Z7809 u118 118),(R Z670 u73 73)⟩,⟨Z1570,Z5007,Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R (R Z6356 u82 82) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3167,Z7080,Z3167,Z3167⟩⟩,⟨⟨Z995,Z4294,Z995,Z995⟩,⟨Z1770,Z5322,Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3399,(R Z7435 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z288,Z3680,(R (R Z7573 u85 85) u118 118),Z288⟩,⟨(R u96 Z1244 96),Z4536,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,Z5624,Z1977,Z1977⟩,⟨(R u119 Z2872 119),Z6817,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3876,(R (R (R Z7698 u41 41) u89 89) u105 105),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z4753,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,(R (R Z6003 u41 41) u105 105),Z2232,Z2232⟩,⟨Z3052,Z6965,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5103,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z6404 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3223,(R Z7112 u85 85),Z3223,Z3223⟩⟩,⟨⟨Z1034,Z4338,Z1034,Z1034⟩,⟨Z1828,Z5396,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R Z6641 u41 41) u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7463 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3758,(R (R Z7605 u41 41) u105 105),(R (R Z326 u3 3) u5 5)⟩,⟨Z1312,Z4578,Z1312,Z1312⟩,⟨(R u119 Z2020 119),Z5723,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2947,Z6842,Z2947,Z2947⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3986,(R Z7731 u89 89),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1488,Z4817,Z1488,Z1488⟩,⟨(R u112 Z2269 112),(R (R Z6076 u41 41) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,(R (R Z6987 u89 89) u118 118),Z3103,Z3103⟩⟩,⟨⟨Z774,Z4186,Z774,Z774⟩,⟨(R u96 Z1643 96),Z5163,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z6484 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7145 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1099,Z4390,Z1099,Z1099⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨Z2672,Z6713,Z2672,Z2672⟩,⟨Z3517,(R Z7495 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3614,(R Z7522 u82 82),Z185⟩,⟨(R Z1172 u55 55),Z4452,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1923,Z5479,Z1923,Z1923⟩,⟨Z2742,Z6742,Z2742,Z2742⟩⟩,⟨⟨Z360,Z3826,(R Z7644 u85 85),Z360⟩,⟨(R Z1383 u11 11),Z4654,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2067 112),Z5785,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z6894 u41 41) u105 105),Z2992,Z2992⟩⟩,⟨⟨Z647,Z4054,(R (R Z7779 u41 41) u105 105),Z647⟩,⟨(R u32 Z1534 32),Z4921,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z6317,Z2335,Z2335⟩,⟨Z3143,(R Z7022 u118 118),Z3143,Z3143⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4258,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R (R Z6544 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3372,(R Z7412 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z262,Z3647,(R (R (R Z7550 u41 41) u82 82) u105 105),Z262⟩,⟨(R u32 Z1215 32),Z4502,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,Z5520,Z1954,Z1954⟩,⟨(R u119 Z2833 119),(R (R Z6801 u82 82) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z403,Z3859,(R Z7675 u85 85),Z403⟩,⟨(R u32 Z1430 32),Z4718,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z5914,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3021 u51 51),(R Z6950 u82 82),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z695,Z4094,(R (R Z7821 u41 41) u105 105),Z695⟩,⟨(R u32 Z1575 32),Z5068,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z6368 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3180,(R Z7086 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z1003,Z4306,Z1003,Z1003⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5351,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),(R (R Z6601 u41 41) u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,(R Z7441 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3708,(R Z7582 u89 89),(R Z295 u66 66)⟩,⟨Z1255,Z4548,Z1255,Z1255⟩,⟨(R Z2001 u55 55),Z5649,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2893,(R Z6821 u85 85),Z2893,Z2893⟩⟩,⟨⟨(R u75 Z557 75),Z3880,(R (R (R Z7705 u41 41) u89 89) u105 105),(R u75 Z557 75)⟩,⟨Z1474,Z4767,Z1474,Z1474⟩,⟨(R Z2236 u105 105),Z6041,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3078,(R Z6972 u85 85),Z3078,Z3078⟩⟩,⟨⟨(R Z746 u11 11),Z4144,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1607 96),Z5119,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,Z6425,Z2401,Z2401⟩,⟨Z3234,(R Z7122 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z1038 u82 82),Z4350,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1845,Z5414,Z1845,Z1845⟩,⟨Z2646,(R (R Z6645 u41 41) u105 105),Z2646,Z2646⟩,⟨Z3489,(R (R Z7468 u41 41) u105 105),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z334,Z3762,(R (R Z7615 u41 41) u105 105),Z334⟩,⟨Z1325,Z4590,Z1325,Z1325⟩,⟨Z2025,Z5743,Z2025,Z2025⟩,⟨Z2962,(R Z6851 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z600 75),Z4002,(R (R Z7741 u41 41) u105 105),(R u75 Z600 75)⟩,⟨Z1508,Z4851,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z6092,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z6993,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4202,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5173,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6505 u41 41) u89 89) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7155 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1104,Z4406,Z1104,Z1104⟩,⟨Z1867,Z5455,Z1867,Z1867⟩,⟨(R Z2676 u115 115),(R Z6720 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3525,(R (R Z7502 u82 82) u85 85),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R (R (R Z7507 u82 82) u85 85) u118 118),(R u65 Z30 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4426,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1873,Z5460,Z1873,Z1873⟩,⟨(R u49 Z2686 49),Z6725,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z346,Z3769,Z7621,Z346⟩,⟨(R u74 Z1349 74),Z4606,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2039 48),Z5749,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2971 u50 50),(R (R Z6866 u41 41) u105 105),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4016,(R (R Z7751 u41 41) u105 105),(R u9 Z619 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4878,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6141 u41 41) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,(R (R Z7002 u41 41) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4214,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5185,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3328,Z7161,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3619,(R Z7528 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨Z1191,Z4464,Z1191,Z1191⟩,⟨Z1930,Z5487,Z1930,Z1930⟩,⟨Z2750,Z6784,Z2750,Z2750⟩⟩,⟨⟨Z379,Z3831,(R (R Z7655 u85 85) u118 118),Z379⟩,⟨(R u75 Z1405 75),Z4674,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2076 112),Z5813,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,(R Z6932 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z658,Z4066,(R Z7790 u118 118),Z658⟩,⟨(R u96 Z1549 96),Z4927,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u105 105),(R (R Z6324 u41 41) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3155,(R Z7030 u118 118),Z3155,Z3155⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4276,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1752,Z5305,Z1752,Z1752⟩,⟨(R u112 Z2478 112),Z6564,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3385,(R Z7424 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3661,(R (R Z7558 u82 82) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z4514,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6808,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u74 Z498 74),Z3864,(R Z7689 u89 89),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),Z4732,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,(R Z5973 u82 82),Z2197,Z2197⟩,⟨Z3035,(R Z6956 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z705,Z4110,(R (R Z7830 u41 41) u105 105),Z705⟩,⟨(R u32 Z1580 32),Z5080,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6376 u41 41) u82 82) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3191,Z7099,Z3191,Z3191⟩⟩,⟨⟨Z1014,Z4320,Z1014,Z1014⟩,⟨(R (R Z1817 u67 67) u115 115),Z5372,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),(R Z6612 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z7448 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z308,Z3721,(R (R Z7590 u41 41) u105 105),Z308⟩,⟨(R u9 Z1266 9),Z4562,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2010,Z5701,Z2010,Z2010⟩,⟨(R u49 Z2908 49),(R Z6830 u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3885,(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1480,Z4777,Z1480,Z1480⟩,⟨(R u48 Z2249 48),(R Z6056 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3087,(R (R Z6977 u85 85) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z762 75),Z4158,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1631 32),Z5144,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),(R Z6460 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u119 Z3252 119),(R Z7132 u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4366,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1851,Z5430,Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6656 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3498,(R Z7480 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3572,(R (R Z7514 u82 82) u89 89),Z159⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4436,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5471,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z6735,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z351 u67 67),Z3793,(R (R Z7635 u85 85) u89 89),(R Z351 u67 67)⟩,⟨Z1362,Z4626,Z1362,Z1362⟩,⟨(R u48 Z2047 48),Z5757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z6871,Z2984,Z2984⟩⟩,⟨⟨(R u9 Z625 9),Z4030,Z7757,(R u9 Z625 9)⟩,⟨(R u32 Z1521 32),Z4907,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z6160,Z2311,Z2311⟩,⟨Z3121,Z7013,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4230,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5213,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2460 48),Z6533,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3337,(R (R Z7399 u82 82) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3635,(R (R (R Z7539 u41 41) u82 82) u105 105),(R u65 Z225 65)⟩,⟨(R Z1195 u85 85),Z4474,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1934,Z5498,Z1934,Z1934⟩,⟨(R Z2757 u50 50),(R (R Z6794 u82 82) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z385,Z3847,(R Z7664 u85 85),Z385⟩,⟨(R u32 Z1414 32),Z4690,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z5863,Z2153,Z2153⟩,⟨Z3005,(R (R Z6939 u41 41) u105 105),Z3005,Z3005⟩⟩,⟨⟨(R Z666 u73 73),Z4078,(R (R Z7801 u41 41) u105 105),(R Z666 u73 73)⟩,⟨(R u96 Z1559 96),Z4936,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2347 u105 105),(R Z6352 u82 82),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3163,Z7074,Z3163,Z3163⟩⟩,⟨⟨Z991,Z4286,Z991,Z991⟩,⟨(R Z1762 u66 66),Z5316,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2482 112),(R (R Z6574 u41 41) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3394,(R Z7431 u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z282,Z3670,(R Z7569 u85 85),Z282⟩,⟨(R u96 Z1238 96),Z4526,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1974 u118 118),Z5613,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2864 u55 55),Z6812,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3873,(R Z7694 u89 89),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),Z4737,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨(R Z3049 u115 115),Z6961,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z716 74),Z4122,(R Z7835 u118 118),(R u74 Z716 74)⟩,⟨(R u96 Z1600 96),Z5093,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z6398 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3208 u118 118),(R Z7109 u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1023,Z4332,Z1023,Z1023⟩,⟨Z1821,Z5385,Z1821,Z1821⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z6632 u41 41) u105 105),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3460,Z7455,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3737,(R (R Z7598 u41 41) u105 105),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1276 u17 17),Z4570,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2016,Z5717,Z2016,Z2016⟩,⟨(R u113 Z2930 113),(R (R Z6834 u89 89) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3978,(R (R Z7718 u89 89) u118 118),(R (R Z588 u10 10) u11 11)⟩,⟨Z1484,Z4802,Z1484,Z1484⟩,⟨(R u48 Z2259 48),Z6064,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R Z6983 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z766,Z4174,Z766,Z766⟩,⟨(R u32 Z1637 32),Z5157,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2410 48),(R Z6472 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3264,Z7139,Z3264,Z3264⟩⟩,⟨⟨Z1095,Z4382,Z1095,Z1095⟩,⟨Z1858,Z5436,Z1858,Z1858⟩,⟨Z2669,(R Z6688 u118 118),Z2669,Z2669⟩,⟨Z3506,(R (R Z7490 u82 82) u89 89),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3595,(R (R Z7519 u82 82) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1159,Z4444,Z1159,Z1159⟩,⟨Z1919,Z5476,Z1919,Z1919⟩,⟨(R u113 Z2724 113),Z6739,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z356,Z3813,(R (R Z7640 u85 85) u89 89),Z356⟩,⟨Z1375,Z4642,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z5781,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6888,Z2988,Z2988⟩⟩,⟨⟨Z634,Z4046,(R (R Z7769 u41 41) u105 105),Z634⟩,⟨(R u32 Z1531 32),Z4913,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z6304 u85 85),Z2329,Z2329⟩,⟨Z3134,(R (R Z7019 u41 41) u105 105),Z3134,Z3134⟩⟩,⟨⟨Z941,Z4246,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5264,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2469 48),(R (R Z6541 u41 41) u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3352,(R Z7408 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3642,(R (R (R Z7546 u41 41) u82 82) u105 105),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z4490,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1943,Z5506,Z1943,Z1943⟩,⟨(R u119 Z2821 119),(R Z6798 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z392,Z3855,(R (R (R Z7671 u41 41) u85 85) u105 105),Z392⟩,⟨(R u32 Z1424 32),Z4706,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2177 74),Z5869,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3015,(R (R Z6947 u82 82) u85 85),Z3015,Z3015⟩⟩,⟨⟨Z671,Z4088,(R Z7811 u118 118),Z671⟩,⟨Z1572,Z5053,Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3175,(R Z7082 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z997,Z4296,Z997,Z997⟩,⟨(R (R Z1787 u3 3) u33 33),Z5326,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),(R Z6584 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3432,(R Z7436 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z289,Z3682,(R Z7577 u85 85),Z289⟩,⟨(R u96 Z1245 96),Z4538,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1978,Z5627,Z1978,Z1978⟩,⟨(R u119 Z2873 119),(R (R Z6818 u85 85) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u75 Z544 75),Z3877,(R Z7699 u89 89),(R u75 Z544 75)⟩,⟨Z1463,Z4755,Z1463,Z1463⟩,⟨(R u75 Z2233 75),Z6005,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3054,(R Z6966 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z738,Z4138,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5104,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z6412,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3224,(R (R Z7113 u85 85) u118 118),Z3224,Z3224⟩⟩,⟨⟨Z1035,Z4342,Z1035,Z1035⟩,⟨Z1834,Z5398,Z1834,Z1834⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z6642 u41 41) u105 105),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3465,Z7465,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z328,Z3759,(R Z7607 u118 118),Z328⟩,⟨Z1314,Z4582,Z1314,Z1314⟩,⟨Z2021,Z5724,Z2021,Z2021⟩,⟨Z2952,(R Z6843 u118 118),Z2952,Z2952⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3990,(R (R Z7734 u41 41) u105 105),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1489,Z4833,Z1489,Z1489⟩,⟨(R u112 Z2273 112),Z6080,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,(R Z6989 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z777,Z4190,Z777,Z777⟩,⟨(R u96 Z1644 96),Z5164,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R Z6492 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7147 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1100,Z4394,Z1100,Z1100⟩,⟨Z1864,Z5443,Z1864,Z1864⟩,⟨Z2673,(R Z6717 u82 82),Z2673,Z2673⟩,⟨Z3519,(R (R Z7496 u82 82) u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3615,(R Z7523 u82 82),Z186⟩,⟨(R Z1173 u55 55),Z4454,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨Z2743,(R Z6743 u118 118),Z2743,Z2743⟩⟩,⟨⟨Z374,Z3827,(R (R (R Z7645 u41 41) u85 85) u105 105),Z374⟩,⟨(R Z1385 u11 11),Z4658,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2070 112),Z5797,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,Z6895,Z2993,Z2993⟩⟩,⟨⟨Z648,Z4056,(R (R Z7780 u41 41) u105 105),Z648⟩,⟨(R u32 Z1535 32),Z4922,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,Z6320,Z2336,Z2336⟩,⟨Z3145,Z7024,Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4262,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5277,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6548,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3375,(R (R Z7416 u41 41) u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z263,Z3649,(R (R (R Z7551 u41 41) u82 82) u105 105),Z263⟩,⟨(R u32 Z1216 32),Z4506,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,Z5531,Z1955,Z1955⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6804 u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z404,Z3860,(R Z7676 u85 85),Z404⟩,⟨(R u32 Z1431 32),Z4720,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2181 74),Z5922,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3023 u51 51),(R Z6951 u82 82),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z697 u10 10),Z4098,(R (R Z7822 u41 41) u105 105),(R Z697 u10 10)⟩,⟨(R u32 Z1576 32),Z5071,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z6372 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3181,(R (R (R Z7088 u41 41) u82 82) u105 105),Z3181,Z3181⟩⟩,⟨⟨Z1005,Z4310,Z1005,Z1005⟩,⟨Z1796,Z5364,Z1796,Z1796⟩,⟨(R u113 Z2508 113),(R (R Z6602 u41 41) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7442 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3710,(R (R Z7583 u89 89) u118 118),(R Z296 u66 66)⟩,⟨(R u9 Z1257 9),Z4550,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2002 u55 55),Z5658,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2895 49),(R (R (R Z6822 u41 41) u85 85) u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3881,(R Z7706 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1475,Z4769,Z1475,Z1475⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨Z3080,(R Z6973 u85 85),Z3080,Z3080⟩⟩,⟨⟨(R Z747 u11 11),Z4146,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1608 96),Z5122,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6428,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3235 u55 55),(R (R Z7123 u89 89) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z1039 u82 82),Z4352,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1846,Z5416,Z1846,Z1846⟩,⟨Z2647,(R (R Z6646 u41 41) u105 105),Z2647,Z2647⟩,⟨Z3491,(R (R (R Z7469 u41 41) u105 105) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z335,Z3763,(R (R Z7616 u41 41) u105 105),Z335⟩,⟨(R Z1328 u10 10),Z4594,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2965,(R (R Z6856 u41 41) u105 105),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z601 75),Z4006,Z7745,(R u75 Z601 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4854,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6096,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,(R (R Z6994 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4204,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5176,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6506 u41 41) u89 89) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7156 u41 41) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1105,Z4410,Z1105,Z1105⟩,⟨Z1868,Z5456,Z1868,Z1868⟩,⟨(R Z2677 u115 115),Z6721,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3536,(R (R Z7503 u82 82) u85 85),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3564,(R (R Z7509 u82 82) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4430,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1874,Z5464,Z1874,Z1874⟩,⟨(R u49 Z2687 49),(R Z6726 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3771,(R Z7626 u118 118),(R Z347 u67 67)⟩,⟨(R u74 Z1352 74),Z4610,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2041 48),Z5750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2973,(R (R Z6867 u41 41) u105 105),Z2973,Z2973⟩⟩,⟨⟨Z621,Z4018,(R (R Z7752 u41 41) u105 105),Z621⟩,⟨(R (R Z1518 u85 85) u89 89),Z4900,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2295,(R (R Z6143 u41 41) u105 105),Z2295,Z2295⟩,⟨Z3117,(R Z7004 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4218,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1653 96),Z5186,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R Z6524 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3331,Z7162,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3620,(R (R (R Z7532 u41 41) u82 82) u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R u119 Z1192 119),Z4466,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1931,Z5491,Z1931,Z1931⟩,⟨Z2754,(R (R Z6786 u41 41) u105 105),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3832,(R Z7659 u85 85),Z380⟩,⟨(R u75 Z1406 75),Z4678,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2079,Z5816,Z2079,Z2079⟩,⟨Z2998,(R Z6934 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z659,Z4068,(R (R Z7797 u41 41) u105 105),Z659⟩,⟨(R u96 Z1556 96),Z4932,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2344 u105 105),(R Z6332 u118 118),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3156,Z7034,Z3156,Z3156⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4278,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨(R u112 Z2479 112),Z6568,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3388,(R Z7425 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z275,Z3663,(R (R Z7560 u82 82) u118 118),Z275⟩,⟨(R u96 Z1232 96),Z4516,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1971 u118 118),Z5600,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2840,Z6809,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z501 74),Z3866,(R (R (R Z7690 u41 41) u89 89) u105 105),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z4733,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z5977,Z2206,Z2206⟩,⟨Z3044,(R Z6957 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z706,Z4114,(R (R Z7831 u41 41) u105 105),Z706⟩,⟨(R u32 Z1581 32),Z5083,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z6380 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3205 u118 118),(R (R Z7100 u41 41) u105 105),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1015,Z4322,Z1015,Z1015⟩,⟨Z1818,Z5381,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6620,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,Z7450,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z309,Z3724,Z7591,Z309⟩,⟨Z1267,Z4564,Z1267,Z1267⟩,⟨(R u119 Z2013 119),Z5704,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2911 49),(R Z6831 u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z565,Z3886,(R (R (R Z7715 u41 41) u89 89) u105 105),Z565⟩,⟨Z1481,Z4779,Z1481,Z1481⟩,⟨(R u48 Z2253 48),(R Z6057 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3088,(R Z6979 u85 85),Z3088,Z3088⟩⟩,⟨⟨(R u75 Z763 75),Z4162,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1633 32),Z5145,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6465 u41 41) u85 85) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u119 Z3254 119),Z7134,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4368,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1854,Z5432,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z6665,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3500,(R Z7482 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3575,(R (R (R (R Z7515 u41 41) u82 82) u89 89) u105 105),Z160⟩,⟨(R (R Z1147 u82 82) u118 118),Z4438,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1899,Z5472,Z1899,Z1899⟩,⟨(R u49 Z2700 49),(R Z6736 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3794,(R (R (R (R Z7636 u41 41) u85 85) u89 89) u105 105),(R Z352 u67 67)⟩,⟨Z1369,Z4630,Z1369,Z1369⟩,⟨(R u48 Z2048 48),Z5758,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,Z6872,Z2985,Z2985⟩⟩,⟨⟨Z628,Z4034,(R Z7760 u118 118),Z628⟩,⟨(R u32 Z1522 32),Z4910,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6168,Z2315,Z2315⟩,⟨Z3125,Z7015,Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4234,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5230,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6535,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,(R (R Z7400 u82 82) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3637,(R (R Z7541 u82 82) u118 118),(R u65 Z227 65)⟩,⟨Z1201,Z4478,Z1201,Z1201⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨(R Z2759 u50 50),(R (R Z6795 u82 82) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z386,Z3849,(R (R (R Z7667 u41 41) u85 85) u105 105),Z386⟩,⟨(R u32 Z1418 32),Z4694,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5864,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3006,(R Z6941 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z667 u73 73),Z4080,(R (R Z7802 u41 41) u105 105),(R Z667 u73 73)⟩,⟨(R u96 Z1560 96),Z4945,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R (R Z6353 u82 82) u85 85),Z2348,Z2348⟩,⟨Z3165,(R (R Z7075 u41 41) u105 105),Z3165,Z3165⟩⟩,⟨⟨Z992,Z4288,Z992,Z992⟩,⟨(R Z1763 u66 66),Z5318,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2483 112),(R (R Z6575 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3395,(R Z7433 u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z283,Z3672,(R Z7570 u85 85),Z283⟩,⟨(R u96 Z1241 96),Z4530,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1975 u118 118),Z5617,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2865 u55 55),(R Z6813 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3874,(R Z7695 u89 89),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z4740,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2224 75),(R (R Z6001 u41 41) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3050 u115 115),Z6963,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z717,Z4126,(R Z7847 u118 118),Z717⟩,⟨(R u96 Z1601 96),Z5097,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z6400 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3210 u118 118),(R Z7110 u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1024,Z4334,Z1024,Z1024⟩,⟨Z1822,Z5389,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R (R (R Z6634 u41 41) u105 105) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z7460,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3741,(R Z7600 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨Z1307,Z4574,Z1307,Z1307⟩,⟨(R u119 Z2017 119),Z5720,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z6837 u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R Z590 u11 11),Z3982,(R Z7721 u89 89),(R Z590 u11 11)⟩,⟨Z1485,Z4804,Z1485,Z1485⟩,⟨(R u48 Z2260 48),Z6068,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,(R Z6984 u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u75 Z768 75),Z4178,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1639 32),Z5158,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2411 48),(R (R Z6474 u85 85) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7140 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1096,Z4384,Z1096,Z1096⟩,⟨Z1859,Z5438,Z1859,Z1859⟩,⟨Z2670,Z6704,Z2670,Z2670⟩,⟨Z3510,(R Z7491 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3596,(R (R Z7520 u82 82) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1160,Z4446,Z1160,Z1160⟩,⟨Z1920,Z5477,Z1920,Z1920⟩,⟨Z2736,Z6740,Z2736,Z2736⟩⟩,⟨⟨Z357,Z3817,(R (R Z7641 u85 85) u89 89),Z357⟩,⟨Z1378,Z4646,Z1378,Z1378⟩,⟨(R u112 Z2064 112),Z5782,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2990,(R Z6889 u85 85),Z2990,Z2990⟩⟩,⟨⟨(R u9 Z637 9),Z4050,(R (R Z7776 u41 41) u105 105),(R u9 Z637 9)⟩,⟨(R u32 Z1532 32),Z4915,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R Z6307 u89 89),Z2330,Z2330⟩,⟨Z3135,(R (R Z7020 u41 41) u105 105),Z3135,Z3135⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4250,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5265,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z6542 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3357,(R Z7410 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z247,Z3644,(R (R (R (R Z7547 u41 41) u82 82) u105 105) u118 118),Z247⟩,⟨(R u32 Z1210 32),Z4494,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1950,Z5508,Z1950,Z1950⟩,⟨(R u119 Z2822 119),(R (R (R Z6799 u41 41) u82 82) u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z398,Z3856,(R (R (R Z7672 u41 41) u85 85) u105 105),Z398⟩,⟨(R u32 Z1425 32),Z4710,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2178 74),Z5870,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3018,(R (R Z6948 u82 82) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R Z692 u10 10),Z4090,(R (R (R Z7818 u41 41) u105 105) u118 118),(R Z692 u10 10)⟩,⟨(R u32 Z1573 32),Z5055,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3176,(R (R Z7083 u82 82) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z999,Z4298,Z999,Z999⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5335,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2499 49),Z6592,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3433,(R (R (R Z7437 u41 41) u89 89) u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z293,Z3684,(R Z7580 u89 89),Z293⟩,⟨(R u96 Z1247 96),Z4542,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5631,Z1990,Z1990⟩,⟨(R u119 Z2876 119),(R Z6819 u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u75 Z545 75),Z3878,(R Z7703 u89 89),(R u75 Z545 75)⟩,⟨Z1466,Z4757,Z1466,Z1466⟩,⟨(R u75 Z2234 75),Z6008,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3075,Z6969,Z3075,Z3075⟩⟩,⟨⟨Z740,Z4140,Z740,Z740⟩,⟨(R u96 Z1605 96),Z5114,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R (R Z6422 u41 41) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3232 u55 55),(R Z7120 u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z1036 u82 82),Z4344,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1843,Z5410,Z1843,Z1843⟩,⟨Z2628,(R (R Z6643 u41 41) u105 105),Z2628,Z2628⟩,⟨Z3467,Z7466,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z329,Z3760,(R (R Z7612 u41 41) u105 105),Z329⟩,⟨Z1316,Z4586,Z1316,Z1316⟩,⟨(R u119 Z2022 119),Z5727,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2958,(R (R Z6849 u41 41) u105 105),Z2958,Z2958⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3994,Z7735,(R u75 (R u74 Z595 74) 75)⟩,⟨Z1490,Z4834,Z1490,Z1490⟩,⟨(R u112 Z2274 112),(R Z6081 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,(R Z6990 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4194,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5167,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z6493 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7152 u41 41) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1101,Z4398,Z1101,Z1101⟩,⟨Z1865,Z5446,Z1865,Z1865⟩,⟨Z2674,Z6718,Z2674,Z2674⟩,⟨Z3521,(R Z7498 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3616,(R (R (R Z7524 u41 41) u82 82) u105 105),Z187⟩,⟨Z1180,Z4456,Z1180,Z1180⟩,⟨Z1925,Z5483,Z1925,Z1925⟩,⟨Z2744,Z6745,Z2744,Z2744⟩⟩,⟨⟨Z375,Z3828,(R (R Z7647 u85 85) u118 118),Z375⟩,⟨(R u75 Z1394 75),Z4662,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2071 112),Z5800,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,(R Z6896 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z652,Z4058,(R (R Z7781 u41 41) u105 105),Z652⟩,⟨(R u96 Z1546 96),Z4923,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R Z6321 u41 41) u105 105),Z2337,Z2337⟩,⟨Z3147,Z7025,Z3147,Z3147⟩⟩,⟨⟨Z967,Z4266,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5287,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6549 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z267,Z3651,(R (R Z7552 u82 82) u118 118),Z267⟩,⟨(R u32 Z1218 32),Z4508,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1957,Z5537,Z1957,Z1957⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6805 u82 82),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z405,Z3861,(R (R Z7679 u85 85) u118 118),Z405⟩,⟨(R u32 Z1432 32),Z4722,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),Z5951,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3025 u51 51),(R (R (R Z6952 u41 41) u82 82) u105 105),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u74 Z702 74),Z4102,(R (R (R Z7824 u41 41) u105 105) u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1577 32),Z5072,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6373 u41 41) u82 82) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3182,(R Z7089 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z1008,Z4312,Z1008,Z1008⟩,⟨(R Z1812 u115 115),Z5365,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2509 113),(R (R Z6603 u41 41) u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7443 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3715,(R Z7585 u89 89),(R Z298 u66 66)⟩,⟨Z1258,Z4554,Z1258,Z1258⟩,⟨Z2004,Z5662,Z2004,Z2004⟩,⟨(R u49 Z2898 49),(R Z6823 u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3882,(R (R Z7707 u89 89) u118 118),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1476,Z4771,Z1476,Z1476⟩,⟨(R u48 Z2243 48),(R Z6045 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,(R Z6974 u85 85),Z3081,Z3081⟩⟩,⟨⟨Z748,Z4148,Z748,Z748⟩,⟨(R u32 Z1628 32),Z5139,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R Z6432 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3236 u55 55),(R Z7125 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1040,Z4354,Z1040,Z1040⟩,⟨Z1847,Z5420,Z1847,Z1847⟩,⟨Z2648,(R (R Z6647 u41 41) u105 105),Z2648,Z2648⟩,⟨Z3493,(R (R Z7471 u41 41) u105 105),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z336,Z3764,(R (R Z7617 u41 41) u105 105),Z336⟩,⟨Z1329,Z4598,Z1329,Z1329⟩,⟨(R u48 Z2032 48),Z5745,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2967 u50 50),Z6857,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u74 Z605 74),Z4010,Z7747,(R u74 Z605 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4868,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6100,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3111,(R Z6996 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4206,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5178,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z6507 u41 41) u89 89) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3320,(R (R Z7157 u41 41) u105 105),Z3320,Z3320⟩⟩,⟨⟨Z1108,Z4414,Z1108,Z1108⟩,⟨Z1869,Z5457,Z1869,Z1869⟩,⟨(R Z2678 u115 115),Z6722,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3540,(R (R Z7504 u82 82) u85 85),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3566,(R (R Z7511 u82 82) u85 85),Z141⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4432,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5469,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2688 49),Z6729,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z348 u67 67),Z3773,(R (R Z7633 u85 85) u89 89),(R Z348 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4614,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),Z5751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2982,(R (R Z6868 u41 41) u105 105),Z2982,Z2982⟩⟩,⟨⟨Z622,Z4022,(R (R Z7753 u41 41) u105 105),Z622⟩,⟨Z1519,Z4904,Z1519,Z1519⟩,⟨Z2304,Z6148,Z2304,Z2304⟩,⟨Z3118,(R (R Z7009 u41 41) u105 105),Z3118,Z3118⟩⟩,⟨⟨Z894,Z4222,Z894,Z894⟩,⟨(R u96 Z1654 96),Z5188,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6528 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3333,(R Z7164 u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3632,(R Z7533 u82 82),(R Z193 u66 66)⟩,⟨(R u119 Z1193 119),Z4468,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1932,Z5492,Z1932,Z1932⟩,⟨(R Z2755 u50 50),Z6787,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z382,Z3842,(R (R (R Z7660 u41 41) u85 85) u105 105),Z382⟩,⟨(R Z1408 u89 89),Z4682,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨Z2999,(R Z6935 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z660,Z4070,(R (R (R Z7798 u41 41) u105 105) u118 118),Z660⟩,⟨(R u96 Z1557 96),Z4933,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6340,Z2345,Z2345⟩,⟨Z3157,(R Z7070 u85 85),Z3157,Z3157⟩⟩,⟨⟨Z989,Z4280,Z989,Z989⟩,⟨(R Z1760 u66 66),Z5308,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2480 112),Z6569,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3390,(R (R (R Z7427 u41 41) u85 85) u105 105),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z276,Z3665,(R (R Z7567 u85 85) u89 89),Z276⟩,⟨(R u96 Z1235 96),Z4518,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R Z2861 u55 55),Z6810,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R u74 Z504 74),Z3868,(R Z7691 u89 89),(R u74 Z504 74)⟩,⟨(R u96 Z1450 96),Z4734,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5979,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R Z3046 u115 115),(R Z6958 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z714 74),Z4116,(R (R Z7832 u41 41) u105 105),(R u74 Z714 74)⟩,⟨(R u32 Z1582 32),Z5089,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R (R Z6381 u82 82) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3206 u118 118),Z7101,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1021,Z4326,Z1021,Z1021⟩,⟨Z1819,Z5382,Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6624,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,Z7452,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z310,Z3733,(R Z7592 u118 118),Z310⟩,⟨(R u9 Z1270 9),Z4566,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2014,Z5707,Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3974,(R (R (R Z7716 u41 41) u89 89) u105 105),(R (R Z586 u10 10) u11 11)⟩,⟨Z1482,Z4782,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R Z6059 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3093,(R Z6981 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4166,Z764,Z764⟩,⟨(R u32 Z1634 32),Z5146,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6466 u41 41) u85 85) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u119 Z3255 119),Z7137,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4370,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1856,Z5434,Z1856,Z1856⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3501,Z7487,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3589,(R (R Z7516 u82 82) u89 89),Z161⟩,⟨Z1148,Z4440,Z1148,Z1148⟩,⟨Z1906,Z5473,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6737 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z353,Z3799,(R (R Z7637 u85 85) u89 89),Z353⟩,⟨Z1371,Z4634,Z1371,Z1371⟩,⟨(R u48 Z2050 48),Z5759,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2986,Z6873,Z2986,Z2986⟩⟩,⟨⟨(R u9 Z630 9),Z4038,(R Z7762 u118 118),(R u9 Z630 9)⟩,⟨(R u32 Z1523 32),Z4911,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2318 u41 41),(R Z6293 u82 82),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3130,(R (R Z7016 u41 41) u105 105),Z3130,Z3130⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4238,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5260,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2464 48),Z6536,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3341,(R (R (R Z7404 u41 41) u82 82) u105 105),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3639,(R Z7544 u82 82),(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z4482,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1940,Z5502,Z1940,Z1940⟩,⟨(R u119 Z2815 119),(R Z6796 u82 82),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z389,Z3852,(R (R (R (R Z7668 u41 41) u85 85) u105 105) u118 118),Z389⟩,⟨(R u32 Z1419 32),Z4698,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),Z5866,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3009,Z6945,Z3009,Z3009⟩⟩,⟨⟨(R Z669 u73 73),Z4082,Z7806,(R Z669 u73 73)⟩,⟨(R u96 Z1561 96),Z4957,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R (R Z6355 u82 82) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3166,(R Z7077 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z993,Z4290,Z993,Z993⟩,⟨Z1765,Z5319,Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R (R Z6576 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3397,(R Z7434 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z287,Z3675,(R (R (R Z7571 u41 41) u85 85) u105 105),Z287⟩,⟨(R u96 Z1242 96),Z4534,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1976 u118 118),Z5620,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2866,Z6815,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3875,(R Z7696 u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z4752,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2225 75),(R (R Z6002 u41 41) u105 105),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3051 u115 115),(R (R Z6964 u41 41) u105 105),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z721,Z4130,Z721,Z721⟩,⟨(R u96 Z1602 96),Z5101,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z6402 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3211,(R (R (R Z7111 u41 41) u85 85) u105 105),Z3211,Z3211⟩⟩,⟨⟨Z1025,Z4336,Z1025,Z1025⟩,⟨Z1826,Z5392,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R (R (R Z6636 u41 41) u105 105) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R (R Z7461 u41 41) u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3756,Z7603,(R (R Z323 u3 3) u5 5)⟩,⟨Z1309,Z4576,Z1309,Z1309⟩,⟨(R u119 Z2019 119),Z5721,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2946,(R (R Z6841 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u10 10),Z3984,(R (R Z7726 u89 89) u118 118),(R Z591 u10 10)⟩,⟨Z1486,Z4812,Z1486,Z1486⟩,⟨(R u48 Z2261 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,(R (R (R Z6985 u41 41) u89 89) u105 105),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z769 75),Z4182,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1642 32),Z5160,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R (R Z6476 u85 85) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7143,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1098,Z4386,Z1098,Z1098⟩,⟨Z1860,Z5440,Z1860,Z1860⟩,⟨Z2671,Z6708,Z2671,Z2671⟩,⟨Z3515,(R (R (R Z7494 u41 41) u82 82) u105 105),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3613,(R (R Z7521 u82 82) u89 89),Z184⟩,⟨Z1162,Z4450,Z1162,Z1162⟩,⟨Z1922,Z5478,Z1922,Z1922⟩,⟨Z2737,(R (R Z6741 u41 41) u105 105),Z2737,Z2737⟩⟩,⟨⟨Z359,Z3823,(R (R Z7642 u85 85) u89 89),Z359⟩,⟨Z1382,Z4650,Z1382,Z1382⟩,⟨(R u112 Z2065 112),Z5784,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R Z6890 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z646,Z4052,(R (R (R Z7777 u41 41) u105 105) u118 118),Z646⟩,⟨(R u32 Z1533 32),Z4916,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6312,Z2331,Z2331⟩,⟨Z3141,(R (R Z7021 u41 41) u105 105),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4254,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R (R Z6543 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3359,(R Z7411 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z261,Z3645,(R (R (R Z7549 u41 41) u82 82) u105 105),Z261⟩,⟨(R u32 Z1212 32),Z4498,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,Z5516,Z1951,Z1951⟩,⟨(R u119 Z2823 119),(R Z6800 u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z401,Z3858,(R (R Z7673 u85 85) u118 118),Z401⟩,⟨(R u32 Z1426 32),Z4714,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z5871,Z2179,Z2179⟩,⟨(R Z3020 u51 51),(R Z6949 u82 82),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z694 u10 10),Z4092,(R (R Z7820 u41 41) u105 105),(R Z694 u10 10)⟩,⟨(R u32 Z1574 32),Z5062,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3179,(R Z7085 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z1001,Z4302,Z1001,Z1001⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5339,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6600,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3434,(R (R Z7439 u89 89) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3688,(R (R (R Z7581 u41 41) u89 89) u105 105),(R Z294 u66 66)⟩,⟨Z1250,Z4546,Z1250,Z1250⟩,⟨Z1992,Z5646,Z1992,Z1992⟩,⟨(R Z2892 u118 118),(R Z6820 u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3879,(R Z7704 u89 89),(R u75 Z548 75)⟩,⟨Z1471,Z4763,Z1471,Z1471⟩,⟨(R u75 Z2235 75),Z6023,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3077,(R (R Z6971 u85 85) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z745 u11 11),Z4142,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1606 96),Z5118,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2399,(R (R Z6424 u41 41) u105 105),Z2399,Z2399⟩,⟨(R Z3233 u55 55),(R (R (R Z7121 u41 41) u89 89) u105 105),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z1037 u82 82),Z4346,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1844,Z5411,Z1844,Z1844⟩,⟨Z2645,(R (R Z6644 u41 41) u105 105),Z2645,Z2645⟩,⟨Z3488,Z7467,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z330,Z3761,(R (R (R Z7613 u41 41) u105 105) u118 118),Z330⟩,⟨Z1322,Z4588,Z1322,Z1322⟩,⟨(R u119 Z2023 119),Z5733,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2959,Z6850,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z599 75),Z3998,(R Z7736 u118 118),(R u75 Z599 75)⟩,⟨Z1502,Z4850,Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R Z6084 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3106,(R Z6991 u89 89),Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5171,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z6501 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7153 u41 41) u105 105) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1102,Z4402,Z1102,Z1102⟩,⟨Z1866,Z5453,Z1866,Z1866⟩,⟨(R Z2675 u115 115),(R Z6719 u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3524,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3617,(R Z7525 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R u119 Z1181 119),Z4458,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1927,Z5484,Z1927,Z1927⟩,⟨Z2748,Z6747,Z2748,Z2748⟩⟩,⟨⟨Z377,Z3829,(R Z7651 u85 85),Z377⟩,⟨(R u75 Z1396 75),Z4666,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2073 112),Z5807,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,Z6898,Z2995,Z2995⟩⟩,⟨⟨Z653,Z4062,(R Z7782 u118 118),Z653⟩,⟨(R u96 Z1547 96),Z4924,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R (R Z6322 u41 41) u105 105),Z2341,Z2341⟩,⟨Z3152,(R Z7028 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R Z984 u115 115),Z4270,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5303,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6552 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3380,Z7422,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3656,(R Z7554 u82 82),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z4510,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,Z5558,Z1959,Z1959⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6806 u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3862,(R (R Z7681 u85 85) u118 118),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1440 96),Z4726,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u105 105),Z5956,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3031,(R Z6953 u82 82),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z703 74),Z4104,(R (R (R Z7825 u41 41) u105 105) u118 118),(R u74 Z703 74)⟩,⟨(R u32 Z1578 32),Z5073,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z6374 u41 41) u82 82) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3184,(R (R Z7090 u82 82) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z1010,Z4314,Z1010,Z1010⟩,⟨(R (R Z1814 u67 67) u115 115),Z5368,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2510 113),(R (R Z6604 u41 41) u105 105),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,Z7445,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3716,(R Z7586 u89 89),(R Z299 u66 66)⟩,⟨(R u9 Z1260 9),Z4556,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u119 Z2006 119),Z5679,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2902 49),(R Z6828 u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3883,(R Z7711 u89 89),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1477,Z4773,Z1477,Z1477⟩,⟨(R u48 Z2247 48),(R Z6048 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3082,(R (R (R Z6975 u41 41) u85 85) u105 105),Z3082,Z3082⟩⟩,⟨⟨(R Z749 u11 11),Z4150,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1629 32),Z5140,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z6448,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u119 Z3248 119),(R Z7127 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z1041 u82 82),Z4358,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1848,Z5422,Z1848,Z1848⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6648 u41 41) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3495,(R (R Z7472 u41 41) u105 105),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z340,Z3765,(R Z7618 u118 118),Z340⟩,⟨(R Z1330 u10 10),Z4602,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z5746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2968 u50 50),(R (R Z6863 u41 41) u105 105),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z606 74),Z4012,(R (R Z7748 u41 41) u105 105),(R u74 Z606 74)⟩,⟨(R Z1515 u89 89),Z4871,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6116 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3112,Z6998,Z3112,Z3112⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4210,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5183,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,(R Z7158 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z1112,Z4418,Z1112,Z1112⟩,⟨Z1870,Z5458,Z1870,Z1870⟩,⟨(R Z2679 u115 115),Z6723,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3543,(R (R (R (R Z7505 u41 41) u82 82) u85 85) u105 105),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41492 ok41492)
