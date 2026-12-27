import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s25377 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7379481334988652527632) (lf 1138823) (lf 1138823)) (node (lf 135802505322663) (lf 725157614727577612) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 91268994875406) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554745) (lf 137452242026566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7600842271574581174406) (lf 7600770212876601507868) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1564855) (lf 1098989370558283850) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029675162) (lf 882796790993436692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913)) (node (node (lf 8043618172539877081226) (lf 7822176178857304195102) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107668906183) (lf 945840589646282760) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7305658333195195957270) (lf 16577798375) (lf 16577798375)) (lf 3277139)) (node (node (lf 57727112241161) (lf 6863008546213539004462) (lf 57727112241161) (lf 57727112241161)) (node (lf 122609439662223) (lf 78074720927756) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 1044919782925025306) (lf 62129856946281) (lf 62129856946281)) (lf 878285499884830736))) (node (node (node (lf 13355835527) (lf 9298239956233342550032) (lf 13355835527) (lf 13355835527)) (node (lf 12416639145) (lf 88520752545812) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 882783596854001678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 134155988795496) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 9297933718055750565916) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564833) (lf 1044912086343319560) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 15838576660) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 34636696870935) (lf 7600878300367170224158) (lf 34636696870935) (lf 34636696870935)) (node (lf 113813212455051) (lf 13153894408) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835915977) (lf 1044917583901769750) (lf 136904835915977) (lf 136904835915977)) (lf 3195235)) (node (node (lf 12684992653) (lf 7896134305132256542774) (lf 12684992653) (lf 12684992653)) (node (lf 14027448525) (lf 1062926485121302540) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 1125984577426145306) (lf 16577880275) (lf 16577880275)) (lf 963877533244899358))) (node (node (node (lf 13624270987) (lf 6715371531134182948888) (lf 13624270987) (lf 13624270987)) (node (lf 1126004373065261210) (lf 1062938032812687382) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 1044913186258354190) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 909835981346619442) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118209782145171) (lf 7600896313666168111132) (lf 118209782145171) (lf 118209782145171)) (node (lf 112163609419970) (lf 1098956382188716040) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070879) (lf 107759522054164) (lf 14967070879) (lf 14967070879)) (lf 3522861)) (node (node (lf 8191210140627843104910) (lf 8043699237328807100446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121509793849541) (lf 7382384648) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255299691) (lf 909809595483504662) (lf 8255299691) (lf 8255299691)) (lf 3309935)) (node (node (lf 7583703087) (lf 7896161336625625464904) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 747674507313201164) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 9224254833649393369126) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1135017070347386952))) (node (node (node (lf 1171471) (lf 7896134288639582126104) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 15839010924) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 82470754238484) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 909835983762571334) (lf 1056893) (lf 1056893))) (node (node (lf 32437673631771) (lf 7822347314543632957468) (lf 32437673631771) (lf 32437673631771)) (node (lf 8486466157489772093634) (lf 10066509832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827025) (lf 127550731649044) (lf 1827025) (lf 1827025)) (lf 3260743)) (node (node (lf 1368103) (lf 8043618178033072422952) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 111058056986632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 91269800181786) (lf 139104127639725) (lf 139104127639725)) (lf 3449251)) (node (node (lf 168228903354419) (lf 88520081375240) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771155) (lf 9224254819355742208012) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775440055) (lf 108864805060676) (lf 136905775440055) (lf 136905775440055)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1597579) (lf 7379517363785671557136) (lf 1597579) (lf 1597579)) (node (lf 1107989974287310998) (lf 909815644810723340) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 9224119712466432475150) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933528) (lf 13556891722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 82209907429036952849055752) (lf 8855148809891132719132) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516157) (lf 1126029660020228204) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 1044926379994693652) (lf 8389369947) (lf 8389369947)) (lf 3211543)) (node (node (lf 33537051025421) (lf 9297915704756752678942) (lf 33537051025421) (lf 33537051025421)) (node (lf 972891882211819716) (lf 1107970178647539720) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781927) (lf 9224119716864478986262) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 12416524455) (lf 7600959373956556062766) (lf 12416524455) (lf 12416524455)) (node (lf 999913480378728590) (lf 7453124193896525578252) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 111225898279995991730552880) (lf 7748515301152875118618) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 954870333050617872))) (node (node (node (lf 891803995751956615) (lf 7600761203478323494936) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12416622745) (lf 10804936724) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 7305793436785970806798) (lf 1777753) (lf 1777753)) (node (lf 138004481663163) (lf 135255768875116) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 46732801187861) (lf 8043564128240474112028) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515697) (lf 1125976880843948040) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 16778215444) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 52231030431771) (lf 7600896314765679738910) (lf 52231030431771) (lf 52231030431771)) (node (lf 8043708269824413548682) (lf 15570108424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 1107967979624480790) (lf 136905372803241) (lf 136905372803241)) (lf 3342691)) (node (node (lf 1433647) (lf 9298239977124063477814) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1125976880844013580) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 127554489745446) (lf 68727597867061) (lf 68727597867061)) (lf 900827139535339566))) (node (node (node (lf 3020038157) (lf 9297942723055982067736) (lf 3020038157) (lf 3020038157)) (node (lf 4094124077) (lf 882794047985975322) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1107963581578461198) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 115456103563314) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7896026202252887867526) (lf 8855274910680699322396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 47834058006599) (lf 163848) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827023) (lf 909835981346619412) (lf 1827023) (lf 1827023)) (lf 3309875)) (node (node (lf 270365) (lf 8855392005370522796062) (lf 270365) (lf 270365)) (node (lf 121509793849485) (lf 891820483057057800) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726091) (lf 945838392502534166) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 7583703057) (lf 9298239987019668127816) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 108861046964236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982617780) (lf 1107976775717994534) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 963886881576763476))) (node (node (node (lf 43433863667727) (lf 9298113859841822457880) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 945863684692525124) (lf 1564735) (lf 1564735)) (node (lf 138003542139035) (lf 747682203089190932) (lf 138003542139035) (lf 138003542139035)) (node (lf 3219847) (lf 1062960570116702282) (lf 3219847) (lf 3219847))) (node (node (lf 1270064576834273307) (lf 8855392004271011168284) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8486466157489704943750) (lf 945838390622994440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 135247849963540) (lf 1810593) (lf 1810593)) (lf 3490121)) (node (node (lf 161631833538599) (lf 8855337967672552390696) (lf 161631833538599) (lf 161631833538599)) (node (lf 52232104534031) (lf 115456103563272) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 747682207921127450) (lf 132507057627309) (lf 132507057627309)) (lf 3219847)) (node (node (lf 64324987412501) (lf 91270269943816) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 9529622542) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 129755526299716) (lf 16577781943) (lf 16577781943)) (lf 8043483056850111528976)))) (node (node (node (node (lf 172041) (lf 7822320286348798918672) (lf 172041) (lf 172041)) (node (lf 3825655849) (lf 10805690382) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 111060204470286) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 127557442535506) (lf 2056315) (lf 2056315))) (node (node (lf 936845490254913678) (lf 7379454319987958022172) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 499761) (lf 639588113840177160) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1107976775717404692) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 121506572230797) (lf 7379481342685233922078) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044953874766045380) (lf 891803990382395400) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642281) (lf 111060741341206) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 15637815465) (lf 9298086850338686091310) (lf 15637815465) (lf 15637815465)) (node (lf 5436465229) (lf 9076437672385918910476) (lf 5436465229) (lf 5436465229)) (node (lf 132506990739632) (lf 8707809043382299934746) (lf 132506990739632) (lf 132506990739632)) (lf 1135014318682636312))) (node (node (node (lf 22541666230281) (lf 6198817661073102192664) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 115459526115348) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 9002893891570336563214) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366109) (lf 16778215534) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47830836387863) (lf 8043591149838238384156) (lf 47830836387863) (lf 47830836387863)) (node (lf 1614019) (lf 9529573384) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 127550328553492) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 105014032031887) (lf 8855274911780210950174) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679437) (lf 16509747208) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465768) (lf 7748524306153106620438) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309929)) (node (node (lf 855780697969049742) (lf 8043708259921224646714) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 7748308127873434304524) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 137450094542886) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 918841538850160698))) (node (node (node (lf 112711552835723) (lf 8043618169236979400728) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 88521021702170) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 10066509844) (lf 52232909905947) (lf 52232909905947)) (node (lf 16846348511) (lf 137447141654578) (lf 16846348511) (lf 16846348511))) (node (node (lf 84628054252200188107210772) (lf 7822320292945868685340) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179226167328839) (lf 115454224007176) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 1062960569982205972) (lf 778329) (lf 778329)) (lf 3440961)) (node (node (lf 1319069) (lf 9298140884738121613342) (lf 1319069) (lf 1319069)) (node (lf 130306155323533) (lf 107759522054152) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 1062931982814380054) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 16174686383) (lf 8855401042256591503444) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 9396142092) (lf 51132995625029) (lf 51132995625029)) (node (lf 205616728432694) (lf 13556596786) (lf 205616728432694) (lf 205616728432694)) (lf 5829855753602429288464))) (node (node (node (lf 96217938911371) (lf 6198817663272125448220) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228309023) (lf 1098986072023400516) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 891797393312530452) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391749) (lf 1126029657402884204) (lf 3391749) (lf 3391749))) (node (node (lf 120407060603019) (lf 8855419025868775440412) (lf 120407060603019) (lf 120407060603019)) (node (lf 57729259986953) (lf 1098960780235292680) (lf 57729259986953) (lf 57729259986953)) (node (lf 999920078052524192) (lf 693636809342795798) (lf 999920078052524192) (lf 999920078052524192)) (lf 3260747)) (node (node (lf 100617059360903) (lf 8855364989270316662824) (lf 100617059360903) (lf 100617059360903)) (node (lf 61029271330831) (lf 1099008059235991560) (lf 61029271330831) (lf 61029271330831)) (node (lf 1080994218401956012) (lf 108861986488346) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375485)) (node (node (lf 1499191) (lf 107762944606216) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 909805195020632078) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 137452107808836) (lf 2039929) (lf 2039929)) (lf 6862900443329807499280)))) (node (node (node (node (lf 565269) (lf 9298086833846011674640) (lf 565269) (lf 565269)) (node (lf 3825541145) (lf 1044923633766301710) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 9530359822) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599027) (lf 135254024044626) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 8043537106642709839900) (lf 14161240211) (lf 14161240211)) (node (lf 96718788214909369626001440) (lf 9395339272) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 13288128532) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 8117414157133615939724) (lf 7822230222052832739358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1486246157188956235) (lf 1098969576328445960) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621357445551554600) (lf 10067230742) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490145)) (node (node (lf 11068532865974057410572) (lf 8043618184630142189620) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436448785) (lf 882782497342128140) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 9076843004048964386842) (lf 16577896691) (lf 16577896691)) (lf 981891931620196380))) (node (node (node (lf 9597722763) (lf 7822131139562495524888) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393243) (lf 135250735710228) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 8707773007988211138574) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 891820483057057842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047977422454807) (lf 8855256896282189807644) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1613893) (lf 909805195020582920) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 135247849472020) (lf 6375989279) (lf 6375989279)) (lf 3506473)) (node (node (lf 122606218043535) (lf 7822320294045380313118) (lf 122606218043535) (lf 122606218043535)) (node (lf 100344827939109294114897932) (lf 111055640870920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 9002902903167637831702) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 855780697969049742) (lf 9298140900131284402234) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505580115) (lf 9076473701182937939980) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 8560172046994641551398) (lf 139104933028053) (lf 139104933028053)) (lf 1135014320964337722))) (node (node (node (lf 918820095555379338) (lf 7896107267041817853976) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685107381) (lf 882796797234806822) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 909809593067159572) (lf 50033349713947) (lf 50033349713947)) (node (lf 16779231454) (lf 9003056050843736145988) (lf 16779231454) (lf 16779231454))) (node (node (lf 118757994471574) (lf 9298059818845317169180) (lf 118757994471574) (lf 118757994471574)) (node (lf 127008023060679) (lf 134148203380744) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056849) (lf 1044950569250865172) (lf 1056849) (lf 1056849)) (lf 3547567)) (node (node (lf 12081004712) (lf 7600842277067709333544) (lf 12081004712) (lf 12081004712)) (node (lf 130306960629901) (lf 909835981346619400) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429734148749316948012) (lf 1107967979624972310) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277175)) (node (node (lf 11879653521) (lf 10805583880) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 882782497342373900) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538359) (lf 901170) (lf 136905775538359) (lf 136905775538359)) (lf 7600743184681767469072))) (node (node (node (lf 6420178585566483398790) (lf 6715326497336932417564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819325087) (lf 108862456578118) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 84669777526804) (lf 138003407855771) (lf 138003407855771)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 6420223629252828135454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912455614661) (lf 10334978056) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 693636813369327638) (lf 1892547) (lf 1892547)) (lf 3490125)) (node (node (lf 1035923583082487942) (lf 8855401018067335692328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858267791) (lf 135247849963528) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648379043718709326) (lf 134150754304026) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 3473789)) (node (node (lf 65424633159703) (lf 115459526115336) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 82472901722126) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 129755660517446) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7600815242275805528080))))) (node (node (node (node (node (lf 1204359) (lf 7600842263873569800208) (lf 1204359) (lf 1204359)) (node (lf 135801968320663) (lf 88520081440780) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 747675606824828942) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 115462277578826) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7600842271574514024582) (lf 7822131141761518780444) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819226783) (lf 1107996569813041226) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 891803990382395412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 15944730714125) (lf 7895963155152276619294) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035269) (lf 1044919782924828680) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 7748380190965030502422) (lf 15638257863) (lf 15638257863)) (lf 3293523)) (node (node (lf 89464347826477860678582280) (lf 7379517380278345973806) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 999913480378728646) (lf 639588116256112652) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129722695761) (lf 1062934181702942746) (lf 62129722695761) (lf 62129722695761)) (lf 878287698908119056))) (node (node (node (lf 11208417415) (lf 5829873772398985314328) (lf 11208417415) (lf 11208417415)) (node (lf 12416639129) (lf 88521021014036) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 909805195020877838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16846250171) (lf 135255500439656) (lf 16846250171) (lf 16846250171))) (node (node (lf 3556974613) (lf 6862972507520915324956) (lf 3556974613) (lf 3556974613)) (node (lf 1548473) (lf 76973196017672) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 901140) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 52228882915351) (lf 8043600158137004769310) (lf 52228882915351) (lf 52228882915351)) (node (lf 129207314784459) (lf 13288128520) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915945) (lf 1062931982679687190) (lf 136904835915945) (lf 136904835915945)) (lf 3228003)) (node (node (lf 15906349229) (lf 9298086854736732602422) (lf 15906349229) (lf 15906349229)) (node (lf 14027448521) (lf 76973196083212) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 11140481062) (lf 16846315731) (lf 16846315731)) (lf 981891931754414110))) (node (node (node (lf 13624369291) (lf 7379454317788934766616) (lf 13624369291) (lf 13624369291)) (node (lf 137451571470490) (lf 88520753266710) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 9076842997451894620174) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 945864778902454322) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6715326495144419672198) (lf 7822257242551085383708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 116561655931074) (lf 1107963581577674760) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038159) (lf 1098986069003108372) (lf 14967038159) (lf 14967038159)) (lf 3162419)) (node (node (lf 8191210140627843072142) (lf 7896134291938117009438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130305886871749) (lf 134148203626504) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 9076707893861119770646) (lf 7449960523) (lf 7449960523)) (lf 3375473)) (node (node (lf 3288702993) (lf 8855392028460266979400) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 7231871351402665394188) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 891803993067012134) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 963882483530252364))) (node (node (node (lf 25840603766799) (lf 8855364980474223640600) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 1319022) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 1098960780235292692) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 9002920943954426413126) (lf 1056889) (lf 1056889))) (node (node (lf 50029859676187) (lf 8043708243428550230044) (lf 50029859676187) (lf 50029859676187)) (node (lf 7896134315035445444742) (lf 82466727706632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 1126027458379579412) (lf 1826977) (lf 1826977)) (lf 3293511)) (node (node (lf 30239724216359) (lf 7600959370658021179432) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1107996566926999560) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 747682203894595610) (lf 130307900154029) (lf 130307900154029)) (lf 3506553)) (node (node (lf 168229171789875) (lf 88520215609352) (lf 168229171789875) (lf 168229171789875)) (node (lf 121510330785989) (lf 9076707888363561631756) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 111063828348996) (lf 136905775308983) (lf 136905775308983)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1597587) (lf 9297978747454954586128) (lf 1597587) (lf 1597587)) (node (lf 1107986675685179542) (lf 1098966829160628236) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631495) (lf 9529868302) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521802424) (lf 134153975529546) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 97316511015053) (lf 9150296715071022415900) (lf 97316511015053) (lf 97316511015053)) (node (lf 516153) (lf 134151224066158) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1062940778772611092) (lf 6241869853) (lf 6241869853)) (lf 3277079)) (node (node (lf 51129237069837) (lf 6862963501421172195358) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044949476249747652) (lf 11140382728) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 10066739222) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 15637749927) (lf 7822320302841473335342) (lf 15637749927) (lf 15637749927)) (node (lf 999913480378695822) (lf 7748272099076415275020) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279994892218925104) (lf 8560181047596826542106) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 963877532305375248))) (node (node (node (lf 1677860873) (lf 7822122132363240767512) (lf 1677860873) (lf 1677860873)) (node (lf 16711622837) (lf 107762944606228) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 7453367389375915655182) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 137454792163436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704687637) (lf 9297942725255005323292) (lf 5704687637) (lf 5704687637)) (node (lf 1515681) (lf 78066667864072) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 107756703334420) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 86441664369572614550765582) (lf 7822257243650597011486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634004080183119200394) (lf 15838576648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 1125982378402398230) (lf 132506789159081) (lf 132506789159081)) (lf 3178857)) (node (node (lf 61026049777679) (lf 9298276005921082507318) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 6124994649384040972300) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 129753513033766) (lf 66528305913909) (lf 66528305913909)) (lf 1135014320159031342))) (node (node (node (lf 24740957921293) (lf 7822230218754297856024) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 891801247240732698) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9224480000436622770190) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054572732) (lf 1098993765584617522) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7896026205551489900678) (lf 9150422815860589019164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1468220762757857351) (lf 3355607048) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 108859033698324) (lf 14966972575) (lf 14966972575)) (lf 3326259)) (node (node (lf 270361) (lf 8043744273325080887326) (lf 270361) (lf 270361)) (node (lf 130305886871693) (lf 909834881834975240) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250187) (lf 9002956946363166375958) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 11879702701) (lf 9298113888429124780108) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 111060070252556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 1125991174495911974) (lf 2023543) (lf 2023543)) (lf 1135023667417153620))) (node (node (node (lf 1216014783430770703) (lf 8855401009271242670104) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341815) (lf 1044942876494856260) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 10334978068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 9224434997425697816650) (lf 3252619) (lf 3252619))) (node (node (lf 1270064576834289691) (lf 9298113862040845713436) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1646665) (lf 1044917583901540360) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 1126034055449444372) (lf 1777873) (lf 1777873)) (lf 3162443)) (node (node (lf 100617059377319) (lf 9298059825442386935848) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 127550731649032) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 9076545766473557393434) (lf 139104127393965) (lf 139104127393965)) (lf 3244411)) (node (node (lf 16443187381) (lf 1318920) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206597) (lf 78068681179150) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 13154238532) (lf 16577650871) (lf 16577650871)) (lf 8855139796094808195088)))) (node (node (node (node (lf 565257) (lf 7896107262643771342864) (lf 565257) (lf 565257)) (node (lf 3825655833) (lf 882794047180668942) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 115458251046926) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702428837122228282) (lf 129756465823826) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 936845490254913676) (lf 7600815248872875294748) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 466993) (lf 76967156219912) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 1125991174495322132) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 121508719730843) (lf 7600842271570151194654) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 909818389160312840) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 115458787917846) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 15637881001) (lf 9298113871936450363438) (lf 15637881001) (lf 15637881001)) (node (lf 5436465225) (lf 747674506507747340) (lf 5436465225) (lf 5436465225)) (node (lf 132506990543024) (lf 945840591525789722) (lf 132506990543024) (lf 132506990543024)) (lf 878288799225069596))) (node (node (node (lf 40133852274697) (lf 6420178589958019465240) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 127554154201108) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9076680867865308987406) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 135256305746036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 47832447000599) (lf 6863008536317934354460) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630403) (lf 78068681129992) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 129749620244500) (lf 6376087583) (lf 6376087583)) (lf 3326247)) (node (node (lf 122606218076303) (lf 9150422816960100646942) (lf 122606218076303) (lf 122606218076303)) (node (lf 59928551710789) (lf 16778215432) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110232232) (lf 8560181045397803286550) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342697)) (node (node (lf 104465417232550) (lf 8043735281518988918842) (lf 104465417232550) (lf 104465417232550)) (node (lf 16174948497) (lf 8559964867118130970636) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 882796790993535014) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 927848738104918074))) (node (node (node (lf 112711552868493) (lf 8855274908481676066840) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 1098966830100152346) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 82466727706644) (lf 52232909840411) (lf 52232909840411)) (node (lf 16846348479) (lf 1108019656671526962) (lf 16846348479) (lf 16846348479))) (node (node (lf 84628054252200188107210760) (lf 7896107269240841109532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393167559) (lf 127550328307720) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 111058056986644) (lf 761945) (lf 761945)) (lf 3473729)) (node (node (lf 1319065) (lf 9298239963929923944478) (lf 1319065) (lf 1319065)) (node (lf 130306960629957) (lf 1098986069003108360) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 9003074039953478221846) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 11879686313) (lf 9298239993616737894484) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 134149814779916) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 14093533234) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6420151563962208682000))) (node (node (node (lf 113810124955787) (lf 6346391615862070296604) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228243487) (lf 1107993271278157892) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 909811792090447892) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 102815008776331) (lf 9150566931048665137180) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729259970569) (lf 1107967979624251400) (lf 57729259970569) (lf 57729259970569)) (node (lf 2900074) (lf 7231817313704694988822) (lf 2900074) (lf 2900074)) (lf 3293515)) (node (node (lf 127005875364007) (lf 9298086847040151207976) (lf 127005875364007) (lf 127005875364007)) (node (lf 100948774286038799349235726) (lf 1108015258624950280) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 127553684439066) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 30239992635415) (lf 107760797122568) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716100) (lf 78072707710990) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393833) (lf 111063962566726) (lf 66528440393833) (lf 66528440393833)) (lf 7379409277394614468624)))) (node (node (node (node (lf 1170973287853948936) (lf 8855391997673941401616) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 8120639529) (lf 1062938032275816462) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 134149948997646) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 137453047332946) (lf 16980599019) (lf 16980599019))) (node (node (lf 115459056910483) (lf 9297915703657241051164) (lf 115459056910483) (lf 115459056910483)) (node (lf 1564861) (lf 76969169485832) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 13556596756) (lf 14832853197) (lf 14832853197)) (lf 3244315)) (node (node (lf 990895282853224588) (lf 8043591150937750011934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486246157188972619) (lf 1107976775717404680) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361843598065704) (lf 134150485868566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3514795)) (node (node (lf 11068532865974057410572) (lf 8855392017465150701620) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965257) (lf 891789696731086860) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 1062934181837635610) (lf 16846332147) (lf 16846332147)) (lf 1135014318951071772))) (node (node (node (lf 10403029131) (lf 7895918115857467949080) (lf 10403029131) (lf 10403029131)) (node (lf 138001528610971) (lf 725164212468531222) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 9224281842053018107918) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 909834881834975282) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033067543) (lf 9297978754052024352796) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 5167980613) (lf 945833992576417800) (lf 5167980613) (lf 5167980613)) (node (lf 14967070935) (lf 137447141163028) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 122608365592727) (lf 8043681222930297585694) (lf 122608365592727) (lf 122608365592727)) (node (lf 114912724082885) (lf 115454224252936) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 9076689879462610255894) (lf 7449976939) (lf 7449976939)) (lf 3211631)) (node (node (lf 104465350049934) (lf 7822347338732888768584) (lf 104465350049934) (lf 104465350049934)) (node (lf 185823505596499) (lf 6125012663782550487052) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 882796793812254758) (lf 139104933028021) (lf 139104933028021)) (lf 927851487487967304))) (node (node (node (lf 918828891648401546) (lf 8855337958876459368472) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685107373) (lf 13288874054) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 945838390622994452) (lf 67626072694811) (lf 67626072694811)) (node (lf 137455464071358) (lf 9224434994127162933316) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 972878685320454294) (lf 7822338307344378200092) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 118210990497927) (lf 135247849226248) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194915959185433296928) (lf 1062964968028782612) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 1409192) (lf 7822203205952626606120) (lf 1409192) (lf 1409192)) (node (lf 8707854109071898132676) (lf 108859033698312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845393964) (lf 1125982378402889750) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342711)) (node (node (lf 16174686377) (lf 88520082333708) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 1044912086343630860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 16375513138) (lf 16712130791) (lf 16712130791)) (lf 7822104113566684741648))) (node (node (node (lf 7600770206283894702214) (lf 6862900449926877265948) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564859) (lf 1098987171535028294) (lf 1564859) (lf 1564859)) (node (lf 138003407790235) (lf 1107970178647539732) (lf 138003407790235) (lf 138003407790235)) (lf 3211535)) (node (node (lf 8043618172539944263826) (lf 6715371534432717832222) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 119310502125765) (lf 84665750994952) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 9002704744784033169430) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 1035927981128999046) (lf 9298122875837170237480) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 122609439695047) (lf 1126034055449444360) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503521126143666798638) (lf 135250265948186) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3506557)) (node (node (lf 101717107859607) (lf 127554154201096) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 7453160223793056235534) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 13288456262) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7895963147455695224848))))) (node (node (node (node (node (lf 1597575) (lf 8855220860888101011472) (lf 1597575) (lf 1597575)) (node (lf 855785096552431766) (lf 747686058225090572) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415303) (lf 8707610878401625505806) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 127556905664586) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072140) (lf 7895918118056491204636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564847) (lf 1126027460996972648) (lf 1564847) (lf 1564847)) (node (lf 6241869909) (lf 909818389160312852) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 33537051025429) (lf 8043537107742221467678) (lf 33537051025429) (lf 33537051025429)) (node (lf 128107668906181) (lf 1062934181702746120) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 747680008897871894) (lf 15638257831) (lf 15638257831)) (lf 3342675)) (node (node (lf 10920940896786848227336) (lf 7600878309163263246382) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8191291231262545068174) (lf 7231763265011608305676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 84669777723418) (lf 62129722695729) (lf 62129722695729)) (lf 878288798419763216))) (node (node (node (lf 13355901063) (lf 6715317487938654404632) (lf 13355901063) (lf 13355901063)) (node (lf 16711622839) (lf 91270269943828) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1044913185855258638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 15838593132) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 7600842270470639566876) (lf 5704458261) (lf 5704458261)) (node (lf 1548465) (lf 1098955282677071880) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 16375513108) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 34636696870927) (lf 7379535385880762466334) (lf 34636696870927) (lf 34636696870927)) (node (lf 129207314800843) (lf 13556596744) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608430249) (lf 82470754467862) (lf 128108608430249) (lf 128108608430249)) (lf 3260771)) (node (node (lf 15906218125) (lf 8855392018564662329398) (lf 15906218125) (lf 15906218125)) (node (lf 16174948559) (lf 1098955282677137420) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 107763280150566) (lf 2007157) (lf 2007157)) (lf 900827139132686376))) (node (node (node (lf 909811796654784651) (lf 7895963151853741735960) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 137451705688218) (lf 1098966829831716886) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 9076861011850404134926) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 1044950569250865202) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7895918115861830975622) (lf 7896044218846057807900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 116561924366530) (lf 1125977980355592200) (lf 116561924366530) (lf 116561924366530)) (node (lf 1827031) (lf 1107993268392067092) (lf 1827031) (lf 1827031)) (lf 3195187)) (node (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 135247849472008) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266891) (lf 8560235088593331830806) (lf 8255266891) (lf 8255266891)) (lf 3408241)) (node (node (lf 3288670225) (lf 9298113886230101524552) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 9395650572) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004367540) (lf 909818391576526886) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1135019269370642508))) (node (node (node (lf 43432789811215) (lf 7896161310237346398232) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 891820489163980868) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 1107967979624251412) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 9076707920249398837318) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 8855364982673246896156) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486430125394151096454) (lf 882787994900283400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 1108015258624950292) (lf 1810649) (lf 1810649)) (lf 3342663)) (node (node (lf 161631296618535) (lf 7822320299542938452008) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028197556295) (lf 1044950569250865160) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 7231871359099246788634) (lf 139104396091597) (lf 139104396091597)) (lf 3539321)) (node (node (lf 168229171806259) (lf 10804690952) (lf 168229171806259) (lf 168229171806259)) (node (lf 134705007206611) (lf 675618010907705358) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 115461874925636) (lf 16577880279) (lf 16577880279)) (lf 6862891436130552741904)))) (node (node (node (node (lf 106662426919046) (lf 8043618164838932889616) (lf 106662426919046) (lf 106662426919046)) (node (lf 9076653869361651826838) (lf 88520215658510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 107761669537806) (lf 135804653068499) (lf 135804653068499)) (node (lf 1121531562716496056) (lf 135253487173706) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 114908697059469) (lf 9297870667660967264284) (lf 114908697059469) (lf 114908697059469)) (node (lf 516145) (lf 135250735710318) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 91266847391764) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 85837127663781805736280076) (lf 8043555122140730982430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044953874296258756) (lf 91262820859912) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 128104984289447) (lf 8855337970971087274030) (lf 128104984289447) (lf 128104984289447)) (node (lf 999912930287337614) (lf 8559928838321111941132) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057856721) (lf 9002902905366661087258) (lf 132507057856721) (lf 132507057856721)) (lf 878304192119652376))) (node (node (node (lf 4899151881) (lf 7895909108658213191704) (lf 4899151881) (lf 4899151881)) (node (lf 12416524441) (lf 108862456250388) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 8560172033800502018062) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 16375513198) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 6862999529118679597084) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 675618010907656200) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 108856349179924) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 87421577519247) (lf 7896044219945569435678) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634058123378647646346) (lf 901128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835670185) (lf 7748515298953851863062) (lf 136904835670185) (lf 136904835670185)) (lf 3211625)) (node (node (lf 97318524477583) (lf 8043681238323460374586) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 82472767504396) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 11140972582) (lf 68727329169461) (lf 68727329169461)) (lf 1135014320695902262))) (node (node (node (lf 42333143965709) (lf 9297978751853001097240) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 1044923634571608090) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 693636807732150292) (lf 1794139) (lf 1794139)) (node (lf 1139548160517701820) (lf 1108013059601662002) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026205551422750854) (lf 9297996768450533867548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 179225630408775) (lf 107756703088648) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826975) (lf 945866977925742612) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 270353) (lf 8855419026968287068190) (lf 270353) (lf 270353)) (node (lf 130306155323589) (lf 1044942872669356040) (lf 130306155323589) (lf 130306155323589)) (node (lf 137454793089226) (lf 9003056025554968707094) (lf 137454793089226) (lf 137454793089226)) (lf 3539313)) (node (node (lf 11879702697) (lf 8855392031758801862734) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 115458116829196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 13153894450) (lf 66528440148023) (lf 66528440148023)) (lf 1135024766928781398))) (node (node (node (lf 113809185431687) (lf 9298122867041077215256) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228341807) (lf 1062957275004371012) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 84665750994964) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 9224471026222716846154) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 8043744272225569259548) (lf 120407194837147) (lf 120407194837147)) (node (lf 57729259987013) (lf 1062931982679457800) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 6125012669280108625942) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 96218610196615) (lf 7822347321140702724136) (lf 96218610196615) (lf 96218610196615)) (node (lf 52232104501263) (lf 1108013059601661960) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063399416012) (lf 10335174682) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3277179)) (node (node (lf 16443220149) (lf 10804936712) (lf 16443220149) (lf 16443220149)) (node (lf 9003002018649834406084) (lf 882783596853755918) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805189939383) (lf 134153572876356) (lf 135805189939383) (lf 135805189939383)) (lf 9297861653864642740240)))) (node (node (node (node (lf 172045) (lf 8855337954478412857360) (lf 172045) (lf 172045)) (node (lf 3825639449) (lf 891801246435426318) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 127552879132686) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946297033705294348346) (lf 14093762642) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10403111059) (lf 7822176177757792567324) (lf 10403111059) (lf 10403111059)) (node (lf 1056825) (lf 693631310173929480) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 409620) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 846764701413228684) (lf 8043564129339985739806) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12175328519692063703115) (lf 945847186716147720) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361844068098120) (lf 127553416003606) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3440993)) (node (node (lf 1044936280432255142) (lf 9298122879135705120814) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7583965263) (lf 9395404812) (lf 7583965263) (lf 7583965263)) (node (lf 132506722107568) (lf 9002956948562189631514) (lf 132506722107568) (lf 132506722107568)) (lf 878304192388087836))) (node (node (node (lf 40134926016521) (lf 6862900447727854010392) (lf 40134926016521) (lf 40134926016521)) (node (lf 67624193450011) (lf 10805428244) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 9224254820455253835790) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 137455329034356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447049751) (lf 7896026204447548293148) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 882783596853706760) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 7382384660) (lf 6376054863) (lf 6376054863)) (lf 3424553)) (node (node (lf 122608365592731) (lf 9297996769550045495326) (lf 122608365592731) (lf 122608365592731)) (node (lf 59928551710733) (lf 107756703334408) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129196200) (lf 8707754997987748134934) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178861)) (node (node (lf 96768768655502) (lf 8855419042361449857082) (lf 96768768655502) (lf 96768768655502)) (node (lf 1728595) (lf 8707538819708075819020) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 891803990382493734) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 963877535123947578))) (node (node (node (lf 112711552966797) (lf 7600959361861928157208) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 1107974029354909722) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 882787994900283412) (lf 67626341195803) (lf 67626341195803)) (node (lf 16846151871) (lf 891820485741428804) (lf 16846151871) (lf 16846151871))) (node (node (lf 84628054252200188107194376) (lf 8043681221830785957916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127007486189767) (lf 129749619998728) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 1107996566926999572) (lf 761937) (lf 761937)) (lf 3506497)) (node (node (lf 1319057) (lf 6715398561528040243240) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 1107993268392067080) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 9076861016248450646038) (lf 68726792233005) (lf 68726792233005)) (lf 3211639)) (node (node (lf 11879686289) (lf 9298239994716249522262) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 135249326424076) (lf 46734814781461) (lf 46734814781461)) (node (lf 205616661053494) (lf 15570108466) (lf 205616661053494) (lf 205616661053494)) (lf 6715299469142098378768))) (node (node (node (lf 113811198697611) (lf 6420178592157042720796) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819325111) (lf 909835987185123398) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 1044919782924828692) (lf 138003407855819) (lf 138003407855819)) (lf 3482023)) (node (node (lf 120407194820747) (lf 9298140883638609985564) (lf 120407194820747) (lf 120407194820747)) (node (lf 99135754527527676485877768) (lf 1125982378402168840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 8559982887014198624278) (lf 1925351) (lf 1925351)) (lf 3342667)) (node (node (lf 819750800968704134) (lf 8855392010868080934952) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858300615) (lf 1126029657402867720) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399170220) (lf 129752707727386) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3416479)) (node (node (lf 65424633258023) (lf 108862456250376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1098956382188765198) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 115462009143366) (lf 66528440295513) (lf 66528440295513)) (lf 8043492064049366286352)))) (node (node (node (node (lf 10134610055) (lf 9298113855443775946768) (lf 10134610055) (lf 10134610055)) (node (lf 8120639513) (lf 88520216395790) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 135249460641806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067229403) (lf 129757942218856) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1946361877) (lf 6862963500321660567580) (lf 1946361877) (lf 1946361877)) (node (lf 1564857) (lf 882782497342062600) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 14093533204) (lf 16980353243) (lf 16980353243)) (lf 3277083)) (node (node (lf 1302559) (lf 6863008537417445982238) (lf 1302559) (lf 1302559)) (node (lf 120410416455883) (lf 1125991174495322120) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404873) (lf 135249997512726) (lf 132506789404873) (lf 132506789404873)) (lf 3539297)) (node (node (lf 11879686285) (lf 8043618185729653817398) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 945832893064839180) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 9003074042152501477402) (lf 16443662547) (lf 16443662547)) (lf 878304192522305566))) (node (node (node (lf 13624254603) (lf 8043492068447412797464) (lf 13624254603) (lf 13624254603)) (node (lf 104466222637210) (lf 10805755926) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 8560235084195285319694) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 107759522054194) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1252047979033116695) (lf 7379535384781250838556) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 117111747322053) (lf 1044913185854963720) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 909834881834975252) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 8191075032088930599054) (lf 8855337962174994251806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130306155323595) (lf 127550328553480) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255283307) (lf 8560199059796312801302) (lf 8255283307) (lf 8255283307)) (lf 3244399)) (node (node (lf 3288719401) (lf 8855365006862502707272) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 84671790792716) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9002893904764476096550) (lf 136905641074869) (lf 136905641074869)) (lf 963880284506996808))) (node (node (node (lf 918828892453707914) (lf 9298059816646293913624) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058221) (lf 13557309514) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1044917583901540372) (lf 67626072629275) (lf 67626072629275)) (node (lf 16779034814) (lf 8560199086184591867974) (lf 16779034814) (lf 16779034814))) (node (node (lf 118759605141657) (lf 8043699236229295472668) (lf 118759605141657) (lf 118759605141657)) (node (lf 127008023109831) (lf 137447140917256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827037) (lf 115456103563284) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 1474728) (lf 9297942731852075089960) (lf 1474728) (lf 1474728)) (node (lf 8117504253868195217548) (lf 945866977925742600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 9076897045045469675542) (lf 132507057873101) (lf 132507057873101)) (lf 3375481)) (node (node (lf 16174686353) (lf 134151224172660) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 1098955282677383180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 16509747250) (lf 16712130775) (lf 16712130775)) (lf 7895891089861657165840))) (node (node (node (lf 7600842263877932630150) (lf 7379409283991684235292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292335) (lf 945866983227408458) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 11140382740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 6862945487022662680606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128106595147973) (lf 882790193923571720) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 9076491721079005593622) (lf 1925315) (lf 1925315)) (lf 3195219)) (node (node (lf 1035927981531652230) (lf 9298239969427482083368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 639588114242846732) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648378493627121710) (lf 137449289236506) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3539325)) (node (node (lf 135802102669479) (lf 10805428232) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 134153707094086) (lf 136905775554793) (lf 136905775554793)) (lf 9297915697060171284496))))) (node (node (node (node (node (lf 1204363) (lf 9297942718657935556624) (lf 1204363) (lf 1204363)) (node (lf 1107989974287311014) (lf 10805673996) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441649815) (lf 9076545759876487626766) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 129755928952906) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849072136) (lf 8043492070646436053020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564831) (lf 1108015261510713452) (lf 1564831) (lf 1564831)) (node (lf 6241869901) (lf 945847186716147732) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 51129237069845) (lf 8855193846986918133790) (lf 51129237069845) (lf 51129237069845)) (node (lf 8560262142083443769540) (lf 84669777526792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 9076545764274534137878) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 11879653543) (lf 8043618181331607306286) (lf 11879653543) (lf 11879653543)) (node (lf 936862535504150670) (lf 7305550241306580729868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991998988336) (lf 1107970178647736346) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 878301992559493136))) (node (node (node (lf 13356032135) (lf 6862891440528599253016) (lf 13356032135) (lf 13356032135)) (node (lf 12416622761) (lf 1318932) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1107963581577969678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138005018534075) (lf 134156257230956) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 46732801155093) (lf 7822203199355556839452) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548449) (lf 1107962482066030600) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 16509747220) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 52228882915343) (lf 7527109338470707314718) (lf 52228882915343) (lf 52228882915343)) (node (lf 8634058124478226456770) (lf 14093533192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803273) (lf 1098960780235522070) (lf 136905372803273) (lf 136905372803273)) (lf 3309923)) (node (node (lf 1062952877965025420) (lf 9298113876334496874550) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448465) (lf 1107962482066096140) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 108862791794726) (lf 68727597867093) (lf 68727597867093)) (lf 1135014319756378152))) (node (node (node (lf 1155085) (lf 7600842268271616311320) (lf 1155085) (lf 1155085)) (node (lf 4094124085) (lf 10805788698) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9224434964440348983310) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 1062964968028782642) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026205551489900690) (lf 8043618171436002656284) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630279) (lf 91262015406088) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1126007667169984532) (lf 14967038111) (lf 14967038111)) (lf 3277107)) (node (node (lf 270367) (lf 8043735266125826129950) (lf 270367) (lf 270367)) (node (lf 130306960629963) (lf 137447141163016) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 8707809041183276679190) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 7583703081) (lf 8855401035659521736776) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 107761535320076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513849524) (lf 9224281855247157641254) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 963883583041880142))) (node (node (node (lf 43433863553039) (lf 8855392002071987912728) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 909834887673495620) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 1125982378402168852) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 1062958371093446726) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 8043735265026314502172) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486466154191170060422) (lf 909809593067159560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 1126029657402867732) (lf 1810641) (lf 1810641)) (lf 3424585)) (node (node (lf 161631833489447) (lf 7896107275837910876200) (lf 161631833489447) (lf 161631833489447)) (node (lf 43435743043599) (lf 1062964968028782600) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 7305658335394219212826) (lf 139104396091565) (lf 139104396091565)) (lf 3187075)) (node (node (lf 1482805) (lf 88520752545800) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 747675606019375118) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 127556503011396) (lf 16577781975) (lf 16577781975)) (lf 7379400270195359711248)))) (node (node (node (node (lf 106505) (lf 7600959357463881646096) (lf 106505) (lf 106505)) (node (lf 1107989974220062870) (lf 747686058359308302) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631447) (lf 108861181181966) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121530463204868280) (lf 137452510462026) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7674638256168252850316) (lf 6862945485923151052828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 499769) (lf 1108019659557224564) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 1098969576328445972) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 85837127663781805736230924) (lf 6715398556030482104350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044953874766045382) (lf 882796790993436680) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642313) (lf 108861718052886) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 128105521160359) (lf 9298059828740921819182) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 639588120282644492) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 9076689881661633511450) (lf 132507057856689) (lf 132507057856689)) (lf 900827138058944536))) (node (node (node (lf 4899282953) (lf 8043483061248158040088) (lf 4899282953) (lf 4899282953)) (node (lf 16711622825) (lf 111061479538708) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 882783599672721422) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 16509747310) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30238650343447) (lf 7822230220953321111580) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295642878112) (lf 747675606019325960) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376087639) (lf 111055640870932) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 105014032031895) (lf 8043618172535514284062) (lf 105014032031895) (lf 105014032031895)) (node (lf 8634058124478159274122) (lf 16375513096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465800) (lf 7453376400973216923670) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3228009)) (node (node (lf 105015105872015) (lf 8043699252721969889338) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 7453160222693544607756) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 135251071254566) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 900827140340645946))) (node (node (node (lf 42334217707533) (lf 7822257240352062128152) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074909) (lf 1062938033081122842) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 747680004065902612) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139544861982818492) (lf 135247849963570) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 13745439023113) (lf 7600959364060951412764) (lf 13745439023113) (lf 13745439023113)) (node (lf 179226167279687) (lf 108856348934152) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 1044946171204288532) (lf 778333) (lf 778333)) (lf 3408193)) (node (node (lf 1319071) (lf 9150566932148176764958) (lf 1319071) (lf 1319071)) (node (lf 114912724033677) (lf 1062957271447273480) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 9076843001849941131286) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 11879702673) (lf 9298239990318203011150) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (node (lf 205616728432726) (lf 13288128562) (lf 205616728432726) (lf 205616728432726)) (lf 5756068777307456864272))) (node (node (node (lf 113811198713999) (lf 9298239960631389061144) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341791) (lf 107762944950340) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 882790193923571732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 9003074072938827055186) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 8855401011470265925660) (lf 120407060603027) (lf 120407060603027)) (node (lf 40136939708425) (lf 82470754238472) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 84672461881366) (lf 1712289) (lf 1712289)) (lf 3244363)) (node (node (lf 127005875314855) (lf 7896134297435675148328) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197523471) (lf 1126027458379579400) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399415980) (lf 107762474844186) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309947)) (node (node (lf 134153036562613) (lf 107756703195144) (lf 134153036562613) (lf 134153036562613)) (node (lf 990910679573217476) (lf 891790796242714638) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9150697582724241866934) (lf 135253084520516) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6198817656675055681552)))) (node (node (node (node (lf 565261) (lf 9298059812248247402512) (lf 565261) (lf 565261)) (node (lf 8120639541) (lf 909815644944941070) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 129751902421006) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428286225432634) (lf 134154512400466) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 14161207443) (lf 7895963154052764991516) (lf 14161207443) (lf 14161207443)) (node (lf 1056817) (lf 747674506507681800) (lf 1056817) (lf 1056817)) (node (lf 8389369885) (lf 13153894420) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 990895282853224602) (lf 6862999530218191224862) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486246156383649867) (lf 91266847391752) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098088) (lf 129752439291926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473761)) (node (node (lf 1417261) (lf 9298239972726016966702) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 76969169551372) (lf 5436465169) (lf 5436465169)) (node (lf 1085497268139327664) (lf 9003056027753991962650) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 963877533110681628))) (node (node (node (lf 40134926082057) (lf 7600770210677578252312) (lf 40134926082057) (lf 40134926082057)) (node (lf 67623924949019) (lf 134151224066068) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 8560199055398266290190) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 137455463252086) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252030385236410391) (lf 8043600157037493141532) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1728707) (lf 891790796242665480) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 134148203626516) (lf 6376054815) (lf 6376054815)) (lf 3457321)) (node (node (lf 105014031999119) (lf 7600959365160463040542) (lf 105014031999119) (lf 105014031999119)) (node (lf 100344827939109294114947084) (lf 108856349179912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621220008) (lf 891795196973989910) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244397)) (node (node (lf 104465417232526) (lf 9150566947541339553850) (lf 104465417232526) (lf 104465417232526)) (node (lf 185823237144659) (lf 675616917301673996) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576213) (lf 91266847490086) (lf 139104664576213) (lf 139104664576213)) (lf 981891933633462330))) (node (node (node (lf 774704907479523466) (lf 7822320290746845429784) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107741) (lf 11141390374) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 891795194289242132) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577716415) (lf 9076707919149887209540) (lf 16577716415) (lf 16577716415))) (node (node (lf 101165808427158) (lf 8855337961075482624028) (lf 101165808427158) (lf 101165808427158)) (node (lf 113812943986823) (lf 7382138888) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056857) (lf 1126010965704917012) (lf 1056857) (lf 1056857)) (lf 3522881)) (node (node (lf 12148121769) (lf 7379481348182792060968) (lf 12148121769) (lf 12148121769)) (node (lf 130305886822541) (lf 1126007667169984520) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408012) (lf 9224434968838395494422) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3252619)) (node (node (lf 16174686381) (lf 9298276037806919712880) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 137448349712396) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 15838576690) (lf 16712130803) (lf 16712130803)) (lf 7379382255796850196496))) (node (node (node (lf 113811198828687) (lf 6641539521041959993372) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325103) (lf 1044943976006484038) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 1062934181702746132) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 9298239962830412316700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 99135754527527676485861384) (lf 747682203089190920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 8707556839604143472662) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 1035927981531660455) (lf 9298113868637915480104) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858300559) (lf 134148204118024) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 10335666202) (lf 62129856700463) (lf 62129856700463)) (lf 3441021)) (node (node (lf 65424633258007) (lf 111061479538696) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 6124994650483552600078) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295481) (lf 127556637229126) (lf 66528440295481) (lf 66528440295481)) (lf 7379454313390888255504)))) (node (node (node (node (lf 11208351879) (lf 9298122862643030704144) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 1098966829294845966) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 137448483930126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067163867) (lf 15570157672) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 29139004497941) (lf 8043555121041219354652) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564849) (lf 945832893064773640) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 15570108436) (lf 14832853149) (lf 14832853149)) (lf 3293467)) (node (node (lf 17044242358287) (lf 7379517371482252951582) (lf 17044242358287) (lf 17044242358287)) (node (lf 129206509478091) (lf 409608) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404841) (lf 137449020801046) (lf 132506789404841) (lf 132506789404841)) (lf 3162467)) (node (node (lf 15906250925) (lf 7896107283534492270646) (lf 15906250925) (lf 15906250925)) (node (lf 7583965201) (lf 1044912086343385100) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 9076861018447473901594) (lf 16846348531) (lf 16846348531)) (lf 927848736225869854))) (node (node (node (lf 10403045515) (lf 9297870665461944008728) (lf 10403045515) (lf 10403045515)) (node (lf 137451705696443) (lf 1044923634303172630) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 945833994456023054) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 1107993268392067122) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100615985488019) (lf 7527109337371195686940) (lf 100615985488019) (lf 100615985488019)) (node (lf 954875284611965122) (lf 78072707661832) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827035) (lf 1044942872669356052) (lf 1827035) (lf 1827035)) (lf 3506477)) (node (node (lf 8191210140627843104918) (lf 9298059819944828796958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724082829) (lf 129749620244488) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 8707773012386257649686) (lf 7315742795) (lf 7315742795)) (lf 3285391)) (node (node (lf 3288719377) (lf 9298086864632337252424) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 91268860657676) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664330421) (lf 9076680881059448520742) (lf 139104664330421) (lf 139104664330421)) (lf 1080973874818842696))) (node (node (node (lf 918828892453732493) (lf 7822347312344609701912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058205) (lf 15570575464) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1062931982679457812) (lf 121510733439179) (lf 121510733439179)) (node (lf 16510599358) (lf 8707773038774536716358) (lf 16510599358) (lf 16510599358))) (node (node (lf 1269787) (lf 9298077833243826683932) (lf 1269787) (lf 1269787)) (node (lf 127007486173319) (lf 747680004065902600) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 1098993765584617492) (lf 1827033) (lf 1827033)) (lf 3227975)) (node (node (lf 1474732) (lf 7896026211044618059816) (lf 1474732) (lf 1474732)) (node (lf 8707854109071898132620) (lf 1062960569982205960) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 9224470997635414523926) (lf 132507057873069) (lf 132507057873069)) (lf 3424633)) (node (node (lf 32439284441139) (lf 137449759055994) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 9076680866765797359628) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 16778215474) (lf 16712130743) (lf 16712130743)) (lf 9297843639466133225488))) (node (node (node (lf 7600842271574581174410) (lf 7526983236581629083676) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292319) (lf 111061479833674) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 91262820859924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 7379454321087469649950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035271) (lf 909811792090447880) (lf 128107132035271) (lf 128107132035271)) (node (lf 133056612319426) (lf 91269531746326) (lf 133056612319426) (lf 133056612319426)) (lf 3227987)) (node (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 122609439694991) (lf 6124958620587021942796) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 891797393312727066) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 105015642742935) (lf 134151224066056) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 84671925010446) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 135253218738246) (lf 136905775554777) (lf 136905775554777)) (lf 6715398548333900709904))))))
set_option maxRecDepth 524288 in
private def p25377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad63b086b49d4f18b431546d78532136c75386d69f83116418d4fbf85321b6436b4f9980420ba2795c095025a3caa73bc5450a7a381a39ec53b1c550e3601f8f98870f13cc73b873c83770e342708386836b06d414f81ba9f7b150c18b457d8a8215f27ddc59d09fd3a061fc8e809f730dbc75f476f8b4613fa379c6170ede1bca7dbc5451d493b161fa8ec503c93ab622682331d5919fe387867e9f6b0ff41684fb388b60eea7d8c477065d3ebe2e986e10eb31cfc3ac476d8e7e1db2749c5431d253eb629d8e9e9f5711341dd4fa98dbe3e9e3ab873c8ed7151422e831a8cd7185c335876a9f3f116c7cf4ec59d8a1b2a7d1c01d1f453e9637182d09da3185c76883ba9f47025409680cc9f4302547424f9f8e4a0eea7ceceaf02cd3e6e0f98e969f33007409680828e771da439d4f979d8e05a2394c72909e53e561fa82d09f2713e41604f9186623a6a73fc4f31cfe0b327c7c911101d3e360a480a1043203527c5c0330386012c7a54f898b6e13fa7c3c665038e144c2c54f85897e197a186c4c508390c2e18584eb06193e0e133864c9e1b0e847864f818752126c27845898cca16227bfc5bf1efb128c3254f7b845616ec305411b82a2046a7bcc0c7045203727bbc2570c753dd626682871ee7197c32e859f0a023ba27b8c4dd09c20d7a7b7c43b09863db61d184f09ed7007403c471189b61c440954f698292094c025810e9ecf01541318f188d07087421b84db0d0603427b2c03d0651086e10d81849ec70d1401e80589ec302647a646858e361a127afc1c9073e02127aec5990a0213fa292c52509fd3d6e20980c48d4f1c6c3534f598b3213fa7abc50306213d5615e83609cf30acc04b859d1cf13b4e769858a9ea7142c0bc4f318296125c04f8f309ea31a5435bc7490d6d1a860a586a09e9f02547a6c03b00191a4e3b086928da31b4414c4f4b8296035404487198d261d84340410d8e32043234bc71b0d2d3d260e0858a9e77010479d4f3184ae043a797c5a91e611c4635487108eff136c341c6930ec21c5233ac6750d051d0e3a186a98efe1aa2385cf2f0e151a8606a86a1021d3d1e2ea86c50eab1da43aa4f45846e3a5a7a1c3b71e833aac0f04f3f89f61702343c023001919e633c86869e7b39fc279471f8e3e13ca74dc4f31d360c5a350c6a10eea1a423a3c6750e8d3cee00f800c9e730bdc15c83f29e6f061435dc6790d753cd6021800c80a301440064f3383920e7c2c54f3184a218f23b9c7750ee53cbe3b087768d3319e434c4f2d8b4608fa795c03f02013ca620982e89e4f00941744f2581323c8e01f800c9e43132427840f384f203cc0a048a18a52183a12ac255049a09244504255913a095446642e985660ba278bc3a91e2d1c2601d805a822f054408b43dd89b61c241ee4f1f84be054407781169e3b24dc23f483380ce01944194f1b8b3613fa78cc1cb034d3c5e15e830881fb11041f840fb81fa001c07d4f1585620e8c25e8f0f131213c418e844105893c4e1d785969e230af4250835c9e1f126424d82c49e1b0c741c24f0b906e018c42346cf8d9e0a62783c5810af526261d18f0709e124de1e383c90b46120a488c93700ce01944884937926e018c4c44f0985620b0a783c2fb07090b5e15982d700193c162a684fe9e0707cc6484f018076015a753c6790e391d7e0b582048d133a9c34446738ce61d7a38cc4db0d421dd438946bd8eea1af208cc1510952015408c47098e261dd438446778cee1c6426d455584aa124c2aa819b06721afc37cc71b0df13bfe18e847e9dfb1da43444efb888e183234dc7570d353be611b8dcc9def0a7c14d8547034d3bd62a385729de714b43074ef18a8e15c2777c54b06b53bb62cf84fe9dd7141427f40d782a6035a774c54709fd3b9e0088c7c944b28941574ee5894e193a52bca57055d3b8e13a823c9d733ae43444ee18a7e328276fc50b09fd036e0a980da8cf719ec3b486ec9dbb0ac427f46ad9d721ab276dc6ef0dfd3b660078011172d1dbe387876e9d770fe475d82ce972b00440078b948cfb01ac35787570cf93b5e0088ca285c30acc1704ed58eea1a82769c2990e8e1d2436946678cce1baa336c0eb0d3a19b4378831a9da31bfc767c7570ed53b3615882fd05c11cd63b387348ccf199c39a855a9d973abc0b247218e4213ca764c5070bdd1a2e39f868a8dc71c3c37146b39d0e0b32337c66f0d653b1e3598ec585a219bc3724ec38826009406646698cd205a2760c6dd05a13afe1fb8ebd85a23aee1dd86dd8dba3ae63b486fc8ddf1d5c3774eb7856a0d1416240e9820603a275ac1e31d560ee2381c70f0e051c9639284f29d6713cc1dc87258e4a1c0639f87009d630bf42974eaf89e61ab43b487209d5b0eec0f28eab8e061c3c3644ea9835605a2753c7690d893a960fa8e9789e63a5c0f246698d5a19a436281e49d47078436286690d5a059a750c1f503c93a7e39284f29d3b3a5c2794e9b9cee1bba74cc1e909e6078c74bc7250d8f1cfc3634e9586623a3a746c0391d193a2e745831a9d2713cc1b2872706363a4638786f29d1f3a2c18c4e8d80420032745c66b0ddd3a260f881689d0f39f43764e85803a0032741c03900193a0627982d11cff1c8473ec7690db919ae33587238e4613ca73dc4fd09f639e620983cc9cef1d5c3914e758ed21ab2739c36505a1) (q (ReplayFast.packedGroup 6 0x11dc19650e9807a0032873c03d068a0caa872c3671cfd438e1b386b2a1c30cc435950138a7e404a86fc58106ca26f286ec51921b71c7439050d987ee3cba86bc35f0581435601382e69eef07dc7bb50d383563b2a80fc257021b0134086455ba03e156a868c7170e3d433e0b581b29e47007c79147338cde1cca866c17f20b1432e49b81b6a1933f7416850c78be6173a862c6e30599430e104817aa1830f4c79750bf8356059205fc0bf027d42f60108f24a1771dcc36950b99e4a0e2285bc457077517462e890b58eb23a7a859ce9d03c142c6390871d0a3542be1b285431cfd1ace3598316a15b151c78d50ab8a9200f41a5832aa153152419550a7829a1c4c36a86750d26021c14980d49e3b139426f8445087e3c72852c4990905428e020800ca143098c0d3509f804e05f284ec2830281426e11680dca133110421c82e0a12f0bec78450958b02407c2ac50938b4611e404c83ca8a2f17cc28b5091810601ec847c1cf0125423618884e108412e5e00c8b96a1170064656508986ca0c5a843c18b209205ec0ae821f04fa0822842ca3f055d420e21f80dca10332c40088b3ca0ff0fec1db507d80222d9283dc5810af141e662e801115d541168229053a0a62d4283bccb500222d0283ac2c5079e16d2839c4790132406a838c4cb02813f960cb8fe4a0df0564836c2a5055207ba835c1d3034d41a60fb81e49ec30adc7b04f25856e3c92833c13f01054196114821f0282030a831c25d03960aba830c5f30a35417e0fa81e0a0bb17cc2d84f139e26076c16083ab0b2d0d6e27484ef02a205541ad8058a0b7075c2c9505983ce057282bce9f0d8e1c8473a905583ea40560b3817f2029083e39184f30dde1b8c1075053802233027e6c3f71f9941466468011162d405680a815ca093141482446338c66122436b504f985e00645f9500387f6400a826c3f7059d412e1d282e4a093062c0bc50478022337255fcabf00222fca789cf1303b6075c0ad50458032004c56b5043832607ac0ae5041889a0ee2419c72309e61bbc4194bef956e00445f74be7955e00445f3503f86ca3ed2419c6e3106540f62d183cb07920ffc812503b8c560a047c2503984c2193a81bc2250c1540d604b8c5c841f0d9c419420b841e0a74105483390660b32819c1f71d2d40c61f38f08a05f168c17f8301204a406c1e5840b07ca13c2816c18102cd40ae1f182c4a0530f8c7e75027845e182a812c46108da13c2811c2fd05814086315864f0536197a80fc7350e3d40761f382c4a037168c1e650178a0a405a80cc3671f49405e0c781fb02f540560f381e0a0270d9474d5011874a164a807c20902ed40362c08518a01703e40a8811109e140261eb83b69f9311647e45007879e0ee2802c0271fe5400e0fc80bca0030be41724fff8a060bf41724ffd9e7a39ca7fdc3a105813fce2818ff29ff30d941654ff783f205a27fac6ab05313fce17e82e69f9b3cf47e68f09079e3cba7f8cf3d059d0cce1998e9a9fdf3c241608439094213c27f6c2eb1cab0f3c7844ccb9caa00646654feb85e20b3a7f4c3b91fcf0cc41e782c49fcb05fc0ad4fe38be616ca797cf2f09e53f8616082c505d60f3c7efc2cf1fbb1b741db46f58dea0c5a7edc221041108ee11c823a9fb307ac0c4815c9faf078405383b69fab07a40f04fd3875a024211dc23b055d3f4630c84fe84cf12ac133811a9f9f0d541624fcd85d60b3a7e5c3f506c60ba27e4c31b1db61d9a7e3c2650c9d3f161eb81e91e853f0e175836305c93ec62cd86410c553e8601d82b100193e361588f1a9f1717cc7bbc7210eaa174a7a4c25b034d320e641801116213cbe38183b69e173a1c18b4937807e3e82419c31701570bac19882c0814b02ac052868983c21a2405d476185661d823bac335062d1da636586f48ecf11641dd4761804a3d3a3afc36705a11d5e2c387518e8e1c4a3a7c39d1f151a0e0a586828e930adc49b473f90663c2a39bc0431f611cb62198f8c8e3719847bb470f8cc63cba374c6651e911b66110875e8bf7198c2fd410f8292043a2fcc6630bf118de3308636811305340444085829a02122c5c6650b1503560a580d481a3052c06840d38296034a31cc6610c7118f6330863c8c6b198431a463b8cc218ea2c3c6650b0d1b0636c86c08d9b1c6c37446ab8e361aaa365c6cd0d951a3e366868e8d3f1c3c34f468d8e1e1a3237dc7490df51bde3a486f68dcf1d84373401b8eea006a395c73f0ea11a7639f869c8e4f1d5c39b471d8ed21cb238bc7670e9d1c563b3872a89e71c9c27944db8e3a136a389c71709b51b5638a84da8da71c4c26d42998daa0a62338c6d30531006e338801a9f0f0ac47414087829a021a095c14702551cf62a0873c87370e6c7c34f0d897a3c327b2c2b51ec93d7e0a68f5e9e6719947994f29804a3ca2787c2b11e1d3c5e2208f1681e7053c0794f1187523c42049c155012502460aa809085830ac4160408f82aa023a08ac15102290cae15a832a8287053c0a1413f829e04fa162c2b105890f2615b83c8878f0adc1e343c5856e0f1215fc2b1057d0b9e15982e685c70acc17142e585660b921e5c2b707950f3615b83cc864f0ad4193432f856a0cba06ec15301b903660a980d886530ad4194432d856a0cb273dc0971cf504f60a7813c8283053c0a04f1f893e3c7a08cc2630231) (ReplayFast.packedGroup 6 0x221c13781550fd220f4277824d147a23cc318850d151210dc10e866109c605141508fbf0eca17ea318c21d086e196c330815102aa1fa4271814509de0ab4150859711e207247df82990eca1a1434b86310bf72a142fd46318efa054415684ef0b2e23c43169201029e13a428788d50c6218dc31d85f30b4e124c54388e7121a167c15e8eef0c5518c60a882ad09de165c478876502aa1fa41cf8437043a19840a78887028a18c426d812702463d7c00a80d08c6310dc27182a10c624664542c5cb0cbd196e27182a1150a196a901c4ef055a164a542c66102a205543f4814509de172c542850d0bf61d947df8a898386072444f905b11e12a162e59201151219840a881550fd2051427782ad0b2e2a1447881c90a22154c7df8899113e1d9410b8157116128f627182a10cbe053c0a88887107a054c2ef85dd116e031c0578a3ca403138c15091ff8c2219728fec155029e1fc40e48930a3f7053c0a8893301c6232a888c14f02a24442413c14f02a2054c41380e3106947e67af810301a147de47980e1129d47d6070849712a120f60a7815102a620f4070882ea1e3198c10e843721e217ea8f9c4ef055a14a42cb4ff5815e084c7fa812aa223444449a51f1868a439c196918d1e2a0b027fcc3f720111bce2a1823708ba1bcc3b54f0b86ca3c2416282eb06623c2c7fc51efa32a13c28f6c285037247ae284865e9f63126c7d8449f893e17828bad1db22e947a61768ff0a3cf08a48f2c44501b9478e02a9164a3c308ac2de860e83ab075404951df87d20fac27851dd86860cb2035c36b035601aa8edc2e707460ba28ecc32d07420cba8ebc5470b3618fc31551d589360d7a8e9c3a50b294746266865aa2db126c78483a922d91cde15a80990e6e11dc8e7c4fb079947361a283289eaf137c27082e91eae0b8a89ac3a10b46446c2d1901b226a0f2a8e5c3df1e11472629d871ea38f42a425e832ca38b140476e51c38a060bf429951c1831614ca87cc2ab029e0a840a98025018643e40624ecb8a823b2a84ac53b212946fe06180c7004a107241bc14f02a620dc05989429da3150476851bd85de39fa8ddc155029e46e6010837d00f53d6e0a78153012e3d6a8dbc5fd0b85156e317855aa36b1a4c36851b384ae18e28d8c4ed09c614242858424a35f17f429a51ad806227828d5c2f305da27d28d4c22302f5469e113821f02f5440e0d2815e8103126425d910280ff01fc00080809e5700fc0968f2b012a03dc24f811aa34b087c0ae50898a8642228d1c2b3056a0e941c14719843a10dc06984278e32021a211c42709be108a8d0c4b9050e1e828cfc43b0839467603182730255466e11081cd02d606528ccc21d0bf1465e22d83b89f270d147c95195888210e4173519389ba139c1c451918346067c157518f833a06841574f7f86f20e0416184f105f60b9a30ec2611efd16de15983430a920b0416284ff0ada15c417d82f9094616dc0d184f10c960dec30e8326a31b01041be832a85870acc169916b05821284161518ba2be412c2ca51898a16009c89e82e908760c428c3c1d1227e457c89e51858a0a14ca8c1c5091dd9460601181ff02f945fe1fc83b6a2fb0e9c8bdc4bd071545e6282817aa2ef0d2c0d2805a8e8305ec13e821f20c519fe33f8740a2eb0c4417351738c9a171a8b8c18b045605728b7c44708860b0a8b6c4bb09e210ec21c82c2a2d73dbc26182c3087213c27b6c2c5065a0b0422084bd09323db28a5c4bb229545a631785b4a2cf115c1dc51658952046a8b1c4a5023545860af822702b51d4e1dc87531fc544f6013913ca2bf0ebc2ca515d84c244ea36dc6db0e2a40328adc15b04ba05728acc18b02b5455e01382e8a2ab0e841c45153899219728a8c4c90cbd427e285909ea137112484d514f84ca0aba8a6c4752035452e21d8f80a2930dac18d51479db60eea33dc34105f613c2035c31b0cf601aa8a2c1d304b60aba30bc45d0c2d450e0c585050a69032e28380ca90c308fc07b483b82aa053c0a988610fba019441d51418ade15c413084a70c9544fe1d281d10b2944f628582e4a27713d42b9856f22730eac2ca5137817a0b44347c68f0dc944d621c9133898613c2898c4750659178613181168bb340dc2ec85e11dd144be2f19036a25b10f43064ef3812e10542d083c8845f08bc779512b8d7a066210bc2170b5217e2854c343215144a6132856b0c99449e225823101b944960c0851b0e66059a891c43b0892032206dc44b01b5448689084ff0a3a1652890c55f0b25032e012841b05d1031e06380030195447e23a85a3065a001c1e5511d86ae0b0288dc49b09420f2a122c05d00b20754048424384860a6c122511984be07ba88bc3f7059544560d58668a22743dc4a8511181c623323a9c7030ea53f961b182cc8ab314647f28558a21f05fc0ae510d86fa0cba885c3d71d65442631480f69583004456051078e421c74806482d910a02bc416482590f202c4412510583e20fd47e2490d91ba250407089ae9217026423c80f890e721cc48680e51215440e1de847ea203069c0af50ff87f63cba87ec17f0a3543ee1b286b292df240c4b780650ff50e1e1c38f06a1f3106c10350f79372038447a50f588260f32879c459077143c633986d4a16b009c0bd45cfa16a173a877c02302f143b67578ea88cff19fc03550eb8086))) (q (q (ReplayFast.packedGroup 6 0x1dcc33a863b0aa2154c43f887306be011c0ab8089006221c210bc21b029e048c07380e502a213a4153864f111a0934244825102aa1f849018889073e072433281531046138c0a282a1042a197c2e5857f0daa1b5c339826b042e21e43b2888a8aff05440a781530afe208a229c25102a2048c10d80e702aa053c07287e1240622241cf866502a6208c90081450b4a114c4468489049a18e43bd86770aff10bc21b88850bba222a229c1230436039c0728151029e13a4153864d0b361e4c30d84fe84a3048c10d80e702a2053c072879309c60a84257845308a212c4442857f1101086e0aa814f09de0ab410d87f104a20e7c2c9893084a3048c413825123f610dc10e8597029e054410d887b091605543f8814509de0ab42d684db0b2647f401585b98d3219e447a45ad8246053c10d84af08a61144258892d1252053c3ce84e3054215fe32f865d0bce17942bf854b09fd15fe27184ef0706104453e42518b2e053c10d81230afe16e412884af0b59165e0a7821b0f3a480415384ef09d20ab4332866113be24c449a85970c62193a2dcc14f0436048c413842f0b5b1774496457f829e05543f884ef055a0e7c1ce8931124a149c2cb42518246053c0a8821b10f6122c0aa87f1104e051427782ad0cee1b4c26d877b0d723b5433c869904a224c42cb91f30a4e23f449281c5043228f2128c123029e054410d887b091605543f88827240213b415582a709de13a42bf81c904a21694327860f0c16444428685010e3615442a9892710e616b449585b9122e08547988a3d008e3d5449245b9829e05543f885b9008e0224018815711f916e627784e906c2055c15e85328b5b053c0aa87f10b5a245c0ab88fd006208640c24251829e05543f8815110f60a9c27491b3126a193c2dc85bb1256245c10a8a888437054409180e309de0ab410d85931191086e09180e302a217e4451821b02aa1f94259882709c60a9c27482a10cbe197431985cb23f610dc1288489119a193c30d85a50bf646642f385e90eba231445986a9016a46722fcc21b024612cc071882709c6054415384e9055a0a8432f865d0b9618cc8fd843704a21224466864f0c3616942fd91990bce47b42f4875d118a018445986a9016a04aa128c123104e10dc10e815502a2038c3f2839f0392199410d84b3028a0a9c27490f10dae19dc2888763111e17e42d2864f22220954128868382ae22b2319c4e30542197c0aa815101c61f941cf81c90cca12cc41382ab029e051415384e9055a054c3b285dd1166031c46280af042629042178a430b0242142fe864f148a18cc88845fb82a21e5415384e90912121446688c31f12193a10dc15502a2048c07187e5104e0a34092812104e222cc9018765119247ec1cf802b0e31048e10d84ef055a1ad40a9821b10a217ec4db8437043a1b440a888c702aa20340a7892f028a0a9c27481c9073e04a487b864d0c9e048c083824f04a60414084899912fe3d2c018815712c1048e3db815310a20554406814f125e0494090827304e21c644c3899d0c6200c48cd8960820f048c1cf81c90dae0a64083810b0d0a1a5c7af811f01a1048e0e481228253072421b821d04ae1a0c091c129024e048c14c86850d2e47e2341c257092e0e7c0e48437043a1b5c26d8125024219e47af81030d0517ee368821b02a621442fd8213150d1b4610d84ef055a199435ac593136917ee10d8eef123617ec0a9885102a2231c0aa880d029e24bc90084ed0556051414c86cf0da21a5c3b986b5150a2584018872d136623cc307850d03092a1610d8eef123617ec0aa880d240247cc542839f13693bbe0a7892f04e22a1e3b2899c9237054410d88c7029e24bc15384e9049e095c4cc891b21ed2a160a9885102a2231c0aa880d029e24bc276814505321b3c34b8773129e26b411788f31366124421980a10dae048c068494f8d2e1a1421a8a3c91e716942dc90f7092e18e22fdc155101a07140e4896123e626d210dc14f107a17ec070821b085e10dc4a5894f0bbb138c15085dd0cbd16fe0a7826b0eca248a10dc14f0bf603840aa87f5049620f40a285bf120a00c40e29203129a19941cf863704d6248c3b2894f0a2223cc04486810d6a086a479c219038a00c408180d50d2a1adc10d46378432071401882990c6e1a1447945bf829e17ec070883d0b7e084c10e89230eca253a48dc5bb0c9d1d9627182a10bbe197a2dfc5fb01c2053c2df826d04d62454491816b0cb70ab415081b28b7f17ec0708155029e1fd427782ad0b7e07242c9894c8b7f17ec070876502aa053c3fa824b107a480427681451f7e1b4414c877d0d261a1451e893b0cb6246c2df894f045e16942dd91f50c7225422dfc5fb01c2053c32d891b107a05543fa81450eca092c368869305321a1451e893b150a25347df877d054e13a4543864f0b7e2a244a3465b828a17ec070876504961b44349883d013e196c06a4a89814200ac06a4a878bf6092c0709201029e05448fa89510e3618e42d485531236055c4394a8589de0ab42958596947b00cc1ce88f581aa23ce08180888ecb053c3328663129a47cc4a7465b8bf6053c070883d02aa00ac3fa4637806207148da80d48bf7054415684ef0bf623d431b859711e2298c52f858114c118de0a884e9054e193432787990c63138c150861b1eba197a2fdc14f02a2) (ReplayFast.packedGroup 6 0x8d42df88ad086e0cdc45991f50e361ddc3498369013a03521b4c21b020a03840a781550fea20f4092819b020e0a2c091854f046a0cdc8fa88b30e361dec4a7893b0ef21d1c136891504d6248c0188905233614342958f3311990cde10d8105107a0384092819b020e16fc4568437029e0544136891504d6248c0aa87f50496048c2a784e3028a13bc1b888cd073e134c439856b1282013424a85550e961a1437c8677010a0cdc1b4806106260e244a2455582aa053c3fa839f055a0a842c58511219e2412269c39f0096066435f86bd0d0a1d14044858b006214348cd890486e3053c0aa87f502a215942b3894100be0134503419b82aa053c10d810501c21fd409181510cca198446689510aca159c4a0805f009a276a092c155029e086c08280e10fea048c27181510542070c0e48873119a157c2b3865d0cbe04262cf862a820f053c10d810501c220f4083842f086e252c2ee88ac820f053c10d810501c220f40838213043a043c491410782aa053c10d810501c21fd4125883d0246153c276814502a213bc33886cf05321d1c4a7893b021218dc08381250dae47d424a8491121a251c2b282bd119a0c442868916824b086c08280e1029e241449d81230a9e13bc15681250b0e2334094c52b0b290496030814f0436041407087a30246138c27782a106e225141c4838b0a920b5432e865f0b3e042e35a862a820f0514082824b0d9e04247df877d0ce219d40aa814f043603843fa81230a9e138c0a882a1020e0214267804b009a21cc486856b116647fc31d410982aa053c10d810501c21fd412581230a9e05441cc839f121a23342b48873009644aa082c12311e20412083c6710dae19d40858084820b054c4288109115a10dc331819b020a0554406814f125e1edc10d8123028a0a9c27484d3136a04a40e4839f020e26e4092812104e609c43258719130e1d8c2a38619006200cc4b089ad0a4a466a269c7b70246138c27782ad05423dcc2ca428f8b3e3ba2129c4970c7904260cd8109020a0554406815310a2048c2a784ed0556051477788f313ba183c2868917136a22844b0803113fd066e0a98851042608743b1810f8eca22b2084c15310a21edc09184ed054e13a42d2810f1372192c0848213043a1d8c2ec88ac82130a9c2d2815310a20aac084809f051d04260aa880d021225fc0e1810502a621440a2819b09ae134c21b8f69115a1a9c77782988337048c15384e90b4a043c4dc864b0a8e0554406810912fe012c0e1815310a21edc10d84ed029e0544277874f135a066c26a849509223d2c48689b300620af44b0831107da168c292419b82aa20340a98851021225fc3a789ad0096070c2d28105029e24bc10d84ed028a3da435086a30d4e00c4349896101a208bc09088ad0cc60a62087c253115a169c4d9815310a208740878155101a04244bf804b03861694082821b0246153c27684e907e60af40cd89ad129e1afa129c5a502aa2034084897f0386094c4da8661020a054c428821b09da0aac0a2860f1dde22842938961135a08644a78298821f16940aa880d021225fc0e18253136a012c0a9885109da0aac0a889af00be043c45688a1235a2582087c155101a0e64084897f0096070c2d284ed09d2169c4d983f305721552084c5a502aa203427682ab021e22cc08481c5039225844da88a1115a16a40ab89988213043c459849702aa20340a7892f0246153c27184ef04a626d42b489af0732013435286750dee021419b806100ca0422352c155101a048c08788b304a626d42b489af009a054c42882ab054e1a94798828f83de2662129c661020a0554406815310a2053c497821b0246153c27682ab028a04a4456860f1dde1434799874d1f7e093e10987650ec5043e0828155101a054c42881230ace15ac4da89af009a125412786a5021e094404f8998849f0554406839f0392048c2a784e309de19d437b87471ebe0cdc2c3806106d6042618983891361041610d8123051e0a441298109049e041412b897f133226e42b389b512360554406839f02a62144091854f09da02247a58685086610dc3a589b3115a162c28691e09237055440681530056214248bc1c9073e3b4a47ac15102aa1fa4463821b0246070c0e4889f0ace23323a8c39f0ea23cca479c12311e3475c2cb48cd829e054447880e11299231627782ad0bfa1652456c21b115a26da35bc1c50062086433886b7030922ce10d814f02a2444a456c14f02a247da3b1c21b029e05444ce891d01c622ca3aec71f0e2e16d23abc03d06591b561fb8fe08da3048c2a3862b09c60a848f586b58a8e3f4234bc50909fd19ce315859f22a1193e2d08411079917e60aa814f0bf118ce15682a1036d17ee0e485868bf30024002807a8b7707241cf87568b5b152401e834b0659165e27182a10cb915fe2fe852e8ab717f42984553a28e0c622a8c4571d1d114e29e855a84a30aac15381ee8437053c0a880fb148d085e01080788247053c0a880fb148e053c0a881230436039c072920311121e4c0a9882309c60a8412884f5042e197c2f38f5d0bd2031c44288790166290c5208581147d0946229821782a2048c10d80e7029e039410b887709d20a9c327888d049a122412881550fc2480c444839f039219940a988232402138c0a284ef0542197c32e857f0b3e18ac36987130a96)) (q (ReplayFast.packedGroup 6 0x86c08380e30966012c41384370cc6048c2a784e3028a0a841098121111e018c26d87130cee19e437b877b0336227401988bf23fe049a0cdc21302a2153c2b391110e1e1a0a019c15502a21f9427684ef0386013c044833900660ae445e852b0621049e109854f02a215a42b282550c764442031c0850436041c07181510242223c0aa87e5073a22f429580628243048c10d80850096209c10e84370cc6138c15091ff01c605440aa87e5028a209c259821303360e6445f8565222215a412a8031038a153c093863b02421ddc34980d28427054424484872222159445f419b80620714094c10f09b619e4043412782aa05443f2854f028a13541cc88bf0ad2159412a91111f7e1df431d4107829e041c47e81550fe2012c042821b0246138c150812707320e7c49389310cbe19742ae85650211049e413814f02aa1fc401881c502a221ec245879d043a10dc331854f09c6051415384e9054216e43be874d09b6115438d91110c961864092893100c63ba4280865e824b1444799410b80660e742dc84da820f02140a7815110f6122c3ce81550fe2012c10d8827086e198c091854f028a041c085850d024a1d44498412589c60a8428f865f051e1972085c14f0f3a138c15582ad0542197c32e85470b3e1a5c0ca4107829e1e74042812309c60a84257892d0cbe19742f285e70a8e042a031c4ef055a1652025c0850436048c2a784ed055605540a7815300c6038c07287f1106a24cc02588f3045e183c45089250a1a24c48fe8f330e96093c4a741058a521652025c0850436018c071814f01ca048c47e88f10436021403180e502a6053c071883502aa1fc401881c512661e74091854f09da0aac0a8860b0c1e140408281070112012c0268873124e158c2eb84fe820f053c0aa87f1055613b430781050a1a054c41a8031038a13a434086850d261b9c3a5872d0b1624ac4988527124a10d479c4105873e0e7449885271249018e042821b0246153c27682ab02aa054409288f3020e183c0828129104e1f940318127073e0e7446485271179049e0aa81510fca223c01881c50336021a031c15502a21f944478031038a08640a7887b055613b4307850d0a9e018408f806300ca228c4608213024e2322109c50109c613bc15682a10a4e06e41c589e7083643520cdc15502a21f944478031038a053c43d84b3055613b4307850d028a13a434086850cf21b9c3a5858b1192149c45e89d9086a0bdc26d82b9090a0fcc4614129855613b404288f30c1e143410d8155029e05440a980e70fc2208c4388219038a00c409488890a4e21f44fe819b0d7206120cdc15102aa053c3f0839d02a6208c21a84e309de1a14366808705ea0184163836f07162202094c14f02a6054410d808501ce208c0aa87e10062071410c81230a9e049e7998f370e99041610d8085024a0aac27688f30c1e1434091854f020a08bc094815502a2209c3f288c9024e22f2094c2ab09da0214479860f0a1a086c091854f02aa053c0a8815301ce1f84411888910fa049e0e4839f1e6610d4019874b0d0a1b34044801705ed04960a7815123f6039c445410789da0aac479860a820b13b41558151020e04144654107810a086c27682ab029e0544073888b020b23cc4504085843613b4155815502a2041446387e9010a07140e48899119a041c45688a10a5223143064107820a021410d8151118e05543f481c9119a041c0e28899037e22a4149814f110e054c41782a1086e049406980ad015e1b6445b4125820a021447a88b302a205543f481c3113e048c10d88c7039223342b488dd09260a442a786910ee6480431d410f823e049c3bf80d2820f05440aa87e9038a22640a9882f09de0ab4019812911a902160a78151020a221c0aa87e90f32048c042810700c2018c45484e3055a0a848f686b50cb9041e9008151020a054c41781550fd200ac042810702a20414463814f110e09bc0aa87e9024613b41558145010e1a14092819b115a182c0878f7b23ae22c44ef82470531066e0a88155020a1fa4083814f110e054c41782ab05421c6405680af041222da092c15102aa04143f48107010e1a140a7888702a620bc09288ad0e3202bc05888b70bd623b2092c08502a20414463814f110e09bc3cc8123028a043c0cd82990492227c2b085d70249066e0a881050f32048c4ef85470c3204962ed84fe821f054c0a88105105e084c3b288b6810b05440a78105110e05543f4879909c60a8404288e3021e018c45491510cb619742cf86d0821f04140a8808511c622cc087848f11ce053c10d8493121a133c463824d0cc2041c443826f02a620bc0aa87e9028a3fd445b8765115a087433882990cea1aac043812b006602c446a88ed05a63c5a042c151020a22cc087848f11ce053c10d8493121a133c463824d0cc2041c443826f02a620bc0aa87e9028a01947fa88b70eca22b410e86710cea1bec04380850066011c46a8f111e2e0c4c1638372821f22cc9008151020a231c1268661029e221c1378153105e048c2a781450c761df47df8213043a043c45b410782a20414463814f110e09bc0a9882f02aa1fa410d81230a9e051415684d909aa0e641cf8397121a233447185690aca22cc12a92010c761df47df8219043a2264456852923a5041610d81230a9e053c082883d01c204940cd81070516) (ReplayFast.packedGroup 6 0x1f961b18f948dbb1b0436e917e8fc31f8400b8015198d1f865f0801917511d361ea87e08d331a643be46bb87ae45fa0c1c1830d761d323f0c3d319491a7e075869f0d911ede1fe81f7226d1e8e11581ee8f3b336c0088b668f3311ec197479387c20f123bfc53d1e89146e2f8851a8ef73a9c2da47779bd214ec6f54765889a3ad23b1c6e50e0a15fa3aecc77012a317a3a8cc5d012a31d23a7c09518f11c6e6eb853b1bb11b6e36d82cc8e3307dc7a3471396920064567470f85e239fa37dc4dd09ce0e0a37cc53b1c251bde772862a8dcf37e429d8dfa8db30fe416846d187f23b048bf413f850604fa367c3d71e5d1b061fc82ce8d7f015c02d84a9022d0d661ac84f08d7b12f485246b997e2004455c46b787ea092235ac2eb07ea0872357c41305cd1ab601e833f09e20dd419546ab86f60cfa353c0571fa60172352c22b0c1d1a8e2a18ffc8d4305440aa80568b530bb42d4467384be097433982a504be097404880568d2b18bc29e875c8d270cac25e84808d070fd42f746819d560eda33dc01917e119e678f805c831b0a7c154818d218519ce02e83ad00ad156e13a82ae867f0cfc2ad467186f6102c7ab465b82fa3f6c0bc45e18bc2016a31bc2750c6d18f62f98f768c7708f4771863784ee427a314c4e72326462230cc1f7216517ee60885431831179619791d922650fce26e84df07e5177629d8541188d175e1e485d70799176e14181428bb314ec27945d789320fca2e7c3ff060208722dfc9e3002228322ddc2850cb916e607b84828b530bbc55e45a788b20c622cbceb9017516260128301080e0b9a2c3c49909420cb22bfc2d106c63eac197412985da04a22b5c475051244d419745678d5a0eda2b2c41b004a0b9a2b1c545183d15862b085450a7a30e22b0cc3b0a7e311a2afc4570a8a3aca2aec3f503e217c42f7455b869213c22aac481005514468a5832e8a1f307c29e8c1689b7150c78543878a760e1a26cc5410b9d1356332875089a7053435b44b3829a16ea035c54300d512be0e89120895714ec88343338a7e0cca24ec03b2015122e01e91f089130ac48b64487856245aa22ac2f90cf507067b6832a821f0e84087404f8382013a12dc25b0065088611091a4886f0d0c8e34373873e17ea1b8c5010afd0da6280855a867315248ee4337896a468217bc30523950a6602091b88523025c87a428d807a4732145c03d22ed0a262a5913084df152c88f426d892e1c6a069c02301a509ae13191e284ab00947ad424f808246ea124c50b22ad08d626491a2845f0a1c8e8421d8a16435210dc447045d084e158916e838710f489740db8462036a0cdc4a7225106660119016828b12ac7c1412987a6049e82683f71fb9049622683f50799048e13284a30c9904861598ede821f0e8c160410986de06ac7cb410787fa0b3a072cfa70d5d034e284820302f9022624e864a810b08a40f74063834a056a027c5770b11012e27a833b05820e8c1954049897e1972019c629047d00ae27182a1024600ac32e865f0a8e0422015c14f02a2086c042802b01ce03940919201006612bc44280490f261ad42cb404989c60a842f3865e8067053c0a8821b0096021401580e502a6039c411843702aa1f8433181230a9e138c0a282a100920a241358879020e00cc446863b0ef619dc1cc839f072e21fc44488810aba19cc32e40338246012c331821b010a00ac07280e7029e054c0a88823086e0124144826b10f209b443a810701121b0414681550fc2153c0a282ad054200cc389874701a621fc02788730ace018c444404f809e0662069c54f029e05442b280d31111041e0a781510f26122444684e30542197432f85e90d69034e0a88155029e1f8415682a100c7049486788708093053c0a8821b0096021401580e502a6039c411821d086e05543f087930cc6048c2a784ed09c6051427782a10092018c4398249011212242438485111a21fc44185651112245c286850f10fa197432f82bd0d6a141c18340898efa153c0a7814502a2136c31d80331119018e0a88155029e1f840a2806309b60e641cf887f0ad22222031c14f02a20222024c04b0436021401580e5029e054c0a880e7104608740aa87e10cc6048c0a2806310e60124044c489090e22342b5887e8093086c0a8814f010a00ac07381450096198c07281550fc2054c411821d00c621cc21b81230a9e012444680330e261d1c2b388890392049436b8871048e055c43b40638492070c7df40498096086c042802b01ca053c0a9815101ce208c10e843702aa1f8433181230a9e0514126863b1f7e1dec0e481c30cee222443983990ad221fa019c15102aa053c3f08399073e21fc2b288888057048c478804b04360214413821d086e198c0918155028a054408384b301c61f9401988c903920e7c024889d005604a42448487222215ac45f402b82a2021410d810701c605543f2802b104d0126042821b020e038c41381210246086c0428063020e038c0a88487117e121446181550fca00cc464839f0392012c413821d086e153c087811f01a61a5433a8049011104860a8815500561f92087c15502a21f941cf81c909da13a404386850e963ccc28783f3057a22f2031c15502a2021410d810701c61f9401988c9073e0724259804b104e087421b8663028a136c33c802b021e021a019c151010a)))) (q (q (ReplayFast.packedGroup 6 0x3dcc0be8283055d3dee34782ce9ee705ec0e6817c9edb07640494f6982ae171a7afc52722bd04f613f80c902793d6e130864a9e6b0ad479a4f5585920bd2078c0f101de0032047c3b3011d3d2e0e990a08237097c08d43e584be458a0e8c3e503a1156e10f855a9e8f080c011817a9e83140c27f4f3b893212fc2784f39a3de0e2a79bc02301853cc624d831d09053c7e2b4905a9e2308a40614f0b8846108421d82e4822f129408b41dd854a045a047c1dd011d3c1e2ce80031d4e0f220e8c59d079505b600f816d06d20a140e881b69deb07843628e7d020d3bbe13e81d1055d3bb60c5815c9dcb111c3044ee38b36171c2e084470456183276fc5710ada3b6e1328f7c9dab16741f383c89da713dc27a832d07960f3425084390bc93b4624c8439097613c2753cea71e113b060f88f409d7b4764790832e9d571d9c76d85a69d53452c1a08f6f065d3a9e162914b07950bfe17f904b0a5d0f661a282c087a70f4c1ec4ea38d621b246384a93802e004c00c8a92928b14044a248a98b4622a2746c0211efd24c61d1893088cf010c233418d8a0a063226ac14d09a912ce33284b2895f0ebc257487d8d56381a3b7c2b50edd1446020851090e321f4438456b8a9615aa244c489058930ee2848c3a9cff152c70446ab8a7e1aaa356c0210d59013e1ca804e886f152421b479980861e622c4c5030b1115962838564821705340854e71856a00848514e6b85663a3251ec15f147a056a494c2b5125139a62cd8547024128fe0f98a3e9cbf0ebc82d4e51875e10ec18449b5856a14144da4e4b8032329a6cac0050e81364e29d8e5e928f01041be8021128d364615a8f3a9b1f0df47cc4885808222126c4c599236d35ae31f8ef499bb152c005800319ba233269dcd3b012a363a696cf071f520b3233cc0070cf133763a0818b0a0a0664153815d1e3607ba66dc63f0add2a162a18a8498f731ec6694c87990e328a372c6e10dca1b1c66cc66f20a9077e1fb81de990f14ec6504c7b8a7633423ccc54b0f311a062808eec83bf1a041db86fd0e0a39d436581df20bd174e2e982eb0be214d2638c1f3202923c60c5917883bf079c0ef88f08d030fdc3408ea098c310e42f74c4782ba057c0c4918e987708040d7817c816f051c0a580b6972f0eac5cb4c3985d61b025f0c535172f076c2c94b6798e2025462b4b4987ee3b42567ce2922062f523a0c5050e8126b62cc85fd0b811856363876d0c2a078a466c5051359185646686148d2f166434b4ab99c0215146f94a899c0215046fd4a8787f2115c1b28ebc950b0fdc1b28fc894fb150c2a28e508cf316b41a581a50cf2440a527c1d90121119e2a48466948f16642fe888e948b3ae41db4a4387620c42520c5431bb128fe8818063147b079c0bf8ea2940f347404a8d7a93bf0a1c32f49dd801642b24edc8e723ad276631f85c6937307d475449b780262ca24dac54b1e3526ce5208095149d26c606780ba935f353c04a8d98935b000c843499d88fe00aa4ccc5411665261e70185451c3525fe70785411c1125864b085450a8639c24b0ce6b0a8239a24a8c703232d253e11b8e2a88cf0dd41bd84f1068e119c196488f8a0e223a2aac4a507dd090615084e9054e09042aa48bf8a0e000c04a88be929b45040af494b898a197246ac1f711a9251e172851105d125162fe83710a6a076c80845679fee0fec2b345598a7615624a0cc7b012a319249dc4a1126b129412249338a960cba319c633209124c627384e107521204194492f99fe02546b0492d803224ae0098ac88ab316042ac490580062412493c599124d24a62a58eec924f17f42e24511849e0df4288918c924b14fc471492388ba0c6248dc5fd02be048e2e281230b85245e2e285c30c820fba48ac2ff0b25243629e88e2920b062c3a0817b02ba056c8ad82a109de0aac0f7905b06d2082247ec15d22b607ba3a0d049031605743a0815a91eb07a48b448f387524622478d10f02cd23b68d39062911f17bc44782e891c73abc471466d88ba08dc08f866c91cf09ec32f48e383e642cc866816691bb171c2e088cb845644b2232c54b08c922fe45f80d31196032c265909c91ab33f40f98d6a919b18b4466476f8a961dba466c1e70b8d1b0e36187171fc5232e06588bf00ee034a464c8c9012a025c6c948c999f202646a448c79c22025c68a48c59a32230e04b8e149183337404b8c60917f080c20d856502f6426c06348bd84b207ba33fc11f06d619fa45bc2e7043617ba459c1e9216522c629d8f0686b30d441ac48ad9f8640321ecc3d91939214629f8850915313c481283e50789228e20882e891430e041bc84f08d5b105c1c082e88d3f1a7c0f246ab8a86389233fc1ab0a7619fa232c6ab08e21194356467f8cfe3c1a355c32f0d560cb244fc5f307f63dda179c2f3095522161278884913b07cc754488d865e223419548998bde223e1409152911b0c7489e914b0491222e0fb85d4910f10141734885a31a0df489e85110491220669380971c9521fe0088b5290fb026404a8d2c90f7314404b8c9c90f3313c04b8c8690ef40d466c47f18fe2025c67d48759a36025c70b48739a1a025c6f248719b12025c67948518a76382241ecccd012e316241accdb012e317a3f4c7e90132025c67b480d802e2e5a3facfaf020d1fc66a580951b291fa66a380951b21) (q (ReplayFast.packedGroup 6 0x13a41e783ef07aa0edc0f387050d960794119802b0c763e8407b8f2b0f52010c2cd8f8d0c3e170c1c48fff0c1918ee359824087ab053c0a980c3018a07c41fa8f42813f027c51340e785fa3c2204fc09f01ce07a453d8761049f005450540e7812a17e427684e3029e13bc0a980e714f6009406180c503e20fd40f086c90e060eec226849d1416003c4ff40e7812a053c0a883d70152000407b80f904661d92054c14f02a6030c88280c4813f0a9c15581ef09d213b41f885f902a2054c04f8a5303d20f5c457809d1095027e27484ed07e217e40a782a70542054c3df81e914f6039c04f80a91072038411e884e81cf07a427484ed07e205440a980e7014620aa073c2a7055607bc27484ed07e2138c0aa814f02a20ab40a983d5014e29c43e78823058a3c240ae8f9901ce20bc23f831d049e20a40328a1e81cf054c0a8814f10460a9c073863b104d1efe15382ab03de13a427683f101c60f5c00889fe81c7053c0a888af1232038c0708eb48bf317e451847a98482053c0a882a70542242c11f804301ed1ace7c685fb8a9616e2120c4e3048117e600889f886b724a4313431b829e054c06180010d42085e0088a08809b0c6c10b89590a12138c0aa8151054e13bc15682a107060d6c0db87a90002000c002804d031628844fd898521463ba40d3859300b214c48e085e31e2e0f22026c7ff09da13bc18d830f09c60e0c1ad815502a2285c4f18a19143a17ec50a85f920960bc40d286b3101e233c0268a008f530ab415084e309de0c6c1c1835b036e085c82487a9107619723d4c4ef055a1654276830f056227d43dd87a90f7e3e3c2bb8a1c9077085c4ac85090636138c277838306b60ab415081b7209227ec77485f90fff0ab415084e309de0c6c1c1835b036e27ac52d8a1114bd17e627782ad0b2a13b418784e30706285c4f18a19143a286c50a82f121bd0d6e10b89590a1205540a782a7055a007c03d85f9007e00e480a828f034d0c6e10b89590a12065c15382ad05420acc01389a113f60c6c11e823f1dd2069c1ad8fa1210a0cc44828a28863725644fd82b3042e1424015831b0a7213fa18dc21712b228b42088249043a27ec013850909c613bc1c4831b209201d485089848637138c277821712b228b4208824907120d8c22687ff06361bb439d89fb004e0acc2848155029e250c80a8ee91076001c03c81a914c629844588a5e945b085c4ac85090b720acc4fd890b1dd20d6c01382a7055a069c7d089a1120a05540a8803b00b20cc40cb8a2994c6298484a8a5e93f716842cf890a9343009c0a78153117e106c0624943842e009c27184ef217120ee00f82a7055a0acc2858e8321850e1627184ef070a053c4fe883b134202bc4a149f593ea27ec5324a21831614140bb49e793ce00445104a1189da138c27782c705e20e141878f8e93db27b40088a28941300544f049f78be644924fac9fb14d60bc44f84217842e27dc4fa49fd93fa29d48258a7893fb0d9c1b78a7e93ef0ab415081b309c613bc1c1815102a629745318a5b144e0d9c49088a5013a211a4fac155029e138c2778383055a0a840d9807f0b7d2676516801113e9261680a88611215243e5048015145d189e04b9086842f085c31347ffa01627da1adc2a7055a069c01d835a8c4f28d400889fc8c4726143ff8065121d16e627182a709d20a844ce42178542138c10b85070cbd085e31182170b72284443045b98b720a9c15681a7042e188c1598627142300fc508462794ee138c0a7815109d203e423e86271dd116e610b8623056600ec430890b14ee00342dc90a294ef0ab415081b302aa053c00190ce9217138c274847d14ed21860a78151054e0a8404c890b10c1085e31182ad054206cc15984e302aa053c15384e9047a00ac241847f0b463ba40d38a110072085a867c0790b7d200e7e88a2b002227c2311c4e30542197427184ef00c20e244ac80cb05560a84102850705660a9c156859f0c461044401901721873ba40d35017800e138c274803b202d200e27184ef00c20e244ac85070566167c06582ab05420814311841121460b9415382ad09fe151c0d3835b1f32200a851c4ff00060004271814f02a20a9c27482ad0a8e069c7d7910908fd188e2cf8507056613b415582e105d217bc00090a10c1e3c6c31186210055428615982a7055a3ba417e835b034d421e27182a709d20a8404a899c92b30a84271865e92430aac15382ad05422482401c4e309de01841c482ad054206cc15582a714ba27ac52b836b0356200a490c1ab14ad200e0aa8153108e200c0188958906f047c0a78837124142160aa8151000e0162825c36506d6285281ad01509c613a42d1901788fe3eba80ac4e309d2120c53b500b802228ba4cec23d13393fd61b782d09fbb003c50142df89c613bc16f838a9fb7004c4f14fd389c60a848c1865e9f1f05540a78f8e94ef00ac15382a1047d27ee8d589fb05de29da7e8c013003227927c7c9111f1e200403487f29f1f05540a78f8e9f931134119802a8b73138c0a78151054e13a41508faf0c4e168c11f85b88c4f138c0a7815109d211fc23e862701ed3ebe27684e3029e0a9c27782a10056127411e4fab847a00aa7d4c1d30329086e109821b05fa1a940ae4f9985fa06527cbc4a107e13e560ae815f030e453a210c4c308413e0e109860c9eff) (ReplayFast.packedGroup 6 0x93e0aa81511ec616e2120c59f0bdd08fe29d8d2c847b14fc3ba41b9805628ec1fe8a5481c7150c7e040a9809a057a04fc92114c501460aa814f0c4500ae4f6805104aa267401588028067013402f402b80a2025c04f82550556053c1508153015200ac1de80c7018a00040118207078213b4277830f238a0af40aa815100b20a9c15583e703de138c15688610c4242942a491008057027c276805104aa13bc18780330b7e025c0a782a70542054c0158233047a08fc430804320e6000406181f113fa3b12054c051012e090402880971de613b412a84ef013e0c3c01982b709c60aac0a7815109d20ab415081530152081c16280c701863c341e1800110c2038c241804d0d4e0d7c2a3852502b5038e0a78153018600040aa8151054e0ab47b190a9034e0c6c7ee89e4815313b4028825509de027c18780230c6600ce0288097056e138c155814f054e13bc27482a102a6007406280c3082a081c2828f87037209041e180a900663cac0718041058a120c774835e80670a9c150803284830a9c150802b1e5a0f2a0dcc14f00a2054c04b801d018a0a8415b82a7077a24dc7d5409f80a2025c0a78153013e000406282410b7e0a9c150803f037109060288097013e054c0a78001018a030c0f8824106ce3c241de802b04663b12120c4ed09c6053c2778f09077a090424e8043121d090615382a1077a3eaa04fc14f054e0a840a9809f0482093c0638fab01023c22127c241013e038c0288097056e138c1558155054e13a41508207082a16841e68483049e094402686be84a313bc27490d6849f151c127424180a2025c0a78153048210542d080c704a20f3212dc343058109462d082b705820c8c127c5e909fd090604f80e300a20aac0a782a70542054c10380c703733eac1de8f0881c7014404b82b70d0d02a62828edc813f2184028c5f900a200740118005000600041208307013e0b1c155814f02a20ab415080a901ee03e4128815d02be065412d86810f5102a627684ef09d20ab415085fb0a020b7c0dc830f07e23c244fa8f8f1fb6284a028c24f04820c1c04f82c7015a13b415582a709de13a41568051012a24b41f881ef0bf614042ca835b07ae07a4071899b149229445268581058a02a44d9435b89d213b41f884ef07aa28aa054c3430b7101462f3824f015209040a781530186080c1ad830709da13a41f889e502aa0a9c7e8800f1456280c15882c500a21afa2f3c24f015205540a889e51fa2003c5158a031ec6405a1adc14f02a6030c0f880c507ea1efc01d804306b6281400789e886b7013451e424f813e0c1c27684e9125a0fc451b8a7115163c2416282eb0662093c54082cb8a8643ea127c15502a23d8c1274241860e027c16384ed09c6053c2748153083a031c0f88765012a0fc412083630bf224b42f38a8f14e20fdc78482eb05961b84363870103ca3f241ad45e78bf213a427683f109c6179c0f28fd5046628ac0158eff0589179e15382a10d921c0c1ad844d1f5509062fc809f058e189c2f38153029e13b4271841d018e1d9404a824119ba027c1638153029e13b4271841d018e1d94496862700460554003807b09d20c1c1f8809503e211fc015823303ca1b143648e7d0e060d6c3ff8f0905d617ac2f68a5508b22a0a2f6c2c7222e3fe44fe8a0c8bd72a3c5298a8107ee1d9a2f3c09f060e200c27484ed07e20b1c27783d5861e3c221adc3bb07720fdc54783d714710c1e04f82c709da138c0a78153060e02541ea8307012a053c0a8835b000203dc07c8625060e02543d4435b860e053c0a98095018617ac062430782a6053c2f680c706b60c1c2f3863a8bdb0d6c18385e90c750d6e18382b10482027c16386270c7613d47e943078482027c16384ed09c6053c0a9835b060e0f563b291be860f027c16384ed09c60aac27782ad054218c418383d5004600744fa81950b2a0e2c0dc8f8f141e28744f18a19030225a44ab857712c50f560a7815304820d6c06180c50bda0f52318c5010bf709041eac9290b710d6e04f82c707aa17ec313850106b5189e27684e30556053c1508153083a081c06345fb936a189a1eac4ed013e166c16384e30556053c0a989f507aa107430680c7122e07c40f381e10d8a39f47e88a69209a29ca1eac2c702a613bc276830713ea13a41f782ab02a20ab41ad8509125a06545158a6b13e229640c08891108602844b24217830212aa04fc4ed09d2027c1ea800b012a24b4120899d042e141c2b2841b0d66277417583ef14da17ec0bf863114d612ac53746318c6226b22fdc507000613b427782ad22ea164c1b44217933a17e41ea892d012a000c003809f055605540a782a7055a0a840a985fb040e031c10b8a391456289431d81f513ca0b742818a3500f628cc0ca81b9141a06040d58954842f17ec1fa84e3055605540a884e9055a200c31d82d90a063c240ca83cf076e1c14365905903c608cc015847f1ec6085a2fdc2410b3617ec090476589da138c155814f0542054c20e8207004603121eac99d013e17e40a78153004a43e406180c503e20fd41ea876510051ffe524845914cd1efe0a781510f7d1d96285814f02a218ec7d087650f7f03dc75680f88ecb142c31d84ef09d21ea402182c51cd20d7a1eac153029e009406283f5018607c487c89a10a16027c2fc84ed09c60aac0a882a709de))) (q (q (ReplayFast.packedGroup 6 0x287e0fa8108943b2a4c50dca1b159a003c5cc4a1b802a004454e4a19802e285e548801116f928561b38f91058922be1749001115d284e2a19148942304741fa80cc8e17010488646398a0e10441e6855b87920ba48ed84bd0932465418b44458892111427584e51e120d7229bc2af0b7245740af44658c721c2c1ed427784ee14da1ccc03d08c9096612c855a821b0e640864a0f8cc20e4480f4a0d897a0e8418b4a0b8cb212fc26283c69413111c30549158a0614d448a8530940b130c2774a0385fa140c20885a105ce0b8400180e7105e0f32500c5fd0b32140444c82d3128927fe2fd8eea93fb0acc7a049fb807a15aa4fcc44318c127de6508011165527d620c837b05c51b0e0f486c320bd27c62a585e3057a11c419649ed8b420f2c1e4845f08020c5a4f5c04308ee18ec79a89eb057a0b6c1e349eb86760d0478483df062e102c1bd82e0916b148477d41738be642c20b8c17102e622d24f4c50b2169279e0fe82010b7927961d4830e93c744f410e83a1058527862a5859b024126ce10180d3213a033213cd18103fe0a0c79b40f981f209e407f49a183ea27da4cec02505c9266e0468058931343442d9498585d2476c1e1474388ea0f2a138cfb507fa1b843ac888a820b076c0824183873600d42898182809f013c03482730e8504ae13884b902552596275843d043a0e2a4b0c29b054a06da4afc02505fa3ffc7f9858909860dd42f1831706820afa4acc4bd071121864258861189d0a568538295052e109e21380d484a7095c12949558292125c85d826c8a57076c295915e92870c1478449218c0e0c5a48cc30907023d5a47dc4c102810e5e0a3839700ca23ea481c0dd062e088c26180cc91f712e4388427984f2050a422c4a110830ea418b4831875a0752057c831015e211405a8840815f02bc058895e9063240c41880b311f5245e6fb8df90b0237ea489c5a1081a0f32487d0830199242e12c8277055d23b6013850b02f242d40ae815b116b09f435848b1a1520ce41ea825a915f3adc318828c91530d140e048a59e7a4132340c3e70d01228631d91d9082600941be837b078e161c31247198e3241a2446c44710fb0e8c18b486183ee3c0a428c41705d11d0e3a1812a909f08dc599484b83e607d463248479a02341c1fb8d029087392c6f7413d827a05021e9c3d31bca0f5c64b474d8e9a37b20d9c1cb036520ee25e8f569073142c12491db097a0c5a41bcff70cfb047c33e482f897a12641ef85e7062e0f547fd482d800e000417484f70791083606280cd088a0832414c01d025a0312128c01d04a11abe01286ae904f150487648038d8a1bf47eb47ff87420c0e18182c08f7f130c16083a109dd1af61e486bd07991ea62ce83e700551dd615b85a31dd1107621c841c8ecf115c74547659cee258429f8e0e805700ac1e4474189d61384010801d083d1ace7638164805700ac75346b1805623b2350c02b1f291a5e0158eee8d0f00ac75e45e580561792340c02b1e0d18ee0158ed28c6700ac79d463180563b422adc02b0ab5189e0158ea88c4b00ac79c462380563dfa2fdc02b1b2917e60158c4686b300ac1ac45ed80561d02233c02b08cd17ae015888c8bd300ac45445e780562282232c02b08c915ae015856a867f00ac19f45e38056477a245c02b091516fe0158e8c8b7b00ac8c745b980564642244c02b09110b0e01582c28b6f00ac2db453780564512243c02b090d11560158454838300ac0e045258056418a278c02b205d13be0158fee89db00ac81e44e98056409211dc02b0475138e0158f80894700ac7b7449d80563de21eac02b1e290f0e0158f20870b00ac4c44317805613c2157c02b055d0c1e17c82d586760b02155c02b06f613c425182aa855b0d0c16242ab8ada15cc0c2c1d722bd034610880b3006203447a8818483ab014c0ea42a782b605741608f090ad214cc29b8501088616f4115860a8543010421b4133807e04cc8484251825a3e8c127c0c5041b088c06e41b985621a5a0d8c547230505562818ecc82a70b541604151882241ca0a7c82d116902a62a5914d08ea001c197409f8b460f1204ec85110f901462818edc809b0d0c2a4856c80671044124402b860e200c0a881551ec6013435080390b7e00cc028830702aa05444018f63009a3c043508001000e00e41278033013a056c128802b09c613bc1c4809f02de46c428589fd070a20dc0dc8a4a813f0c1c401815102aa3d8c02686a1000200e47808007049e00cc04e802b05420ab40db817d0556082204ec80302aa05447b19035202a02a415882ab054e0ab415081b700a214248c1817d1f5e07bc30f83e71daa178c2e0405185560a9c15682a114ad00ce401824f060e05540a88f63009a1a8478080390002056c12884e3029e13bc15682a102a605840d880330712027c02889fd1226211c452811f013a288a028c80305560ab428384111f320b9a019c2ad05420c1c401815102aa3d8c02686a1007205840d8815b02fe00cc1ab833104a200ac27182ab09de08341c4809f02ca014435881f91d222a0c546836b062d093e401815102aa0c1c7b1804d1e02093a18bc6ab062d0d6e1e786dc8637167c7644307860e003c00a89e4860f280c00889e085bf07cc51e403382aa0544019410b886a042a12ac5490ae5094601589e6815305440aa8f630151) (ReplayFast.packedGroup 6 0x8ac082852500fe031c05485330a0646144d685470ada153c2d28611016209ac5fc873f12de10bc249824b039202840d5895a81632fdc423896e815318fc2a3856d13b204142cd85c10456153c2d286110216183411888cb1dc613ac26f84290a4a060c78480e1069602a43cc811903aa02c40ab824b13be197c14080c7015e31445d6810319dd02c608c80b1021a052c01b824d046a0a5c13984b50726002414a882084e7239413989ce852b052c25a800911ee265c24880a100ce0a5214bc8ef13aa09ce396869904d908d640d88e913a627444e6839d0cc208d2126c0370a26112a086c1bf073a0434415886710d2219442f8665046b12d44aa410d873a053411a886f10d604344314235806a0e740e2814d0cca144c1cd8b6d16ca2c0c5a6874b07a21a143668677010e0bd4228836d1d7d02c608c80b1037e215c42e885910b621540a682348163052c08c824d13be00c44e18811138226ec4e2898b1272199424b80b0806312440508031102a271c4e489bd131a24f433080b184e602c41cb40318cca00c4400880f0fe60e5413980691026052c25a80b10e2100c60e38219006224441cf8426849b1f9c46b88cf11a623644688235873e043625a810c8393092c11a87f712d6259c4b48963092e072211ac24d046a0e74330825312aa1de43a3837312f212d44b8424d8ff61fe468087fc8497224c44887e3112a225c44d84b507260534004423592ee25ec4b9897d0922072625a84b2837f1f743e787d90fae34043ef41838c7e042c77189d90b361704115860d0a8e15b40c1862b063a03860828f09034a03820c1c59b0c7e17044ec822b0216183426f88e6821718fc4ec810504ba166c2e0822b0216194c15741158392060a086c42b0011042e0cf810481b7123c31a40098cc2123c0044005820a166c31f82b5056e1634002808f01b5038627284eb06b9036e2a3862b097e11fc273849b0ada03460eb8594811f166c31f89d90b820414115827b0b71002636987730c6900164ec810504ba166c31f85c1045620940eb82af04d2149c29485690c0e26b428680090b1a0adc002800b0566151c2a785a50c22018c08a89210c5640ec25f82350a4a0c344ef8083093a023c06d80e1066e03443c687b90f661ebc3ca87b1086a19841c8895481a303443c487870f021e143c180b501423142068c48d0216198414b84d70f961e9c3d6879b0f220284068410b829a09343b986350f821eac3d387ad0f361f143c8842d037e0844125810b021909362698495049a1f0219bc337096e1e7a269c4950f4a134c3c74495829a10b424a40e1891a1e843e187cd0f921f1c3c587bd0f6a1e5c0a384b901c210c45074921820a209431f89d904ba166c2e0822b03ae09ec15748258b3618fc4ec85c10456041415882b509f2151c2b68f690b72018c29983a906ba09ec7d8482389ba126c4ed458d93b204140ab858c8a4b0a14292458d8b3618fc2e089d90456041412e85470b1a15b400580090b72018c8b2827b050e03da0c1c21102c6060a2c6c5470c7e166c0eb823b055e18ac32a865308d2208c275858d0c19208e49085948fa707b415747d1893612ec18b473f8e7e1f643e880690fa5053e0a78825016a02cc4114d01896a0e4c3308954820b35ac2cd863f0b82151c2b783ab020a056a66ec50708220b82630ca6318b711bc18b4c57804a476a623c20103fa0aba41bc1ab106d228e0108507114528162a58475064d22361a1825b08820b12221c003140a0b9a1bac41106f60dd42838317111a110c173800313d930ee1d58f1e95270bac2554a918b420f324a1c44312852a3e1d882c0951b009c7a94a8b84120abc0eb836888e711cc1464a83804617b2540c477008643ac19484fb06f60dd41e583cd01f210e425283169397140c17e852f0886039a475c63f0c820d7a084c3fd03f2042246fc45505891ffe17e87fe830b18fc1608d6b030a15b209fc07b027e01f246dc0070f51124e62b849318c912561ce86d289270fdc62d4481864e0cac0218480891b1234249848f0922237a249c48d11b6125c4e5448d891a124c24a88ea8e9b3cf4083444b925a2d32118c44b046218321e9c3d30e9a385a53fc43b075210344d684a7062d29ee30f8f3e94f3152c1934a7786f2008417c82e294eb0cec18b4a739dca472c30449f18a96439c1ec8eb7074627c24ecc59b13b129c60d5838694df0c9c31882e894db0dbc3684a6b953200545644a69854201042f18377215126664cc8b2c94cf14ec83d494b8bde09ec4a54a65808215aa531c3cd079629862058a5f87c60c5a52ed0d11fc5296e1a0833b06f611542838887062d127e02c849f00b50d460d283511ad529662ce83e7058a3c242e0844709c5295e27d85c494ab13dc2e248518a0e2142529c3a3076201ea528cf0906e20eac2f14a4d8bb20dbc7d2493b89ce24ea525c37706551ffe17382e50ffe2812210c2e708420b922edc4cb00ee176a277c3ab09dd292636082eb1caa45fa3b3c5450ecd291600e8f869477032489385ee8a37146c2f74a3987f629148014a3789420c5a51ac54506ce1d9a519cb25146314fc5954a2f82f605740bc817102b528b600f8c3a945706bc8c04a2983ee3bd2513c509031207f40bb47f58be60ff40fb87f4944b0dbc11f4a23830e056a3f2c3ad0ae10e361c687e51f45)) (q (ReplayFast.packedGroup 6 0x9462358250891b37c477c8d6e8917003c5c5447f956a003c5c244658302146222fc99d1e4e1064420430186020c5a228c007055e19cc2fc4433830e0624157442f830e06243e985f8885b01041a1888d06720b147878a6907e108960e1822514120b9a215c1730d6a3e2a214c34f0e11109e2cd86430b85107e7848f97058110061fb875e87db161c220831687b70bb44524219804e08621e8c5450e510ef622e866a87670fd428d43ad8b420f342808048873f0fdc7cf439d87ee1d8a164c1ab059102f61fc80bc8737089c48543978876107a1cac4f5031e181429884fd09f6456451384af22850e4615a90e8871f17cc2e843258c8a15ba0a9c003000e0d1475b83d9064a3d940a9919505f20df41bd8935062d0c96001848b09ea0c944574387800e3adc1ec90e706ff161c220837386fe0c5a1b8c3e108020f121b6c003063a001c172885108aa0c5c787832886b3200c05d430d85f60ffc17340d7861a035a1a5ceaf20590b560bd817d02fe06a416a433780222c0a18ec2fb110d0c3611691a885eb32c400a8bda85ab0e1c7e184aa85a34724859871503e205f40bd81a902fe22b41c342c98cfa227214bc7f1012a02646a542958e7615ea149c011156909ce0088b2084db14d45cb852e84af060485f425397c214ba128c45f062d01262fe85ef05020122126c10b03260644157424b888218ca05fc27f017d08d6039907084632ef45e2823717ad07560a482bd1e2e00840ea4219893246540b64211831642d2103c10f2001075e01189b283ab138448c4183812e2282027c183009d073e01e89f0838f026454041c5888e25920dfc5450aa106f604a8250826713840994183815a2352070c0e102bd05de04c89ea82db009c41c41658a0a47020b1c02513e9053e2d18742829b0254414414b893628320a4c4411089051e26689de8257141c35641198bfa16642e08261124d0456280817b02da05da086c4c50bdd042e0f686471b11041688e8357034a018c881852b1de20382081c3b1149d03c68c38a8c81c3056c16282c10c3a14ac2ba40db88da187c52c40b9800602d628187fe815f0b042808a5106e217f42708be080cf000c003808300f602bc033908e815f000c0038a53212100be37e8efd07f239f405786c1005a02e408e82d106de39cc7f580ad1cea00bc1758363001e00444968c97016a2fc41ec8b7c816b0b040018007010601ec0d481cf075a059404983d9223a321466780b18a0a2412057c0110dfa39f41fc8feb0e0a1b2c73a800319c232d42f68c711919021e24d84bd063a11f404c8f308103021c040863081530ecc3f240a188760ec418b408f880a0c5a040c439077a020416a83ec810f0ef407e4067875a0b02032cd2703ea3572027cced03ea33f201ac1f91ca500c66568011166d0026274901a800b0024082859b0c7e170400281d71ebd002608280050ad20afc0d28a1c800b00144ec81050b3618fc2e0822b0a8e153c2d286110ada02a428689ad0c0e208c05780b1001213fc4fe85050a420384047862b02063dd42928f85062e20c4134838f00620c3421283b5212602b408c8115021a052402780a1224e1cfc03280f104da0a4c1088779006a1f52032c10b107e21bc0a38848809f1244033810b009e0f6c383870d0d521d1c0a68953135204ac0328820809f1344218893f1392013c4c7406789220524078825704da0844232877109a210c43548809123e46744c140318b3618fc4ec85470b8208ac05489ad000a13fc28280e10ada208c303808f02060c5c315838f1f0a09a408280af0a4a20c47ba852113fa02c4004850d0a9e1844893807f0b4a031c01480db010e052c10c80b501e2042c0c181c7014200c4033803710420a544ea40f18cc2095c13687790efa1d1c7df814d037a071440240b5829e0452043c73f010e02d206dc0f10231021e04381c5006a1de406d8253105502d6085883f10de21344368849016a051e25c804e810f06fc3ee842b0fb500d633a8747010e053401a885a821b060c13687710ef21aa43a3814d021904560a3816311b21fb447b88ab022a22ea0e4c4c511cd071e219843110b9060e4e289d3134e207408a8992821b27344a489a5021a206a0b1c63501b6133c47488e1114e013c44141478ee21de43548747028e05360e3858a828f239445c88890fd60436032812a80cf071c086858b0e961b34033410b937e268c4c88819022a273a033c10b0aee019c5f9410d902e207c40588070592058c2bb8dc28217264c4ca898f085600d47aa4103897e18aa058c523215902be1d083c28013166c31f85c10152181c4d685470ada00144ec81050456169405784ff13fa1484411850d0a9e18447ba8525098a0c3418b842521260e3c1d680ad0232002426780b10e8a1dcc31a897309722422058c0b109721fe479989708163241c37488f88013002444989630ff225c44b68973092e10c426a4009816200244be895d009e2422058c90112b6013c4ba40098162036c004877108621aa447f8957233a1fda057c0a9000a166c31f85c10a8e02bc29084fe8163051c0a687ee815f040c2cd863f13b2151c2e0822b015226b48c280e10ada04144189127015e02c2081c0a9000a3dd2070d03b04ea081a058c0a90b3618fc2e086070a8e15b4058809f206212fc1ac8a1c816327642cd863f0b82) (ReplayFast.packedGroup 6 0xa44209846d079204f410691e5053a23ea170c5030b46280c17e84ed07ce0f7c39682e10756408a2bfcca305930dac16444a38a7e1d12238c11f0f6d0e6628091ae86c3150c869432f8b4611d42a5800705120cbc1b08341078a128c784421785e2085a16ec76f0b4600f421c82dd073110e6283892883bb13cc38186e307ee15fa0a0c29d0281024612281dd0121101e0088b1e87ab0dbc5384361867612841a1847507aa001c1b043d5a29a131421c413f80a604fa0b1c54b0e1611c4203837d231a00840b1845505c50e1e1a284d7070d0dfe17590608097012c7c9834521ce0f543ab404b807a3e4c75b90e700960dfa1ccc4750a960e642d6875709be1bda16ec4f708ea1e4c2a5832f23b20b741bd85e88f270ffc3c9446788ce15ea37bc65f053609ec37b47918a863f323c7c33121111e3616081970662425220dc54308351e2e17890ae8f13025c52244b9812e12e22bec1ab0af91e1e1b2854310651e161fb8ffc8f07464c1e142d1804e0b423c0c2eb21c11df61b290c9079e136a3bcc01f1f0d1dce80c84f28ee3004458445138a2614923b1c5a30ab51d7e1fb86a280eb0acc10180748e97023c44747478dc63ed23a2c7451d65012620885a10092000c523455f88ae157c3a2c3cf1d2a0b123a1c4ab160d19461b287668c370ac42cc84ff0ca2186c2f185c08dd30044583460d8dd216841b885ff14f515a620885a10c9e0f2425f90a489d3104418682e723b60ba4274860d205615a236dc2f106ca1b6a39fc0210169106e1b28e80819717f42cc80cb0836226239dc701200e1852024c4110092193a0dfc1bf1fce157a399c1f506951cb68e18eb11396409a276c47b09d91496292814a8ccb0ac477445e78042179c173455b804a104c14880970ab5075e2dc894c80eb427c01388bf0196106c332800d00ea132c0eb471193c60b02386c70314910e5e1cb82528e13311c1578285213d1ade1b186b68e0f0f3c86c46e5826e3daa229c4530c5e0cc483a456585fa15920efc6e503be3fb482646b3804a02d2126c36f03561aca085c10b049a0abc2c78368872b14242d082b709fe062c2f6839502ba456c34081ee8d1f0ff4083868f13611306260820c89c715ec818901d097e138a382c505031614c472891428dd30f9c80e89e51e11052e340857b203a0c340a582e88a4b104420583ff07ce149423d83168bcf179c17246d3804e17b2366caff002231ca35ec1ab1449074623081d086670dac199468783563b2a165c3e7203a3c2419882eb05950d861b0835f07be152c34343a1874228da35ac413012e0f1a356c5fd061d1aa60088c648bcf0ffc2f3469992060312342c4c3062d19f66b7801315f119de11b8bfe827b04f406240f584fe03d447d46759bae253c6ba40aba12a02ac25543f3871225641f94673804a025c2098f2905c612dc27b82f90982297c1e442238826025c012824e81b3037406c82230c61017e0f7825f00bd19ae77880e087d30fa475b466588360332330c5a113da11ac1e54647807a127a31dc099239e43aa31ac3af04b518ce11b81e2811315240268339011215c22b4c3a30785134e2a48ede86e70ddc1b9426585820b142f68441061d02261328088881f15a4269432984b6164209cc097081e007409c820c838f010c23b90eb065239ec0e34631812e3b0a313c03d1161187e26e84df07e118761f18251062e0cb427e800707990b861f18a610012318435e82e08ad30f7c17d82be89a71874183856906f6134a30ec34709ea13ec16283df07c60b0417c8595062e0f341bd800305d1162e2c5918c849f093c06645c38132170c1d482bd05f6316c1e3460d8b42141c1d0864f078a0af42214607812e007410645d189d2027a115c4f704c21834151822b22e5098627b8a5504c217022e1c49b09420f1a2cac3df04a11636385858b89ea363a26ac19b09aa1932130c2610c99161e836825d84ba069a266c4cd0cb915ee1f3859d07890fce1e683c70b3a0fca1bac5070b420dd444c45779286146a2b6c15f22c222f221cc43914bd0d1e20583ff068e15b417c82c08adb102c1ff834714c20b122b4c30704a20c9a2a8c03d02a6003416d83d883a7074c7a4452f89460f62294c1530721149e0208251062e0ca419f911b0132024a24ec0990939071e1be81c681430104010813f01420b92292c59d11ba129c80e4523a0520c5a288c34f05811196399846488f70be47844417839240820b1c54b060e0084020870b06fa463428884bb08f6439c0b18092811f105c047451b8a060bf41294519868e0f8c502887d0581144e17e903088cf236c80e86272061024e09f8093211e0a7c8334347868229d219ec043067a1524021846706550cf62a48347067a1f442f2450d8a061dd2169c549055a0d0c1838631064e0b4c12d44fd8976130c19344d78082292a26ac26102bd134e8158316880f463424d870a82c700941be81630676101c171406785f20bec01283170bce106409c80670189101e203831689a30f9c00244cf9726004454b44bd86a640aa25cc5a3062e13a420783cc896f0a4420984f71e4d12d62ec836f218912ce28583c904320f32257c9b11d724022180c50323b60c04173449d808611dc31d44898c62122224bcbad092b003c570449380223312149c29317d912464968ae500223152247d09907dd))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c3cc82f919ba197444c829d0c1d01ae0a0831301b21e9c0a0831301b20acc0a08025012e0034209806b0a161b4c10e9175232a112489186b501ea0312035c14104ae15843b08563091a01ac6b78def1be207d426645638282095c2b0876100262c7c0098af9109e2cc47db8b328ac31f3c3f085451436415c406434b9f3a433485942579616004c6d24155925a2c3c0078bc28283095c0a08aad00222f920a0c66904ae05042b1847b020a05542b08c2706962aca2b0c56311c511ee50b8015001e2aaa0a0c66904ae0c4c23d8105205215840aa81410d3e142c01388ed0e220c347b0817f05d60be418b840b04920d8c3a18597156600445f545978b2e1f14625469f8cd211ec082815504ae082c5578c09180e300c602801103ee1dfc3e3447b8cd2095c34f86a908f62e0c00a8bea88f71c4417588ed02fe142c369852508f615143de46a98f822b0a34fcaaf001e2dfa334c2570f4d11fe610801315650bd650c847e84af0bd412b84ef95c6004462944cd88ba3a84334869f0d9201a4748876a84af0bd427786a90922041426681550e5219bc3f38af31a9e095c6ac47e78e5219bc4dc8d188d5313bc17a8313092204140aa81410fce1aa457947e7820a13343cb88ed0e2205fc175907902e62bc40088c628f2f2b7c0088c4e89df0bd424b442b83ea28f21e8cadf001e2eaa17ac42b05ea2d1c0088cba85eb10ac17a87e70f2e04140aa83d1168a39340c083611c9d0f461e8866f09dd1e5e21587971c7e004c5a2479785ea10ac0fc8797104e2d023cbc0110f2d1f9e21587e39db22a6c00a8aca85eb1514215831305ea1f6c0828155028242043ee87e311da1c440bf82eb0fcb05cc5a18011196d1f8e58687df802231fa3eecb45002232e23edc92d0f9b2cd40088caa85eb24b43e687d70da623b4388817f05d60bd43ec850b0a4a05cc5a1800f17b91f663e08b448faf2c340078bc08f9b2cd40078bd8885710ac18987cd0faa1f5c082876511c51f5e3eb8a3f124a2dd23ebc013147e249472d47d58fa22aa400a8adc8fa3003c0088ba88f9b1f3421547cf8f9e2d5400b8aa68f9f003c0098bde8f9b151447147cb9532005c590442b885611ea3e2c7c500222dbc1158b7a8f8b338c1158cea8cdb2c740088c9288f732a40088b32885711ec2a287c5020a40a40aa842b0a16009c4768711061a3d840bf82eb05f20c5c205824906c619b43a1c7c900222c143a18b028f9331dc63a84ab18f110ae105842b16360044648442b8a8a07dc21587c700222bdc7b0868111662c623e3cc69205204147b086811912322c3248a73191e18bc2f989aa82ab02d434081548f8b15143d7850b0da623b4388852502fe0bac3de87c38f822a9c00a8ada8f83003c0088ba68f7b1ef43e08015154205cc55247c195a605cc56c47bd801e00445d2822b173d1ec657b800f17751ebe26780150d33003c563447b88f624b43d8447b908607dc2158699143a24b4587847b15f91a66007801100262e646408c6f08f7009c7b0442b823e08dc22e869e845707dc21541418b3a40741f3814108f6129c84b88dd078a3c3c115434b984a07e41a542d9a03a0f9c0a08f09212e0ea416c85d087e705747d4815e80d70c4c71e806b089a0fcc27b829080d706ac509806b0dda047473a8e890c610fce04b83f281b3009404b841301b213dc1e687af0055036601280970826315c79480d9061a464c26586988aef05747a5815e89df07e46ea902d163d0e162a185451c61050623d852481b33ca43578025012e104c1868385027a03640a080dc899b14fc2a28d5682ab13bc266857702aa0e9428d47b989ca137c1ff83008f6f2cc43dac011194d1ece5b9801119c91ec65ab8011198d0dae5f5836b19691ebe41783df0ce6093a3d6d17509be0e22276c413012e41cc27647ab8022325a28cc3df0a3118761ef861c85ab009c16a472d8a0e22da304c599123513be1a384ee8093140402444e98a0e13a22bbc4eb0aed0db61a184d281130d0c04442e18a0e0db20c1c183096d063e0c78608817302e417040cb8a06032a266c5030e590cee19d82c4850f0a1c26642ff8a060bfa3d3c92d052513561ef8a608653457c19444a7894e13520eac44103a9071626f81c4897712ec41d46398b4218e231dc4770c7509561a182548aa30acc2a847a586820b1210cc50b04311e8615b8fba86e316841b8431d8a0e0c723cfc54719b50846282821087371514491417782ee071a0e6c1cd073512662848f4685570e8c1554081893202020c2c5470309118e04c846289df280c281847b0e5a102c277447b8d0211ea277c2fd09de408a28dc5030e5a146c80882a90c151e6e2a285431b950fce2098f2718ae0fca2e1c011197d118e630846314c50e160128413061a170c11184cb0709063e3059037031e27a23ccc3170132118c1e384a501f1165e22e8e8a870b40ac1c2447b9fe63ffc1f3840b08f60e221dbc36b14e102961fd80a51e860edc051859686f30de480046d189b60f3c36843598dc239f434583588f2f004c65546f78b460a44230841314ee1bda3a2c4590e8913c649b8f0a8733150c6f543698732397c1b441d18a06074427885e68393072431547958a8614fc73347939bfa00146fc4757802232ba200cf3d0801038e1b280e28e170dac7de46f787be12e2276c5a3004a) (q (ReplayFast.packedGroup 6 0x142c05c8525035601ac05088ed02fe35ec6b9822b1af104060988100817306d4050867c8157028428580330042168c16c80b90156060c1868665031a149404e846319f633c467a8c4d02ee33da0c1c0ab0142060c0dad0bd0065060e4968cf28157028405c82d90b46142c019802101560c34332809d031a118c0c188ed0e2236046c1818f82fe2a4a0c6c02106f1060e285852511da1c440bf82eb0f92060c6cc84ab1b3d060e0fb81831166365a0c1c4ab0456367205cc033004206342e7850d017200ca055c0a10066008405581219e4a35b2055c0a1006600840558f251af502ae09080aa8173062c46680b88243168c29c81208157028474f8759015502e648a81d1031d02ae33e907307ea222a050c0a1017202ac0a4c06b1a22342c68f8237077902e605080ab0a16168c0a480b90cca149404e850b1a1634546288d171a3605de0f482d08293028405584908143037c285803300420df44a38d8f09f60ffc20580a109ce149a055c1410156142c03580330042052471b8e0d08ba3a3c745833106c6092480084d5058905260a080ab023e142c289806b029237446ef8dd51bb611742f98e8b0d6e13620a4c1410156142c289806b03ee40cc74f82370d8e38d47ea8ca8823f142c0198021061a144c0c782fd05fe179c25e82528157050405580f9880e3252055c0b90b46142c33288ed02fe1edc04e81f72166079c0af819701f2004464f80ab194103e659580ab165101ae2a1897e806701ac08f8033038e2ffc08f8c19023e00cc0a480f91815052603581c708aa009404b84130a06162462b86af0ce2094409e86b523ce426c0ae40f980d6047c0198097004a104c8a68391038e307c2a082371d2e3a7c0f8869d0d8e18c40f1811d03ce03ac2268291096e060c73d86b509ee08d419091950d5e0a6c14f815f0556069a019c06b02920af408f904f023e302c08f814901f200cc5fc806b0872307c2308c008293052408f80f917fd052608f806b0292103c1a2847a8293047c605811f1832047c0198149046e15040bb8bfd1d4a2fda0bbc23701be0dac2308c068293047c16e8c1e8067047c0a48bff00d6047c0d5847f023e01ac16c81ab006605dc60c41ab868e0f1c2074177823e1b4c17a806b05b2009c29483910cf217740bb82370e523a5c36581f1035641a45fc41ab8a16310c16a8c4482ef24b461a411f80d605040bb8347081e11541a28343078e0c7c08f81ab1ad236846c28cf9121a366a0d5c11f028201ac15e840f068e0f1c22a817704d606ac6c38d6305b633c20d5c26b023e01ac0a082bd068e103c1a283c708aa05dc02788270f61047e0358141081e0d14164814100d60d1c2078345063e05dc12183c7036a0af422a820b04d6047c3eb8d0b05b61f6208fc237023e44540f981aa823f36bc1e88237023e07dc117891c84d701ac0a08347081e0d1418f87d4838f11dc02181839cf6060a0d5ccff1a3a346468f81f5035608dc4c041c5853a1972019c5a10822141c01385ed0066087444791db038a0c4207cc06b08ee071c04c8043067a1cdc1e6837b0b3a03e413591612232057a19ec06b008602640e3847707fe102c19e833f01f212a42f284fb07960f942bb4149804e01ac04c804302910b7603582dd1439158e0088b388ab7326c0f48e0a80d701ac5928011193514464968b4b09df004465e44ed802e2f8a259ce6d1166335a1bac75716710d0671d801316710af61a3840f068a0c7c1a0830706ea0b8466e82bd0cc112765b184938022335222ac40f068e0c1c04b845509ee0a442ca83c888ab009404b82e90d5e0c8416b43c7843a09241bd8454863f0cbc8a64149893a11dc0e3814909f617ac8ec837b01f212a4312831707fe0f1a0a4c1c708ee12cc09083cb08160c7c0a4913c88df07d441344618a8219dc7cd43a7941214c21b5c54120650b6e0fc882685b3152c2d181208593156c00880151545054617c851080d70acc03585a305b2141c0a882c91439054616c850700d6168c15981510fb60b26274800309fe1884327415180d60b640a884110b460b2427480010006193c1e4846d08c20f7c18b82f9069e33741d3849e859324b403582d90a0e1d8c0a8831309221e9c33e82db04ae0b2482942db8822141c01386d30066476c3d642d985b21f8c16c806b09da13bc189806b0b46050405c82d908de0b6c082836b00222cfc59e8b0d15662d0433f8afa86d70dac636446f8a1623b438881210fba4204292817f05d614e43f2436b97d632e465a8c7f06d620da16cc06b09da0b641a6cc5100222b8216cc06b0b46050418980b908de13b43e1849303ee11ec16c85630132424c23c907307c60f7c531840b05f20b043df834d082e13d480080010f5e03e451e826322c9158e2b18011002a133c54a82c91545158e266855b0ac3150c471455b9746003c56b44cd8d322e4a249c50b11da1c44090852502fe0bac29c87bc88df0504035849305b604142378ab100222fa2237c46f00220c4c04e88e316150b6e2d18099212611e48398f6107be298c16d8510892705042858027061a1c4481482f9062e102c4c2446f98d615fc63e414b9d5e26e206cc49316a901ae189806b01b2050649680f58f562c8206cc4110a0e03642b48003063a476c3c182e881b3141c208814b140616842ad80990c72193c1e4800108de) (ReplayFast.packedGroup 6 0x119c27f833b0f4a09441308447206112a604c802a88ff05242a48343058a134c31a861c88fb00cc23dcb2308d7004464c44699bd615046f84465965a2cc43af8b2488c71e2c61e44618df2385222ace290a7638ba068cb250a8a2cca026c04d0c6a0342224c3e7203a1e0478444439c1a1b54701443d9796150c5e844139dc231ea18fc31f098a1462208ca411ba1103e04c8f34837306e4710440b808622c2092c3670ee6049474543ff8d46049474941b99bce06e471143ed982e18bc60f409181221784122404b89ea012a075c69d0d8e03aa0f2c3e71d6d07561a284770c7640a4297828c81d71c0411b845b1f6607940ea80ea86ff0acc2a48343055a01347c484d28603008c7a740518a8e009c285830700a20d0c15682c1232a0ffa171c17f06fd02e628580070a960c1c2f5837b08860fb446f4051860e009c28580330a96014405c82fd200a3ffc171859f04320c021ffc2ab14dd0f964958c96825b2c7c3c58dd4806300cc01840f7825a03da1e6c2f70a450c3639e830c8797167415b8f04878f2cfc0088cb2877f022c35f43bd8022334a090c469047604821d3c7951b2639821d0c45909450e3e1cc8de2870f169c22c8fe886f30fe42798f2f0dc60de21c2cb5d0022333211ec365047909561eb8c9a81a30954068804c87032cac29d8b2c86f30f3c61c8f0886d729f46e8435b870a25fa1a3c01116450d066a2878b15d10cf61788ff0845f0ad41174295852a1c82083c3fd0ba6041a190cf7b13610c361868e2486230e9c299430d8a7a38c2181c1ed0b8d0c06129843d0841082e04b820a840b025c10242ff94ca152c1c3832e85cf0d0c0c242dd81fa0b12078c0270a1603c40ed918a804b009416e41199f9e26b408c864c85bb0c1c7f982dd1ffd0866169833904320ab2171c307200a0b764af85650b120b4c28d42db8b02214a16cc1810db50b461a7830284570adc04b822a857b0e2c127c4df0986132c127426d860a1404301826c8523139426f847c851f0bc4255426f88b608dc5a4426b877e17ba0c9c3fd0e3103964dc80e5032508d6282877484630fd47ef422f8a923d62115c0411d09088e17784b4841b008c79a420b882a2a42102c5090b42008c1018415147507560f88a1083a30fe436841c7868615242d1826f0c3a138428c41c59fca0a32074c23708b603a20dec3d711e906d61ec8eb705d60d6a0d5c5fd1295064e1b7857c829b001c21688b082930d0c80e400987be002206fc4652059031617884b48173000405a407387ae01ca058c8e31a2502ae1598507051d01de3b38fcb216d01ce0f48a5c80931b2c66c40338092025c2098033004201cc1be8d8f0b160b8c27b81d5079101ce0da80b90d9a012404b803300420acc06f807301720d0401980210092025c31c80b900ee02c40a482b31d0605544bf80ab09da395a055c1f501563a9205cc0330092025c05c8e6b101a0c4c01980210092025c15981b5029a01ce0628073001905363e680b9836a02e2039c049082600cc039867307be20b2062c049012e104c01980210566031411186071e3a1ad205cc0b9016200cc0108049012e18e41598e83070a053482b8d7a829b1f0c1c28ea5109e003c11840b9925a02c401980210092025c15980b9217a00340c98da31ac20e143918ecf029a36c20c9c049082600cc010850b04920c34039822281730c4c05880330042012404b8639082601dc05c8dc11b7636fc6d981491b7a064c6dc85030b123ca41b181bd0de635920c9c723071e3b3c0f88fa31aca053611b8616829302c40248097082600cc010859d1cf20f2425d90a5025a083203bc049082600cc0108249029216248248077044505260248097082600cc010850b049208748ba838109ca4654224814d0e9102c60198049012e104c2d183c90dee00840a4406b888e064c0d5404980660084035850708220b9c45185a1038a02c444c80490327181429688fc816301ac2088033004204ac0e283010f7218e4003850723b6228c2d0850d0ba217a425283a10162064c0ae81c70b0e056a0e3c15d00b2017404581a10f4624520c9c72d0326194c10241c580660084035850708220b9c451812b0b42071444c8447035614948ba41c58b42141c1598033004213fc20884e922ea465431083c4835707143074163802e2efa0a4c2b31d062872090c11301fd02e63cd8dc50a82371a055c237096502865898011190901ae03581410a06144c01980210f72140c0c682fd1fe63ffc26a82bf0156179a035c0f900660084792806b1946024e0088b2c80d7050404980a1024201ac0a48163017105260a48cee812700cc010804106fa0c1c1a3858d0a52024a0b1c06b20ad048605081410066058c0d581211a3a158470641218066058c0fa81c71a22346c2a18120838f00cc0b181c70ac238120e3c03302c6415c2a18e0b164a071c17589a0838f3c2447183cf0a86382c3618c9a835700cc0b184d1013a415c3db418380222ca2050c0a102ef3b9c585412191663142049c46b0125047e0ed913a817335ec71b81f31e89028605c811f014241dc0508d19017202842858525035638247178e1f1c5a048435583850b461992090c22b02fe23b205cd045014302e408f80a081570d4c28d40a1815600cc01080a1024102ae0198021014202ac7928cee815700cc0108f250156))) (q (q (ReplayFast.packedGroup 6 0x321c01e83b5041632a425b856a8417049465280b10a1e328c1f28065194215842338be8824b02c42f0850f00ca0494293820b07a612a42a5801903d21ddc6f28de121b2442c74c871f1bde113411987170b3e1dea105c0b10bc2143c03281250a4e00f41da856b00321ddc4718872824b02c42f0850f00ca04943108125016217842878065061a00f402583451d6e0f640e083cf0c3e0bac27d82dd051a082c14c8e171bfa08c42d6420b9d6e0f3c03281e90bba13cc37181c4824b02c42f0850f00ca0c341f680190e521b2c1da82b51be237b40f488b31d3218cc0f981f5091a21c46868def024a24dc10543ed816217842878065007a111c0ea8561068a3adc1ec8595079e0bac1f68e271bfa38b460d86bd1c410fb6186871f0e2e1ca436581e90bba078c2da867507da18bc25a8e308c4300640decdf11bda37a40de8de48bc302c46e78dd90c6217842f5c5270825178605880651bae176437180191b9a07146ef80b100ca375c6ed8dcd0ac2119c60545ad80d622620e2c03d068a0f640e082eb05ba07122b0c5611d6d165616880908ac30f7c0ea8447068a0dcc1468595011a191a2adc2b70c9d12de471887a895300646f640b181620502209c0191b9902c62878105016237442ad8c9b0826380c04e8e0b07ae17844598e9922161b3c74f898903e207d4119844d07ea1cac2f88e0d0b6a09042cf862d09ea18aa209c4130a1e041404e44138a1e40a401980b11ba2382c64d855b082630440828e07116615840fa8e0d1de60f3c1ef85e109720b4425b44138f121582058c50f016200cc08280f90952104c64e88e30e8a31443b08c6a8953143c0828621016200cc28784a90ec217aa254c0f90a1e041433040b18a1e02c408284a9082616b464c44a9868e143c082809d016207461078011156102c6287810501623b8464a8c9911c607446288789193902c620386690162143c082809d0a3502c62878105080e19a404e84a9056219940588937002216ce593874515f102c605881df11c60d2c74f8d1b1a3a07c439581e907ae1b3c28085b307ea17c412046658a1e04142038669013a0ac433289370bd700442f58b268cd3101c28781050f12198600886608ccb0274286c8e30a191986519865d91c62b82254c4070952143c082876500222ccc2af8b268953143c3c4850f020a1d9474f872911c61b1c3378d1b1a3e345c82a81e91a3a1a5431985a1079e12a4677464f812e192e00e8e828c77004431ccb3b0abe2d1a318c015178918961de8b6089df24b42774621802228ca2f5c5eb08b22be22bec2d91c29105620a857c8c1f0044307410f821e0e0a222d1e701ba1114162428ba33e107478440a9802a2f5a032c67900ca0a2c03181a50a9239ac054461d802a2f52054c0a9149d185e1a1804d058a3b6c070460f801e2e6a16ec3231e1e0b74160460784261a9207ec03d1d6e0c1c2a8804b068a0f6407e8d8f1269181609880788bd7442c59745e996b2004466441d1856207422f3c01517e115de2bb825f0bcb458c8b282c48bc3382c70786951c0d177670086951bf112fe25f89128ba700540088aa48b9f004466843bf985a30c482e8c3281db0044389407f81da01fa01cc0390b7a0efc15745ad841e2fa22d3c2b1193a326c0e8cca306ca0744107828397d21d14141459788b61cea2c3ce0d0a8638ba29ec92d08d1143e5ca8a6a884b0bac2ac44158022003c5ce435f89a20d7a18fc483061d0bf6197831f029d0a666fe8e3303be385a0e9c1d3053235d410b8d72853324dc21282171a29074e68c89371aed03fe223804308ee074c2c3811b0ada03fa105cc170a1e06f44598c1303ea11dc1058c1c837b14f486881bc8507105462841b386fa0b84738407d80420df414c807d050606ca057c2fd015d16361a983eb058910960088ca086bf166c1f387a9203a3c2404b832f1ee20ea48ea835f11d615ec27285c10d5a10920a3c14701f516262538f170b810d660f983f906b21c34751448389be10ec241857a8aff15241a181c0882b24dc63543ad882a0eb22beca9f002a2b42299c2ed0a6515a664e8011164d04960198de10b42082c09284771bc5159e1d785308a670bbc594406da0ae3832032c5330cf20e44855806d051500d603281f3006915966e68deb181a287c6f745619ba2238c68843679bc60d946f542bb86ce3a6c15d90e48a8b238c68645418b7a056a29dc2eb096914ce855828b22fa16b2297cd190a76345a00bcbc9002e3782296cde7181a37a41ea8dea873b01241ce4527807a1462292cbc9001e2c8a28dc8e3056237d46f987450a350ede6fc8dfb181e0edc6fb451b9ae224dc68745198a9622a2289c039069e266a286cd1909ef3454276c78b15c10cd619a901283b7076c0ca44e996820f5459f44d987361da431944d58a860d941668e870629134e51c80690acd1316026915f054a192a0c6c12b0042141c18e818d062d12f65c6800f1579074e0af815d0aee074c07f44bb9fce459a25bce051be60f5470444b38426183a233cfad0d0e1cac0bf845382ba056c0f3819708a50486151812085ab142c16a44218066108207bc09501ed02960fb80a485c30c1c170444787c61e92155c44105550ca601e834502a60b0475b82d7079e41041464261855a0d0c1b69023065201341528f7c84a3052415b859d07ce) (ReplayFast.packedGroup 6 0xf641f482d107d60dcc125828c823327e42aa4103928a0ddc184405b807a0d141ec810300b501fe01e83451d6e0fa416883eb00ba0dcc2f18473022d01f603f8c9f03a202c4036850f00fe375403e804b03ca0b746fb81190aa2363a03fc92d00fd03f607e850e80ff01b4287806500fe03f4293877681fb0194186407f80fe01b403e80b10a1e03f40c081191bde37ac0a58c0c830301b4287807f00fa03f4010852916421ccc6f740fd816201b4287807f0302073c1ec80fd05d6415c03e806d0a1e01947148dff1c5e1af460e418180fa415c6f740fd80fe415c03f806d0a1e01f407e82b5194e37bc6ff8e371c323adc0e98e9f06b20f3c3258701232e281a07ec06d0162143c0f2855b0a8901fe058806d0a1e01946e68dd707b201fc08c82eb1bb2302c25a8dce80ff01b4287834500fe15442c5407f8a1e01b40588eb707d60fa41b9828d089a07941e780650e363acc07e407d80da143c0b0807f036601f464f80b100da143c08c8065159206046508ca305e6325a0d9c07f193e01b4287807f00ca32846518ac9042e3262095c1190fb501fe058806d0a1e01fc0b0807d0247050408cc03d068a3adc1ec8153060e0fac16b85e308e6024203ec507007a0df4010812b0366363c172840514860cfc03e805a81a3152c01e8475051203448ec893306920f0a03fc1830022143c036806500fe2ac45968b2307aa2caa03fc01100fe0064036850f0a4e2c82068c47506e101fe058806d0a1e058403280d1023209cc0f581ed07b20fa403f830f0b7a00e404684288233143c2ad80110a1e01b4032830d0cba0464008806d0a1e019414c8b36823301b4287803d02c204648b0815b032a076402d83450fb50466036850f0bd6143c03680ed016201940b080d103d616f403f87da81fb01b4287806501fa391a03fc03d068a3adc1ec83e907d60c3c1b982850a260234498807f1ec903b6058850f00da07943ed40e784f6475a04ec2370b2d022e2cc85ff07c21702036c06d0116143c08283e4811701b464d806d07ca01b4650809d00da02c429f808b006603b407386b320461cfc1e78331015e32746288be9194e134c02486f481db022c29f82b1013a01b40768c9f1592328c0c0836111c60a0a076c0331939022e29f850f013a01b404580ed193202c406f8c9d03be04643298ca68233077c0588ca7023232a2076c06d1932143c058901d0f5201b416882f701c6025c04e884b147a014c29188db07ce1a0450a80ed0ba2130c263807b17d103b6821854d0465022e045806d193214fc03685a68117143c05883e71e1240741a783310b3a14fc0b0820b061e084c21d85c10b8a15ec316864303d6113404581970cce0c62045c7a90132236c0ad86bf032a022c118409d992a01b603680111649024e2878105028101b6036850f020a09ca036c50f080e01b400880331462024c3b080190b662c82049ca310cb901b6287806d020a03b2036c1db0126048c04e806c83b7024c2b141238126048c28841ab8a02166412c81aa824702c4287812301be16648e286530a99038e07184e28247024c6f980931c0a38247038217164903b6049851081a316640af812307e5024e28780b101a2101c04980df01da04142a3863f000a018c0d283510ade15cc250851f0a561dd4856842b07de194c26f8dff1bde38bc598838306ca0bbc3dd40ed81da05020c8c36902b503b6058850f01a2027404982d101da0d1c0c880b083a738641ac8d1c83230044596846506ca112459340ed8a0217f430d40e3881a0f3206fd0430b7a15040af81910fa5024e06f809301d9037e04984070a1e04141d380df0a360eda06fc10501621ea41f380971e120bac6fb89171a1e2c8c0f980de8127101c058850f01a2058404981d301c6151c31f910300c606942b781eb03b5038e0e88019013a37a46f583671bca160474082951a1a14b42ec834b03521b8c74881f1071a038c6b741d38126143c06881d305b326dc6f341d38162047c00c8de916420b646f541d18032379a049c50f020a101c049809d03060744082831b06b20414158850d0e8a00747a781d315f10c6e709857d164d0b7671181df1c21024e058901d07ce0cc41a78f0905d60c3c21d857b089a1354049411f8a8e18fc3ba8063034a047c2b740d181a20d1a119c59d203a0f9c3d084a71e1222d42e042318f520f9c04c8f0902061afa08cc2d10b3214042fe86090232079c1e785e322ce3b0408640d1846603440088b33156228d459340d1846608c4008801901a22c8459382b106b22b8449b85b28467143c16e823304e50b7628780b1041609ce00c827285332cf42748ab2846308c43ed850f04660dac31d4233820a02c42ce901d07ce129c78485c10a420f2a118c7db0a1e0dac00886390162082e340901d07ce40a47b0834f063e3c220e2c0970759048e3008122837b0d9407186ed0de239f438082cd1fda43ca092c00f174103f67248b3b1c86085c72240b1816204940de850f01fa0f920dec1250162143c07e81bd125a37b20dec0b1038a143c032812501fa00cc1e9801903d200cc0de87771bca262445986cf0be217340f883f5063637ba07ec03301f907160928033016237646e9863100ca375c7d687010652104a092c0b1024a326428780651942328c2ec86e3041607141f2420b824a02c464a850f00ca)) (q (ReplayFast.packedGroup 6 0xad40d8806502c22874093802506860b141e786dd0daa34720b0c12700ca01340078a1d05fa2f32098c127009a0bac17782f104b6379a07bc12701ee0d5c0d540f78196049c15882c1058a0bac1e780f70362110c6f940f7804a2ae44c386dd1a21032e06581b280db01246d3405b89de0132012c02500b60134277805b0a864112004c0970972100c004405b824e00940c8804c8077060406e4025824e14e415a80f700760004003804100b60d0c162888d05820094098830f00da0db428e84ff057a040619383c1020101b607b805b024e00ec1a182c5058204c400380010a72178c12784fd00d904c609383430a72139c270863507460db40a48480804b049c02d834300760b041628007000203dc29c8307004a0b4c13082ab0bc601b6260832680b704c401dc0f7024e00ec544805b0a7900ee0b080f70076049c29c82c7023211a41a190a900fa0e94273833b01120f9c036416181ee01340b0801308d105860b08126838b0c142624161845610b209ec1af0dc9048632281ee81ef049c09080f7038e04c601e8a1c824303dc01e80cb143a049c0208a83056a06c401e8007000200ec2a7804d0686014412d888d058a0b9c18782eb079e13841d1841d027a29e48f3844d02ba05fc0078bcd07721bf438e8bd3159e41845e740cb81ee00f406540f7824e01940a581268077071409381cf007606940d5403b82c204c401d8a230046025415781ff025e243c79b403b838a0584011803b024e025429c82a50242191411c856f0ae60eac04a800d02be0ac412f80f706b9073e1ad81c5812a08340b0c03b0366049c03281608367049c0658105009a004c1c740f781ee1a9a0c8c105032100ee01d8043035701340c8c00f0879032e02480cb00990606114822d02b904c60248127009a04c40c482272206032a0b0c0490afe05520a5c57f143904c60268049024e018c09880ca828b087c788413185520a7401181fb02f605d427c90ca8257149c17e4129801e2f3a093c04d0022321a091cfd9085e150208cc0130099045e1a183df057d01360248381022e01945858999023226d431f804d0f9504665858117056a26640d885390246062c08c81290686071c162805104b622341e782eb061e0e8c193844d024e2cc45588b271f722c8a093cb7916d2049c5ad41298256045a08ccb0b0246062c08b82b5133206c429c8885008215fc5988b2f16422c7c59181290231048e08b8123008215fc095c0650f9504a611a822b165214cc3fa8ae08247045c03287cb1616045c15a8999036214e41a181c7029a23b4162857f04b60574446840b079e479c00082eb03ce17b418784e107460a2c193813d089a2c8c091812916d62ddc3a98b68825304a475d8b2682532fe47dc8d128247386475d8d1c82332cc45948b23165e2c9c0948b20822f2c942a18b2c821b08840ff85b88013168c00483c8821318cc0f48c7c82073f642dc815b02be07b4219410187e23e5c787832681db3f1c81c815e81cb00545df40d181a2041454b8015158d034608280cb80221332058d0fd02b902be29383d080ff11b409e407d865a45ec195406d8d260cb202dc30704c210dc2f182ac809302c4036850f00b6048c05780b100da01f402d850f00fe140c39f892d1b1e37bc1fa81f5009102be036805b0162143c095807d00b61cfc3ed407f8a0600cc06f829f007a01940c88285087202bc50086090196055c03f86a7028a26b4252848e80ff00cc0108e6b010604c404d405b80fa02c4036850f007a019415a805b0a721c6c03f80d108c20e7437340d18a723d7422a407f80fa01b415a80b100b614e47ae850f00ca1c6c01e8455061a1b9c4fd8475012e24cc29783630e8e3a8a02dc0ed20ae01fc725805a80ff016c15c80ed016201b428780d100fe01f406f829f007a019415a85991eba14040c8854b0c12055c3538a3d028a07c408c89ac80b703b4058806d0a1e034403f807d01be0a6c01e805b02060d1475b82d1048a045c07285e280b703b4058806d0a1e01fc03e8065056a16647ae85010bfa06442a5817f0c12055c02d8a3d1bc230346f581f10d060932076c06d0a1e01fc0328dd71b9e302c0768dcd1bb2088c58f40ed816201b4287807d007a0d1475b82d107d6178c2ca80e5899211ca068c07f016201b4287807d01be00f4068854b08ea476449986550715034603f8161016201b4287807d01a203b40728dff1bf638042378c0e81cb03b482b807f01ca0584058806d0a1e01f40688e2f183a0dbc8de8b3081cb0584058806d0a1e01f406880ed03ca0ed46f08def0aca30346f5810901ca0fd4439914d1be1034606f829f053600f4032819101a206cc30481570d4e051408b89ac80ff040407c807f016201b4287807d029624b4081cde51bc237bc0fa83f7009301243ad85d480ff02c4036850f00fa037c14d803d00ca0ad42cc8f5d0a0217f40c882850a9618240ab807f05be28f40f8810d0bde060414380030922020c2048102820302c4287807d00da07942ad81010356415c4718d1c835732546e68dcf1a162c7c1778ddd03f21a3a080c06503ca037c14f819101a218240d58157020106ce15a8f5d0a960714014840e8303019415a83910c961d041cb4101856a3d742a585fd0a020a6c01e81010d7e0234129830909ca1934045410188ee0264080414b9d6e) (ReplayFast.packedGroup 6 0x40c20fdc32304a1078e11b81fa838f39f40c24059869e2a3c02c414b8296078a03ecc7d003236940f280e480e7071c03e4013802601ca04ec013013908b6009833c83bb004c0ee420f8026083a115c0130c3108a60098386844f004c3a6422580261d12111c013206508860098400843b004c4c4421b80260e7a10bc0130c7908460098e80841b004c3874173802605ca105c0131d5507ee009861483f3004c45941f58026227a0efc0132165076e0098eb283b3004c7bb41d780263cba0eac01321c5074e0098e9e838b004c39141ab80263a620cfc0130631066600983148323004c2ab41818026184a0b6c0130af1045e0098e968203004c8de4089991e004458c407d8a920d0c0a4803302da010403e847f0002001c2d0888d058a0db4080863506c60e2c127800f16222c6c586827115bd01060a485490686111c02084d70542022418b81c5022d05b626785610c4d02c61e78f0905d6079c2d580b082c3004c1bc414b80263a720a3c0130e5104ee07b90088217004c87f40f38e721cc41628f0906621092073c01305750326275860b228502ae8ba908d084101de8968efb04390146064805100ee039a028c051015503264968051010200cc06480f101963032076c629004e142c8c4838909be1a148ba40cb91da009c2858e6900660acc388810502061634103837f05f6426c14d8637062e17940668135008a0034065809a819b12240b640cb827610640ff80c6819301dc0c5806311da052a03bc2c7019601dc02880810f4e142411781051fb203cc0c5810b0402045203bc077020a1e9a03bc07703220bd41a186d50f8501de076841500261f0c3c282c880a30144558405b80460334064812f03021114098405180b601dc02887a7004a1694082861702c20bc40078b89215e0b2203bc0510b4a016c0c5806300ee06641ca82a702ba0bac0f3819f0356051c5fc41ab801e2e0a0a3ca29028d067e5598aad14522b0a0ccc18b00c60bd203bc18b0a0a008c102807680a3016c16380cb033204140cf85ed000222c40768c131506014420d8bf8833f1694082861701e703b40798c3f08c62aea079c0130abe03ca0ccc05b05ea01940d29159125a30bc55a8c2b0f1630b203bd0ef033223c44b086970621016e03b805b00ca0bd202dc5a500ee039c0cf80f100b606ac31488ed03a2440c17a419f8316067a0e8cf5b02ae15d20cfc19f13d106ae013850b0356455426184df22e901de03b80e6826b04d407d41cf91da061c0c487110a56086c17c80270a16075c2dc84fb0cd606dc1a9874b0cb501de02d80270bda169430b8105006601dc0c8c48b157501de00980270a163a7c38080f300ee304202dc0130b4a151c159918300b603c44968e9f0e421cac38e81cf034a0bd425e81911839073e2d2856f02be18b40f383bf0b62041425e85f30d5107260c48547086616e4192419f951a09f40db819f20dd016e013850b03160844824822504fa016a0ddc01321b6145a03fc3fb00fd06ce00990dc835723cc89e41918e220b8c476418580261c820b0c00f1719032e06580e781ce30a4082814b970e003c55b40e785721e9a065c0cb125a039a08cc01321b1039e60980e7023230ca0a3c00f1721046608286a881cf04641fb80e703160a4c2f682a702ba2a0c00082eb03ce22c40a38a290efa2fea0a3c77d1845039e00983f701ce30b419e8ab481cf004c1fb8119020a051c0408103030a0b9c0738331089a154c076414780260fdc38382c50686051c26d8c36828f004c74f8759218d04662a38c3f18920464617812780263f32028c10500a22e3a08cc01307ee0f6c8608c410102166c4ff40cb8a8e460c2848929056217ec82782b1061606ec08c8ab51856032c1b287ba82330ac418581bb0b521eec1b2867a81ff004c38f40fd802613ca07bc0130e4903ce3e88ac4815702ac04040ed8bce2e22055c0ed013202aa076c04917ce167401280330156001c00185ed0f4e0f9c80e8f0907520c3c2728213090615fc2c440cb85de0bc461640ab8f521e9a040cac117e901fe0fb868880fb09841a190a901120e9403e405b836e163c298404388ee010c04c87a90672075407f4009812e168c15b87a9005600341f1800909c201fc7b0834f05820ec405581a10196025c2d1802b07c600241a782c10f5204140768f6102ba17e484d827900b613d404081c8819707bc14e90648157057c8b0805e80ff025c2d1802b07c6002427087a9008a41cc23c807f02be15b408d814680ff01fc77b865e80ff072420b8267033e04340a3823b01e6060479b405b812e01fc80d4025804a00cc5f74025804a1e9c3c38abe80a300545f94025804a1ae2026c01323d10096019854b08ea009400391d9126613241c54025825627ec17a4013809a004c026800f004a0c4c093843d020a0e62012c0510196049c02d80f71cd200cc0558025009a34446e88e0d1c06382c0fb83fb095e326a028c0cb024e016c07b806500a2287207bc0cb00b6142c093897f023211a4476825b0a5616da02dc0fd06b6049c07e80cb004a01340a5816100b608d47028df30822161c1788a291a21016e07e80f700b5058607e81e7024e440c0d5414b81fa032c09381b105621442098c15d02be068c219405b80b603f606580fd024e01940a5812700ca04c4307804c826300042f68131024e)))) (q (q (ReplayFast.packedGroup 6 0x15dc7b6802101f600fc2ed865a809f00e40018cff1a3a17b468a8d19031e1e4468740398072013c68981bf15ea004463340399a161e5c2cf8039032a23b40c080030bda0b1c0a38d19031a1cb41fa819f000617b409d419f8006317c6a9819b8336074a09dc18f1a9a04ec62e418d83e2060400185ed032a06340c78d14831b317c0fc8d52830323b40c38189031a06042ef909f050a06da0cdc6c70e023f540f8900907ea1cb201ccd19032a00e402780030bda167c0cd8d150a1208942768d3916ce0f5c0f4813b03f2157410e4039800617b40ca8035033e34bc69f8d410072316425a8bfb002a08d45d7419f800617b468c84f71a1d066e1a08146831b23b42cf8a2d031a10cc32083eb0605060638481ed084d051e6a381e31a91038626584c70491033638882f905f63c3c06640af80060c7400581b1015e0d4c0c683170cae073a057c00b036203840d1870880fb1e1c68c404f806a3442020c025011100d668581b9015e12440cf807d00820ed40e48035028e1b2c0c08099009e066c0248d08809f31340278fd4833708dc3bf81ab10c100d60c08491008206e40cf83b500fa02bc0e480891102357c01a877f052d0606248819f076a01f443a81b9033e0ed40c08d251ab623040cd88c8830302bc0cf81b9092201f402080030bda074c3958a73076a07242238649030234ac6948d2108a618bc2f985811e26275a0c0c1b91a3e067c0dc849100fa01040e9876d076a072404c862f19de08dc0c041c99aae348c3f488350336354a0cfc1b9092201040578d0b033e07546aa8d511aae351c0e48d3501de09bc5da80150eb907262488153039107560cf849103ba07ac0f28d3702a607520f5c0030bda1244699815315d6003c5d941e58922063c68741e39a6235140c7c711031e23b20d3c2a90546069c8b041dd892206e40cf82c701de02bc24a8bb9024e2ec20dcc491033e02e40dc8d0e83ab2bbc0078bb683932ed40078aec837312442a5812b000e02bc68981dd1a39067e0248796815f02bc6858491013201f409583b51a3e346c43d8cef033708dc0d540af80921244005819b0a96460c057419b8092124467f806b092e03be0018007068a0f64132805912620e8c077828c80d7000c00383070e220b8452d82c306f60b140e085e309f601ac4474041829a04ac003814d008222c20cac105092d06460248176829f089405041498d361a7437f86f1045104ce0248256825b456c09f4063809204cc03180bf143903ce0c3906e80c70694031910301e645648b08187025a07bc14d9139039104b60318187034a45640964133817e095a010c02100660acc09984f105d1036606c814910fe330a0a4c01303ea315209fc01f02ba06dc14e81ee825b44e43cf40f39ad6151c881857322c20482068c04901a1016e04a805a81c7083c5b140df853609fc311403f807e06bc30240db861e107a05fc1050a1d027e1fe82168117083c050407ba2e214c2018d077025600c43c3837480a704b46e8402580661a041f3807b203a00940248f090876014c6d14025a03a0cc403e807b07ea00942ce83e70d0200cc02487a91e12025c04c82eb08760ea4029830f014229fc04580e31acd022e22e808a80fb407403d8681006640c421d8053009201f203dc0250c220f9c2bd82c503f601ea045c39b03c61bc203dced5013240c4012861107ce1674162857b0936120c34080330092014c050807b03ce171c0cd815e80f70f9c162833100923b5404c8025006601ec04582cb1b6d022e02484d91ac101ee6da84d91acd00e669e82f115cd00963d4803907ce1a040198f09203a0094029c3a90bda0c3a012c3e71e120264029802509ca120a029c039004a16741f386810292111c1288f09203a0ea419183c508760c5c20684a70bda237201cc0490cda009602482310072009402983e7212600cc04f80a10d9a022c03d87a9012e17a41b78e0d1a2211c46e8409fa03a0cc401c802507ce1a042d28033017e17b404f870b03aa1bb4375871d0e6a1e4c2ac8df6817f00e4012901d066200cc0ea8c82813f009401981d51bf5022e029862480f70f9c34080330562460c2f6860c80a70f9c0a781e5065d00e626883e72126236c2ce868100660bfc11987a9203a3c2419883a905d6022c01c80530bda06bc1878ee309be18b41c18083017e05d40bf807b20ee420406f83c680f70bfc11987a90f12407419883e71e120bac340808b00a617b4019859d21260ea401c829d1f060c3c21d809f089a3b8c46d81af09be0e0c04180bf02ea05fc03d80db0b8a079c31684d10b4a0ed415c80f3145204fc46380df118904fe2688d3f05963542079ce2f037238a406fd00d0b021cbc393819080f70f9c2d280330bd2067c74887931bee03cc6fd40538466022c34083e71e1240741d4878905fe236c01980a101be0c141e685d1098e0fd4261807b00a6057c0f38c831e120bac26d8d051b6e28a46e440e39ac633b40278c6906422bda06fc2ff07ce08cc784901d075200cc2ce9093011600e43c488db0d0204fa01ccf0901be0c3c01c8ee281170f9c784901d07521e2417f84d12126236c2ce8681006608d4071830f027e022c01cc2130c8617140f5803881c70f9c784901d075209b4071413f853e0a741d4830f032a137c0ad8383027d08d65168122846700cc1af423185d6) (q (ReplayFast.packedGroup 6 0x647ec892d002600440468509045e33046638a87197902360098019058e0ed40568423011a0a04104408d802600641fc80f9125a0bc4008899f03ee3312041c069089601a449685c2809b0064026825680d3000c03480b500920234641808d0092414400c801300920234041841b0141020e024808d0f5e01a400c81b5002501a60468132806f03e400981f3012a05a40b380fd0352004c00c83f901f207cc4968003000e1b8c34682cf0db202f405d8363023a01a401b80831569025673a8184811f00640858012811b000c2f6407d8026058400c406f8e220be44768187031200641da8013015a00e4057404d82c2004a00cc0490ad211f407c8177009a006400185ed03050066008801900de0bb45988013013e019a00cc06f05da0bac00185ed0a1201640c480190b42019c59085a5096609ac784401983e207e400c406f80de14242d0805902fe01f400cc01900cd01f60fc818503e239f438e83b3059d01be00982271661019e5978025164101660018a2e809b01342b4809918d501360bb80590ad211f407c801300ce329c1fe809f009a01ba03ac1e703bd019e03385691952328c23e81770a121dbc564878b1935019e651856908fa05dc07c80990026002c3088237032601641218ca70a12168403384fe80df325c0128ca480cf2b2400980ad0006035c2f680fd0f16045c3718c9b03e23fac2a48f73016632842c882da80b3000c2f68c9e808301046d240578456004a027c08f130900e62858013015a002c7ac809b00720604035854c8097142c00185ed13ba0a44043854901e215c201cc71105f20bec066858d02060c5c082829b0c6e179409a403582ae05ec0b881788027012401a80970072004c58a801110f100e6024804f0026143c01c81051b5500e602480130072013c287815301420e84025404f8092004c12b403980960124009804f0142116401c892d00ae3a4c6dd405780960124009814f009f004c024804b18fa00d404b892d1b4a05346d5892d1b4a001c07285191d6e36b46d883cf12a21762025c049002624ba01cc06d0027050401c8013009614940828df88097050401a809500ea142c38888ed2136012c02b8a2b009e019c26e865e80af143c476818703121c4484d82fb0006142c10380070151012e01a8097000617b47088035012a01d404b8e19006a025c025814111da05fc38882eb002605cc7378cdf020a174a025c035012e000c2f680f1012a01d40a088ed031201dc388909b0026012c065879c809723b40c487110a16012a009c0350026025c2b4404b945610cc09181ed00ce1a84025401380ae004c01c8dfa80af050401a8003000e142c38888ed040e0bec84d8189030e143c054804f8a16050401a8a2b00ae0232009c0130a1d012e1f585c88027013c01c8141006a000c2f6800700fa012c09185f90c0e023402b80130a12080c24c843304be016403784df081209042dd406f812e036a02bc5f90006001c285871111da1ac417d843304be017402b835500de117a046c0350bf2048c0a0800701a6004c28588ed213e10cc0ab80c104be3c9c02e83550b7d004e01c8141006a025c00185ed013a02341128e651cba390466480131cc5023601c8035000617b404a8b671b1635fc69d80131b19012e0018007053a07fc51581af027a04dc285804b011a020c08786fb090e137c06e80c680fb000c2f68c0f031e3052027c04f00c2050401a8003000e01f4285871111da054417d8189030e426c054c45103fe037c0638419062e24ec7e7407d807201f4591409d800e1464077407d807211aa027c039028201f40bf804f05d61c44292407d91da1492027c4ab000617b401fcbcf001e2ca201cc035012e050401f8039058e03bc287403f8072050401a8097007e013c7078e1b08b232a42518e2b020a02a2027c035012e013c1c2803f043600fc027845b03b609540e98e0d1ba2382c2cc809c809f013c3288035012e04ea027c035118600fc0a0807d165900fe01a80950d9a00d404a8097007235f40a0803f037e2c0201fc0030bda00fc0088750807f00d404a80391afa00fc08c8034807f0bc40a08365009e0b3422b86df0dc21bbc38084bb033100e601a8039007e051c0a0818d164a124c0a381270281063600380970a3205345ca80070a96070419880030bda2cc45958b2907ee075c0c280ff079e1c7439a8f09084a2cb20a3c035012e2c9c01f8141006a025c0038011082a146441e403f806a00fc04b8147208e025c5b44147806a025c01f813b964e013e3c58035012e000c2f6907d10ed00fe01a80030bda0254027813b150a00fc19b8750807f013c09d8a85006a025401f413b809e00e40a081bd006a000c2f68095135e1e2c584404f8072050401a8095009e08943b88940809f050401a83f70232013c1054119812a1ba43a7404f9fce046201cc035093205fc06981a9028214240059183036224a400185ed0072013c09d8b2b07422c9209dc07d1cfe381c1478e0480fb06f476b404f806a142449480030bda02543668d731aee00fe3c58af88073000c2f68035012e231c5938e13118a380c1788365047d00d62488039006600d4688807d1a1d00e60248d130072065401a8003007e34fc0508d430bda34f407e86e31a82063c69783f71fd62b9a01fc195009e345a010c71105f20334476850b0006) (ReplayFast.packedGroup 6 0xdc09c86588057061c0c4801d0b461dd401591e502de14dc09b8012808f0dbc080402d809205dc54180298052143c00d802d031645642f6915b033a279c5108115027d00b6014801b0a1e024c02382d9004a00b2023c04700af00940a040478126006c15b802908fa143c017892d005a00f63d38deb164203146f4402d856e168428484ff00ae00bc015803d07be15342918653069e17e4160906d076206dc51385bd00bd006e496847d0a1e011c1a6808307fa07dc03e81851cfa3bf416780bb005a0854051843500361a4406a404383ee14140c5815d03ce07843628e7d0eaa010a041c029125a0adc23e850f005e1ed45aa8ac3007a038a03fc1a702b605748ad825d1e320a7c807407d84560d32021c1f7020d00f601e8043068a111c160809107620e8c24f828c809f00941ca804e80e706b40d782ae809f01a48ac4029809236b40278029004a01cc044812b008636ac7d6866d1ac21b1c084402982aa013c01980070052158412b404f809e01ee019806c809f0124050807b069a061473e8b17009e40fc2d08b1a80f701247734039814200e4336402f803e00ba03cc2eb038e0b3203bc2b1001901be1d7859280d301a40c585050622397c064905a80d713ac3054069801645c472f91428007000c791405d8006051202cc0031e99015e00184be80ab000c075404f80060ffa025c0030ef100e60018a64806f000c505402b800600aa01ac0031e6d00be0018e828043000c6c840198006175a00ac0030791004e00180c2801b000c006400b8312141403d400780060e42002c0490141000e0248177000a142c02c8003002602b401b80210cb60a6c00a800b000e08640a9906b0072057a00ac037002a127400980ad00320ed400580050006142c01b80210cb60a6c84f827504fe033404d80fb0bca07c407c808f079e0b1402a807502bd0056009801901f200d4052800500161c4417d82f90006004c056850b006e008432d829b213e09d413f80cd00320ed404d80fb0bca044418b84ad006a00540828ca0802b00bc009801907f60014005871105d6000c056850b006e008432d8269213e07c402c817f01f2128c0ec801503be074c0d9844f0cc617d42fb82470d1616142c180b70dad00d6002850b00320ed4001800b002602b401b80210cb60a6c84f827504fe033404d80fb0bca04140178035002233940c78ce8806b00140058037005e2dcc0c78b78801703e40348019006e00140258021213e07c400583b50a1601640c480770006004c056865b053602ac272919509d609fc00380791eda00d403a910314ae172478d864c8073427c0f8803880970014010909f03e203e403a8005004200641da8013015a142c001803700d202ac27580ed00b206248ca84e50cb60a6c03b80350b9227843269103143900d601b8019005e03e44968013015a0362010c0350042079c027403983ce077c07c40358042004c0f380f90456001401b802f007200d401b87b2806b004c056800500d200641da80bf0a16000c01b80ab09d646242ed913f09ca016401081cd0312026c03180352232074404380fa806b00641da8013015a026c0028069017e142c0018037015613ac8c485db09ca016401081cd006a07b4025843301f606bc08d867901d9013e0098019006e03e44968b211bde01fc0678c9680430014285805900d2008421981af01e2013c8818a1d019600dc00c802f01f2004c02b87c1001e07d45e94057806e006401780f900262cc40fa8b2e809f0014285805902d6013c0178005125a37a416a8dea809f00641da815f000a142c001805902d600840c482770c46033400980ad013603ec7b382c5079e03dc83f8037005e00144fb8039831e38ba010c019076a001428580590312057c13b8013015a0a6c0d081a304c600e404d8005019a00dc00980ad004203ec07081428073057c0d08a1c806f00dc13983e5006f0014017806f00fa00dc56a818f15ad00de02b8019076a0014037850b00b2062402e865300061c4418e82f9009e061c3848013015a026c0898037005e01ac00c83b5000a00e402b806f00fa01742cf850b00b203e4001819b16e101f600c83b5000a142c02c818900ae01bc02e865300061c4418e82f9009e061c3848013015a026c089803700fa0044092407d80320ed4002805700de01742858013015a000c388831d05f2013c02c8189030e1c24329809b022600dc017806b831e0b2202ec05d00d6173c02e806b000a00bc0c783bc80d701ac002802f031e3b5a035c019037e0044673405d80320014017805d165a063c0df8b7480bb00140178b5f031e2d8202bc005017201aa026c011193d00de002850b00b2062400385bd06aa0172017c069165200440348c9e800b001423d401581f2088c0094005800a013403e8036800b01f400c801307f201a44968005002a00bc02b8e590d7632fa02bc01300320fe41164015803224b45a981d707ae2b32002c0f90032004c10883f901fa1c0c1dd84b103ae121437186c108620e4c34685a5125a00140418feb13de27cc5aa83dd03ee015c05380ba800b006400980fd0dc61b0400282f10105001600c801304220fe407e8703077612c40eb84850dc61b0421883930b4a24b44f789f307ba00145a78b51002a293454e8235156900160418019002645fc1e78005058e01a4496830b1642))) (q (q (ReplayFast.packedGroup 5 0x4b2002c049001a002423e802d000a37646d18b1f11e2007c0278c0b008e3732006c049001a00240168b0d001200b402487de801b0024002803300ae00342d08395002e450c38280130882005200bc5a10386180c00c4013a2860c240c585050ace450a006c18b0a0a01a40798159043e0c44006806b0b250036188806f0a6900260028033001200340128dcf122e37e46fd8df71bfa00a407f87150092369c1028dff0be606ec28a817f05d61e340ad400d801200cc0068e390066422a006c00900660adc0068013005e005a009c00900f50036004803319960024019806d0066303c6f080051bf200a401183331be6001c00b4009809200140068013001236ac10280291bad004e6d6820500523762004c1c51f4e00242c0801306de05b2009c00d032208140148c0b0042014a006c005001a03f4748804900120adc009801b1c5e30746d78e29005e00845ea823d1c19006e004800d000a004c024801b1c4a36ac60b80210f0e381a00dc009001a004c024892d056e006c6d68c19005e0b2200dc1c51f4e03fc38a80250b02006c00e851514ce17cc1b28e0b0042020200ec58105d60bc41608331212a065c0ad817f0a2e019a00dc58101fe1c5c38a80fd1d2201240208be70be606ec28a817f05d6114c160878f0071004e0098e2f06de08345984013800a004c712836f041a2caa009c20f01fe1c5c38a8025002638b470485f3025638c4317905d016216ba009c1c51f4e0dbc533400d801224b4002803d1bd603f415b80491b4a00bc5e380051bd23a4411e80211bc500264968de71c3e00240028e1d009236a40258021179e0cd47024009925a379c70f8c15000a387425a820f05d638141ec803e800b00cc002806d000a003400480331c02373c0098d7103a61b1c31981e72206005a009c0050066373c0148023001a0adc02c8016800b00340098005125a00a400482b7143a440c18081e7091a052a002c013001a006c0248005003a3694014855b0092058a00ec04917ce039c0248da480370124032815480271f6c006c0d1001a08140148012801b0034009c1050fc50036004802501a204140148023150601dc30b8013008a003402d801b006a04bc098906d036e05f40ba81890a6d006e21f803a801b07c40ff80750261002601b80d1006e0adc0d88009003600c2004c5470b4627fc01b82b7036204ac0118009001a00ac00e4037925a151c2d1813313fe00dc08f8a1c806f0adc09985470b4613fc4ff8a1b034a440c0799161024244ea00ec01d02b6456c0ae810d02ea01cc038805c802700a400e802500ee00dc0ad815d22b60434042817500e2004a01bc0290056) (ReplayFast.packedGroup 4 0x36005847b0562083c11281c5001a01445ff86ef182e0c045c0823d18310036107816117f1000e03082b10022004c0178003001e2a6457c84590292128c006401380922c2a008c01100920ac463e802f1729003e558802116490036595806316662c7c0748ac88017064415880270a1e14a402c800b00220032005cb25044a2be2000c0011bce0124005847b009a005a005c00b02c23452005c0491b52008c1588b2902520c040038d73044a3812000c0010321002629d8dac8003000407a8a831a32062c476816108f5000600480f5031617b44768a83003e11ec00080430daa004c5708221001e34441a28bac80032a0c685818b0bda007c0008a830a0a23b423d85cb181629b411083cf1ba20b141a2857f00fd00260c580190bda23b4541801f08f6002468583f91816071c7fa4009831623b423d85ed003e2a0c00480131a3a0dbc00a800b00f20b02005c18b02b6456c0ae8c3b001607ba004c18b02ba079c476847b02b60fe47f08c3b02ca0bac36086e10d8e07840f88a21001200543db4019831637bc00a84991b9a37b468686d308f60fe400c801f181a0dbc108401991e207c47e28c96802f2c2c3698b288013062c2f6800922b100560c58499022a07f41008eed03da2a2c8ac401397f22a0c60a400d9936089463540098396)) (q (ReplayFast.packedGroup 2 0x15a40a08001001611ec0248003000e2f9c045800b08f6001c0248be70f5e012408283d9001236aa003c00f001a002c23d816103a6143c0038ae117f208341b78d18800f0ac40118301000e1b346e880551c1d003e005847b001a003c0938ca71c1a149c30e400f856214240d889291c0e382459280c51821) (ReplayFast.packedGroup 0 0x92d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25377 : (runProg 6 (evenMask 217) (s25377,get4 s25377 0) p25377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h68 h74 h82 h85 h89 h114 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25377 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1404,Z6030,Z1404,Z1404⟩,⟨Z2218,(R (R Z7095 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3082,(R (R Z7659 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z351,Z5065,Z351,Z351⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6618,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2344,(R Z7217 u74 74),Z2344,Z2344⟩,Z3394⟩,⟨⟨Z670,Z5201,Z670,Z670⟩,⟨Z1852,(R Z6786 u68 68),Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z7323,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3703⟩,⟨⟨Z999,Z5521,Z999,Z999⟩,⟨Z2021,(R (R Z6889 u21 21) u85 85),Z2021,Z2021⟩,⟨Z2841,(R Z7438 u89 89),Z2841,Z2841⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4899,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1444 96),(R Z6170 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R Z7118 u89 89),Z2238,Z2238⟩,⟨(R u127 Z3145 127),(R (R Z7675 u21 21) u85 85),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z472,Z5100,Z472,Z472⟩,⟨(R u96 Z1646 96),(R Z6725 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩,⟨⟨Z736,Z5250,Z736,Z736⟩,⟨Z1901,(R (R (R Z6819 u21 21) u68 68) u85 85),Z1901,Z1901⟩,⟨Z2662,(R Z7347 u89 89),Z2662,Z2662⟩,Z3767⟩,⟨⟨(R u82 Z1138 82),Z5681,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2058 112),(R Z6912 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R Z7485 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4940,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1515 u89 89),Z6274,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2279 112),(R Z7159 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R Z7697 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z554,Z5140,Z554,Z554⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6745 u68 68),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),(R (R Z7253 u74 74) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3534⟩,⟨⟨Z774,Z5280,Z774,Z774⟩,⟨Z1955,(R (R (R Z6835 u68 68) u89 89) u119 119),Z1955,Z1955⟩,⟨(R u49 Z2692 49),(R Z7373 u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3824⟩,⟨⟨(R u32 Z1210 32),Z5768,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2115,(R Z6960 u89 89),Z2115,Z2115⟩,⟨(R Z2993 u114 114),Z7596,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4584⟩⟩,⟨⟨⟨Z300,Z5030,Z300,Z300⟩,⟨(R u96 Z1558 96),(R (R Z6474 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R (R Z7184 u74 74) u119 119),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7772 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z621,Z5165,Z621,Z621⟩,⟨Z1812,(R (R (R Z6767 u21 21) u68 68) u85 85),Z1812,Z1812⟩,⟨(R u112 Z2474 112),(R (R Z7279 u74 74) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3647⟩,⟨⟨Z936,Z5368,Z936,Z936⟩,⟨Z1976,(R (R Z6859 u68 68) u119 119),Z1976,Z1976⟩,⟨Z2769,(R (R Z7411 u21 21) u85 85),Z2769,Z2769⟩,Z3861⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5954 u68 68),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2165,Z7000,Z2165,Z2165⟩,⟨Z3034,(R (R Z7643 u21 21) u85 85),Z3034,Z3034⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1409 u89 89),Z6070,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2225,Z7106,Z2225,Z2225⟩,⟨(R Z3099 u128 128),(R (R (R Z7663 u21 21) u85 85) u119 119),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z379,Z5069,Z379,Z379⟩,⟨(R u32 Z1627 32),Z6686,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),(R Z7221 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3424⟩,⟨⟨Z679,Z5206,Z679,Z679⟩,⟨(R Z1866 u68 68),(R Z6791 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2616 113),Z7331,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u82 Z1017 82),Z5543,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z2027 u119 119),Z6893,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2865,Z7446,Z2865,Z2865⟩,Z4024⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4913,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u96 Z1451 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z7128,Z2242,Z2242⟩,⟨Z3151,(R (R Z7680 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z478,Z5110,Z478,Z478⟩,⟨(R u96 Z1652 96),(R Z6730 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3460⟩,⟨⟨Z740,Z5260,Z740,Z740⟩,⟨Z1919,(R (R (R Z6823 u21 21) u68 68) u85 85),Z1919,Z1919⟩,⟨Z2672,(R Z7351 u89 89),Z2672,Z2672⟩,Z3774⟩,⟨⟨Z1148,Z5703,Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R Z6916 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R (R Z7572 u21 21) u85 85),Z2959,Z2959⟩,Z4384⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4977,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1521 32),Z6310,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z7168 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u128 128),(R (R Z7714 u89 89) u119 119),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z562,Z5144,Z562,Z562⟩,⟨Z1770,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z1770,Z1770⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7257 u74 74),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3560⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5294,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1959,(R Z6839 u68 68),Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7379 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩,⟨⟨(R u32 Z1221 32),Z5784,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R (R Z6973 u21 21) u85 85),Z2133,Z2133⟩,⟨(R Z2998 u114 114),(R Z7628 u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4652⟩⟩,⟨⟨⟨Z320,Z5040,Z320,Z320⟩,⟨Z1572,Z6542,Z1572,Z1572⟩,⟨Z2331,(R Z7189 u74 74),Z2331,Z2331⟩,⟨Z3320,(R Z7808 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5174,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1817,(R Z6772 u68 68),Z1817,Z1817⟩,⟨(R u112 Z2480 112),(R (R Z7288 u74 74) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3658⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5378,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1992,(R (R Z6865 u68 68) u119 119),Z1992,Z1992⟩,⟨Z2776,(R Z7419 u119 119),Z2776,Z2776⟩,Z3868⟩,⟨⟨Z1317,(R Z5978 u68 68),Z1317,Z1317⟩,⟨Z2176,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2176,Z2176⟩,⟨(R u127 Z3043 127),(R (R Z7647 u21 21) u85 85),(R u127 Z3043 127),(R u127 Z3043 127)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4861,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u32 Z1418 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2229,(R (R Z7110 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3105,(R (R Z7667 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z404 u68 68),Z5078,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1633 32),(R Z6713 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),(R Z7225 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z706,Z5225,Z706,Z706⟩,⟨(R Z1870 u68 68),(R Z6809 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2646,(R (R Z7335 u21 21) u85 85),Z2646,Z2646⟩,Z3758⟩,⟨⟨(R u82 Z1028 82),Z5564,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u48 Z2032 48),Z6899,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7469,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,Z4116⟩⟩,⟨⟨⟨Z158,Z4921,Z158,Z158⟩,⟨(R u96 Z1458 96),(R Z6206 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z7134,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3175,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z519,Z5122,Z519,Z519⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z764,Z5264,Z764,Z764⟩,⟨Z1924,(R (R (R Z6827 u21 21) u68 68) u85 85),Z1924,Z1924⟩,⟨(R Z2676 u114 114),Z7363,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3799⟩,⟨⟨(R Z1195 u85 85),Z5727,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2074 112),Z6925,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7577 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4520⟩⟩,⟨⟨⟨Z283,Z5007,Z283,Z283⟩,⟨(R u32 Z1532 32),(R Z6334 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2308,Z2308⟩,⟨(R u127 Z3249 127),(R (R Z7729 u89 89) u119 119),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,Z5150,Z588,Z588⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6757 u68 68) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z7267 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5305,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1966,(R (R Z6844 u68 68) u119 119),Z1966,Z1966⟩,⟨Z2748,(R Z7388 u119 119),Z2748,Z2748⟩,Z3847⟩,⟨⟨(R u96 Z1236 96),Z5839,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,(R (R (R Z6978 u21 21) u85 85) u119 119),Z2141,Z2141⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z4734⟩⟩,⟨⟨⟨Z340,Z5057,Z340,Z340⟩,⟨(R u32 Z1578 32),Z6558,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,(R Z7193 u74 74),Z2335,Z2335⟩,⟨Z3330,(R Z7845 u119 119),Z3330,Z3330⟩⟩,⟨⟨Z653,Z5183,Z653,Z653⟩,⟨Z1828,(R Z6776 u68 68),Z1828,Z1828⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7296 u89 89),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3666⟩,⟨⟨Z979,Z5393,Z979,Z979⟩,⟨Z1997,(R Z6875 u68 68),Z1997,Z1997⟩,⟨(R Z2783 u114 114),(R (R Z7425 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3873⟩,⟨⟨Z1360,(R Z5990 u68 68),Z1360,Z1360⟩,⟨(R Z2185 u74 74),(R Z7045 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3052,(R (R Z7651 u21 21) u85 85),Z3052,Z3052⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4881,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1430 32),Z6146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2233,Z2233⟩,⟨(R u127 Z3132 127),(R (R Z7671 u21 21) u85 85),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5083,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1642 32),(R (R (R Z6719 u21 21) u68 68) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨Z721,Z5240,Z721,Z721⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6815 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7339 u21 21) u85 85) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3762⟩,⟨⟨(R Z1119 u21 21),Z5603,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2045 48),(R Z6907 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z7477,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4930,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1502,(R Z6226 u74 74),Z1502,Z1502⟩,⟨(R u112 Z2269 112),Z7147,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7688 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5134,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1712,(R Z6740 u68 68),Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3514⟩,⟨⟨Z768,Z5270,Z768,Z768⟩,⟨Z1950,(R (R Z6831 u68 68) u89 89),Z1950,Z1950⟩,⟨Z2681,Z7367,Z2681,Z2681⟩,Z3816⟩,⟨⟨(R Z1199 u119 119),Z5745,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6930,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7591,Z2984,Z2984⟩,Z4548⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5015,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1546 96),Z6410,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R Z7180 u74 74),Z2313,Z2313⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),Z7756,(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5155,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1799,(R (R Z6761 u68 68) u74 74),Z1799,Z1799⟩,⟨(R u48 Z2468 48),(R Z7272 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3620⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5332,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1970,(R Z6848 u68 68),Z1970,Z1970⟩,⟨(R Z2757 u50 50),(R Z7393 u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3855⟩,⟨⟨(R u96 Z1244 96),(R Z5875 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,(R Z6982 u89 89),Z2156,Z2156⟩,⟨Z3029,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z3029,Z3029⟩,Z4743⟩⟩,⟨⟨⟨Z347,Z5061,Z347,Z347⟩,⟨(R u96 Z1601 96),(R Z6586 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,(R (R Z7198 u74 74) u119 119),Z2340,Z2340⟩,Z3339⟩,⟨⟨Z666,Z5194,Z666,Z666⟩,⟨Z1845,(R (R (R Z6781 u21 21) u68 68) u85 85),Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R Z7303 u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3677⟩,⟨⟨(R Z985 u81 81),Z5404,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2010,(R (R Z6879 u68 68) u119 119),Z2010,Z2010⟩,⟨(R (R Z2808 u51 51) u63 63),(R (R Z7431 u21 21) u85 85),(R (R Z2808 u51 51) u63 63),(R (R Z2808 u51 51) u63 63)⟩,Z3877⟩,⟨⟨Z1380,(R Z6002 u68 68),Z1380,Z1380⟩,⟨Z2204,(R (R Z7056 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3075,(R (R Z7655 u21 21) u85 85),Z3075,Z3075⟩,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1406,(R Z6034 u74 74),Z1406,Z1406⟩,⟨Z2219,(R Z7096 u89 89),Z2219,Z2219⟩,⟨Z3086,(R (R Z7660 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z352,Z5066,Z352,Z352⟩,⟨(R u96 Z1606 96),Z6622,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,(R Z7218 u74 74),Z2345,Z2345⟩,Z3395⟩,⟨⟨Z676,Z5202,Z676,Z676⟩,⟨Z1856,(R Z6787 u68 68),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7325,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3704⟩,⟨⟨Z1014,Z5522,Z1014,Z1014⟩,⟨(R Z2024 u119 119),(R Z6890 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2852,(R Z7439 u89 89),Z2852,Z2852⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4904,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1445 96),(R Z6174 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,(R Z7120 u89 89),Z2239,Z2239⟩,⟨(R u127 Z3146 127),(R (R Z7676 u21 21) u85 85),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨(R u2 Z473 2),Z5104,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1648 96),(R (R Z6727 u68 68) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩,⟨⟨Z737,Z5253,Z737,Z737⟩,⟨Z1905,(R (R (R Z6820 u21 21) u68 68) u85 85),Z1905,Z1905⟩,⟨Z2663,(R Z7348 u89 89),Z2663,Z2663⟩,Z3769⟩,⟨⟨(R u82 Z1139 82),Z5685,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u112 Z2061 112),(R (R Z6913 u74 74) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4942,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6278 u119 119),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z7161,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7698 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z559,Z5141,Z559,Z559⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6746 u68 68),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),(R Z7254 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3553⟩,⟨⟨Z775,Z5286,Z775,Z775⟩,⟨Z1956,(R (R Z6836 u68 68) u89 89),Z1956,Z1956⟩,⟨(R u49 Z2693 49),Z7375,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3826⟩,⟨⟨(R u32 Z1215 32),Z5770,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,Z6961,Z2121,Z2121⟩,⟨(R Z2994 u114 114),(R Z7601 u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4600⟩⟩,⟨⟨⟨Z308,Z5032,Z308,Z308⟩,⟨(R u96 Z1559 96),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,(R Z7185 u74 74),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7773,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z622,Z5167,Z622,Z622⟩,⟨Z1813,(R (R Z6768 u68 68) u89 89),Z1813,Z1813⟩,⟨(R u112 Z2476 112),(R Z7282 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3649⟩,⟨⟨Z941,Z5374,Z941,Z941⟩,⟨Z1977,(R Z6861 u68 68),Z1977,Z1977⟩,⟨Z2770,(R Z7412 u89 89),Z2770,Z2770⟩,Z3863⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5958 u68 68),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2167,Z7014,Z2167,Z2167⟩,⟨Z3035,(R (R Z7644 u21 21) u85 85),Z3035,Z3035⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1410 u89 89),Z6090,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2226,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2226,Z2226⟩,⟨(R Z3101 u128 128),(R (R Z7664 u21 21) u85 85),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z382,Z5070,Z382,Z382⟩,⟨(R u32 Z1628 32),(R Z6690 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R Z7222 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3427⟩,⟨⟨Z680,Z5211,Z680,Z680⟩,⟨(R Z1867 u68 68),(R (R (R Z6806 u21 21) u68 68) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2617 113),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u82 Z1019 82),Z5544,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2028 u119 119),Z6894,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2866,Z7455,Z2866,Z2866⟩,Z4028⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4914,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1452 96),(R Z6194 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z7129,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,(R (R Z7681 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R u2 Z479 2),Z5113,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1653 96),(R (R Z6731 u68 68) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3465⟩,⟨⟨Z749,Z5261,Z749,Z749⟩,⟨Z1920,(R (R (R Z6824 u21 21) u68 68) u85 85),Z1920,Z1920⟩,⟨Z2673,(R Z7352 u89 89),Z2673,Z2673⟩,Z3793⟩,⟨⟨Z1167,Z5705,Z1167,Z1167⟩,⟨(R u112 Z2070 112),Z6919,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R (R Z7573 u21 21) u85 85),Z2962,Z2962⟩,Z4416⟩⟩,⟨⟨⟨Z261,Z4984,Z261,Z261⟩,⟨(R u32 Z1522 32),Z6314,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z7172,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u128 128),(R Z7715 u89 89),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z563,Z5145,Z563,Z563⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),(R (R Z7261 u74 74) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3561⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1960,(R Z6840 u68 68),Z1960,Z1960⟩,⟨(R u113 Z2724 113),Z7380,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3831⟩,⟨⟨(R u96 Z1229 96),Z5800,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R (R Z6974 u21 21) u85 85),Z2134,Z2134⟩,⟨Z2999,(R Z7629 u119 119),Z2999,Z2999⟩,Z4668⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5043,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),Z6546,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2332,Z2332⟩,⟨Z3322,Z7811,Z3322,Z3322⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5176,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1818,(R Z6773 u68 68),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z7291 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3661⟩,⟨⟨Z967,Z5380,Z967,Z967⟩,⟨Z1993,(R (R Z6870 u68 68) u119 119),Z1993,Z1993⟩,⟨Z2780,Z7421,Z2780,Z2780⟩,Z3869⟩,⟨⟨(R u82 Z1348 82),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2179,(R (R Z7042 u74 74) u89 89),Z2179,Z2179⟩,⟨(R u127 Z3044 127),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4862,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1419 32),Z6130,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R (R Z7111 u21 21) u85 85),Z2230,Z2230⟩,⟨(R (R Z3127 u57 57) u63 63),(R (R Z7668 u21 21) u85 85),(R (R Z3127 u57 57) u63 63),(R (R Z3127 u57 57) u63 63)⟩⟩,⟨⟨(R Z405 u68 68),Z5080,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1636 32),(R (R Z6714 u68 68) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z7226 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨Z707,Z5227,Z707,Z707⟩,⟨Z1871,(R Z6810 u68 68),Z1871,Z1871⟩,⟨Z2647,(R (R Z7336 u21 21) u85 85),Z2647,Z2647⟩,Z3759⟩,⟨⟨(R u82 Z1030 82),Z5570,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u48 Z2035 48),(R Z6904 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2890 u119 119) u128 128),(R Z7470 u119 119),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,Z4124⟩⟩,⟨⟨⟨Z159,Z4923,Z159,Z159⟩,⟨Z1466,(R Z6210 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z7135,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,(R (R Z7685 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z522,Z5127,Z522,Z522⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6737 u68 68) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3506⟩,⟨⟨Z765,Z5265,Z765,Z765⟩,⟨Z1930,(R (R (R Z6828 u21 21) u68 68) u85 85),Z1930,Z1930⟩,⟨(R Z2677 u114 114),Z7364,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3800⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5733,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2076 112),Z6926,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7578 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4524⟩⟩,⟨⟨⟨Z289,Z5008,Z289,Z289⟩,⟨(R u32 Z1533 32),Z6338,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R (R Z7177 u74 74) u89 89),Z2310,Z2310⟩,⟨(R u127 Z3250 127),(R Z7730 u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,Z5151,Z590,Z590⟩,⟨Z1796,(R (R Z6758 u68 68) u74 74),Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R (R Z7268 u74 74) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5308,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1967,(R Z6845 u68 68),Z1967,Z1967⟩,⟨Z2749,Z7389,Z2749,Z2749⟩,Z3848⟩,⟨⟨(R u96 Z1238 96),Z5848,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,(R (R Z6979 u21 21) u85 85),Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4737⟩⟩,⟨⟨⟨Z341,Z5058,Z341,Z341⟩,⟨(R u32 Z1580 32),Z6562,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,(R Z7194 u74 74),Z2336,Z2336⟩,Z3333⟩,⟨⟨Z658,Z5184,Z658,Z658⟩,⟨Z1834,(R Z6777 u68 68),Z1834,Z1834⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7297,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3668⟩,⟨⟨Z980,Z5395,Z980,Z980⟩,⟨Z1999,(R Z6876 u68 68),Z1999,Z1999⟩,⟨(R Z2785 u114 114),(R (R Z7428 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3874⟩,⟨⟨Z1374,(R Z5991 u68 68),Z1374,Z1374⟩,⟨(R Z2188 u74 74),(R (R Z7049 u74 74) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3054,(R (R Z7652 u21 21) u85 85),Z3054,Z3054⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4885,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R u32 Z1431 32),Z6150,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,(R (R Z7115 u21 21) u85 85),Z2235,Z2235⟩,⟨(R u127 Z3133 127),(R (R Z7672 u21 21) u85 85),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5086,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1643 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3445⟩,⟨⟨(R Z723 u74 74),Z5242,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6816 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7340 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3763⟩,⟨⟨(R Z1121 u18 18),Z5634,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u48 Z2047 48),(R Z6908 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),(R Z7479 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4931,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1508,Z6234,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z7151,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,(R Z7689 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5136,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u2 Z1725 2),(R Z6741 u68 68),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2428 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨Z769,Z5272,Z769,Z769⟩,⟨Z1951,(R (R Z6832 u68 68) u89 89),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z7368,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3820⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5761,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6933,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z7593 u119 119),Z2985,Z2985⟩,Z4560⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5017,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1547 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R Z7181 u74 74),Z2314,Z2314⟩,⟨(R (R u127 Z3260 127) u128 128),Z7762,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R Z616 u68 68),Z5158,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1800,(R (R Z6762 u68 68) u74 74),Z1800,Z1800⟩,⟨(R u48 Z2471 48),(R Z7273 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5333,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1971,(R (R Z6852 u68 68) u119 119),Z1971,Z1971⟩,⟨(R Z2759 u50 50),(R Z7394 u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3857⟩,⟨⟨(R u96 Z1245 96),Z5879,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R Z6986 u89 89),Z2159,Z2159⟩,⟨(R u127 Z3030 127),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u127 Z3030 127),(R u127 Z3030 127)⟩,Z4744⟩⟩,⟨⟨⟨Z348,Z5062,Z348,Z348⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6590,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2341,(R Z7200 u74 74),Z2341,Z2341⟩,Z3384⟩,⟨⟨Z667,Z5196,Z667,Z667⟩,⟨Z1846,(R (R Z6782 u68 68) u89 89),Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z7304,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨(R Z986 u81 81),Z5406,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2014,(R Z6882 u68 68),Z2014,Z2014⟩,⟨(R Z2810 u51 51),(R (R Z7432 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3878⟩,⟨⟨Z1394,(R Z6006 u68 68),Z1394,Z1394⟩,⟨Z2205,Z7060,Z2205,Z2205⟩,⟨Z3077,(R (R (R Z7656 u21 21) u85 85) u119 119),Z3077,Z3077⟩,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1407 u89 89),Z6050,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2223,Z7102,Z2223,Z2223⟩,⟨Z3087,(R (R Z7661 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z377,Z5067,Z377,Z377⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6670,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2349 48),(R Z7219 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨Z677,Z5203,Z677,Z677⟩,⟨Z1858,(R Z6788 u68 68),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z7328 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3706⟩,⟨⟨(R Z1015 u18 18),Z5524,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2025,Z6891,Z2025,Z2025⟩,⟨Z2853,(R (R Z7440 u89 89) u119 119),Z2853,Z2853⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4909,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1446 96),(R Z6182 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,(R Z7122 u89 89),Z2240,Z2240⟩,⟨(R u127 Z3147 127),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u2 Z474 2),Z5107,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1649 96),(R Z6728 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩,⟨⟨Z738,Z5258,Z738,Z738⟩,⟨Z1911,(R (R (R Z6821 u21 21) u68 68) u85 85),Z1911,Z1911⟩,⟨Z2664,(R (R Z7349 u89 89) u119 119),Z2664,Z2664⟩,Z3771⟩,⟨⟨(R u82 Z1140 82),Z5689,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u112 Z2064 112),(R Z6914 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R (R Z7568 u21 21) u85 85),Z2946,Z2946⟩,Z4276⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4946,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6282,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z7165,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,(R Z7712 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z560,Z5142,Z560,Z560⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6747 u68 68),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7255 u74 74),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3555⟩,⟨⟨Z777,Z5287,Z777,Z777⟩,⟨Z1957,(R (R Z6837 u68 68) u89 89),Z1957,Z1957⟩,⟨(R u49 Z2698 49),Z7377,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3827⟩,⟨⟨(R u32 Z1218 32),Z5772,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2130,Z2130⟩,⟨(R Z2996 u114 114),(R Z7608 u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4616⟩⟩,⟨⟨⟨Z309,Z5036,Z309,Z309⟩,⟨(R u96 Z1560 96),Z6534,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,(R Z7186 u74 74),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7774,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z5168,Z628,Z628⟩,⟨Z1814,(R Z6769 u68 68),Z1814,Z1814⟩,⟨(R u112 Z2477 112),(R Z7285 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3651⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5375,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R Z6863 u68 68),Z1989,Z1989⟩,⟨Z2774,Z7413,Z2774,Z2774⟩,Z3864⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z5962 u68 68) u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2168,(R Z7037 u74 74),Z2168,Z2168⟩,⟨(R u127 Z3037 127),(R (R Z7645 u21 21) u85 85),(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4854,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1411,(R Z6102 u74 74),Z1411,Z1411⟩,⟨Z2227,(R (R Z7108 u21 21) u85 85),Z2227,Z2227⟩,⟨(R Z3103 u128 128),(R (R Z7665 u21 21) u85 85),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z383,Z5071,Z383,Z383⟩,⟨(R u32 Z1629 32),(R Z6694 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),(R (R Z7223 u74 74) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3428⟩,⟨⟨Z695,Z5217,Z695,Z695⟩,⟨(R Z1868 u68 68),(R (R Z6807 u68 68) u89 89),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2628,(R (R Z7333 u21 21) u85 85),Z2628,Z2628⟩,Z3712⟩,⟨⟨Z1022,Z5547,Z1022,Z1022⟩,⟨(R Z2029 u119 119),Z6895,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩,Z4080⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4915,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1456 96),(R Z6198 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z7131,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z512,Z5116,Z512,Z512⟩,⟨(R u96 Z1655 96),(R Z6732 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R (R Z7239 u74 74) u89 89),Z2401,Z2401⟩,Z3500⟩,⟨⟨Z761,Z5262,Z761,Z761⟩,⟨Z1922,(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),Z1922,Z1922⟩,⟨Z2674,Z7355,Z2674,Z2674⟩,Z3794⟩,⟨⟨Z1180,Z5712,Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R (R (R Z7574 u21 21) u85 85) u119 119),Z2965,Z2965⟩,Z4508⟩⟩,⟨⟨⟨Z262,Z5000,Z262,Z262⟩,⟨(R u32 Z1523 32),Z6326,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z7173 u74 74),Z2295,Z2295⟩,⟨(R Z3208 u128 128),(R Z7721 u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z564,Z5146,Z564,Z564⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6754 u68 68) u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7265 u74 74),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1962,(R Z6842 u68 68),Z1962,Z1962⟩,⟨(R (R Z2731 u85 85) u119 119),Z7385,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3832⟩,⟨⟨(R u96 Z1232 96),Z5819,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,(R (R Z6975 u21 21) u85 85),Z2135,Z2135⟩,⟨Z3009,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3009,Z3009⟩,Z4688⟩⟩,⟨⟨⟨Z333,Z5045,Z333,Z333⟩,⟨(R u32 Z1574 32),Z6550,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,(R (R Z7191 u74 74) u89 89),Z2333,Z2333⟩,⟨Z3324,Z7816,Z3324,Z3324⟩⟩,⟨⟨Z648,Z5178,Z648,Z648⟩,⟨Z1821,(R Z6774 u68 68),Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z7294,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩,⟨⟨Z968,Z5390,Z968,Z968⟩,⟨Z1995,(R Z6872 u68 68),Z1995,Z1995⟩,⟨(R Z2781 u114 114),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3870⟩,⟨⟨(R u82 Z1351 82),(R (R Z5986 u68 68) u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2183,(R Z7043 u74 74),Z2183,Z2183⟩,⟨Z3045,(R (R Z7649 u21 21) u85 85),Z3045,Z3045⟩,Z4766⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4864,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1425 32),Z6134,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R (R Z7112 u21 21) u85 85),Z2231,Z2231⟩,⟨(R Z3130 u57 57),(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5081,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1638 32),(R Z6716 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R Z718 u74 74),Z5230,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1892 u33 33),(R Z6811 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7337 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3760⟩,⟨⟨(R Z1040 u68 68),Z5575,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2038 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2891 u119 119) u128 128),Z7471,(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,Z4148⟩⟩,⟨⟨⟨Z160,Z4926,Z160,Z160⟩,⟨Z1482,(R (R Z6218 u74 74) u119 119),Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z7136,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,(R (R Z7686 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z531,Z5132,Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6738 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3510⟩,⟨⟨Z766,Z5266,Z766,Z766⟩,⟨Z1934,(R (R Z6829 u68 68) u89 89),Z1934,Z1934⟩,⟨(R Z2678 u114 114),Z7365,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3810⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5743,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2083,Z6927,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7579 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4532⟩⟩,⟨⟨⟨Z293,Z5013,Z293,Z293⟩,⟨(R u32 Z1534 32),Z6342,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,(R Z7178 u74 74),Z2311,Z2311⟩,⟨(R u127 Z3253 127),(R Z7737 u119 119),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z591,Z5152,Z591,Z591⟩,⟨Z1797,(R (R Z6759 u68 68) u74 74),Z1797,Z1797⟩,⟨(R u48 Z2462 48),(R Z7270 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5328,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1968,(R Z6846 u68 68),Z1968,Z1968⟩,⟨Z2754,Z7390,Z2754,Z2754⟩,Z3852⟩,⟨⟨(R u96 Z1241 96),Z5858,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2145,(R (R Z6980 u21 21) u85 85),Z2145,Z2145⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4739⟩⟩,⟨⟨⟨Z342,Z5059,Z342,Z342⟩,⟨(R u96 Z1599 96),Z6570,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R Z7196 u74 74),Z2338,Z2338⟩,Z3335⟩,⟨⟨Z659,Z5185,Z659,Z659⟩,⟨Z1843,(R Z6778 u68 68),Z1843,Z1843⟩,⟨(R u113 Z2511 113),Z7301,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3670⟩,⟨⟨(R Z983 u81 81),Z5399,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2004,(R Z6877 u68 68),Z2004,Z2004⟩,⟨(R Z2786 u114 114),(R (R Z7429 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3875⟩,⟨⟨Z1375,(R Z5994 u68 68),Z1375,Z1375⟩,⟨Z2189,(R Z7050 u74 74),Z2189,Z2189⟩,⟨Z3060,(R (R Z7653 u21 21) u85 85),Z3060,Z3060⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4887,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1432 32),(R Z6154 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R (R Z7116 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3137,(R (R Z7673 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨(R u2 Z470 2),Z5091,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1644 96),(R Z6721 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3446⟩,⟨⟨Z724,Z5247,Z724,Z724⟩,⟨Z1899,(R Z6817 u68 68),Z1899,Z1899⟩,⟨Z2660,(R (R Z7341 u21 21) u85 85),Z2660,Z2660⟩,Z3764⟩,⟨⟨(R u82 Z1133 82),Z5658,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2048 48),(R Z6910 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z7480,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4932,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6246 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z7152,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R (R Z7693 u89 89) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5138,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1749,(R Z6742 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z7249 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3528⟩,⟨⟨Z772,Z5273,Z772,Z772⟩,⟨Z1953,(R (R Z6833 u68 68) u89 89),Z1953,Z1953⟩,⟨(R u49 Z2686 49),Z7371,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3821⟩,⟨⟨(R u32 Z1206 32),Z5764,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R (R Z6934 u21 21) u85 85),Z2110,Z2110⟩,⟨Z2988,Z7594,Z2988,Z2988⟩,Z4568⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5019,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1556 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R Z7182 u74 74),Z2315,Z2315⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),Z7770,(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5160,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1808,(R (R Z6763 u68 68) u74 74),Z1808,Z1808⟩,⟨(R u112 Z2472 112),(R (R Z7274 u74 74) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5338,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1972,(R Z6856 u68 68),Z1972,Z1972⟩,⟨Z2763,Z7395,Z2763,Z2763⟩,Z3858⟩,⟨⟨(R u96 Z1247 96),Z5943,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z6989 u89 89),Z2162,Z2162⟩,⟨(R u127 Z3031 127),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4745⟩⟩,⟨⟨⟨Z349,Z5063,Z349,Z349⟩,⟨(R u96 Z1603 96),Z6602,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2342,Z2342⟩,Z3385⟩,⟨⟨Z668,Z5197,Z668,Z668⟩,⟨Z1847,(R Z6783 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z7305,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3699⟩,⟨⟨(R Z988 u81 81),Z5413,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2016,(R Z6884 u74 74),Z2016,Z2016⟩,⟨(R (R Z2813 u51 51) u63 63),(R (R Z7433 u21 21) u85 85),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z3879⟩,⟨⟨Z1395,(R (R Z6014 u68 68) u119 119),Z1395,Z1395⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,⟨Z3080,(R (R Z7657 u21 21) u85 85),Z3080,Z3080⟩,Z4797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1408 u89 89),(R (R Z6054 u21 21) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2224,Z7105,Z2224,Z2224⟩,⟨Z3092,(R (R Z7662 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z378,Z5068,Z378,Z378⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6682,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2350 48),(R Z7220 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z678,Z5204,Z678,Z678⟩,⟨Z1865,(R (R Z6789 u68 68) u119 119),Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z7330,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3707⟩,⟨⟨(R u82 Z1016 82),Z5537,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z2026 u119 119),Z6892,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2864,(R Z7442 u89 89),Z2864,Z2864⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4910,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1450 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,(R Z7126 u89 89),Z2241,Z2241⟩,⟨Z3150,(R (R Z7679 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z475,Z5108,Z475,Z475⟩,⟨(R u96 Z1650 96),(R Z6729 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨Z739,Z5259,Z739,Z739⟩,⟨Z1918,(R (R (R Z6822 u21 21) u68 68) u85 85),Z1918,Z1918⟩,⟨Z2671,(R Z7350 u89 89),Z2671,Z2671⟩,Z3773⟩,⟨⟨(R Z1145 u85 85),Z5691,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6915 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R (R Z7569 u21 21) u85 85),Z2958,Z2958⟩,Z4308⟩⟩,⟨⟨⟨Z247,Z4971,Z247,Z247⟩,⟨(R u32 Z1520 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z7166,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,(R Z7713 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z561,Z5143,Z561,Z561⟩,⟨Z1765,(R (R Z6751 u68 68) u74 74),Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z7256 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3559⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5293,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1958,(R (R Z6838 u68 68) u89 89),Z1958,Z1958⟩,⟨(R u113 Z2712 113),Z7378,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3829⟩,⟨⟨(R u32 Z1219 32),Z5775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,(R (R Z6972 u21 21) u85 85),Z2131,Z2131⟩,⟨(R Z2997 u114 114),Z7611,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4628⟩⟩,⟨⟨⟨Z310,Z5038,Z310,Z310⟩,⟨(R u96 Z1561 96),Z6538,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,(R Z7187 u74 74),Z2330,Z2330⟩,⟨Z3318,(R Z7787 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z634,Z5173,Z634,Z634⟩,⟨Z1815,(R Z6771 u68 68),Z1815,Z1815⟩,⟨(R u112 Z2478 112),(R Z7286 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3654⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5376,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R Z6864 u68 68),Z1990,Z1990⟩,⟨Z2775,Z7414,Z2775,Z2775⟩,Z3866⟩,⟨⟨Z1307,(R Z5966 u68 68),Z1307,Z1307⟩,⟨Z2170,(R Z7040 u74 74),Z2170,Z2170⟩,⟨(R u127 Z3042 127),(R (R Z7646 u21 21) u85 85),(R u127 Z3042 127),(R u127 Z3042 127)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4860,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1412 u89 89),Z6118,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2228,(R (R Z7109 u21 21) u85 85),Z2228,Z2228⟩,⟨(R Z3104 u128 128),(R (R Z7666 u21 21) u85 85),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z403,Z5077,Z403,Z403⟩,⟨(R u32 Z1632 32),Z6702,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),(R Z7224 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3430⟩,⟨⟨Z697,Z5223,Z697,Z697⟩,⟨(R Z1869 u68 68),(R Z6808 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2645,(R (R Z7334 u21 21) u85 85),Z2645,Z2645⟩,Z3756⟩,⟨⟨Z1024,Z5549,Z1024,Z1024⟩,⟨Z2030,(R Z6897 u119 119),Z2030,Z2030⟩,⟨Z2879,Z7459,Z2879,Z2879⟩,Z4084⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4916,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1457 96),(R Z6202 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R Z7133 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z518,Z5120,Z518,Z518⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6735 u68 68),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2402 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3501⟩,⟨⟨Z762,Z5263,Z762,Z762⟩,⟨Z1923,(R (R (R Z6826 u21 21) u68 68) u85 85),Z1923,Z1923⟩,⟨(R Z2675 u114 114),Z7362,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3795⟩,⟨⟨Z1191,Z5720,Z1191,Z1191⟩,⟨(R u112 Z2073 112),Z6924,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7576 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4516⟩⟩,⟨⟨⟨Z263,Z5005,Z263,Z263⟩,⟨(R u32 Z1531 32),Z6330,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,(R Z7175 u74 74),Z2300,Z2300⟩,⟨(R Z3210 u128 128),(R (R Z7728 u89 89) u119 119),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z567,Z5149,Z567,Z567⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6755 u68 68) u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z7266 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5304,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1963,(R Z6843 u68 68),Z1963,Z1963⟩,⟨Z2734,Z7386,Z2734,Z2734⟩,Z3842⟩,⟨⟨(R u96 Z1235 96),Z5833,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R (R Z6976 u21 21) u85 85),Z2136,Z2136⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z4733⟩⟩,⟨⟨⟨Z336,Z5052,Z336,Z336⟩,⟨(R u32 Z1575 32),(R Z6554 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,(R Z7192 u74 74),Z2334,Z2334⟩,⟨Z3328,Z7824,Z3328,Z3328⟩⟩,⟨⟨Z651,Z5179,Z651,Z651⟩,⟨Z1822,(R (R Z6775 u68 68) u119 119),Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩,⟨⟨Z971,Z5391,Z971,Z971⟩,⟨Z1996,(R Z6873 u68 68),Z1996,Z1996⟩,⟨(R Z2782 u114 114),(R (R Z7424 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3871⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z5989 u68 68),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),(R Z7044 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3049,(R (R Z7650 u21 21) u85 85),Z3049,Z3049⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4866,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1426 32),Z6138,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R Z7113 u21 21) u85 85),Z2232,Z2232⟩,⟨(R (R Z3131 u57 57) u63 63),(R (R Z7670 u21 21) u85 85),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z5082,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1640 32),(R Z6718 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R Z720 u74 74),Z5236,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6814 u68 68) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7338 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3761⟩,⟨⟨Z1095,Z5582,Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u128 128),Z7476,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4168⟩⟩,⟨⟨⟨Z161,Z4929,Z161,Z161⟩,⟨Z1485,(R Z6222 u74 74),Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z7146,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R (R Z7687 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5133,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6739 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3512⟩,⟨⟨Z767,Z5269,Z767,Z767⟩,⟨Z1948,(R (R Z6830 u68 68) u89 89),Z1948,Z1948⟩,⟨(R Z2680 u114 114),(R Z7366 u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3813⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5744,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6928 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R (R Z7584 u89 89) u119 119),Z2978,Z2978⟩,Z4536⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5014,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1535 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,(R Z7179 u74 74),Z2312,Z2312⟩,⟨(R u127 Z3256 127),Z7746,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5153,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1798,(R (R (R Z6760 u68 68) u74 74) u119 119),Z1798,Z1798⟩,⟨(R u48 Z2466 48),(R Z7271 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3619⟩,⟨⟨(R u82 Z920 82),Z5330,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1969,(R Z6847 u68 68),Z1969,Z1969⟩,⟨(R Z2755 u50 50),Z7391,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3854⟩,⟨⟨(R u96 Z1242 96),Z5869,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,(R (R Z6981 u21 21) u85 85),Z2146,Z2146⟩,⟨(R u127 Z3026 127),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z4741⟩⟩,⟨⟨⟨Z346,Z5060,Z346,Z346⟩,⟨(R u96 Z1600 96),Z6578,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,(R Z7197 u74 74),Z2339,Z2339⟩,Z3337⟩,⟨⟨Z665,Z5188,Z665,Z665⟩,⟨Z1844,(R Z6780 u68 68),Z1844,Z1844⟩,⟨(R u113 Z2512 113),Z7302,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨(R Z984 u81 81),Z5401,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2007,(R (R Z6878 u68 68) u119 119),Z2007,Z2007⟩,⟨Z2797,(R (R (R Z7430 u21 21) u85 85) u119 119),Z2797,Z2797⟩,Z3876⟩,⟨⟨Z1376,(R Z5998 u68 68),Z1376,Z1376⟩,⟨Z2203,Z7055,Z2203,Z2203⟩,⟨Z3061,(R (R Z7654 u21 21) u85 85),Z3061,Z3061⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4892,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1440 96),Z6158,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R (R Z7117 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3139,(R (R (R Z7674 u21 21) u85 85) u119 119),Z3139,Z3139⟩⟩,⟨⟨Z471,Z5097,Z471,Z471⟩,⟨(R u96 Z1645 96),(R Z6724 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3447⟩,⟨⟨Z735,Z5248,Z735,Z735⟩,⟨Z1900,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z1900,Z1900⟩,⟨Z2661,(R (R Z7342 u21 21) u85 85),Z2661,Z2661⟩,Z3765⟩,⟨⟨(R u82 Z1134 82),Z5666,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2050 48),(R Z6911 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z7481,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4935,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6270,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z7154 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,(R Z7695 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z550,Z5139,Z550,Z550⟩,⟨(R Z1759 u114 114),(R (R Z6744 u68 68) u119 119),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7251 u74 74),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3533⟩,⟨⟨Z773,Z5275,Z773,Z773⟩,⟨Z1954,(R (R Z6834 u68 68) u89 89),Z1954,Z1954⟩,⟨(R u49 Z2687 49),Z7372,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3823⟩,⟨⟨(R u32 Z1209 32),Z5766,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,(R (R Z6959 u21 21) u85 85),Z2113,Z2113⟩,⟨Z2991,Z7595,Z2991,Z2991⟩,Z4576⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5029,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1557 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z7183 u74 74),Z2326,Z2326⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),Z7771,(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨Z618,Z5163,Z618,Z618⟩,⟨Z1810,(R Z6766 u68 68),Z1810,Z1810⟩,⟨(R u112 Z2473 112),(R Z7275 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3645⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5357,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1974,(R Z6858 u68 68),Z1974,Z1974⟩,⟨Z2764,Z7396,Z2764,Z2764⟩,Z3860⟩,⟨⟨Z1255,Z5951,Z1255,Z1255⟩,⟨Z2164,Z6999,Z2164,Z2164⟩,⟨(R u127 Z3032 127),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4749⟩⟩,⟨⟨⟨Z350,Z5064,Z350,Z350⟩,⟨(R u96 Z1604 96),(R Z6614 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,(R (R Z7216 u74 74) u89 89),Z2343,Z2343⟩,Z3388⟩,⟨⟨Z669,Z5198,Z669,Z669⟩,⟨Z1850,(R Z6785 u68 68),Z1850,Z1850⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R Z7320 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3701⟩,⟨⟨Z989,Z5459,Z989,Z989⟩,⟨Z2018,Z6888,Z2018,Z2018⟩,⟨Z2840,(R Z7435 u89 89),Z2840,Z2840⟩,Z3881⟩,⟨⟨Z1403,(R Z6018 u68 68),Z1403,Z1403⟩,⟨Z2217,(R (R Z7070 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3081,(R (R Z7658 u21 21) u85 85),Z3081,Z3081⟩,Z4814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25377 ok25377)
