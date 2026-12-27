import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s39828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 7305793436785970806798) (lf 155653)) (node (lf 123705863954589) (lf 878304192119652376) (lf 123705863954589) (lf 123705863954589)) (node (lf 16980123805) (lf 9371909845535072895004) (lf 16980123805) (lf 16980123805)) (node (lf 140202699612319) (lf 1112518859728715788) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112160656171140) (lf 9482770506747171700960) (lf 8781370839695903424538) (lf 112160656171140)) (node (lf 1333096279248805926) (lf 1135014319756378152) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 581699) (lf 9150395800859894513704) (lf 581699) (lf 581699)) (node (lf 13208400242012121219142) (lf 1112511164489383968) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14429708439) (lf 3473717) (lf 8117360116132747804708) (lf 14429708439)) (node (lf 11745419407) (lf 116561319460936) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 8855446056262632734764) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 5903597691702104670220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805813397) (lf 3318163) (lf 1071978764487606352) (lf 10805813397)) (node (lf 466983) (lf 6198817663272125448220) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 1080987063388209224) (lf 15101255833) (lf 15101255833)) (node (lf 8121131109) (lf 9445615748240659480588) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 141304358985919) (lf 8707854072781503954958) (lf 1335443)) (node (lf 1351843) (lf 878304192388087836) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 6346436652957855711262) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 1112497969141694478) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5436088335) (lf 3293453) (lf 1062934181703188506) (lf 5436088335)) (node (lf 15772016813) (lf 878300895061114926) (lf 15772016813) (lf 15772016813)) (node (lf 1026937276495052932) (lf 1080956277062434856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 882803945067020336) (lf 16712081639) (lf 16712081639))) (node (node (lf 12416393365) (lf 3375425) (lf 882802289357127728) (lf 12416393365)) (node (lf 4362477615) (lf 1035944475614822484) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 9297996778346138517550) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 7305577262904345001996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52228882915343) (lf 3178861) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023575) (lf 8264898035527627112476) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 9298276022413756923988) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 8707863078881247084556) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074117765) (lf 70927023808625) (lf 9445453623052120358932) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 878307491057238046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 8855392005370522796062) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 882803943187972116) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7748434236364146507923) (lf 3490073) (lf 8117360113933724549152) (lf 7748434236364146507923)) (node (lf 1417381) (lf 107214463893556) (lf 1417381) (lf 1417381)) (node (lf 180324806475844) (lf 9150368781461153497132) (lf 180324806475844) (lf 180324806475844)) (node (lf 8255299691) (lf 1071953475719815216) (lf 8255299691) (lf 8255299691))) (node (node (lf 102815008776339) (lf 3539273) (lf 1153018270220681264) (lf 102815008776339)) (node (lf 132504104607919) (lf 1117015865977405536) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132995510293) (lf 9298239976024551850036) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722499121) (lf 8781343810401557757964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122606218076311) (lf 3424627) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 9372063014101892137072) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 6051225688587089690638) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13356032135) (lf 116061638510497148659695712) (lf 8707745989688981749780) (lf 13356032135)) (node (lf 6912598055) (lf 837761894164414504) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 6420241649148895789096) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789605) (lf 1112511164086730778) (lf 15369789605) (lf 15369789605))) (node (node (lf 7822122132367603810436) (lf 3326245) (lf 990879885126402080) (lf 7822122132367603810436)) (node (lf 1433647) (lf 1035935129162006586) (lf 1433647) (lf 1433647)) (node (lf 1053962173398220994) (lf 1080958476085690412) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68727060930605) (lf 122052099571763) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129237020685) (lf 3490133) (lf 999906875724660804) (lf 51129237020685)) (node (lf 1482931) (lf 1144046255204073483) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 1080969471201968192) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395718072385586) (lf 8191093036038052151308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214846489) (lf 3473789) (lf 2214846489) (lf 2214846489)) (node (lf 16845856923) (lf 8855301932278463594524) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 1112485874379390988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9372081034554964132026) (lf 8781370833098833657870) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 548871) (lf 17249050845) (lf 8707745986390446866446) (lf 548871)) (node (lf 106113677893785) (lf 1008913529116033048) (lf 106113677893785) (lf 106113677893785)) (node (lf 16979959965) (lf 8855464061865049227292) (lf 16979959965) (lf 16979959965)) (node (lf 9371954918371161194654) (lf 1153019920293822476) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1171471) (lf 9482770504547611443392) (lf 7305703371390492999706) (lf 1171471)) (node (lf 11879653543) (lf 878304193461829676) (lf 11879653543) (lf 11879653543)) (node (lf 1630403) (lf 7822257249148155150376) (lf 1630403) (lf 1630403)) (node (lf 16040911075) (lf 1112519960582537248) (lf 16040911075) (lf 16040911075))) (node (node (lf 1261025489527685140) (lf 3408183) (lf 882795692287361060) (lf 1261025489527685140)) (node (lf 16040452239) (lf 125357412614216) (lf 16040452239) (lf 16040452239)) (node (lf 5436465223) (lf 9298185928430976794668) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7305550241306580729868) (lf 1957999) (lf 1957999))) (node (node (lf 14832378013) (lf 3514795) (lf 9445732885811436437596) (lf 14832378013)) (node (lf 93696104730989123072213014) (lf 8264852999531353325596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 1135039055815114824) (lf 16711852185) (lf 16711852185)) (node (lf 8389566549) (lf 8707754992490189996044) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1089541) (lf 140204578824415) (lf 7231817312605183361044) (lf 1089541)) (node (lf 1351717) (lf 963877533110681628) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7822194193255813709854) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450596896) (lf 135799216144398) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5436219405) (lf 3260687) (lf 8707854079378573721626) (lf 5436219405)) (node (lf 128655344107682) (lf 954870335063883822) (lf 128655344107682) (lf 128655344107682)) (node (lf 56629748359175) (lf 8855392010868080934952) (lf 56629748359175) (lf 56629748359175)) (node (lf 16175112361) (lf 1112497971423395888) (lf 16175112361) (lf 16175112361))) (node (node (lf 12416458905) (lf 3522881) (lf 8781532981377116962864) (lf 12416458905)) (node (lf 62125695672361) (lf 1144030866671910996) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770998018190) (lf 8412670156396781273134) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 8707529812508821061644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86441664369572614550798358) (lf 3309933) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825639465) (lf 9150341751067296202780) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 9150621006130030886998) (lf 14832853147) (lf 14832853147)) (node (lf 991351) (lf 9445795892225754628108) (lf 991351) (lf 991351)))) (node (node (node (lf 13221798021) (lf 70927023743041) (lf 8117306064141126238228) (lf 13221798021)) (node (lf 125905692598437) (lf 1008913529518686238) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862534705) (lf 8855446048566051340318) (lf 70922862534705) (lf 70922862534705)) (node (lf 15772459235) (lf 135799618797588) (lf 15772459235) (lf 15772459235))) (node (node (lf 46732801155093) (lf 3244315) (lf 9445525687243228184608) (lf 46732801155093)) (node (lf 1941677) (lf 1026927929504596020) (lf 1941677) (lf 1941677)) (node (lf 876635) (lf 837764093523214380) (lf 876635) (lf 876635)) (node (lf 1941739) (lf 1153057306105086000) (lf 1941739) (lf 1941739))) (node (node (lf 981886983818403986) (lf 3260747) (lf 9445723854422925869104) (lf 981886983818403986)) (node (lf 132504104607913) (lf 1144037463741677664) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308434414017740820) (lf 9150539925943575281722) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577380161132188794928) (lf 7305631306099873546252) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 122606218043535) (lf 3408249) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416524441) (lf 8412499009715336232988) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726917660) (lf 16576544819) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17249018041) (lf 693632413309550606) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 10201645188) (lf 141304359002337) (lf 1062930883168305172) (lf 10201645188)) (node (lf 15503532199) (lf 878307491728326696) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 7822194198753371848744) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 806241101060374560) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309060) (lf 3506473) (lf 1153009474127659040) (lf 7822230220957885309060)) (node (lf 61026049777679) (lf 1144021520219095098) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315529805) (lf 7896161321232462676012) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630630956) (lf 129754385449040) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10478164982626875768844) (lf 3473751) (lf 8707854102468317904964) (lf 10478164982626875768844)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9298167925027583557696) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 792710505600253964) (lf 2007251) (lf 2007251))) (node (node (lf 6509830175) (lf 3383707) (lf 6509830175) (lf 6509830175)) (node (lf 16980123835) (lf 1116978477548503068) (lf 16980123835) (lf 16980123835)) (node (lf 69825498701911) (lf 1112497969007476748) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 7305649321597894688782) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484317) (lf 8117459183229922230286) (lf 77978150488493595035746308)) (node (lf 864779649745649816) (lf 1135014318682636312) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1135012671697289372) (lf 9150620974244193681436) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1843297) (lf 1112477078420455438) (lf 1843297) (lf 1843297))) (node (node (lf 113260302033030) (lf 3326211) (lf 8707655920994969059354) (lf 113260302033030)) (node (lf 12416524453) (lf 963877534184423468) (lf 12416524453) (lf 12416524453)) (node (lf 55531042054213) (lf 9297996775047603634216) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 882803944261713956) (lf 16040911015) (lf 16040911015))) (node (node (lf 1261038684137005076) (lf 3522871) (lf 891802891542118436) (lf 1261038684137005076)) (node (lf 1450033) (lf 136347495497795) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 9298239971626505338924) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 8707502790911056789516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832345229) (lf 3457381) (lf 14832345229) (lf 14832345229)) (node (lf 2023609) (lf 9297870667660967264284) (lf 2023609) (lf 2023609)) (node (lf 136353804877976) (lf 8412724220483030745172) (lf 136353804877976) (lf 136353804877976)) (node (lf 7852433461) (lf 999876089399083020) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 9445881521099733975230) (lf 6051252713483388846100) (lf 2483200005)) (node (lf 55528357437477) (lf 1080971123422527516) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 8855211861385427648542) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 1071934784022142990) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1204243) (lf 3178773) (lf 738678305187987488) (lf 1204243)) (node (lf 59926672416805) (lf 1035935128356700206) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 9150593959243499175976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122792) (lf 990888681219186736) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 32437673615379) (lf 3227973) (lf 8191246178216592326704) (lf 32437673615379)) (node (lf 4362477609) (lf 1117010368419266646) (lf 4362477609) (lf 4362477609)) (node (lf 101553901350691461298487368) (lf 9298167915131978907694) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926084202605) (lf 6051225687487578062860) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 105014166282395) (lf 3285391) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543129) (lf 6862963500321660567580) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 9298240000213807661152) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 6493920524759159963662) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1171591) (lf 70926889590849) (lf 8117360107336654782484) (lf 1171591)) (node (lf 8412526040113757855906) (lf 1116999920575774750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568816) (lf 9150611968144450551838) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 55531981545509) (lf 1112477079225761818) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 83418980840616371454885892) (lf 3391773) (lf 8191237162221244547104) (lf 83418980840616371454885892)) (node (lf 130304007577765) (lf 1135014320561684532) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 8855274919476792344620) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 1062957276212330564) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 3211601) (lf 8781713125362212110384) (lf 18143888236557)) (node (lf 1080969475564880044) (lf 1135032463510175844) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916693) (lf 9150620990736868098106) (lf 14295916693) (lf 14295916693)) (node (lf 16175194289) (lf 8707583855704349605900) (lf 16175194289) (lf 16175194289))) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371814629402) (lf 9371729701549977747484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709890928797) (lf 1112470481216372748) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615675) (lf 6051252710184853962766) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11275534468) (lf 141304358772929) (lf 6051252716781923729434) (lf 11275534468)) (node (lf 15503581351) (lf 1008898681950724136) (lf 15503581351) (lf 15503581351)) (node (lf 17248559265) (lf 9150359772062875484200) (lf 17248559265) (lf 17248559265)) (node (lf 16443547813) (lf 891811143248035872) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838725143) (lf 3440943) (lf 9445723845626832846880) (lf 5838725143)) (node (lf 11879702695) (lf 1008913531800387648) (lf 11879702695) (lf 11879702695)) (node (lf 5167947789) (lf 9150539918246993887276) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623227781164) (lf 130853897093200) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 121506840682651) (lf 3244381) (lf 1062958370958999622) (lf 121506840682651)) (node (lf 93091568007182266614972436) (lf 8855274908481676066840) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038151) (lf 9298239982621621616704) (lf 14967038151) (lf 14967038151)) (node (lf 2056419) (lf 8781442889593360089100) (lf 2056419) (lf 2056419))) (node (node (lf 53330676293661) (lf 3506559) (lf 53330676293661) (lf 53330676293661)) (node (lf 12550774941) (lf 8412670146501176623132) (lf 12550774941) (lf 12550774941)) (node (lf 69825364418591) (lf 135799081926668) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227553884) (lf 7231916388498450808846) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1597573) (lf 69827243663455) (lf 999877188910710798) (lf 1597573)) (node (lf 1008911880453079192) (lf 878294296783290396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592315) (lf 9372026939125384740892) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 806241099852414990) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 2214715405) (lf 3383707) (lf 8117450182627737239578) (lf 2214715405)) (node (lf 12416589993) (lf 1080971124496269356) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943859833552900) (lf 8265006128515753967656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 135800692539428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805780631) (lf 3473723) (lf 1071946878650286116) (lf 10805780631)) (node (lf 62125695688749) (lf 139651063988296) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 5903624713299868942348) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52229017165851) (lf 3408231) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564839) (lf 6641584557038233780252) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 9298194957620464107604) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 8191345237617185357836) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1220741) (lf 70927023841401) (lf 720657309608706068) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 878294296917508126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 9297942726354516951070) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 1112477078823108628) (lf 17248821469) (lf 17248821469))) (node (node (lf 10403094675) (lf 3375385) (lf 9445471644047699640352) (lf 10403094675)) (node (lf 11879686309) (lf 1135014320159031342) (lf 11879686309) (lf 11879686309)) (node (lf 1035945575395639430) (lf 9298275998224501112872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549839528) (lf 999897535378866224) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 85232590957988797898440714) (lf 3162439) (lf 990888681219424304) (lf 85232590957988797898440714)) (node (lf 91882494649641645491191848) (lf 1035951066443415619) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 9372080992216517935150) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202545) (lf 693631313797922828) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 105014166282383) (lf 3457393) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639513) (lf 8412490002516081475612) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 9372026978707803340900) (lf 68725987057755) (lf 68725987057755)) (node (lf 1693423836756623476) (lf 8117234003248553295886) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 10134610055) (lf 70926621089889) (lf 9445525680646158417940) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 810740295393411083) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664302850080) (lf 9150666011339979096094) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 13134604253569890156580) (lf 882803943590625306) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 99516071190661) (lf 3244321) (lf 891800692518862880) (lf 99516071190661)) (node (lf 11611185293) (lf 954870335869190202) (lf 11611185293) (lf 11611185293)) (node (lf 1925327) (lf 864785691287486508) (lf 1925327) (lf 1925327)) (node (lf 59930565189677) (lf 1112519963132674118) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 51129237069837) (lf 3227987) (lf 8117459212916736180292) (lf 51129237069837)) (node (lf 434227) (lf 1135033563021803622) (lf 434227) (lf 434227)) (node (lf 14832803989) (lf 9372026955618059157562) (lf 14832803989) (lf 14832803989)) (node (lf 17248952497) (lf 7231862344203410636812) (lf 17248952497) (lf 17248952497))) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (node (lf 1564859) (lf 9150422815860589019164) (lf 1564859) (lf 1564859)) (node (lf 8265136760400524181660) (lf 1112477078286237708) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 720654011073822734) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1155085) (lf 141304224686273) (lf 720660608143589402) (lf 1155085)) (node (lf 10920724719606218145828) (lf 1080971124227833896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197630113) (lf 9297942731852075089960) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 87968916832288) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14429659287) (lf 3309873) (lf 9445804910420125663264) (lf 14429659287)) (node (lf 97318524477583) (lf 1116998268757762112) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 9150548925446248644652) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 1112518865097424988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537361549) (lf 3162463) (lf 1062970465587003472) (lf 10537361549)) (node (lf 12148056213) (lf 1143997876692123672) (lf 12148056213) (lf 12148056213)) (node (lf 15101255893) (lf 1144030862041055304) (lf 15101255893) (lf 15101255893)) (node (lf 1728691) (lf 8117450174931155845132) (lf 1728691) (lf 1728691))) (node (node (lf 6510092321) (lf 107215269134347) (lf 6510092321) (lf 6510092321)) (node (lf 12953493661) (lf 9371900838335818137628) (lf 12953493661) (lf 12953493661)) (node (lf 105785658228184424395685918) (lf 1112510063635562508) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249050875) (lf 8191147080333092323342) (lf 17249050875) (lf 17249050875)))))) (node (node (node (node (node (lf 286725) (lf 17249050869) (lf 882783597659455502) (lf 286725)) (node (lf 106113677910169) (lf 878307490654584856) (lf 106113677910169) (lf 106113677910169)) (node (lf 12148121757) (lf 8412724189696705167388) (lf 12148121757) (lf 12148121757)) (node (lf 140202699579551) (lf 1071933684510515212) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112161729912964) (lf 9482770506747171700928) (lf 6493992588950267789338) (lf 112161729912964)) (node (lf 1333096279248805924) (lf 1144021519011135528) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 680003) (lf 9297969753449839362088) (lf 680003) (lf 680003)) (node (lf 13208400242012121219110) (lf 1062947929088426016) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14429642887) (lf 3506485) (lf 8191147092427720228900) (lf 14429642887)) (node (lf 16040452263) (lf 117660831105096) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 9298167914032467279916) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 6051171644292049518604) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 121506840682645) (lf 3342687) (lf 1153043558988234832) (lf 121506840682645)) (node (lf 466967) (lf 6346391615862070296604) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 1144037459110920264) (lf 16711868569) (lf 16711868569)) (node (lf 8121131093) (lf 891789697402585100) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597587) (lf 141304358887647) (lf 8781650056275731136526) (lf 1597587)) (node (lf 15235063971) (lf 878307490923020316) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9150341752166807830558) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 78070694699022) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 5436219407) (lf 3326221) (lf 1071941381092147226) (lf 5436219407)) (node (lf 102266259734690) (lf 878304193596047406) (lf 102266259734690) (lf 102266259734690)) (node (lf 1630279) (lf 1144006672785145896) (lf 1630279) (lf 1630279)) (node (lf 16175128745) (lf 1112496871911751728) (lf 16175128745) (lf 16175128745))) (node (node (lf 1253525) (lf 3408193) (lf 8117450194722365145136) (lf 1253525)) (node (lf 7583703087) (lf 1080980471888609364) (lf 7583703087) (lf 7583703087)) (node (lf 16040845519) (lf 1135002771931070510) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 666609716033650700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52231030431771) (lf 3195245) (lf 52231030431771) (lf 52231030431771)) (node (lf 9076653869361316282518) (lf 8412471988117571960860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 9372062998708729348180) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 8781650055176219508748) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 6493992585651732906004) (lf 13221601413)) (node (lf 99517145063587) (lf 107212987498526) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 9150539910550412492830) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1112496870032703508) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3522841) (lf 8191147090228696973344) (lf 1220629)) (node (lf 11611185293) (lf 954870335466537012) (lf 11611185293) (lf 11611185293)) (node (lf 180325276262470) (lf 9297942734051098345516) (lf 180325276262470) (lf 180325276262470)) (node (lf 16040960235) (lf 1071955129416925232) (lf 16040960235) (lf 16040960235))) (node (node (lf 837756402579759250) (lf 3162443) (lf 8191345257408394657840) (lf 837756402579759250)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 1080966172667084858) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926083956785) (lf 6051252709085342334988) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014032031887) (lf 3539315) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526441) (lf 9371720694350722990108) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 9372081028500401651824) (lf 68725718556701) (lf 68725718556701)) (node (lf 2040053) (lf 6493947546356924235790) (lf 2040053) (lf 2040053)))) (node (node (node (lf 11342651527) (lf 116061638510497148122693696) (lf 891794095449096212) (lf 11342651527)) (node (lf 11342766243) (lf 878304193193394216) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 6641602578033813061672) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 806234503990509600) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7822230220957885309074) (lf 3375401) (lf 999887084515360800) (lf 7822230220957885309074)) (node (lf 26941189316623) (lf 1080971125435793466) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1116987273641525292) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 122057803939920) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10477894764999764770828) (lf 3539285) (lf 1062957271447371844) (lf 10477894764999764770828)) (node (lf 1532083) (lf 1144046259834699888) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 1144019866924679232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 8781388846397831544844) (lf 2023669) (lf 2023669))) (node (node (lf 35736342749209) (lf 3506557) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953542837) (lf 954848888547246108) (lf 12953542837) (lf 12953542837)) (node (lf 1826911) (lf 882803942651101196) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 9445453619753585475598) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286731) (lf 139104664527069) (lf 8781532962685419290638) (lf 286731)) (node (lf 123705863938201) (lf 1026927927625547800) (lf 123705863938201) (lf 123705863938201)) (node (lf 864793395117523100) (lf 9150611967044938924060) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9371954918371161129118) (lf 1153057303689166860) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3154370575) (lf 9482761497348356702400) (lf 792718202181648410) (lf 3154370575)) (node (lf 1384615) (lf 878307491996762156) (lf 1384615) (lf 1384615)) (node (lf 1728707) (lf 8264979106917989695528) (lf 1728707) (lf 1728707)) (node (lf 15504007367) (lf 1153019921635999776) (lf 15504007367) (lf 15504007367))) (node (node (lf 10330428900450345598996) (lf 3424567) (lf 8117450188125295378468) (lf 10330428900450345598996)) (node (lf 131403384938639) (lf 126456924258376) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376005711) (lf 9150620983040286703660) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 639588118269378572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312397) (lf 3539297) (lf 10537312397) (lf 10537312397)) (node (lf 1564857) (lf 8412426952121298173980) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 1144046255204073544) (lf 16711950489) (lf 16711950489)) (node (lf 8389566517) (lf 8781541968785162420236) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409392645) (lf 140203773386943) (lf 7305604288900155785236) (lf 1409392645)) (node (lf 29140078338083) (lf 1008913529384468508) (lf 29140078338083) (lf 29140078338083)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976316379168) (lf 1112510063769780238) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 5436219425) (lf 3326223) (lf 6493992592248802672672) (lf 5436219425)) (node (lf 128655344124066) (lf 963877534318641198) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821735768226848834) (lf 9150539916047970631720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711983273) (lf 96762392371248) (lf 16711983273) (lf 16711983273))) (node (node (lf 1515673) (lf 3547567) (lf 9445615768031868780592) (lf 1515673)) (node (lf 4362477613) (lf 1008923977362178134) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 9150539919346505515054) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762365821102) (lf 8781316788803793485836) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86441664369572614550765582) (lf 3342701) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825639449) (lf 9297915703657241051164) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 9298185957018279116896) (lf 14967070931) (lf 14967070931)) (node (lf 1040503) (lf 9445804899425009385484) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1105927) (lf 70927023611969) (lf 7231916391796985692180) (lf 1105927)) (node (lf 125906229469349) (lf 1026927928028200990) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862534689) (lf 9298167906335885885470) (lf 70922862534689) (lf 70922862534689)) (node (lf 8634112179769926238370) (lf 990890334245060628) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46732801187861) (lf 3277083) (lf 7305793446681575456800) (lf 46732801187861)) (node (lf 15906218125) (lf 1035935128759353396) (lf 15906218125) (lf 15906218125)) (node (lf 99740291233317385855844362) (lf 7822257251347178405932) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16846282987) (lf 1112497972765573188) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952621714) (lf 3293515) (lf 8707863098672456384560) (lf 981886983952621714)) (node (lf 864788446912544936) (lf 1035953271707844708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 102762974726246480931749908) (lf 9298113878533520130106) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194349) (lf 720652911562194956) (lf 16175194349) (lf 16175194349))) (node (node (lf 122608365592719) (lf 3424633) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622825) (lf 8486285986010308657180) (lf 16711622825) (lf 16711622825)) (node (lf 105181121517887267174711324) (lf 806222408020246540) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2039993) (lf 8117261024846317568014) (lf 2039993) (lf 2039993)))) (node (node (node (lf 11275387012) (lf 141304358969537) (lf 1071938082557263892) (lf 11275387012)) (node (lf 11745419427) (lf 107213658587176) (lf 11745419427) (lf 11745419427)) (node (lf 17248559289) (lf 7895981175048344272936) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1112485875721568288) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3522857) (lf 8191345248612301635616) (lf 1237015)) (node (lf 11142112670088899641358) (lf 107215269199936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448781) (lf 8265096202707324796972) (lf 5436448781) (lf 5436448781)) (node (lf 110016382146554406048989228) (lf 129750358917200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88521223397525) (lf 3490135) (lf 8781713136357328388164) (lf 88521223397525)) (node (lf 31339638464533) (lf 7822122132363240767512) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 9371954901322555981888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 8117360102938608271372) (lf 2007219) (lf 2007219))) (node (node (lf 35736342732825) (lf 3408255) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550840493) (lf 1134992876326420508) (lf 12550840493) (lf 12550840493)) (node (lf 53332690001951) (lf 76971183071244) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 738668409583337486) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131228) (lf 8191246159524894654478) (lf 1106053)) (node (lf 1008894837821505688) (lf 1144021517937393688) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1135009372759752860) (lf 9298194926834138529820) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 53332690051153) (lf 806234502782550030) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 113261375774854) (lf 3416479) (lf 8781442897289941483546) (lf 113261375774854)) (node (lf 12416524453) (lf 1008913530458210348) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115943860034904130) (lf 9371783751342576058408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 1112496871106445348) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893333) (lf 3359035) (lf 990882084149657636) (lf 10268893333)) (node (lf 26941189365801) (lf 136352529055816) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 9372026947921477763116) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 8781289767206029213708) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8117288054694580748428) (lf 3506533) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 136354475983000) (lf 8855464092651374805076) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980582645) (lf 1062926485121794060) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630683653) (lf 9445881518900173848766) (lf 6493974571253223391252) (lf 4630683653)) (node (lf 55528894308389) (lf 1116999920441557020) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 9150359766565317345310) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1071955127135223822) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 3227925) (lf 8117306070738196004896) (lf 1812111379)) (node (lf 59926672416781) (lf 1080959575597277230) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575865442498) (lf 9298167911833444024360) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131956832239784) (lf 990890336124108848) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 50031738740763) (lf 3260741) (lf 8707755012281399296048) (lf 50031738740763)) (node (lf 62126769446953) (lf 1135024766928781398) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 9298185929530488422446) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 6493947545257412608012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606352326811) (lf 3309935) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120705081) (lf 774704902646890524) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 9372026976508780085344) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 7231790287708884205582) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1237127) (lf 70926889525345) (lf 8191147083631627206676) (lf 1237127)) (node (lf 8412490009117514285188) (lf 1135014319085289502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705568800) (lf 9298185920734395400222) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 59930162274341) (lf 792718200235491354) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83418980840616371656237060) (lf 3490077) (lf 8707745996286051516448) (lf 83418980840616371656237060)) (node (lf 11879686285) (lf 1144021519816441908) (lf 11879686285) (lf 11879686285)) (node (lf 1925325) (lf 9150422824656682041388) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 1112518863486812228) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521691) (lf 3244369) (lf 9445795912016963928112) (lf 51129505521691)) (node (lf 1080969475564880040) (lf 1144039662764933220) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510330785941) (lf 9298194943326812946490) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952557) (lf 8781370831999322030092) (lf 17248952557) (lf 17248952557))) (node (node (lf 8191210140627843104910) (lf 3539321) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1414197357364863026) (lf 7822230220953321111580) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 139103322218653) (lf 806229005090111500) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 6493974567954688507918) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 106507) (lf 141304224751857) (lf 6493974574551758274586) (lf 106507)) (node (lf 15503515783) (lf 1008913530189774888) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 9297933724652820332584) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 1112497970349654048) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893331) (lf 3457327) (lf 8707863089876363362336) (lf 10268893331)) (node (lf 12819243183) (lf 1026927930309902400) (lf 12819243183) (lf 12819243183)) (node (lf 7315628109) (lf 9298113870836938735660) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091627) (lf 135805658841168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86322065875085) (lf 3277149) (lf 1071965570347958342) (lf 86322065875085)) (node (lf 12416622757) (lf 864774696171208728) (lf 12416622757) (lf 12416622757)) (node (lf 14967038103) (lf 9372026958916594040896) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 9445525676248111906828) (lf 2056403) (lf 2056403))) (node (node (lf 4362346521) (lf 3539327) (lf 4362346521) (lf 4362346521)) (node (lf 16980074669) (lf 8855392004271011168284) (lf 16980074669) (lf 16980074669)) (node (lf 105785658228184424664186958) (lf 990868890009886732) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020088513050675347548) (lf 7305703364793423233038) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634747966) (lf 1062927584633421838) (lf 1204359)) (node (lf 1008911880453062808) (lf 878296495806578716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 9298275991627431346204) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 1112485874513608718) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288457229) (lf 3178765) (lf 891797393983979546) (lf 3288457229)) (node (lf 1450153) (lf 1116999921515298860) (lf 1450153) (lf 1450153)) (node (lf 1026937276964839618) (lf 9150449844055423057960) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175128805) (lf 1112510065246175268) (lf 16175128805) (lf 16175128805))) (node (node (lf 1253527) (lf 3506491) (lf 1153011673150914596) (lf 1253527)) (node (lf 35737416622121) (lf 963886881576763476) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 7822230230848925761582) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 6051198665889813790732) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 52229017165847) (lf 3424615) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 9150666041026793046100) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1351813) (lf 70927023841393) (lf 8117288049742616723476) (lf 1351813)) (node (lf 88255274414894044227608610) (lf 878297595452440606) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 1008893184392626206) (lf 12819226783) (lf 12819226783)) (node (lf 15101304993) (lf 792714901700608020) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161191059) (lf 3408153) (lf 7231916398394055458848) (lf 14161191059)) (node (lf 1450157) (lf 1144021519413788718) (lf 1450157) (lf 1450157)) (node (lf 8486466157489704943750) (lf 9372062974519473537064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1112511165563125808) (lf 1925227) (lf 1925227))) (node (node (lf 85232590957989897410068490) (lf 3211591) (lf 999895880608383024) (lf 85232590957989897410068490)) (node (lf 132503030849709) (lf 1035951072684589152) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 1080962874132201524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856716849) (lf 8117261023746805940236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122606352326799) (lf 3482023) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526453) (lf 8486276978811053899804) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 9298276032309361573990) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 8707529813608332689422) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11208351879) (lf 70926621089857) (lf 7305793440084505690132) (lf 11208351879)) (node (lf 1368103) (lf 810740296400142376) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 9298239963929923944478) (lf 12953575601) (lf 12953575601)) (node (lf 13134604257418382180388) (lf 84667764465690) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 117110136316053) (lf 3178789) (lf 8117459193125526880288) (lf 117110136316053)) (node (lf 15906218149) (lf 963877535123947578) (lf 15906218149) (lf 15906218149)) (node (lf 1794243) (lf 954857684640268332) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 120952453726259) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18143888187405) (lf 3375445) (lf 8707755023276515573828) (lf 18143888187405)) (node (lf 483379) (lf 1144040762276560998) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 9298276008120105762874) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731837104) (lf 7305649320498383061004) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18144022470681) (lf 3391869) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 9297996768450533867548) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 806234502648332300) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 8117288046444081840142) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 3020136461) (lf 141303956250817) (lf 8117288053041151606810) (lf 3020136461)) (node (lf 10920724719606218145828) (lf 1116985074618007563) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933327044768) (lf 6862999535715749363752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134705543946405) (lf 135800424103968) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671546515) (lf 3375413) (lf 7231916400593078714404) (lf 10671546515)) (node (lf 131403519221927) (lf 1116999922857476160) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 9298122878036193493036) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 1071977664975962163) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506572230797) (lf 3211615) (lf 1071977664975962192) (lf 121506572230797)) (node (lf 16443154581) (lf 8855446045267516456984) (lf 16443154581) (lf 16443154581)) (node (lf 16711868629) (lf 1080981565829988424) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056518695862450) (lf 8191237151226128269324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87046201075363972919820312) (lf 878287699444989976) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16980123829) (lf 8265105201110486532124) (lf 16980123829) (lf 16980123829)) (node (lf 140202833862871) (lf 999897532962947084) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 8707655914397899292686) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 8117450176030667472910) (lf 155655)) (node (lf 123705863954585) (lf 107212584845336) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980025517) (lf 8855446047466539712540) (lf 16980025517) (lf 16980025517)) (node (lf 9371954918371161194702) (lf 1071955127001006092) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 112161730035853) (lf 9482770506747171569856) (lf 738675006653104154) (lf 112161730035853)) (node (lf 11342766245) (lf 878297596391964716) (lf 11342766245) (lf 11342766245)) (node (lf 811075) (lf 9371756729744811786280) (lf 811075) (lf 811075)) (node (lf 13208400238163494748198) (lf 1112518861070893088) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7895918115861830975622) (lf 3522869) (lf 8781442902787499622436) (lf 7895918115861830975622)) (node (lf 12819226767) (lf 123151745351747) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472097415308) (lf 9371954890327439704108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 6493893502061884063756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805813389) (lf 3375457) (lf 1071986461069115472) (lf 10805813389)) (node (lf 516119) (lf 7822131141761518780444) (lf 516119) (lf 516119)) (node (lf 16711950549) (lf 1080989262411497544) (lf 16711950549) (lf 16711950549)) (node (lf 8121131061) (lf 8117459182130410602508) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597603) (lf 141304358887615) (lf 9445732842930482954254) (lf 1597603)) (node (lf 1368227) (lf 107212853280796) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 9297915704756752678942) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 98415820800014) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 3288604685) (lf 3162383) (lf 1153006175592775706) (lf 3288604685)) (node (lf 128654538801314) (lf 878307492130979886) (lf 128654538801314) (lf 128654538801314)) (node (lf 56630151028807) (lf 8265096200508301541416) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999657) (lf 891809487940640816) (lf 16711999657) (lf 16711999657))) (node (node (lf 12416458905) (lf 3440961) (lf 8191237171017337569328) (lf 12416458905)) (node (lf 35737416605737) (lf 1117009268907638868) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972559) (lf 1144009971320029230) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452463) (lf 8117234002149041668108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882882575) (lf 3244397) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515577) (lf 8486258964412544385052) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 9372081013107238862932) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 9445732841830971326476) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074183301) (lf 70927023808577) (lf 7231862348601457147924) (lf 11074183301)) (node (lf 125906229436579) (lf 954870333990141982) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862583857) (lf 9298113863140357341214) (lf 70922862583857) (lf 70922862583857)) (node (lf 6913040483) (lf 81369229582356) (lf 6913040483) (lf 6913040483))) (node (node (lf 29139004497941) (lf 3162395) (lf 8707655924293503942688) (lf 29139004497941)) (node (lf 15906218149) (lf 963877534721294388) (lf 15906218149) (lf 15906218149)) (node (lf 180325276262468) (lf 9371729710346070769708) (lf 180325276262468) (lf 180325276262468)) (node (lf 15906726115) (lf 1112519961656279088) (lf 15906726115) (lf 15906726115))) (node (node (lf 981871590655615122) (lf 3195211) (lf 8707854091473201627184) (lf 981871590655615122)) (node (lf 132503030833321) (lf 1144037459110920203) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 1144016568389795898) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577380161132323242032) (lf 6493974566855176880140) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 122606218076303) (lf 3252619) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526425) (lf 6862972507520915324956) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983244) (lf 9372081032898448162936) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105593) (lf 7231817309306648477710) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11342651525) (lf 141304359002361) (lf 990873288056635412) (lf 11342651525)) (node (lf 11745435815) (lf 864783491727163403) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 6862963506918730334248) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681061) (lf 1112479278651703328) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822230218758660702340) (lf 3424553) (lf 1062937480238071840) (lf 7822230218758660702340)) (node (lf 61026184060967) (lf 1116999922454822970) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448837) (lf 1135001672419442732) (lf 5436448837) (lf 5436448837)) (node (lf 68726792429613) (lf 135804584968272) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10478164982626875818004) (lf 3359063) (lf 1071964470836330564) (lf 10478164982626875818004)) (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7231916387398939181068) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793625) (lf 3539325) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953542829) (lf 1008892084880998428) (lf 12953542829) (lf 12953542829)) (node (lf 53332690034775) (lf 1112496869495832588) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889607277) (lf 6493992582353198022670) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 286739) (lf 16980549869) (lf 9445615749340171108366) (lf 286739)) (node (lf 123708011454621) (lf 1080971123154092056) (lf 123708011454621) (lf 123708011454621)) (node (lf 1135012671697354924) (lf 9298185919634883772444) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9371954918370892693662) (lf 720654009127665678) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 81605370723245044522893318) (lf 3162371) (lf 8117360110635189665818) (lf 81605370723245044522893318)) (node (lf 11879653541) (lf 107213927022636) (lf 11879653541) (lf 11879653541)) (node (lf 1859779) (lf 8855274917277769089064) (lf 1859779) (lf 1859779)) (node (lf 15504007335) (lf 806241101328810020) (lf 15504007335) (lf 15504007335))) (node (node (lf 1261038683667218452) (lf 3473719) (lf 8191237164420267802660) (lf 1261038683667218452)) (node (lf 131404458745999) (lf 131948912115723) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 9298194935630231552044) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 8117206980551277395980) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121506572181645) (lf 3375461) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515687) (lf 8855148809891132719132) (lf 1515687) (lf 1515687)) (node (lf 136354475983060) (lf 1144050653250650184) (lf 136354475983060) (lf 136354475983060)) (node (lf 7852564565) (lf 9445624755439914237964) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483134469) (lf 9445881521099734106334) (lf 693635711844433940) (lf 2483134469)) (node (lf 55528894275619) (lf 1026927927893983260) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575611) (lf 8264916051025648255006) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 1112511163281424398) (lf 15101321437) (lf 15101321437))) (node (node (lf 1225005489071439884) (lf 3408145) (lf 7231862355198526914592) (lf 1225005489071439884)) (node (lf 1417261) (lf 1008913530592428078) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 9298113868637915480104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 98418102501424) (lf 16712081577) (lf 16712081577))) (node (node (lf 1269787) (lf 3178821) (lf 891809488611885104) (lf 1269787)) (node (lf 62126769446957) (lf 1026938375871692886) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965257) (lf 9298113871936450363438) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 9445399575458545303564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521357615255) (lf 3211631) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639541) (lf 9371702679952213475356) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 8855473106447699329120) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 5903624714399380570126) (lf 974951) (lf 974951)))) (node (node (node (lf 4764852231) (lf 70926889590897) (lf 7305703368091958116372) (lf 4764852231)) (node (lf 125906229436549) (lf 1035935127282958366) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 9371954882630858309662) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 1071938082557026324) (lf 1876069) (lf 1876069))) (node (node (lf 83418980732527781374738436) (lf 3293467) (lf 882793493264105504) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 1080971125033140276) (lf 11879686309) (lf 11879686309)) (node (lf 1695949) (lf 7896044227642150830124) (lf 1695949) (lf 1695949)) (node (lf 1958123) (lf 107764152664132) (lf 1958123) (lf 1958123))) (node (node (lf 1286173) (lf 3342667) (lf 8781650074967428808752) (lf 1286173)) (node (lf 8855301943827497320616) (lf 1080989267981631588) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 9371900854828492554298) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 8117288045344570212364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7010483411371519295630) (lf 3449251) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9150449853405299277976) (lf 9150368772665060474908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715324264476) (lf 1112467182681440268) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056315) (lf 8707556835206096961550) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92369178378372) (lf 141304358904033) (lf 1153002877057892372) (lf 92369178378372)) (node (lf 15503515811) (lf 954870334661230632) (lf 15503515811) (lf 15503515811)) (node (lf 12953460897) (lf 8264916056523206393896) (lf 12953460897) (lf 12953460897)) (node (lf 15906676901) (lf 882803943993278496) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 3457325) (lf 8707854082677108604960) (lf 2080579607)) (node (lf 11142328850567662002214) (lf 954870336271843392) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241755205) (lf 8412670155297269645356) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630434348) (lf 135805524607056) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 88521223397517) (lf 3178845) (lf 990900775847329862) (lf 88521223397517)) (node (lf 11363716797751741530148) (lf 8855139800492854706200) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967038163) (lf 8855464081656258527296) (lf 14967038163) (lf 14967038163)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 4362346525) (lf 3441023) (lf 4362346525) (lf 4362346525)) (node (lf 12550840477) (lf 1144000075715379228) (lf 12550840477) (lf 12550840477)) (node (lf 69825498701855) (lf 98415686582284) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619436) (lf 8117306060842591354894) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 8707754993589701623822) (lf 1204357)) (node (lf 8265006124671624773784) (lf 711654507528044572) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1135012671294636188) (lf 9150666010240467468316) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010329693) (lf 1112479277443743758) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 113261375897743) (lf 3514795) (lf 9445525683944693301274) (lf 113261375897743)) (node (lf 1384613) (lf 1026927928967725100) (lf 1384613) (lf 1384613)) (node (lf 97926090784102505085681668) (lf 864783492264230952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 90165322604580) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893333) (lf 3391803) (lf 999889283538616356) (lf 10268893333)) (node (lf 35737416622125) (lf 138551552344136) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 9445372553860781031436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 1466535) (lf 6346436651858344083484) (lf 1466535) (lf 1466535)) (node (lf 136354475966616) (lf 9298185950421209350228) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712114405) (lf 1071933684510752780) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 7231844334202947633172) (lf 4630814725)) (node (lf 55528894341157) (lf 1135014318951071772) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 9297933719155262193694) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 1112473780288176148) (lf 15101321377) (lf 15101321377))) (node (node (lf 5570256915) (lf 3277077) (lf 8191093047033168429088) (lf 5570256915)) (node (lf 59926403915789) (lf 1080971124630487086) (lf 59926403915789) (lf 59926403915789)) (node (lf 963883583311200390) (lf 9371954888128416448552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136354878750888) (lf 1112510066051481648) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 85232590831888008332066826) (lf 3293509) (lf 8781541988576371720240) (lf 85232590831888008332066826)) (node (lf 7583703081) (lf 1144031966183538774) (lf 7583703081) (lf 7583703081)) (node (lf 102157552558725185994768402) (lf 9298194936729743179822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946225) (lf 7231817308207136849932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88521357582479) (lf 3342703) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825541145) (lf 7822194192156302082076) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 9298276029010826690656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 7305577264003856629774) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1368199) (lf 70926889525313) (lf 8707655917696434176020) (lf 1368199)) (node (lf 8412526037914533249156) (lf 1144021518340046878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806492703664705503264) (lf 9371972897029367824414) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 64328208785445) (lf 806241100657721370) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 99516071190675) (lf 3359007) (lf 8781532972581023940640) (lf 99516071190675)) (node (lf 15906250925) (lf 878307492936286266) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 9297996777246626889772) (lf 1695939) (lf 1695939)) (node (lf 68727060930667) (lf 1071964470836232243) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944730714125) (lf 3260753) (lf 9445804919216218685488) (lf 15944730714125)) (node (lf 1080969475564863656) (lf 1080990367493259366) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832804037) (lf 9150666026733141884986) (lf 14832804037) (lf 14832804037)) (node (lf 16175177905) (lf 9445453618654073847820) (lf 16175177905) (lf 16175177905))) (node (node (lf 8191210140627843072142) (lf 3187075) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11585104751532957909018) (lf 7822257242551085383708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 1112473779751305228) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 7231844330904412749838) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 122891) (lf 141304224751841) (lf 7231844337501482516506) (lf 122891)) (node (lf 8486285992611741450374) (lf 1026927928699289640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 9371720700947792756776) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079493) (lf 87966299349024) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10671562903) (lf 3522863) (lf 8781650066171335786528) (lf 10671562903)) (node (lf 11879702671) (lf 1035935129564659776) (lf 11879702671) (lf 11879702671)) (node (lf 6241755149) (lf 9371900847131911159852) (lf 6241755149) (lf 6241755149)) (node (lf 139104396091621) (lf 140749501890640) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537361557) (lf 3293533) (lf 8781650087062056714310) (lf 10537361557)) (node (lf 12416622741) (lf 8855301930079440338968) (lf 12416622741) (lf 12416622741)) (node (lf 14430036119) (lf 9298276011418640646208) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 7305793435686459179020) (lf 2056371) (lf 2056371))) (node (node (lf 6509830169) (lf 3277185) (lf 6509830169) (lf 6509830169)) (node (lf 16980074653) (lf 9150539909450900865052) (lf 16980074653) (lf 16980074653)) (node (lf 105784551419033653416149022) (lf 990890333708189708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025498824900700) (lf 792711605111881742) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1335431) (lf 115457138711704186634616894) (lf 1071934784022380558) (lf 1335431)) (node (lf 1335331) (lf 878297595318222876) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 882803942785318926) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 5435940877) (lf 3244301) (lf 990876586591518746) (lf 5435940877)) (node (lf 1515689) (lf 1135014320024813612) (lf 1515689) (lf 1515689)) (node (lf 954875284410613892) (lf 9298023796645367906344) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16711999717) (lf 1062947929356861476) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805780629) (lf 3522875) (lf 8707854084876131860516) (lf 10805780629)) (node (lf 3288719401) (lf 1008922877850550356) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 8855274920576303972398) (lf 14966972615) (lf 14966972615)) (node (lf 110621361574202983892762670) (lf 6493920523659648335884) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 52229017165839) (lf 3457383) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023615) (lf 7084306414808068325404) (lf 2023615) (lf 2023615)) (node (lf 6376087635) (lf 9298239993616737894484) (lf 6376087635) (lf 6376087635)) (node (lf 16980549845) (lf 8781641047976964751372) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1613957) (lf 70927023841377) (lf 8707583860102396117012) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 878300893987373086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 1080950779504295966) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 806241100255068180) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403111059) (lf 3424537) (lf 7305703374689027883040) (lf 10403111059)) (node (lf 11879686285) (lf 878304193998700596) (lf 11879686285) (lf 11879686285)) (node (lf 44535120453701) (lf 9372080988917983051816) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1062947930162167856) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421711769747) (lf 3375433) (lf 1062946276331094064) (lf 87421711769747)) (node (lf 106114751783081) (lf 1080987063388209163) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1144013269854912564) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 8191048000041778364428) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 122608365609119) (lf 3359091) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416622761) (lf 8855211860285916020764) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 9372081023002843512934) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693419988264583224) (lf 9445399576558056931342) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13355835527) (lf 70926620958785) (lf 882786896194338836) (lf 13355835527)) (node (lf 3154452519) (lf 878300894658461736) (lf 3154452519) (lf 3154452519)) (node (lf 12953575585) (lf 9372026940224896368670) (lf 12953575585) (lf 12953575585)) (node (lf 15906676963) (lf 98416626106394) (lf 15906676963) (lf 15906676963))) (node (node (lf 117110136348821) (lf 3227941) (lf 8707755003485306273824) (lf 117110136348821)) (node (lf 130303739076749) (lf 1008913531397734458) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925315) (lf 1008900880974020652) (lf 1925315) (lf 1925315)) (node (lf 68727060930661) (lf 120958292295760) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129505521685) (lf 3391829) (lf 8781541999571487998020) (lf 51129505521685)) (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 14295802005) (lf 9372062984415078187066) (lf 14295802005) (lf 14295802005)) (node (lf 1007733) (lf 738667310071709708) (lf 1007733) (lf 1007733))) (node (node (lf 2214846493) (lf 3416479) (lf 2214846493) (lf 2214846493)) (node (lf 1532059) (lf 9371783744745506291740) (lf 1532059) (lf 1532059)) (node (lf 9298167940976811278492) (lf 1112479277309526028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 8191075022739054264334) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 81000834017453136196747268) (lf 141303956119745) (lf 8191075029336124031002) (lf 81000834017453136196747268)) (node (lf 1333091880732508196) (lf 1116985074618228776) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1597507) (lf 7084360464600666636328) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 990890335050367008) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14429642899) (lf 3391797) (lf 7305703376888051138596) (lf 14429642899)) (node (lf 131404458762415) (lf 1135014321366990912) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 9371909854331165917228) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 5460875833932270125068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345243) (lf 3277151) (lf 1153042459476590672) (lf 14832345243)) (node (lf 9002839869819446395028) (lf 9298239960631389061144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150809) (lf 1144031961552699464) (lf 14430150809) (lf 14430150809)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 88521357631641) (lf 878288798956634136) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953428125) (lf 8855401011470265925660) (lf 12953428125) (lf 12953428125)) (node (lf 123710025162911) (lf 1112511163147206668) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599021) (lf 8781442890692871716878) (lf 16980599021) (lf 16980599021)))))) (node (node (node (node (node (lf 286727) (lf 17249050861) (lf 8191237152325639897102) (lf 286727)) (node (lf 123708011454623) (lf 954870333587488792) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980025501) (lf 9371954881531346681884) (lf 16980025501) (lf 16980025501)) (node (lf 8265145767599913156766) (lf 1112519959240359948) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 918828892453707908) (lf 9482770506746634698944) (lf 7231916395095520575514) (lf 918828892453707908)) (node (lf 11879653543) (lf 878300894926897196) (lf 11879653543) (lf 11879653543)) (node (lf 1614019) (lf 7084387486198430908456) (lf 1614019) (lf 1614019)) (node (lf 13208400242012120989734) (lf 1071944679626792992) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1253401) (lf 3359031) (lf 9445525689442251440164) (lf 1253401)) (node (lf 16040583343) (lf 123158389325896) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 9150611975841031946284) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 7231763265011608305676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 121506840682637) (lf 3490145) (lf 1153052355081388112) (lf 121506840682637)) (node (lf 319511) (lf 7895918118056491204636) (lf 319511) (lf 319511)) (node (lf 15101239449) (lf 1144039658134208584) (lf 15101239449) (lf 15101239449)) (node (lf 8389566565) (lf 8191246158425383026700) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 873787397950718084) (lf 141304358756543) (lf 5903651739295679725588) (lf 873787397950718084)) (node (lf 1859747) (lf 954870333855924252) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 7084324430306089467934) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600452128) (lf 78073312182286) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5436088333) (lf 3211535) (lf 8191345245313766752282) (lf 5436088333)) (node (lf 128655344124076) (lf 107214061240366) (lf 128655344124076) (lf 128655344124076)) (node (lf 56630687899719) (lf 8486457129393218813992) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081637) (lf 891811144321777712) (lf 16712081637) (lf 16712081637))) (node (node (lf 1319065) (lf 3506497) (lf 8707746005082144538672) (lf 1319065)) (node (lf 3288703017) (lf 1135023667417153620) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 8265096203806836424750) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 8191020978444014092300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86440483642843358226989070) (lf 3260781) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362543157) (lf 8855193845887406506012) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 8855446079352376918102) (lf 16846135515) (lf 16846135515)) (node (lf 9298276040562678857908) (lf 8781713105571002810380) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221666949) (lf 70927023743073) (lf 738671708118220820) (lf 13221666949)) (node (lf 99517413531813) (lf 1008893184392585246) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953509409) (lf 8412724190796216795166) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504023779) (lf 98416223453204) (lf 15504023779) (lf 15504023779))) (node (node (lf 46731190542357) (lf 3195163) (lf 8781442900588476366880) (lf 46731190542357)) (node (lf 1417357) (lf 1008913530995081268) (lf 1417357) (lf 1417357)) (node (lf 876621) (lf 8855247897879028072492) (lf 876621) (lf 876621)) (node (lf 16846266603) (lf 1153019922709741616) (lf 16846266603) (lf 16846266603))) (node (node (lf 981886983952629915) (lf 3244363) (lf 8781641067768174051376) (lf 981886983952629915)) (node (lf 132504104607917) (lf 1144037459110920259) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879316) (lf 8855392020763685584954) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577380161132323012656) (lf 7231844329804901122060) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 122608365592731) (lf 3375481) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711688377) (lf 7822203199355556839452) (lf 16711688377) (lf 16711688377)) (node (lf 105180088500219139439820828) (lf 98418102820912) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018041) (lf 7305604285601620901902) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 92369178378372) (lf 141304359002353) (lf 999880487445594132) (lf 92369178378372)) (node (lf 11342766215) (lf 864783491928686632) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 7084324435803647606824) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 792721498770374688) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 1071944679627030560) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 1135014320964337722) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241787981) (lf 1144008871808401452) (lf 6241787981) (lf 6241787981)) (node (lf 110016824881924623630630988) (lf 129749620490291) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10478164982626875817996) (lf 3424599) (lf 1153029265336959044) (lf 10478164982626875817996)) (node (lf 1466515) (lf 1144050657881211000) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 9150593972437638709312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 7305703363693911605260) (lf 2007267) (lf 2007267))) (node (node (lf 4362346527) (lf 3359103) (lf 4362346527) (lf 4362346527)) (node (lf 12953542813) (lf 1080949679992668188) (lf 12953542813) (lf 12953542813)) (node (lf 69825498701915) (lf 891811141905858572) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727732019293) (lf 7231862345302922264590) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 548883) (lf 16980549853) (lf 891790796914212878) (lf 548883)) (node (lf 123708011454617) (lf 1116999920173121560) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671697354908) (lf 9371972895929856196636) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9371950412022486253726) (lf 806232303759261710) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95668115988614) (lf 3227907) (lf 8191147086930162090010) (lf 95668115988614)) (node (lf 11879653541) (lf 954870334929666092) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 9150422822457658785832) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1112485875990003748) (lf 16040911047) (lf 16040911047))) (node (node (lf 1261038684137005078) (lf 3506487) (lf 8707745998485074772004) (lf 1261038684137005078)) (node (lf 8781505959783715618958) (lf 131954482479176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 9150666019036560490540) (lf 5436465167) (lf 5436465167)) (node (lf 62129856897071) (lf 8190993956846249820172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (node (lf 1515671) (lf 9150296715071022415900) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 1144052852273938504) (lf 123159665344664) (lf 123159665344664)) (node (lf 7852564533) (lf 990868890010124300) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 9445881521099734106302) (lf 8117261028144852451348) (lf 4630618117)) (node (lf 29140078370853) (lf 1035935127148740636) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 8412490003615593103390) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 1062947927880466446) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1225023082331373582) (lf 3490065) (lf 7305649331493499338784) (lf 1225023082331373582)) (node (lf 26941055082509) (lf 1026927929101942830) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 9371900844932887904296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 135801497845808) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 32437673631771) (lf 3195205) (lf 8117459201921619902512) (lf 32437673631771)) (node (lf 7583703085) (lf 1080981571400237142) (lf 7583703085) (lf 7583703085)) (node (lf 7584096337) (lf 8855446057362144362542) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 5903651734897633214476) (lf 1974385) (lf 1974385))) (node (node (lf 88521357615247) (lf 3260783) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543145) (lf 6420241642551826022428) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 9150666047623862812768) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 6051198666989325418510) (lf 974935) (lf 974935)))) (node (node (node (lf 4765048839) (lf 70926889590881) (lf 792714903646765076) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 1080971123556745246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238511067168) (lf 8855464062964560855070) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 59930162520101) (lf 806232304564568090) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 83418980840616371656237074) (lf 3326235) (lf 8117450185926272122912) (lf 83418980840616371656237074)) (node (lf 97318390243469) (lf 1116999922052169780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679555) (lf 8412553061706957799468) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 135802840023108) (lf 1925347) (lf 1925347))) (node (node (lf 18143888236565) (lf 3178833) (lf 9445732861622180626480) (lf 18143888236565)) (node (lf 1080961229026328744) (lf 1117018065000661092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916741) (lf 8855446063959214129210) (lf 14295916741) (lf 14295916741)) (node (lf 17248952559) (lf 8191075021639542636556) (lf 17248952559) (lf 17248952559))) (node (node (lf 8191075032088930599054) (lf 3473785) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 9297942725255005323292) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 806225706555179020) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 9445426598155821203470) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11275534470) (lf 141304358904001) (lf 8707854076080038838292) (lf 11275534470)) (node (lf 11745419399) (lf 963877533915988008) (lf 11745419399) (lf 11745419399)) (node (lf 17248559281) (lf 8855211866882985787432) (lf 17248559281) (lf 17248559281)) (node (lf 16443547845) (lf 1112496870838009888) (lf 16443547845) (lf 16443547845))) (node (node (lf 5838675991) (lf 3359023) (lf 8781641058972081029152) (lf 5838675991)) (node (lf 91277957943850287122137102) (lf 963877535526600768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315497029) (lf 8486457131592242069548) (lf 7315497029) (lf 7315497029)) (node (lf 110016824868412175078228012) (lf 130849266335795) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805813403) (lf 3195229) (lf 999907975236288582) (lf 10805813403)) (node (lf 11363716797751741530132) (lf 8855211858086892765208) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134471) (lf 9150666030031676768320) (lf 14430134471) (lf 14430134471)) (node (lf 2023635) (lf 8707655913298387664908) (lf 2023635) (lf 2023635))) (node (node (lf 6509830173) (lf 3473791) (lf 6509830173) (lf 6509830173)) (node (lf 16980074677) (lf 8265096193911231774748) (lf 16980074677) (lf 16980074677)) (node (lf 69825364451359) (lf 76973800554508) (lf 69825364451359) (lf 69825364451359)) (node (lf 14020102025499227619420) (lf 8191093037137563779086) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 990869989521752078) (lf 1335429)) (node (lf 1008911880453079196) (lf 878288799225069596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 792711603165724686) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 927837191354310790) (lf 3547567) (lf 882790194729222170) (lf 927837191354310790)) (node (lf 12416589993) (lf 1035935128222482476) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 7822284270745919422504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 98417297195044) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805780631) (lf 3440955) (lf 1062939679261327396) (lf 10805780631)) (node (lf 3288719405) (lf 139646433034251) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18144022454287) (lf 3359079) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466519) (lf 6420223628153316507676) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 9150621005030519259220) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 1152998479011381260) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1155205) (lf 2105473) (lf 7305631310497920057364) (lf 1155205)) (node (lf 55528894275589) (lf 1144021518205829148) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325087) (lf 9371720695450234617886) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 806232304161914900) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10134659219) (lf 3326229) (lf 8781388857392947822624) (lf 10134659219)) (node (lf 11068532859376786243596) (lf 1116999921649516590) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1035941177349128326) (lf 9298194933431208296488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855912) (lf 999895880608145456) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 85232590957989897477251082) (lf 3342661) (lf 9445624775231123537968) (lf 85232590957989897477251082)) (node (lf 7583834161) (lf 1026943873429831776) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 9298276001523035996206) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 7305604284502109274124) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122606352326807) (lf 3441009) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120639529) (lf 8264916049926136627228) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 666610815545278478) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1630343) (lf 70926889394241) (lf 8781442893991406600212) (lf 1630343)) (node (lf 8412526040113556504708) (lf 878296496611885096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268019740704) (lf 9298194927933650157598) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13134604257418382426180) (lf 1112485875318915098) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 117108525703317) (lf 3490079) (lf 9445615759235775758368) (lf 117108525703317)) (node (lf 130304007577741) (lf 107214866546746) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 9371783753541599313964) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 1112519962998456388) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129237069845) (lf 3293521) (lf 891820483728162884) (lf 51129237069845)) (node (lf 1466419) (lf 1117019164512288870) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 9298239979323086733370) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347121) (lf 6493992581253686394892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1414197357163462682) (lf 8855274910680699322396) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 9298167940976811344076) (lf 806232303625043980) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 7305631307199385174030) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 221195) (lf 141304224686305) (lf 7305631313796454940698) (lf 221195)) (node (lf 1384489) (lf 1035935127954047016) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 7822203205952626606120) (lf 141300197695649) (lf 141300197695649)) (node (lf 134706081079461) (lf 98417028759584) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10268893319) (lf 3211569) (lf 9445732852826087604256) (lf 10268893319)) (node (lf 16040468655) (lf 1080971125838446656) (lf 16040468655) (lf 16040468655)) (node (lf 7315496973) (lf 8265105209906579554348) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823917) (lf 140754065293392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506572230805) (lf 3342685) (lf 999920069864292432) (lf 121506572230805)) (node (lf 101716973625493) (lf 1080947480969412632) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1026937269984591944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 882782498147827724) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293657) (lf 3309953) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953493677) (lf 9298113862040845713436) (lf 12953493677) (lf 12953493677)) (node (lf 105785658228184424664121374) (lf 990868891822161932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 8117360104038119899150) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1597575) (lf 141304358985951) (lf 1152999578523009038) (lf 1597575)) (node (lf 11208532131) (lf 878300893853155356) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 891811142040076302) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 3288604687) (lf 3260685) (lf 999883785980477466) (lf 3288604687)) (node (lf 12550791341) (lf 1144021519279570988) (lf 12550791341) (lf 12550791341)) (node (lf 1026932878448541828) (lf 9371810772940340330536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023721) (lf 1071946878650048548) (lf 15504023721) (lf 15504023721))) (node (node (lf 10805780629) (lf 3350935) (lf 7305793455477668479024) (lf 10805780629)) (node (lf 62125695688745) (lf 1026937276360065108) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 9150422825756193669166) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 7231790286609372577804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52228882915351) (lf 3539303) (lf 52228882915351) (lf 52228882915351)) (node (lf 1368215) (lf 7822176177757792567324) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 9372026969911710318676) (lf 8255168603) (lf 8255168603)) (node (lf 16980549813) (lf 9445723834631716569100) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10000375941) (lf 70927023841345) (lf 8781370836397368541204) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 878304192522305566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 17248821409) (lf 1112485874916261908) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161207443) (lf 3473689) (lf 792721500716531744) (lf 14161207443)) (node (lf 15906250925) (lf 878307492533633076) (lf 15906250925) (lf 15906250925)) (node (lf 1477224663142154308) (lf 7822203208151649861676) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7449960547) (lf 1112518862144634928) (lf 7449960547) (lf 7449960547))) (node (node (lf 102815008792731) (lf 3457353) (lf 1071953475720052784) (lf 102815008792731)) (node (lf 132503030849705) (lf 1080987068958376032) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 9371954894725486215220) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186161) (lf 8707556834106585333772) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 87421577519247) (lf 3391859) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 9150359765465805717532) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 9298276037806919712880) (lf 53332555767837) (lf 53332555767837)) (node (lf 1693423836756623416) (lf 5903651735997144842254) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 13355901063) (lf 70926084087873) (lf 8117450179329202356244) (lf 13355901063)) (node (lf 6912548903) (lf 837761893560287243) (lf 6912548903) (lf 6912548903)) (node (lf 17248559295) (lf 9372080983420424912926) (lf 17248559295) (lf 17248559295)) (node (lf 15369789637) (lf 135800021450778) (lf 15369789637) (lf 15369789637))) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 8781541979780278698016) (lf 6641530511650192507012)) (node (lf 15906218125) (lf 1026927929907249210) (lf 15906218125) (lf 15906218125)) (node (lf 1925339) (lf 1026915279751938092) (lf 1925339) (lf 1925339)) (node (lf 62129722662957) (lf 135804450734160) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129505521677) (lf 3424597) (lf 990899676335702084) (lf 51129505521677)) (node (lf 417811) (lf 1135039060579942512) (lf 417811) (lf 417811)) (node (lf 16443416725) (lf 9372080998813587701818) (lf 16443416725) (lf 16443416725)) (node (lf 1007699) (lf 8117306059743079727116) (lf 1007699) (lf 1007699))) (node (node (lf 35736342749213) (lf 3441021) (lf 35736342749213) (lf 35736342749213)) (node (lf 2056379) (lf 7822284264148849655836) (lf 2056379) (lf 2056379)) (node (lf 9298154428528259072156) (lf 806241099718197260) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 8707583856803861233678) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 94568470126724) (lf 141303419248833) (lf 8707583863400931000346) (lf 94568470126724)) (node (lf 1333096278779019300) (lf 1116999921246863400) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 565315) (lf 8264952085320225423400) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1112510064977739808) (lf 1892455) (lf 1892455))) (node (node (lf 10671546503) (lf 3424565) (lf 792723699739787300) (lf 10671546503)) (node (lf 131403519221903) (lf 1144021520621748288) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611405) (lf 8412724198492798189612) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 5682236762817187397644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88521223348365) (lf 3293535) (lf 1062971565098647632) (lf 88521223348365)) (node (lf 516153) (lf 9372026936926361485336) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 1026943867054456904) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 8781532961585907662860) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677910173) (lf 878300893584719896) (lf 106113677910173) (lf 106113677910173)) (node (lf 16980123821) (lf 9298122869240100470812) (lf 16980123821) (lf 16980123821)) (node (lf 140202833862815) (lf 1062947927746248716) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599005) (lf 9445525677347623534606) (lf 16980599005) (lf 16980599005)))))))
set_option maxRecDepth 524288 in
private def p39828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6635e8718a62f474c3755315806e0202989c12700e30a6c037c06f002601c28d9c6cd05ee0a9212cc3890ec246cc484425184b2005c128531180b60c2c049530f837e0e8a986c5a50ef54b5696a85110a264602985c29d074524461c4892b12214b363e28594918f275c46346cf8d9e4b32984c6b90d6e191c34c53038b5e0714981530789161382982caf115fe210c57d497392e626c44995303a5c20512980c3cf25591f763ee8830a5ff00dc0c352fd8f96165297dc30507454be6028803900cd4bde412830d0e554bd61849194a5e7188c2e452f186121b3415252ef86d20392976c2c325d70884154499b939a266a974c63325b14a9636692a4937f26fc3b052e7890e13f4021849ca5cb007412952e382964b8600d809091af262446b52df814a3e5296ecf0b014a3f62459c9c51165231646289d51259259e4e68966a5b71b44367877aa5b31d3c3e288808c63168c31852d780a200dc03552d5a2ea45cc28b916ea2eb14342859174a5a73e0c04d900ea5a3008c27052cf8b5e051a966c22705554b2e411872aa59312343bd52c78d9a1382962c2c323d54b0e110824ea57305b495c8080a583014404952bf8c2a172295ec36904814aee94c8218a57313440a252b78082088495848a3923e228a95ac05125670c24049496f93ae25ba958c2c3049d4abe24384fd008619cc24f52ad8d9a0aaa955c0510121061e280818701014aa63db87b30c094a9e0c4821a85ff0bfc04948cb9362232a952c22105551fe63fc88030ef54a8e02b84b6a5430b0494fc22104a54a762ae80e0a53726a44ba529988ca11dc1d15297899e4a561b38365004d467e8cf86eca527049403448f9930223e2948c29d024201b22b0c04709f2158424e528f89fe1b24270528d836a06e41d1528b84be462a944c4f7005601f48cf86ea935326044d4528789fa021a306c0490941182630684d70c114a1626c84df0c0d483e3d98439241d20c63d98830a50700f425052818f9e1eac41d8711103549fe31d85dca4fb0e3c1c581d68c6318c42ee494d929a132a93dc92f12a148ae2c5806893cf48ac4f349a393ae268a93cd21106dd49de219886f08f50f561ad812f07a949d61ad83d4a4e72484938c9e913cd49be78280a71fe949b6356806aa4d716840d08134a4d30e6c23d492f93ae24ba933c13524cb468c44d52639146247c49b5261813a450292fc97913aa253a92ec12300d123fe4e688fea4b703241b7491393d2244a92ccfb1209e027478e52579faa495604e90cca053056481452539246113a928c60f0c81493e81a8f1f02a240a2926c65d0ef5492e07885330ad1492690c836ea48f102438052458f6617ec418839b0aed490e06289bd937a0dba920c7430e7e1ce48c2523f824e085291ec54d0ef548ee3cd86f51025486e3d483ad243548e60938068a46f1aa412b52358f521e0c2b387bd12cb48ac4b252338836113a482c2710d6d225e44b890486df0d641b752318f661f54416495d93ba2572917cf491e8e12f47a5522d84ba4882911d223021948ae4f489c69127224c48a83d2a4430edc3d49220a453487c14048e79376239a913c0cb0b7e04bc8175225924a272e4e689caa44722544e8522185021ef490fc8e71376273a90ec3b70f520d643c2822f24371ef41b6921991fa2722313c8c30c4e225c4c541d38ab2039a0e7c1cf0736074a90bc1571e5d24a644b8928a417113c905810e917b273445e499d937626724ded2130215226644c89bd0ec148568fa88b8a42723f445d5211924623f64ee88fca41f1f7c41849079132241c1c448e5939a23924cbc9e9132d483608591ab871246ac45c520b917a273449249b9937626e2904c15f204d22fe1da8281021e239c4dd88bea40f1e8c1be52059242113a901c7b3087a20c4419877505f60e8a900c12700d923060ac81512075225644a88c0a3ff0d8c3d987df0ef50df61b0837ca3fb449c3f49122a3f7048c03651f9884247de3e883d2a3eb27a44b251f38faa20ba8f8c6c923d547be31d91ed823e060c10d51eb84420a928f4c0cd23cf24cc45ac9b1116947962d48144a3c70ecc1d68c7c9adf35bc6df883f1b81478605c8144a3bf010c04051dd90e210cc41851db82fe476601f808088eb11d423183a2a3af15c425a51d585ba140c0208082a3a72694498c9c5126115ae3d7856a831b140401f818d0101464e021919291e30bbc1c488f1139a242a25bc489096d474602184fd0105473e167808291e726ec47951cd8122024c0358069020210ec1e49196a3970bdc39451c98b92471e44f91c5936225ca8e1c47f09de194c01a8496a3831b0c27051bf823a037a8dec93511bf260446f51bb8a82172a8dcc5ab0ef546de00e8017236b0a6c03551b393ba26fa49cc9d5127146c600e801700d546be39a86eaa35b0e2447d91ab93d2241a8d4c28d00d5469e14a806aa33310fc3ea9198914b275445251a5822e0e8a8d1c9d51189468646389d7114d467e4d48981114123764e288dc870b0e0c1c28452a33b16f48cdc7890fdd261e4c4898687a70d6c1e945678a66159a8ccc7b30bfe21a441851978f6a09a41d151958a4e025a8c9c4fd093d46463d98725231f09c434c4299874e0d6411a836c85130a6414483a29b531eb43d78da89a3f106420d8d1ea31b0e9c228518b8c8a1a0a3dcc7a90f71) (ReplayFast.packedGroup 6 0x4d2a03c6390bad50161868094a61f070c987540382424c6aa00c90711c60a028fdc03923f54ffe03083a2a7fb02cc06653fb81724fe601c855927ef048c07053f58d920afc3aa8700a7e715b429d53f1854a0aa41328435061d1a3e28f868ea7df18542e242dd8a060b740208086a7db22cc464524ba49603429f5c1a113ad19ae27d866b26694e3601d938ca7d30bc415242438486009a9f3c0df0f4a03829f2c1bb0a4a4aaa9f1c52726224a3495553e18c22084a9efc55901c54f7631d8212a7b7498c24b53d98d8e1b143bd53d7845e2e7a9eac0b302aa27029e9c8050e054f46986877b0d8e13829e7c30905554a764a1897a81d3011c94e40e381d2005407153078b621dea3fdc4ff0dfa202c3fd930d260e1dea9a7c1af269d4f3627f86690cba4c342ee85d90ff648f29e5c15527014eb636182d127594e4636482bf27214f262818037278f0b2c04153bb89da4eea9e2c52101254f0e2bc8104a7830afc14d8755069d4ace29392b2a71700f49c553bf807a4ef6093938aa777150424a53b98f8a18fc44553b7911622249dac7d510694ece21c87df10694936334924ca763133426c8700a75f024402c83a2a75b1d3438053ab806e020a9d4c8cb09954e9e3268700a74b1b0c3a58700a74716844a688cf02694e8636386c50ab7153c2ad877aa73f166c09c539d8b32171a8d2c12523494e6e17983a2a73324e449653978aea04129cac7550cda1c029c9c03d0aba127228ec5a30a3a4a3a9c8c4fb0eaa19ac3805379a6f24e1a9c7c041059e01fa9c6c29500cd4d660199358a717015c03452b58a4e4ad2149c29307994e2608f92cd8c7e4b329c3c0b302ae04d29c2c3a3270703ec07f8026a70302cc09a537f824e18fc109537d8f42158a9bdc4f30fd21cfc37846db8a8200cc27988c9234624c44b693410dae172a36cc541006613cc36d86d90b9625cc9a05379918a4d029bbc0e126eb006c0345373857a46ca9b8c92d0b3624329b7c057004d4db62be84b4a6d708741e782a8a6d30a94153821d079e223c4648138a6cf00444a65365820e03329b1c4cd01014d86093806ea6bf2254087535d92da171a9add31b00cd16ee27985baa6b31bac8e99340a6af00dc161807ea6ab0af403f51df89fa477a9a9c2bd23a108ae068822b00214d4631f8592a69f05ac8f0534d8f8a222a9a5c59912994d2635d82e126614d1e2cd8136a68b24744f9534382c200ac03e51cd82d6473233dc0170549199e333867b0ef54d062a08498a67f003411e4117822e0a222ddc9a3128616ec376533d8572094a99dc03d2673015c0355303a346166c9818134a66f166448653298a7a171a981c00f12194bde2cd92d5816604e2948c761123a0f4a239c46108e54a2e092821aa51316844eb526b8a3e12d2933c5272555492e116888ca437136415251d78a42017404b51cd817203828c6c69104e9462e01080dea2eb1af417387188d1f1a3c25b49f78a42017404849f5851e0d524f4c05709124ca24eec0512399276e039928893af00ac93349d58f0a486a4e6c52725ed271601c929093871ebc92549c180ee49aa4dfc7ad251523060aa88c0937714748eb49b18f5a462a342c7ad0d091a1e3d686868d031eb434046838f5a1a0a24ac47f0929126623f8498892711fc249449788fe125a1e8c35b07a1159e3d785668f7f1ea43df47bb8f521eea3dec7a90f7915a63d78568903b1eac40e481b8f56206a258c48109610f5e1ad83d6827701dc09d413980ee04e209bc077026d12ae24084aa895f1204257413580ee04d21b6c35906d90dc61ac8370811b01d404644ad890212b24c4c419231901f6039807c925724ac96a495f8a4a4c0a495c50922e92476495891c91eb24ac47a48eb925623aa461c92b1185251e4e6894692132734484491f939a257a008c91f0021238648f88e0919f247c46748b7923e22da455c91f1155250e4eb894292d726244b5496193122582469c98911a522be4c488ae932326ec4c848ed937623b249fc9bb127d263e4ee89be930327744ed497993ba263a48ac9dd122923464ee88d091df27a447748d593d223524acc98113ed252e4d889f48a6b271429a488f938a223a486c9d5121922364ea888c929327544bc476193861d824a3c9c10ec114d64ac8534899725242654945928e132a4a1c9450995243e4a584ca921b250c2654389921e0e22485c90d071124264858388912324241c4401191220042447c88f002122364468010a66b00f424f5283890e4a0a940c429250147ce3d991f28c1b121c30651dd8f6647728f1c3b723c512ee24484ba89671224259482d8f6620b241ac7b3106920be3d9882e8a77122c29d449d890e1272419c7b3106503061b380c0a31f1ed48c746998f6a1a6214cc78f053112e624484b8896b122425a464b891a192a24dc4870935128624384a0893f121c24f45778f6e15da988c527262115862438560a3e30b148f84da98f5236a28c9c48723254cce17a809292fb26c44be526780e60554059926700f94cc615c91eaa65f015c996c11d007201a2995c28f04a54c362d3930ca65300ec1108026a64f06b41d15325899a135c2ec42f985f20e8a4d9c98113654c8e32f866f0ef54c8640b871885ff149c17f531f807a13e42438555093911ce239931b80a64c6a98ec46105fa0d4a98dc0550745)) (q (ReplayFast.packedGroup 6 0xde4127559f858247aaacec05d0d1d566e142821f049d566616d86c92b11199633b86650ef5523e268948eab2f143427293bb24f6525a488c35b08462442acac6450d09517e1ee82a6a5a316cc1f092d0a4370b14975467b85ea19ec0418013002e486c049467b85ea1334269867b28bd564e28182df010956462cd81530269563e028958da5825146a28950aab1713c401784948937155424d551b8aca546aac4c2212b0f0f7415446f389fe137c37985deab0b08841515583892a25cc2e255818cda1bfaabfc8070dfd55f62d1947b89fe51eaa53c5a3251d0e0e1d594a6822303c42b3410982220e0c08453518f8a4d429ffc05f27fd55ee4e987bcaaf309ec90f87bcaaef088412b55758a66151a12cc64504b155ce02e8521096955c63de897913914b46968814885430a84270556f8aca53fe28a94fe893713e424d556d831e038aab5c7830f7555a62e7879d1025559e2ff843f106555962808191010d558e3d483b901da2422aabc4ef09ca3e4a0e9c36106ce074aaa1c4f109d63b32932c0b3005604e4932807c91e30d8c1b095568de31bc4680852d19b91bc6295852f19c11ba606d954281ef098447840f381ee03cc01344c78dd2131c3785561a636009aaafd55f1b9a028c6f8555f813602a471454ef824e53baaaec303060e0e8aaadc1892ab320242ed5557831211c4404840eaa9f5534aa7555581463c0aaa9c7d1084655464e3891307a553be0c494eeaa9f3ab470c809d1bbd5536aa6809b01523892aa6cded0146372aaa5cf7701463c1aaa4c65d2619551e07e8026aa8b0d94113930caa871e941be55419dfa028c791553faa7a3dbc78880a31f2554f6a9e913d013a3feaa9ec0a92a77026c80d55398f9e52d43f7898113d554de0268515011954d604d9002aa6700cca7055318f0a5102a97c91313b154b63e28592aa57137c26b95298f6a1ecc3935527802e0aa2a92c04501bd548e00a80130209548635e850d1219547e0b794dcaa3b0acc39a86ecaa37065430349bb80ba26eaa8cc1590b3604d2a8bc1950431545602b9513824e00dc034551192a2543e49793baaa1b0aa4152843506060e8a2f0c5990a16250a257c04d095d176e2ed84d10bc103fe07f80f500d1542e034806b04ca50922e6d1c50b99542601b8674aa0f205c2fb55058a0250f28cfc4f7233e01f2a81c46d06a154060b891e4a9ff013425654fd868a53ee19f82a4a9f300f44ee53878b364e1aa7bc6c9055153d601b8185010153ce4b985caa9e318fca77c471043553b64678976a9d7226c03e54e9892a539e4b985c6a9cb0b1c03f54e3835e4aaa8ecc50323b153862728494a9bf04841ba80dea9bb134c26883dd29b70524a6cc0210551535e034806b01ea0a229b1c03726c64b02a6ac0b929a70f740a446758a0619d2a68c52725810bfe02882fea99f01b42c184b4a99b0dc4909810ca997097c13f47078f021ee237fc6ff09a61c1aa64c10f0c52230c4c554c7804e4a5413583a2a98b03b40f2810ea98710a440d54c1861a06e404a54bf80ae1a3a998c6cd266152f63ea8869102552ee3c287bca9731f4c93a54b78f12170c3f753c580ba4f12a5ac7cf103552ce3c483b124b552c686787e921a552be02b84b50b0201a2a56c867087a1c8c8f954ab883e114aa54c71f1065529e064810aa4bf142c298925f0be5529642883b30f76489422954a38d861c0aa50c7d510614afe2cc92bea93f168c29184e0a93b184c298549b902e36caa4cc43f1069525e30f87370a6151ee31c947aa92b14c42dc86e68a7714ec9ec5493921a268437651cf8082473a942d2850c0a10fc417549191ce2402a1bd43723c1523e26f8700a91b15342ab93d8a91718442eb54898b520522a43c4cb290b47142e2548382d606cc8f05481835e084a358c7b10d6151fe23c8354a8fb24344a748e191c226aaa3dc8050bad51e62cd8942a74702cc9d154778d260e8aa3ac01b00d951ce2d781d4a8e31b0c39553cf8d9a4f3aa37c503010151b69d48138a8cf0ac4a33546b8a064f1aa34c12325f1519e35e945d2859519627e9392a37b46f411e545f857a517aa31c2f928c30724048545f85ea020c04984d3003a0a92a2ec9a9121d516e2928090a8b316b42705457806a194c24c54558aea12d2a29c5c90c221652a28d2ab08764b02a27c52503964aaaa26c06902364c2aa25c29504a92776290805713b9512602b943aa88f00dc0bd8080a88b13b42a093bb12e64e72a21c7e90c461732a20c3ad0f7550fe04682e1054d50f601b94308faf17742ec879d0fae1deaa1dc4891375502e059940aa8731f7c21c882ea86f10dc0a453bb80664eeaa1ac525038a4aaa33ac2d70105198e33186750ef550ce8e284caa8630af4041542f808613f48e7542d8ca646baa15c62d0bad50a60e58094a84f228c03e51af8d7a46ba999c0512665504601e848709f64cd424e8663274250442ad530b85164c2aa12c12b02360e8aa11c05100d201ac095811b05164bec1d181c3011d50862cd940b0c2e507e8d1935ca83b0bd49e0541b8a2e24324eec4b513ba12da17cc09105f2024a9edd3db00f9506645b8976a82f041497dc30125f550560e481cb07450be621d82f8a35300ec02891a8a8270654048539d8c2e4e72a08c5b309c1503e24e849f0cbe156aa06c245004d502e0cc94098b42) (q (ReplayFast.packedGroup 6 0xd76733816f035e4caa025c35f06ba00bc23f80731d6247347298e03119222cc4478e9f0096579c71d51cd9d5606bc4fb8ea5025a12f48e692ab09ae59fa733ce670152029473a4e679c1a399c0538eaaad1716cc983568980a24cb2b43c4df0bb95a1612b83ef0e094cae364932aaaef01141bc9576ad071344b40c4df0e0959fe729934f1c7559f600c8025049d59ee2928096acf3133426c8704acef0e8c9d78059016e135401353afa51a4ebab3ac54d0bbd50763db810107451ac63da86b0a75b0fa41544e0da72a50747119395283a029c9d68e0cace713fc40881890c614eb63aa829b27594c8628b9320ace3119c1aa566b86f209428dec035237953361d594cca6f300cc9bc535989e64d62981c077260558c691896308de31cbc378551d89ee5472a67c057299d4fae2d093eaa4cb0554932552189d25482a4bc50d292d50860a994208db7132436d46d989921b628bac73522e9088e1688222a4330eb490c55af82a656baaf2c6372bc958564269614acab1e043de54df8072537aa77c63d29dd50b6277942c8a6b120c29a534180664d024eac35913a959461629650ac1f0b24b2a5601875a583aacdc03b2b3557d620f9600895f145425755df884a57d2ac4c2c12b11555e2789556aab718f4aad545789de515aa5dc3ad297552e621294b8a983149ca6053f38b564fca9a1c4f526854bde0ab92f6a62f13bc98b8496a4371404aef4e318d92486a374c3bf0dd122c64588e30a72b4e5416a966aacdf1364381566d935a1c62b35c099013a1d5414d93ad1ce957b627f95eca75b11b41aa5395813a026c755422389fe0a6c3aa803b272a19b49d68253043e088c26c801d0d661ae4a67869882ef05dc9fd566981ea075228ec4890a393a1e16a8e86accf16a40b885dcaccb10bc187566390225982ad0c6c90e05536614a806e8beb16642fa532b87ba53640a14e9f8a823a7a8f3c6152a0d473601781612776479cb324e0382b2380a77dc2f706a13bbe9968e449dab00e408e91cc9c070d7c1ad939e916322c47014ec180764caa74fc35f06b200ac0b080d09d0f0a6c1a64e4d808a5682306c6730c1922c64588ec101463bba458ceef2cc622c40148e9f1c9a3a1c03f4e9f806200cc74f942f1da922c6458804b006e46d2458d66300ea0d7c1ae803723a2020c03f8ed50a02053423f8efb111a22c4b328e4d1d0f05fc0508e86accb0d7c1ac854101a14a1e0219286acc7598c76082bd1c07380c04e8eeeacc70b1c04d8e02a85b0ac4a16542b8b4650aab30c5a902fa177ab2fd27b0a6151160ae9444acbb05bc1ed81b10285045eb2e8069022e01aab2ec05500a64694144806eacb70fa41fa8210acaf06ccb2b565985760f6417982a2acaf16bc0b78144acab1b24b29c3d9054d497601c805124b9469e01d91a6aca300ec14a82210cda094ab27d42500d948e60289238ac9b06e4985545180a200dc0409363099a5142b25c9cb122d592625e91c2ac8f0514b22c4d70121590e06a8026ac8316642e452c989164b22a05c14f281558fe36682a6a7fb053c9fe51cb8d9a1d448e5563d89021664288890cac7717fc41854838b5e520ab1cc6c9054958de01e849ca37b46f424b541b8b32506ab1ac4250fa60f4c9a2881aa433583c90c9530ac6702e40a156319066483c2198410a6630bdc998562f8fa21fbab16c78f06dd58ae0aa81571f35588e3c39622ac53098438789b0ac4f1e04b12c3b70f75588e37287d10fd958861db87beac3f1c2440d55f1884a57c2b0ec9cb0f75586e08081d6ac1713d4b0556198b12037ab0bc91311f548963c29224ac2b1dfc3dd561384ba09eab08c78b06dd583e3c2836cac1b244c93a560b8b36275ab04d2712969581e38888490fa6530ab02c7d124e9580e21e8832ac0320fca20c7cf103948969129440abff0e2444a94c4abfb2484938881a93eb1d644fa55fb8fde57e64c089c8a94b1dfca5255f790121772afac7d3103957ce1de87a304960df2af8c7d30bda2072af7c757100e1c0aaf6c8110e0557ae27b807c928b24c44a255e9835e05b495c808100361334048550b8876542a07fc06b01fe4c2aaf3c03924b9579641381bd0c1546860d089c1234254daaf1c2752349578601d83730522093aaeec0372b4556ae8b195ab224e57740519008abbf0644ae755ddab56449c02880a901563df4a8990d2abb716a4a6955d9901e1deaae8c5a902fa5742aebc3a325f60f6415154d582ea5352aeac05d004d574e2ba8697074557461ee8146a9bb05e4a6e8084ab9f010416c8086937712244dd55cd80820b0c04155cb8a4201744fb84b5032a15942fa55c9a78a27dc21d84b5096e15d413895c787465094ae2c29d00dd56e605590d2ab57458cad593132b72434aae1c0150291570605090d28bc3139c2f055bf89a60aa2adec4dd004d4a9e09392a6a8fb51f4298467b857a19eaadcc0a1014e402496b8f7cab63048c03752e580264b92ad5d1632b62434c19f8ed11da656ac80495b9013a3df2addc2a300420522adcd5b121a656de01b95a8ab6b041cad9c611043156c68b18345067e028405390091efa00dc96084cd010556be2cd8197026d56b60a58021054556ae0288297050e4a3404752a788da4a9a9aac03726a956a60c29354a88f1404a2355a7817a06b40a255a5858e568e0c2807eab43) (ReplayFast.packedGroup 6 0xc3449691a3126a26a4aab8f931ed200347c893371eba194c158942d1f2a0254b4886ef0e7e1f8c9748f96812b14946f68f4b00a2132435d8309037e025479c81950396072498591fb1e464c060a79380801b4224b468f831bda3da47c99557061a24b48d1893511be26a423f8511266e3d7401a8653285a3e540068ea51e721b340df400d8a4e3e4c7b48f5d056237b47a5805109921aec1848095032a06fc79c940b1e4647ec13b823d001a087409dd301027506fe2938309012a01440e181bf26160f741558017044a5012b46c05109121484b469677006e4a52b46d089061a24d44d48f931ed237b4ace8f95285a5a347ae518d8b364632844d6b921115af67a880ab1edd59fe49a89b32d7a3dc4399850d0d7a59fab5ec935135202ac7a9942d1e850c3618696b91bda3ba4028803725ae01a494b931502460a547238e9728ae15040c88edcad7312f4b5c8ea7015639c2b5cc05109124a5401b8ddf0156375aa49c97513524deaa14c6bd0e6a524a8c6c1530b8d0c368448051061a00dc96b94512cee01a413b828b052a0a7484dc507099a1364292852711b7020c1568107029a0144af3811b284a5ac446d90e522fe445c83490a1006a02cca0588c9116603342a0819122f1236e23f84ef139a236c85f913b227e413cb5c908a91b7236c10e92fb055610dc04748db8ca600d4470823d21ce4604851906b11b6468ca054d6d8b42519a4e6d119222a421485896b9208d0c36ae49089213601447c98f692d7e5af479c93371eba515c29e89cd0e5e1cfc39a8f971f2a1f1431996bb0b2a509418681cb2329273629e8f930ca601dc2928f691e96555c02889cd1f2a144ca33859b1f1e18b46b6812b02364bec0494d6d8a4a3da47a580510b2a163c3e287cb0ae63e5c3ad942925f611341cc8225051609d423d869d1ad9273629e852500a20c243669195032a072c0e489cd26163e3c31696c3284a08948c656c38b2a163c3e58603283a1a44396430b861a0c2ca1256c1904618cc30556bfab92422484d8f910a225af4aab8f931ed23ce403b8f910b4201448d38f5d28ce5a7695a8f94939b014418491950d9a14f41588653006a150479189c523f6048c13b828b2d3a4dec7cb87c50e9e16444e6941ca8cf11fca3356bda1123e4c99b8f5d2d7a515aa02d40500d95af629e96bd1f1e15047918039024602e40ba80e0ad7b0f7402885a902fa57440a481c3002a03fab5dc28b0d221adab54c17d0c72556299bc051234d45be11096a8a13711fc8968f8322e24b5ca28967709de09dc14a85070a4a149c888916f22e60ac4a1686bd11c226840058ea5266e426ab59d521129d5abe16c8e4ca5d3208c97456ad817a052a844d0890a4a12f4ae4848f2cee5ab2844d5c92d5e00dcb3b84cd01060ab429384d90a0e4b5c14e8295051609dc0288069097a139423f95e702365094b5896b3226644d485e9131209a4224b5cc6bd2d495ace25e96b32d6f02ac86e56b380a212f4b5992fb011e10dc155821d11c202ac85748e1806a194ca1688e104795ad6752894ead6702ac86f56b1806e508ab57c4bd2b92123cb56d22f2d5702ac7b356a987ba0b041515405825650949879404ad4f0ddc12756a580ee16849d4940aad473a944d056a191ba002c11e569f858e5372b4ec9a1134a468c46e933f2b215a6e48a8890ad2f0574b4b4173817205cc0705699817205d4a9256978a824e72b4ac5a9028d50a61d192fb28513a9603b8ea4ad2710dc0e856918ca60ac437555c98a420174ae4568fa61601bab3fd67f0e2d5a3602e8521096a15bc2ba84b70d2600ec14a89e900da47ec060812b261e4bec04a567f85c24f128b6c03b13b9426e84d817b22d9050621b814103a159de02880372b194cde495933722dd4826028803b25292306460920902b6058483d520991824824817540d849a5032b37c25107f60d52ac0c4f1005e539e0ac94e7238e01f2a30c05928c1539e2cd81590b91518e26884df0e0512ee3da87b700ba12ea9e8c1af028d1bce27f86ff0de61c129cad4e727754be69dd88c5270d4b8608e92f8a39b4eec9319342a36b143428490dea31301640e48573022b02dc08a8104a1f343e430c90f4a1ef184c30f90f69ddf0b54af64ee189fe4f4276dc15f27393ade27f86fd09be175a758c4cd2cdd3aae2858ea58b42243274fc7552b013a562cd8599213d399e292805128c5396e2d08199026d394e36482f5054d391601c91b49c770d841b184129c1b0d9c1b181489c0703ec07a95249b93186c312918880970b24025488f8a4a0714048404ba72a012c7118e0d272a012c0548e1686bf05c40d792e123c90d7614880668097012c733881109fe06241ae92ab09ae49fa1aece670096204427f81890c62223c0548ee106ba396c2d080511b920d7c1ab835b09e200bc0ca81b50276232c44f8e3b00fa0abc74a8e0323e138ee0aa8eee911f3834733804b102213fc0c486311d6e0d7c1ad84f1005e01cc755805106ba394c2d0888f027205549968e3a911f142c23f88c91196231c49884cb12f61aec382864d092e12f429595cb1d490d760c4881109fe16a493f404b9c1a399c02580a906ba223a701c2212bc24bea447c35709e200bc76d8dc91cb6380c0ac88c9119622cc44f8e9f00fa39141578039023a3a5497c8291050a38c411083d92ced)))) (q (q (ReplayFast.packedGroup 6 0x37ee0da92fa9aff597c9dd435d9012222a092c03b024a0d726bbcd7f24ba00349f28fa70e825b3c6fd8d771ec137ee2728ddb1bf65b446fa4d77891e1d8c3b6876f1bf237446ee85630cfa15043298d769ec35b3c00681271f4e1d049f284e508fe01bc14e828b27c64a347b0850b293611c422e875b10662c3461e8d8b0bda17bc2988951129e24bca9091c31ec5526e272847f04320844308816f0a6225444a7892f2936470c9dd8f5eada3470c309850b2cbd526e7928f171d0a3caa6bfd6cf001a18ec0938fa70312084c10d847108d206d40dc812727ca123c037828b1f52513c3b587771bb6382433e86530c3235faa27c28b261650749bfc7b10b253ea66fe8dfb25193d867b0944f1f453e9e0068fa700a23ea4af38f289f534f947d08f9b0b32184c28584e50a824eec4998931238a254c2e38531029a58ac3a18f3f1f5206bc9bf4fa7801a18ec09393e51f4237fc70081890426086c0dc847108d23ea49f187430c323e9c3ad883329355b3e00696cb807648e2a60d4c1262246949c656c98d7a506ab57c18b06f25abc0109524ad8b1af4289890cad6b1af42898942a53f10cc41945518aa24a7a25dc55909755ace01f95cd831653922e6d3bb0a8205742e68932a72b06642d085f6a53f02ec9f94e89a5f60a92742c0772d6526fe02096c493331af437648db80820b0c94f430d80ee3aaa09ec98f133226fa006c00d11b63a146f88eed1d5e04f474c91c3061a24d209ec0370ede0e84028813c9d0b236c0bd87b30f6e00342729395006e3a1475f8e6b1d5214245b98ec50e661af47448e8f238600d43298931262e254c156916d0a62020c75d8611099a13443024e89806e0b0c04184cd2556065474454778c2214c2744d21b05b23ad403f818b02f238fc97c8e569d0b00dc3b783a100a23a143a08b7301563a2435e96b51cca04f6161822126ae020c26684cf2556009c09e818b01813a160558e84a72b236c6ec80ab1bc12dce29387b30f6a0c24366872c91b7003423f8b7311b63da489e84ef256a44fc35e95cd21fe470c49693952276145c7529451ad3e422a9cac0371d5a4e5246dcb73001a236ca2895cd28ee00dcb6c569d8a02064498a5477806e014424796770ed61ddc94a96c91d2d04ee01080b102750dde0908376a8a32dcc99b8f5d11b600348e18935135250b4b4e539580a21494ac650938806095246dcb731f263ba401b89dd22e200dc77480512da24ad48c2851325ae01a4b3b945104ee0f24b65828b099a136446d4b73801a51dc5b9909327295ace2cd9520ad635acc298544f8d7a5ad29b1c9351352131a849d093006e1394028848f289e5b3c095811b0246573495a91b526c65b4c97d5363806e014423f93632582023c0a684cd09aa13640ca8083252a0ab4b5892d701fe09dc21b82ab043a5b5485a90b7206241c435e93a380ee4e8ab6ac65323795736b6796d500a200dc095811b060a5732b6cc4cd2daf0b1c04156d5a5821364962544f806e014424785252d9e513cb3b96d38ed61ddc94a96c91cc5513e095852525825184a27803700a2573618095ccada30a5496b56cf806e014403456cd8ca65012ae6d5cd074502f605e8026ad971494a27946126155ad601a865305624c5a849c03700a2579c96b8069052a046c05596cb2616563ca278507099a149c04182ad2d625ad4399914d220a415c84991c3118a502ab5ac4e508fe5ad48e180350ca624c498b89530d7a45b48a656b5a2064414841916d0d7a5ad2b65c48f0ed61ddc94a8e8d2d9319f43298b08ad8f14242859130ad8b0b64b5e56bf8c42450aae6d2972b994e565b9800d2d7e5b148798e8309ca0144af39451207a0534b58907f0b42064487685410c264e52b62ce832d871494b3b56bf801a2dccb5f80ab22963af402895e728a24154a22819122895afe29280ab1d7a59dab5cc8232d715af60c5807ead7318cc4444b7396e65af2089c039022602dc070429185220a141d14b73a8ee1394028800d2d723d9c6ef8f450a124cdc7ab91c31262254c95a8f710e6614c48b681f90c4a07d47b68f730a4a51840498301060a4bec235942516e55ae6028800d0e824cdc0558f43006a194c15893170d7a4acc7a9459d82ea052229ac59d0a695a9e6e792faad1b03d41d1437786ee5492b3fc2212cfd050601380b725f503ee04984d509b2149401382ab011e03ec0a0567f85823932abbc815263151de028848928ee00dc94a89dca8ef5af40e4852100a20034a3b8f57238652fc25b867f2cfd51de00681c901561d047a180350ca60ac498b86bd2b3a3d4aa02c6bd262d4e0629e8492a5c72714a3b84b6a2db142c30d8530a137180c442508980760a44b534e49858255da25dc3792ad90726244920922d905ee29084ba801b00343d8876d0ec60e741d087b50f6e123c02881c91be23bb4757803725ae13bc0348123052a392474c867d0ca61abc18689352682515c76f853d0a02163498a86390c5a05ec3ad81d124cd0c364d4942d256a3bca0e4c7b70f6a014425c84bd1ce602ac75440958a4a0714971400da1120144006803725ae01a413b83c905160a540e48ee90129072600692d721120a5401b8051061a24d44d481c91d5a4a5474b84d5285a4b041848ef08393003496b9089052a0a2c028803700d20f2413b8095acee426ca28400da112) (ReplayFast.packedGroup 6 0x3bc46b68e5c837f0acc09393e500a213c4017807308fe4aac04782e104721af411e807d1142226c4d4890d285a4f842cc81bf1ec2444a11ec7350d7a11fc0a68213042218ec220833911ee268c2dd942d222508e626b84f1005e44648358653047201f444e893109324d0429e917b0c7606249924239829a05540a290a283970a7414581272de503ae09d812727ca07640288139001a13c4017807308fe3b9c7758ee91dda45c48bf8511234e579c91c806f222e41a400a827705160a74157928d27c64aac047918509ae0b8497d80eb2a4615940e5807d1142226c44e88f911be24e42cf8239047a42840b795a6847b25242d08ea50e161c4c19c85f3088256ca11cc8b30a2212ac2588007000a08f411c86550ca212441b580cd021e22e429a8898839705340aa8145214106fe88c96e5210904ee0288139001a13c401786c105665b9c73b8e7b0276439c0df81232072072c03e9343029a055487090790b52508c1ee95c28397439c15984f1114226a48d7942d0c9a42c401d8295254106fe15984f1005e4e348588653285a26944d588dd1262228ca2b807d2bce01bc81c82770196090209dd6e70272014473d8e770a4e04ec18580928277149cb738139001a01443608e7b1cee0acc278802f027601f4af39311012201bc81c829d02aa4c3c83c413badce04e400686c100a2072c871938d2162194c73d8e77056613c401788a11136227446f91a31262126418486cd0a7a46540df819520f2168409d93cb207200e48fd80e504ee4af20e5c5271cf639dc028809100de51840e5930aadcf029400656b98c6615cca9653e1a30250b488a4e8f9d2e3a6498546c18272003405290e48b3f1b042cf890c852715cca914129abae0dcc23481290f960a4a09cd6e7001a13c423f8051256a04e4290817b289212d425b85752d724cb4b659239024e4aac00b93c500de06540dc81af04e25bacb77850b053a4c2c74793e0addf3ae498556eb9d7a4c2ab5cc1392dce00342908051096a15d425b817b0d26029c4fb93c51cd210ecae34139a56a0144b738139097a003489991351d523a9c39986bd2d724cb4b658127209a43f40378653056a0a2c14e89db26b24a340a693dd225d5ae625e80a7217951b63cd867ca29714dc2bb51058e9e1f14b5c51038312176a841c6d105491bc61dd83a28273003427880512dd64f9409396e702721bc4290817b265e12d44fb96cb00de15d40ca81b9035e4c2c74682b527c11bc609c96e72dd6049c9f28051001a13c423f96c72dde4ad4af3923900de005c145829d1d1e452c39e873322aa3b0c762863f251a1bc410983fd04313a3e9f28073055a0ad488291031d1e3a3482186bd251a4aac26c82a9079e0f7484185a102aa51b28a5c12700de0a741459239002a0144af393e509e2123c8a58195037206d40d793e12de7513c985941d0c761d8c3b787b12a03158c2c853e19d7239549448e3ca29713c4017914b238624dc49888a312a601f4298814d27c1452e278802f00e611fc882910320861af48e691010c7654041099083029a3aaca754139add64f94b73914b1d7a3afc0938051001a4ad48a895e7247201bc82a801705160a7494692ab099a135c26c96f3055a01ec09c873722a618fca45c471043104e628584f105520f3c1ee965b2122168405981391192232c49889552b164eec298853d29164512b79d055024e47348a2863b2de3062410956efad965baab76c05127195bae028800d005e5b9cb7492b5014e431c39986bd234e42ac32982b5262d5ba605390c4adcf02a40064d77832a275a006c00d1bce35da9bcc59b26f1568e02095a2a7db4fb406855e98a7a515aaabc37501c535de6bb800d2aae3e4c95a8f691f2a57a479c87350d7a06bc0289239265a5b2c00a8f231eba540432982b126b23e3aaf4c6bd08fe5b2c7ae942d13425b8c9f28f908027004caf456e58d7a5b8e28b8ea4adc306ec7728ee325195b7e028808eadbb5a9ca769386a5374a6c26356cd8e665b32b6dd3bb12e65a9ab23c19513ed17d62b281950be9004e0098015035e05b4b2356a78b3615040ab85c6a57718fc95d56a3a4f653826bbc00d1f1235daad1c2d92b4551b6059946c9f531edc3d986089f1300dcad24de7806e48e26bbc00d1aee12f47c48fa90a16379c6f08ddf1bf63d9a79bc521096e27dc34981b9036a37d698591a500dd379e27284bd0e82379c7d48f372d46148402e84b50aea05ec093932d25564f149c6806f032a06e40d7829d26165a9c6ed8df51ba6194c2cc9378ad47148402e84b50aea05ec27296a2adab250c4d656a388fe049c955835f271a01bc0dc930b1bb638146e9942d0d7a5a8a79bcfa908fe3e2c0288127265a48e435e938d1e4200547ad8653056250b49ac89a11f0a3a947b08f369f535b5402e8521096e50ec09392ab0d2601bc14e8fa89bcf56746f48de72b8b049cae256d5a7ca3e1a7c4ce011bfe3e246fdc12700de27dc9e2829d1bf535de6bb8f6f1bbe378400681272daa3dacb6d87331ee25716ae293e2adb74f947b6812700a213947d38951125e470cb6d56d5801a13946bb8f6f27ca3db428592b51ee21af409380512daa5b6e9c68f56adab3dbc23f91c3125a3a9479996d3835e5742b68c57325315b3e29084b6a93b1f2c1d1549b87ca0fc410d4fa78a1652727b0c1af2a01)) (q (ReplayFast.packedGroup 6 0xaec14d82ff24ba41ac35e93170e5e570a17cc653284e2ecc29a81c305360d7c02882ff26664c4c278802f08fe3a5c74c9047239a056c889807d113a24c424a853d00de01ac095811b002a0be47338507099a135c4e6817d02920fccb304bb38ca613c4989933306be070c29a925d0536014417f847f1d2e3a6482391cd02b6444c0378bb30256046c0be82f91cce141c4e64535814e070e1af91a906be4ccc989802f0a6a0aec0e1829b05fe439c8ca90e905ea5b9a29ac2bb05360d7c02882ff26664c4c278802f216a125c29a893112a60bd404996e7069e141c292872f21f214c285ac29b06be0bfc999931309e200bc23f86531cc642dc73286bd0e66509c81891cd216601bc670812b0eb2399c85c90b5102e12c4673907102fa58c2a13d25d06bf5c0c04c970306be0a3499984f1005e4cbcb3f864d284d5c160ad807cae070d7c1669333262613c40179331265e193424b8935135227d4b81809d21ce465487457039fb23a3c7f051e182ea4782b80c45b26355bf63da87b10d6d5bbe2379104a69b11bc9a65427814e125c7db893702b6509a1afc29b05764ccc017835f2dde026405396f30ca6407435e9195262e5c0480f435f85360aec99993130da600bcb7996fd21ce0d7c35e9195262e43a4b80c72f2dff11bc1aa56fd805e02747e896cd1fc15bae1b08365049d27d623789f4a6675bac02882ad26264ccc17a84d90a4a023ca2f82a5054e005c1ec81d101ea0a6c03356fb85e6116c1a556f9851a59fab75d6eb2df20a3401d82ad0132029c7148e252ded5be6b75828d00760ab498996f9013a39ec73b96f6adf30a3401d8e111c1e5bde11095e12cb24c6c03556f585fa0e8ab79c75105ee0d3ab75c2b52dd65bbe04c80a71fd55bae15a9313216202747e855db82fa576a378c3610de15b9e3ac96e0adcb1d6448256e188de0d32b54c16f04215a661b1836505555a563ac8354acd705348cf564185ea540aabcc3b72af1574e4b692beab870bd41a755b38c3214c2931c4f12686498c9a0525391fa494a9e5c2bb279526663f48998ab3b0bdc15d834ca3670aec8d955598a7a440aa91c933116a034aa75c67d0d69533e35e87310dd5530600e9499802e01a2a11c4cb238a172a9eac0730b424ea49ea540580ae12e29fdc3ef05514f861709536a54f18ec9535371a6e24eea9e5c2f106954d8e326932f84420ae476053258d7a1cc4373530f830608e2979cfc902aa3eda881c63b22054af61b0836308153bee15d87511df548f632993632385466e39e853093331cc44cc51958e6250127b0c2cd2cd53bae3d887b311113b9e0d9816f07ba4b3a412c51f1116221c3e4882527fe12d4ae984b69d4b1af439986ec9d1f1af439986ea9adb1ccc29849bba932085247cc8f90f361ae2482c7c50d7123e635c86b70c8e19f2456c21d05551f2e15c834c8e3b1f1435b47178cc21dea389c55724791c2e3f492f28d830de4b4c45ef88be179e41388888a6b1ccca024139844204e2258c1552dc653aa1afd0e50387194c8584139a5f603ea094c6172c8103ae02894c0815f063caac400d801a04e4075913d1d5a3abc05781c306be0ab415a90ff0442148402e96cf0d2612d42ba812886bf070c057805d027203ac1af932d209d0d7e0e180af0a4204e4075800d09e200bc039847f096201f49a1835e896326ec89d959d227e145c89e86bd00ba5b3c33f88a1113626cca0d96e3121a44e484585970c7606bc0b891d7028e0b8438e85e70bde0a7c61641c3815e04e4075913d001a070c15a90ff007612c20e1c13901d602bc0e1904f007212c675689dc838704e407590bf015e017489e800d09e200bc0ad807d113622748d18931038643fc3299457268214f489c943b2276502c845959d227e1af44ed87312d5245020e1c02f09e242fc0ad807d1136468c45089b3137644eca05908b137644ecace913f0a2e1af4290805d096a5b3c349867f1d5e3ab401d8295271a593ca6785810386475c170843d085e1c5c397873111124502057c0eb027212c4006913d015e0ad4b6590fe815f12c409c80eb227a003429a90ff015e16ee92e904e815f194c0ec912d1d5e3ab4278802f00e611fc0449239015e4f940938015115a44ec03789810a220a2c14e93e3251a44fc95586bd09ae16ec03e89db1142226c44e87311352506c2cf89310dde466c24c45bb829a05540a2908a8a6b5b2c258435f82aa44e41af908a896304e4075912d1d5e3ab489e800d217e014425882b521fe00ec11080fb06020c14a12938c896312c40288eaf1d5a13c4017807308fe469c87f865300fa228444d889d135224c4a2b853d2bce413c9a09139256644fc35e96c50dde1bac2cb87e30e5e1cc48a087c50c72222c44085950bae10cc08d84cd284a4c2c4828092896305340ad815102be413c84593fb227112ae31f8886879b1f1431f8888861705c4b4a423d88e205bc10a42398c7615642ed41cb8f960f320dfc1610fd2467a09dc565020903ae09c800d09e2123c028813b27ca049c0758521096a4cbc4fb96cb00de15d40ca81b9035e06fc159959d03963a3c7788e471cba194c35e873502aa276a0dfd17f20d2445c85082af251103ae09d812727ca014409c800d09e201cc24780eb234e579c91c806f002a09dc145829d256a24ac0df81b9036a06bcb7081cb1d1e) (q (ReplayFast.packedGroup 6 0x35bcbba97769ae335d46b797751ae135d64208849107635d2bbcc43b061d5dde42a8dc4aeeb216c42297749ae3210441c8d70aeeb21446e1577388765072b8bc02f2e2e01f2b4bc2b5056643ea9efd5ab1eca0ac47ac51ef89da5a5a2cec5b30b3908e68f7818327be0fec11c577181665082bb7c64d0dfd5db602b84b70d3e01aaa8cc19501665462b3dc0512cf505061108140aaf703b4488957aaed7214490c427f86da524413f4371875603241b8413d8f5a191409e57698af612d2bb3cb770b0e3602bb1c09308760242b60c7d307a5473601d8253077a0a4498d80bc987b360461e85ed1b1514e629196c081fb14e407e80c09c5f1ddc7664e0d85724dba6ffce0d1bfe0274bb191cd1c5d5d8e6ff80a905ea375c75e56cf80ba5b3a9efc183023e4f7a6ffce0d1bae37fa8e6d71b2a9d387601c91cc9c1b1ddc70e80a31c1a56dc75e4e1d9c1a5d8c70e8e2f0cf60032bb2c03f02fe5d7a8edc4fd23b55d8eb9697631c5e028c04e8ebd26a637fabb1d71b2ec547361b08367023a4732bb1d72d1c1a553a70eced11c3a3a840548e0d1bc53876a8482f51bc6027470e5761a6261ddabafc36106ce46fabaec039237d3a0e2d7836306ce3a0a965c52325955d6e4a897598a7a24bca70575586ca0d840228254ad7b0614ac955d586ca0d9c24495d4a8970d941b0866d289553de09392cca8e70bd40064e8b855a372a741c1b3029539f636496989ce30d8c1b381af02de050a736c04904ad398e1b28363279d38de41a88809c1f019403180269baf0b246e5c36506c653da3bbcdcb0eee02ac0548dd69b971ddc1888dcb0156028c7368e0f1c1a0032719c6fb0cf9387e1618e129c330b1c8e84e13872a0e4c1b2836305460aa4366830e9c1b1b247064dcb8eee02ac6e54e0d86ca0d8c16582a89b975d543bb80510146383a3bbce191c261ddc04e80a11bae372c9a98e6c9b97384c3bb80a11c3202746eb95091d0613a47068e7128e6398c01b850f00ea592425e8933238a541416996bd1cfa01fc71b85411d1605346e584c90b95384e17a8e189b9711fca8281791cfa4dc472747779c321ddc3ba876b06ca1de41b18e0f014e372ca84803728e638347178e131c3e4d4c70e84bd1c660ab4babd5bf010538ce1b28dd526e638cabaac48700864a52ba9c4bd27c15d3617082a2a8e70b3c9b74e698c9a2412706c0371cd10e5e1c9839706c60d9c0a194731c193a2e1b183610fc61fa4745846f08195c6e1b28363057e53da9b7c28d2e3539a61b2836709124dba70cce691c32029cba68dde812b16bc04a572d80a25cb2ba8d27913115d3e3c5962eae9b0144b968ea12792003270cce19014239a2ba5c4f509e2457a770c6691dc1167605c83e10b391f1e44588870f8e209c1d15749a2fa185c8c1574782ba3de2a01c2bb28055ca62779728a70319349c055498cd255220e1c4bd03855d0e02282cd051e0de4ba1574589ae177aba1c0e7004239328c5d18b1c995d0601f96bcae2713c4b8953a98b424ea472d573f8c9a5b92942c55525cd1256a9184948adb1364316856d25095c5eb8b889cae7b1d5cb9e49f5859a27d21aec7c50eb20d7275bc639100a13fc75b948d0df90d76237835ca92f139ca4b573d900a1bfab8cc19928161684b8c53f3802a4fcab9dc0b90b3926662798998ae731fa499257378576517ab9ad3a9270d5cce1db827aa80716a40be9402ae6319344ed570580565c1291cc03d24715cbe1ee8e52a94f1494a53572d890e00f494a572ba3be00e403480d725cd394e15f8e52ae5313dc2748f76ae4f06549444117807a045ab92d42500e15c8e19f806eae43233c4c1571f807a5c76a128068ad9b2a1c1198a94ace30b54b3856bd85a65af2a30c52528c1375601a96cc9ba737546e983a2ae3700ecb755719918e25ec2fb5717926212627adcf5d097a3d6ab8ac6210c263d3ab89c4e509da3e3ab88c50d0a163e8ab54c1af2d515c3e40b87370c325c3631d8db2ae17180c44453f9831e4fe2b81c2d52e055c2631c8805110d5c1e32690b4ae071d5cb7f55d98ffe576217ac2f52e0553ae3d887b50ec61db4a75570380a246dc04984d92cc137263108dc8adeb188c8bb566facde056c0a8902aadcf057c832566fa0ee055481b566185760a922a9c55301760382b18c181102208e2ae1c05723f556eea398148ab6b100c072559186820a9a1a8c47906a10c2e0d883db061502be2ac80aeaaff4eec49991c5116a150497c80b32d4e0654ada80ccaa0f1b2485a534d900e4d3274fc09d013240e2168c2d11d3d4f869f0875505aa0a6cb7e834f06aa46dc037842f0d920bc4a12836305514fd627f93f49d3f1d54147866d2cde3a7aa13c09d2a0d4f869f093130386509ca83c09921c9509e04e93e0a8070f74add53e18386406c0e19313014e3f7a9d8c19527c138860cc8fc89c3f387c710877aa6670b54abf531789be177a8e6c16b01bd46a60cb9590a32b0bccb0750f9a91e16c492650b988c20d5285bc7f70ef542d640884ff0e09411e3aa86c91ddd3a663aa93b097671b2407183ef055200845d94e678a3616840d095069767005c07046f390221bca4e6c03900d6500c0374535813a3f82283c29b26710d7e14d95b085ff10dc0ea42f985f65bd20e1c35f235214d40e1835f266613c401782f9092e24dc451807d02b6) (ReplayFast.packedGroup 6 0x2f9229dc70328c614ea928c4312b75158624e8561099a134492856f18f6610cc378521f876e09e490f87baada310bc3da82710de156ee5fd81cca4ab026492a4c0181423c1a5fdd5bb028503ee13680fa9727137401282aa9713170c2e08b1c81f709cc133405b844a016c07d4b879cfe026471545ed9d0237f404c8e2c8bd72e1c2f58bfb0be2301a2f5c5ed0bd630025c3cb89170e17a45c956bbaa823c72b58cf6b01463c32b21d77d1f71552eb219535aa9602a4a9a56439eca448404e8ff0aa1713cc27b8f78a9db03c41db9234976f2edc5e085bd1769539625b857684cf0364b21426384ce098aa68c91523ed51f648996c0912713a4b584891912622429e3c5990c264f1aa0fc4e70b362704309941e8dab3a144d08e8e8b8b166430984ed0a824eec4968933126258f48e289530b8a1b547d3544389e6510aa2cd30b2f4d4f763f492bea78f0584275802b097a1504a7453c589e2125a9bac74f0f8a44149a896bb2da1243e487947d121a26a449686e70b7a124a99fc2f72c7d098e1318026a6230b0c97684d301051f6e3ed882ca5730a54ad851d982e247063a98904a2ab194cbd7423b8ea608ea841c265061d199e11082c32326420c33350b78a4e4702239c15726e911860939361052e0a1c23081bd036e50749bf828888c34d840938fa9043211cc230806905260a22120c6c9054d08ee11d93d9100219a437f423b8e021c0c334865d216d000e12080030475454e3b287710cf9453e62d8c390e22317a8a4c0f50bfe07428a0c7d3103527be4f790598e12463a7ffc3b30f0a5d427b9c71113df206c3a389b913dd3b1e0c591d882e345040b890590aa65e847638ffe8aa7154c7b9512b89f658da84ad26729a20144a854ec7831605c482c91d9001a477c8954553a2823b1cbd141838ab2060c31d81130aa615dc2c74ec7a12a5e740b8d1491ee605c48958ec724725ec28a4cec702e244ac864c18523bd425605390c89d8f3b1cbd64ec9a4ce5344028931108765c7a763d14121923b1c764909501423ffc89bc5272ced441e021978f09fa148ca2c5095a28245540b8912b23be05348e882ad09fa010c86480a11ffe19ac957933500a24b5c9739153220e193403482770a7a00c4747810711bb269445988dd267e03320b8d2b9229205c4bd68501006e42547ff93c7001942560b890c9014245020b8d2b9229244dc84a8171229e3ffc0d79261824e4f728a7d2b922924bfc9308f72a26f4ae48a492ff1ee64504bd1812722823b1c8a784bd00de44dcab989f7278a0a743fa514fa7ca453c2d091410a164ae48a4800d01664bfc7b9815500e61394019847f29ca0654a0492891192232c15689310996125c35d9706a9cb18ec09396f0a573450495c914f29da3dcca7290c923de25b48d1940b2d3e4252a72d2b9229e184ca768f7329ca12f4a8a9136a9cb4ae48a794ed1ee616642a084ed00665394a7452b9a5724324bd493bb126647148a080a10c423ffcb53943521294ae68a097a52f6600dc31a812725d65ed484a81b325715ece7b997b32f59539601b814d29c95ed697c8195030a084aa76c0792f5a53b4bd9d3e52f6349847ff57a5897a5e92bd7c2b52e2d53b68a797ad29da5e4c88354ed8b323dcc0b0854109e200cca7694e90c264502a76c5991ee605842a097ad09e2049ca6094ed2686227c8e285c70a564502a76c5991ee6058415682b522a61b2415483cf07ba450484a861325ab4b54a7696a6af5b450486480a71ee55eae2ab942aaf53512489b84bd22815e9e037806b00aa5092a2cc48728b2503abc7c4d32f1d5e96a249136af4702747ff57a1813a02847b98f8921915e7e0ca9386af3b5a2482c49b7933626dabcdc7d10fda54bc93a577384ba0c7414047f584ca5dca3f8c7f10eba1fd2bccc361077a0e8abcbc431040e07529dac43d2769116621191f688ab11641bf8454a493135c26c87e099fb30cc68b85f119f133de3c292492a6130b69128450985730ac67b8c2d0be23412615ccfd185617a461b4cfd8bd617b467e540580ae00f49c5806b0afa1a7ca0256dd89da5b72945c63f25155c5e2789716ae7313ccb9c56fb85765beab53c4ed2d4d3a3e2748e8e9d4b13a475256db89da5b6a7d3c4e71f4d4cae164932aa1ef188487b4edb89ea3b6a4eed5d513b94de62769378a2eb146c8ba5437817250da1b8c79106e15b0621296c0a89700eca2554f9ae5a53e2ba5c4eb2e954cce3ab9332822b014c08a5615876e58529a0c4ed268139de3bb8e769dd337fc774536980ee4da2925c03124951f5e26f87d6ac8b1f6c27054e18b02183a9a7c051035e59149a753998aca14f4a7f939929c14a2e23b928aa5c7015c97156c59292572a9f1c4812d8912ae23c84aaa527014494993e2a6db4cd494184cd26d95e5602b91a6af27049ca6c535582fe4d52bc8c8c7270d3b8632e8ee0af1f1b2ca07545d8d7a51748d7551d8d7a547217fc2ff23c95e3601e8068a6eb00ccabf52eb802a4dd26b8c2c125d535be6b88d6f1ac55e2e3f49580af1304740c08210a39305848e49342af0f026c7d9551b89a21334a9b951b29fd5e161fe83e70551424e8498252af071c8c21e882eaf03105414f840eaeff005400d806aaefb026c828577ba00a026c7bc511d855e0acc88e5777855e5dd632992629aeb5a5cad54d6faeea))))) (q (q (q (ReplayFast.packedGroup 6 0x336c04d8e152066431466490ba99b73f447e98fad1faa5ddc7ef4ccf813202947f88fe51ff63ec4664c2b52ee92fbe1fb836108b65f641be876305125e9a4f1c45f10fe39ba4c3cfd11faa3f7c7f18fbf09430ad4bc5405b8c56018c379836100b60364250820f130e340c00689e2970f5efc73749e393c65f5486049e3813202947fb498788b60bd45c389cc80b718ac107805b2fa2018c1fb83f907c60efc1b0898706fa1d8c3be89e30622116c14482f50de25dfc5fd825b11822efc9108b9493c7083cbe590c1015243824c3c20f2fb23984be58e7f21820a4404d8431085e5b7c7ed462b87f20fdc1fd8bef176e5f441f18cc919be34246768ccf1a0e33fc5dc884f0f1207bc295962f0c56261c4f14cc987f20fdc1fd8bef176e5f441f18ceb19ba332466d8ce519c61f443c6884f0fde4a864ef89cb0f7133ae1fc83f707f62fbc5db97d100c60f8c6758491254211b494190cf014e457a950c0632506340a675cbb719d633cc6658cf1109e1e1c3838ef99396277cb174d03a24602a48af4befafa21bcc1fb83f907c60fec1df836100b6312c03d8be31a061284b11849117de0c4403d8c4b1df21b9436f8be5182d2fbe03d9623092212849508bee97cb53b41a4834117ca16f277cd5ab1da63be422d977cac472fdc5ea8bf52f6a588cafc8706a5433be41598ea31ae25614bef92a09df3449c698c0a922c52fbe698807b17de1244b4b910e97df2fbc5fb852b0dca445a698c07b055e0ad4893849117de14ac89e4d0381b25f441fb83e3077e005c01d837d05461d8c21796d10de2099435a405b80f2018c379805b002e340c698803b220134c623682f500765f6a681c3f707c60abc15a8ef9228a0a8c22d82f10de1016e03186f31a060abc15a8ef9228a11b422d90ed0de20264178805b2041340e03c80630de60fdc1f183bf06c25f748808d03014a34c415990ed1cc211741484d039d6a340c6b895852fbf1b34217826525f60c3a880d11d22015f7603183f708da0bd4bec97dba16602647f657d9851a3982b15c7d107aa54bcb1750a9a0de58ac85457d785223982be8c79907ee5f0e1df81231d020df2bdec4250e1a54e2698cef9056637e2693cd271a6216fc6964d278b86170469357a9801a54fa685ccc12da2342abcbd7c32181399600691269c2b3d5c7f280992155340e8a282b525424402652ce651bba026470a4c4b98965ef2137d7a9044a09bc1514bb7976e3294bcb8d02994b170c2e08cea8b7b5f4465285c10b7a2e7abe8ccad196616fc5d5511da23a5f42beac09b1fb55f467cd82b11ebd4c1eb9d859d260d5ea611295bd055132966528ba0af2f16fc6795591814a029c75751cd86f6035406c83e307f60d843da86f104da3b04ade87e1259203ea760c4db004d39be35c91970d5d38b60538fd4848710c412181cc98570284781406387f6018c2c383f907ee4c5c1f1858b18560a6cac886b89857018c10783f707f60fe42c3931707c60efc31c847b085e0a9a2edc4312f2e090e17a847a843f00dcab2406387f20fec2ed86e907ee00ec0318285043d018e09383f907f6176c37480db07ee153412184db0b5203040318e6084870fe41fd85db01b615342aa857d2de21ba437983f707c60d842ee84cd099e18141218149028e008421881d51d8247340068ea31d9e02ac737424387ee030473084cf00c700ec03182428de70d841df83fb07f20fdcbd496f11c5a5a0cb3c86ff185621fc2c386f32fa210c4a1281232f7e1d8c1a48e6106f94f560d096dca5cb14649ea4c2b87f60fdc1df836107f25ea4b788e2d2fa630aa740c2951cc34b948d34c2b87f2564cb7883fb07ee5a0cb3c86ff07c61bc43b192a918560744b9d8e3106f930ae3db81470eaa5a0461585eb1d763a040558ee498571edc03d8c2b1cc2054474056819bb237840558df09c5b59e4107846d040611748d296bd25565a04bea8dfd1d76026c71657d58f6e17ac615807b2abe3782be9c42f2c1d5f46a708640af530fec1fb97a90dfe0f8c1a08240af9f3d347c780a11e195b9eb739038af9b3c9483280a920a1429e8758f9902a2429abe5c0a52f815f267a3815d1e3d5f1e26784dd0e095f1605380a9013a3f4abe1cf6b2f83029c89c57a9877e0fec1fb86ff07321d4cbe05681acf25ea4b40860aaf83049c23d57bf841e21fc23d57bd981a2fc42de8c0287ab108c1ea57bbac3a277a516ca2d004d5ee65128026af6f1c44a6157b597de213c5fa54ed8f021e345fa4c0f8f061e2460d4bff876e55aa5c8cc1b17222eac5ff94ed17ed2fe65fc8bed0922303abd9c64d11b52e3e5c7808b17995d1630b8613217d36ae87190c301463f724f3c9e72bbd3656020807e9b231334ba24c4b989616fc2e08d94989736442e18daa987f07740f78c3f0b86312abd8d0c121c2028c7ed57afad623e3abd6c0210555329665285c319655ea626684d10c155e96101843103a15e8e217826f0de14946101925097cb306c5e08bcf046255e24cdcbe5109a20e460c468393361a0abd0c501239d5e7678980a11ea5087e10f8252aaf30974abc578f976a48b65df878324594c5e2699316a45b2efc5d7922d172904462f88110aefb0a2435c575189a60a9a4e6c28913995c1e5c5808b179156ee15c958497d71ec43d9888097cb305c60d8841183d2f8e5f18beb0b7a) (ReplayFast.packedGroup 6 0x8a490380d901aa18e475a8b8698470fec21287d307aa52e4aef881b025a178cbd2914f18b65b443868c56981b30245e3831f10fe117c237883703d2016c1fd83bf11c6271c5ff8dbf0652303490382290c723ad4378825b04f930361fb845f08de0f8c605c0d901aa18e475a826f0de130265e38871106e161c0f483e307f630246a58da51b422f8c4e3962097c71f4c489927107aa52e4aef8be3188930265e3887110fe20dc2c381e907c630246a48d471a9a1dfcb0a87cf2bf530265e3831f10e221fc41b858703d21f446018d9b1b461b843f889d9122649c41ea94b92bbe2f8c6214c03906e2fe61db877f2f7658ba5e3cbf110e221fc41b858703d20f8c1fd8bc7195632bc6548c89195a10943bf95390e1a1c4465396d118ed2fc618f845f08de016c1fb83f907c6092caf980d901aa18e45f84bc7863e07a41f183fb178d2fc666f826f0de23a6c75a82af1bf12fbea5c95df17c704b42f197a4978f21c443f88370c662fbc5e3812d025e5e946118c250f062f8a5f7cc91191e323437087890f722f96afc87f0978f2f1c65d8cbd0f061f4495094b6978f52e43e98917123a272c4f294b719721e0c3dc431f90e221fc2378837041e161c0f4805b07ee0fe41f183fb024657cc31c853b2f2e2f1c0fd812d063e31a46398c6517ca31d218fc1fb025a0c7c6788cf519965884b2594b8863f07ec096831f19a234446898be58c5654bca5c431f83f604b418f8bef0c56277c5f289cb2c42334a5f7ccc32da21ada315c7890c552f964ef89d91396244cb1094b91a2d2f1e5df8bb517822ec45ca8bb98f063be4b124b8baf82430229dc3bf02460fdc02d9207049a0fe403f41e987ee016c0f480d906f2036c2c183e301aa2e2cba883fb0f461a9c3d883f707c60d8429d849d176f1b3c33e4ba3886620c25c5c36107f60fdc02d87a30f621a9c0f480db01aa0de42c186f301b20efc5c3c42f2f46531a379c487091a133c29d867c83d3016c1df81e9240d154e219886b08f5128601993410a82548a143c4a11e8e5d1c78f41fb918216f479d8f25029e3d320f4c24d2be61ec41fb83e300d65e8cac241479e6a3de40ab8f1e80b70fdc02d87a52f850196ac88e6b015239ea031c42f2b09016e091805b00c60fdc1fc81fb2506337c0328f790aa61bcc5c383f907ee0efc0938cdf00c6016c0328f2525063de47a697d103f60f8c1fd81e9176e051c0ee8c0b181a1b84604887f1f3e20e45fc96f124ee0a1c1a08ba2828f31445c58c53029e1b8479d8c4f028e4b3c43f85b323ba3e7c41c8c5483d307a40f78b8a976f300c0ee8c468de72e1c1fc83f719be018c02d80651bf21bcc1b0843117ca3dacbeb911c970f049c03183f907ee337c02d80651e9a4a0c0fd8bb717722e1c0f78cfe970f0fe41fb806300b607ec09383bf250601945db8bb919be3d34be8836103ba30bc2188be5170d2ede66f8f790aa7194c7408f5e80cb0efc09397d107f20fdc66f928303f6016c1fd836100ca2edc2a987e9178233946798d0909225f222a9ccdf2506154c2378f551f02336c796455399be2e1c22f8cc90aa63d5404f8f1480cb0efc0fd83f907f601942188be5178e1b943708cdd18952f1e1df812700ca2f9421897d107f20fdc66f928300b60fec1b08bf119c616343db8bc697cb0fe41f183bf17de0bd400a925080cb0efc09397d107f20fdc66f928303f6016c1fd836100ca2f941888c3f19c610bc18b8d33062e34b46918bcf187212440ee8f4699c70c445c34c3f8dca1b843f48c3f19bb5efc6c985c3181130fe217845f19923d5478a8f2d02ba5c1a5f2c3bf00b607ec09392832fa201941fc83f719be2f9437286e10fd230fc22f845b0aa530fe1fc83f7077e337c941805b19ba11bc61f8e0b0de133767b28f1d2f7e15046c94c3f87ee0f8c5f7801705e20a8a5f2c3f907ee337c1fd8bf12fb20df43b1845b17c92fc67b28f451e3a15040ae8bf697cb1bc412d83f907ee337c1f183fb06c25f645f7828906fa00543be81430b7a306c9108baa8b7b16f490b8f188b7b05740a98f1680cb0fe41fb8cdf07c60fec1b0858d18961edc3728bc700ca116cbec8bef051200542de814304621ae47988f4302a62f92032cf651e8a30fc0324bc7864e0c5c2de8bc7085e09943784bc79a4e2f3a46cc1571e6507ee02d80630de60fdc1fc83fb03f6083c94188d9176e57747cd48d988ba11b41fb83f907c60fec46c807f010a005cadf48d99c023e6c7be8f291ede1bc42a08327062e16f41328d27178d07ee02d80630de60fdc1fc83e307f61104083836925065f4466f8f511f363df47948cdd006615040ae8bf101a6588c459861111b225c40fd91ef2d4e06547d092cf1e7d337e01b807e99bb3d447cd8f7d1e52336e2a0815d1769333e2a08bb497c73be43dc4bc9a8fa271a5d1cba3181630345e4877f13c709744c3c313244118aeb1794b70f9e335a250c4a120be056c86744a182be058481a406597c61244b11405b80b618ac10786112fa2018c37983f707f20f8c1df836102464a0c667801500ca00ec4f1831108de116c17a8bfb118212844c3809d0d720d04a1390b1056a5e3a250c6110132029c80f901b20063f242508fea93c7083c4f14ccf877e083c37983f707c60d845f789e393c62e1c664c431085e5b7a4f1c9e308f610bcac28079199e)) (q (ReplayFast.packedGroup 6 0x31a46788ccb2c2a1dfc4268ef886530efc1f183f703d2083c2c381cd063e0b7402d8789065210ccb78858108f6096c188862b0a9621343219615076e273c4e488e712ba260413d962f0452333490380c32ae9190e632962b1841152e19496f104b61e240f4805b07ee0f8c1df8c7119a633e41ad87d10f5e14cc61983d5122e2474472891f128e279432187f30da6152c3f6d207045209f22a5c7a301860de42a5848f0cf918ae10785ff0bb50ca63c481e907ee0f8c1948cd31a2e20ec21295390e221c346854329909a18ac4ef89d91396244c938961518ea31943e78bef07aa308218fc72f0b0e07a41fb83e307f631cc68a8cf319aa0edc3c1831f1a3221045c589c70f750c7e1fd820f0b0e0fdc67981e91a2a1e0c0e68319877e10ccb78847b05db096c188922085bb1cbc10785c318d233c46659615109a1f444e3891324e20f54614843108f62fbc67a85ff24060d3a0e6c20f0b0e07a41fb83e3106e11bc43f8871039a0b7418f82ed0b862f0c3f687b5063231a467a8cf1199633bcb0a84250e1a58244e343198b860fdc1f183fb0dc20c647358ebf06520574a318e572e7638fa3f6cbc3039a0b7417685c3063e21c422f846f106e083c2c381e907ee0f8c378825b178e1b8418c83290fda32246a49615076e48a23f6c7ed0efe368c5d894b91b2e2454b6889eb250234aa3f6c7d10fda5e6c4ef84251396368cb0a8cae8653054c0ac81571e8a4314763903286330ca418c8caf191231dcb6896350e1a329a5e3cc6919ea33c46659615076e1f3c3bf8425138e273c4e4927111ce260440d82810e6a1fb25d8c4250e1a52e49a294b485db0c7c438845f106e161c1f183fb077e0d841768d4b1b4a2ec465691971b321c34b1a4bb187f6161c41b82dd05da0f8c6a588711b4a2f8c4e381e92c423682176c31f10e220dc0f483f707c60fec5d88cd51ab6357c5e182ed19212f0e02d8bb9824657ca5d8c31f10e2117c41b81e907f62ec46e2878317721bc43da8dbd024607a41fd8dc507ee346402d83bf240e57cc1148cbd0652097c90f4bb983d20fec6e283f71a32016c12d8bb92be632f4194922097730fdc1f180d901aa09ba5d8c31f05ba21c443f845f08de20dc5c589c72c6a07a41fd87110e1a2ec45ff8d372da236ea5d8c05b07ee0fe41fd83bf176234d465b95f304ca03643788d0d065e01ec03f8de097630d84b68919718f12e2e489927118450c7e16e81cd10e221fc41b858703d20f8c1fd8b8b063e271c48992711762170c6e18c231aad2ec66cf8d470fa652e4aef83d5025a178cbd28c40971736fc2e18d9a863f161c1fd887f063e20dc3dc431f8f061dfc6ce42dd87f220dc43f83fb07c60fdc0f4858710e20adc16e8c151832305ca3e89c7063d0b761fd83e307f20fdc0f48587106e21fc43882b705ba2efc5e08bc30efe1f442128b8b138e49c440d92810e1a2ebcb688bba97171ee45df42dd85ba0fec1f183f907ee07a42c3883710fe21c415b874518362fdc60f8c0f11de271c3dc48ef8fa61094489927111de206c5e7870d2da2304a3a2c7d10dc21fb4607877f17e90b761fd83e307f20fdc0f48587106e21fc43882b713be27644f089cb122626e416e88ed17161f44b0a88ef179a5b443a24b8b906e161c0f483f907f6306c5ff8bf68e8b0ca4b0a86e118223074386874491db2efcb0a8bc085bb27649388361077e0fec1f183f907ee07a42c3883708be21fc43882b705ba2eac60f9197084a1f4c40d870d18250b764ec891307f60f8c1fc83f703d2161c41b887f10e20adc16e89d924e20d841df83fb07c60fe41fb81e90b0e20dc22f887f10e20adc8cb88ed18223074212870d296923b64ef89cb063f1dfc3dc42b797622f5c5ed8bdd17aa2f6437087cf181e4a843f641cd90fe20dc0f483f907c60fec18f8bf1039a0adc5eb8bdb17b22e6c3708be52c290ade0e68bf110fe20dc2c381e907f20fec15b8c1517e6305c5dc8ba6856f2fc4438845f00b60efc1b082b70f6a1bc413991cd240e0934bd342ddad822eb215bc1cd17e221c441b858703d20fe41fd82b717522e945cf8bad17561e0cbde42b7839a21c441b858703d20fe41fd82b7181e2fd46018bf6856f0adcb1289c7139249c44c0962f1826307c386842522810ade6088c1b2f7a30720e6c31f08be11bc41b83f707c62f1c60481cd0f120b743e8962f13be27644f089cb122649c447683d517160ca43708c0b056d2e2e438887f106e07a45c58c5917de37025c5c8372c4923be21083d2856f0c7c237820f00b60efc90382290c722e2c15b42dd981207343c48bc7063e21c443f845f08de20dc10781e900b60fe41f183bf11de1ed4b6886f104b609cc8e69207045218e4606921f2f2e355416e86e12289303619483131a3923be3c488ef1aba3564b1286e117c923be3c487cf296e277c4f089cb137258946a88d550e1a0ca43708744839b30245e3831f10e221fc41b81e907c60fec0e68d571ab6357c176c329076e2ffc4e389cf11de239c1768d212da2354c5c3c25f05010bb6194871104ba10a417641cd98122f1c18f887110fe117c41b820f03d20fec606891324e223bc6118dc51b862ffc19489cf11ce2e1c69c825d08420bac1e88089025a04bc0e68c5e970f07a41fd88711b8a21fc6e1831f06522da4237805b077e5b446de825f2e66) (q (ReplayFast.packedGroup 6 0x1dcc2bb40fb884e03b448340d589a61b44a074065ac961ef202dc12700b5018e032968080b7016c07d8063049a092c03540c1a1865d148604063877e03ec1bc805b049a092c29d806308be11bc06083f707f20f8c1fd836100360154028931b2de249445fd87b71f5203542f58ebb25b20c3c13341a781423c12031c0fb07ee0f8c03183bf034e0fe41fb80fb1b2a07341bc805b049a2f0c1f1836101aa5dfc5fd40d580d65e9c02a80d5063d07361df80fb00b609345e180c107ee0fe41f18361039a15f46ca81a700d65dfc92880552de218242f5826b08b617b4bd3426b9b2a11ec21782671eda3fe404c90c284cf099c5ca8317172d099e18e8327175d09162458487099e17742b141e9849a09143d18361281a56f476080d8839b03ec02d824d178603040f48361039a10bc2c687b72f4d073607d83f707c656120d3c2f5199211ea0a1c1431e323a7c7d6414382863bf40508f2282873a7c0538fb681f7016c1df8123240d03663f092c88183016c5dc80c081ab03540a881551c71035671a815b1ca103061df83f907ee083c0e681a701aa337c06080d903f60f8c07d83190bb503ee1fc83e3028503661df81a701aa0fe402d920707f6161c1f193171ae103561bc80d9039a083c2c3805b0f460efcb7e80d508f610c421982670c8e03ec33e85810ac103ee1df81cd041e5bf406a97d308f5035606a836107f60fdc02d87a30b0e0de422d85810de21bcc07d8266834f09ac0d380d907ee03541f1826f08b603641fb83bf041e161c0e6824306f2016c3d183e30de21db415b975109390ade3aa867c84d7083c1df8581034e03642c381cd04860de402d87a307c611ec93b84310ac2583c5db41a7877e083c0e682430182069c2c3805b07ee0fe41f183fb06c2481c176824d19be09ac98b8d910c5a176cbbf806b23ca0154b78872d065201ec15b43298cda1d6a15bc45b056e0c7e6e98dd9029e3742135c1fb04d60c662d7977f02910bb634d805a85d7121c26787030cf90ade22d97a684d7176c0a1d77f0285099e0f486b68183069c0e6820f03d2016c1fc83e307f60efc1b082eb085e090c23d82b7183628cc60a82ed107630743d996f10c56480cbd182f904d64b3c41782670ee6481c060940c85db0fec1fc81e918360efc10781cd0486305437083e317b210bc23d83110b0e1d144f089b90e9214b45f442b783d20fe41df820f039a0bac12181a70b0e0f8c1fd82ed056e2eac5cd8ba7109a4a843a242b787f60fe40f4820f0b0e0bb41df81cd05d6090c0d383e3056e2f6c60b83191336307cb1288ef138d0c66107842f08f6160431592030bc62e4215bc3fb07f207a41078587077e0734217847b04860fdc1f182b705e25bc215bc2ed1336589415b89c913021d1460c842529a10bae1fc82eb172e0fec1fc8bcf07c62f143e881e9179a1dfc10781cd077e152c4e3891306320c4423d841707a50c661fc81e9179a0fec5e7877f039a48841fd83f9179e096c12f96f117962f443da88390de2116c0b842eb834e07a41fc83e307f60c5c18c8c1b17b22ea421091f904ba246447982eb01122e3cbbf92508633069c1fd83f903d2161c18c82ed13c50c6618c83fb07f2069c1f183f700b6073418b8bab17362eb441c963502e21c541a7869b17490c661fd83f903d2161c17681a7077e0f8c0e683172de218ac12d898717562e6c5c0842123f2022c48c88f305d50bb6607877f17ed069e0f483f707f2069c5df8b95076e0fec5e081cd05da2ef442688ed066a05c44e7834f11ce5b445c38bba85db0fe41fb81a7172a083c2c38bb503d207341df8243175e0c7491642dda03e3c540538fe2848710bc1a0847a834f0734107858703d20fdc1fd83bf05ba069c6888c731a2a33cc3c18243086211ec188834124420974661424387f60fdc0f48d150b0e33cc1f18cd506b61e0c3d483b7186a108c2c08cfb0a9603c44e39235120e17c412d96f11a31069e16e81e907ee0c7c1768d0f18e2069c2c08cf8834f07a41fb83bf039a0f8c66987d1034e345c2e1820f00b60c64218847b06220d04660825d0652090ca5c43298f12245c472891f2aea030c3f643198aca345c2128cfd186604bc1ea80f11236235c0ee81a8834f083c2c0862b24ee33e4619834101e204bc21183d5034e3302176c31f0f120b7410783f707c60efc18c8cd118ca0ca466b96f105da49da194c8390f9e0ca218cc31f0f12170c16e81cd07ee0f8c1df87d1063231bc4ae8c751072190ca5b89d9122649c45f7495d841e1604315927718d630841a080f1025e108c1ea8c61034f246c0ee808b11ae069a18cc7d10f120c641ea89171396152e1db87bc86331f443c485c3039a0fdc1df831913be2e2c2a5895c9717083c218847b076e245c48e88e513ca58bc41c8d1306825dcc66249df8a9630da18cc1cd041e0c624aec20f1a2630dc218847b068233142109275048704b4121454b8fa220e4194c329296d0c7e0e6820f0b0e07a41fb83e3077e31a46788ccb076e1f444ae8cf51072152c18f83d5297230a40a9815902ae10c47aa90412e8211ea18fc31f122d25762c383e307ee332c1ad81e919e21ea40e683bf2de21604315825b19d230a421183d501e25a6a2a5c58707c60fdc66581e917f233c2194c9df063f272cb1042dd839a161c0f483f707c60efc18f82dd0652) (ReplayFast.packedGroup 6 0x553c0c3831e8673146c03a8339263e3b3219ccee906ca0d8c277942d28ce26942cb82ab1262134ca2b853d1012501a194c39507260934044830f1de2011c17383290672030c3b5877906c216dc1c2866b28963b342b18e970a8232fc68d86f7046634a21c2d361063d0ce6023824d072a0e4c19c8e47070a3b74a34830f1c4a0f5c766866b2a9e476c18f43d79c8e110cbaa8e9707ae194c73e8ee887af391c1268ef11cfa0f5a221c24d1de20b9c3ba83930c9a1a9c1eb87530dee1bd44178ef51982331441c8cc287af146c03a84ed08fe3ba435e91af134224342cd8e5d1c3a0c7a1c2c18d1bda553c05292e11ced0ce61268dff0da61d6c023833906ae0dfc0548dce86ff1ddc1b1836108e20b1c20543578eee02a40c28dce86731ddc0c0877704d70d841b3975c808f0ca4126872f1d5a37fc369875b106e3b0c7568dff0d7a1ddc0ec84e91b8e0d5c47884711d66011c0a6818502de06046ef8e551c7a166c9a189db0056499444d919f1d0a1e1c3e884850906263c49189c90f8a1154b138af8808f3b0c7568dff0d7a13a43bb850d06c60d84207840b0fc63a944d588a3058e377c039934304d638f4753954f1d5a37fc369800d2baa011c7504329849a1cbc1b18361065220dc19c8ec31d5a1ddc6ff88f108e23acc1bf840f08161f8c4398ea51356228c1638ead0eee377c9a1838502b23954738954e870b0d8c1b08ba917322e6c7ff8b9c86ff37fc35e877703b213a46e38357029a06140b781811bbe395471e859b2686276c01592651136467c74287870fa212142418a67131e248c22a433986520e1419c8dff0da61ddc0c28266867337fc126836506c60ce435d86bd05520b1c0548e04867320dc1b1836108860ce46438c7b173621bc43d887910fe324c6478c9119161f3c3c295310b8257ea19cc4431bfe13a441b872f0ac216342ed87c50b720dfc2108423084a0ce447b89a3118e1bb41eb8c9b10de32ea1ebc7d12a6233dc4e4898107ae4e1cba745db89d220dc39787e310f2219c43986ed14ce299464f8c9b134252e4a988eab13cd16e622185610b1a16e48fb8c9c8b7321bcb6091f71979163641b8917123a272c4f295310f8a326c43c883719362ea465c887f2e9e17046584561906e0d8463e8b9910de21ec43c887f190a32046418c7f0fa610943bf85c107a654bc3f744438eee076441b836306c211042218c7b0832158464187d107a62454491845323c61f146404561883220dc4398c810a770ecc2298447924a272c3df444388821ddc0ec8dff09d220dc39783a70886106422989251242272c48992712a62111c3f1886710e61bb453d8a7d19762684a5c8eab2bbd111e1b18361081d110e220877703b20d8c1b0840f074e20dc43388730b710e161948837049a1cbc1b183611de2375c77486bd0a7611041c2844303b2111c478840f1dba219c43984f30dda26842b083a70b1a16e66498c8f244a52aa2c6c3a70832114c4928921139649c4a988a7b14fa32eca0d95de8ac30d8c1b08a5914b631ec6408c8528360ecca5592732bbd111e774814d030a06042c64443870a14ec1268dd71de23ba435e83290e5e39dc22387c5088605342b08edd0322063c2c6cded1c8e00ac8cf4561829a3ba435e84f30dda269c8e281291dc618cc0fc8cb3081231b2221c441106e0d8c1b0840f101221dc4338edd088607c430b8ba917322e6c5d689e72a61110e63f8cb11742057467b43858a7609346eb8ee906520e141b187c5088639dc31f8c8b08321582221c44106c60d843f1840f029a3bc435e88370886111c2b086390c663b7477184f30fce1fac28b858d122e0f4c63d8a6114be323c9d4941b243233dc72e889b006205e403e8dec8b1b145c1b088ff13961efc53d8a7d1902506cb08836d11365a94018807d1cba5a7c6f6456186c60d846458c7f19621f44aa894ba870b14ec220836306c21f8c207824d1bae0ca43ba83930c2216344428835070a062c0c08ded014a39da1c2c5e308820d8c1b087e3081e3ba441b8e470ac20764478818502de18a476e8ded1cba26144c584f30b72026c46a892924ca275c1c28419035516363e283288ac307e473b453b86521f1429d88370ed61de41b183610ac231f46438c9b0fa20eb4a988cf7138e273c4e480c3127e2604ba785b728fa327c4368c99233a325c2b1848f098a32522b0c83706c211c4437887f1cee15846318c7f07fa07bc5cc456186c615846388cb107fa07bc5d445618f160eb4a988cf7138e272493889810ac231946498c8b07fa1f3c5cd85c10fdd1586ba7815d0b1a0ff463a856118d916365d08bad0ac3185c21294408a7720dc1b183610a761584238886f10f239dc65e8c91190631cc65c87d3084a0ff41d69531175633dc4e3814f2c19158629d883706c60d846338c7d190e327464d88090812219c1d695311dba2e7464f8cf7138e055c3e984252c1914ee43d887319390ca61268dd70eb50c9e7318e1284cf553413380a906310c7e3bb8e77013e389418cd4732e5a3b32137d4732e5a3a82126c74b0ea2093401b826f28e60144933972d1c5e4a5c03481fd262909be1768037063209bc7124319806e027cad28e7685db00dc756826fab4a1dda135c4810dda2684b1e890d1d72166c7418e5484cf51ccb968de2849b1d44731954e839b180c21f81011062)))) (q (q (ReplayFast.packedGroup 6 0x29f45338155013a02a47e19473263e421a53eca6702b605542f2814d0da637fc04e80a91f86395c930936114f706d4b264a6782c2055484e80a9211a0bd404e8fca94cb1b2416495ec89671edc3da84b294c30b24364928f13be42d252fc471100e4ee224dd3230935296e3a694a294b3201c3a986fe93e30e3c1c581d493cf032c1b743c987920f2c2c949e3ab6a03824efc5a509ae3b824ecc18b2b9d26e616395649357187cb6d499b885a10bc956498b885e0aaa4c3c2cb123d246648c8fd8930b20343814919930a3f4c2678019123250c4780498581523c0426780192dad257600c801f00d5247e2678019010524662438fd512324f8248ec3ad19ed24662438fd509123f5c25e8fd8901b1ff440692c8921f16643f493ee91ef0894180963891e7187473348f184c21c544d848ef81f253920d4c42324ea06a446bc8d7123523b60b7932a91cb150423f85c712da25c448689310d764e9c9a048c588fe139c48748c18676024a43dc4f30fd24a6c9ee44618c6a118243cc2bd2de521ce3a8829b263a1632435c29b06a9219e435882e90cb1f441ea47efa4de3f4a2adc2a5054e089c1ef855a8ef3028c7ef4745a5ee23149a040498566012405490e48cf359fc05b82908cef1b441ef8d7080930abc15680490cf2372c3648079062247ac1108e310cee018c054809b1fb200ecaf083df00a24bec33292c90e891d7e708817b1ce51d1605f80268093012415786788d2f0f741548227260d19e605490b080930ab411080490076095a024c2ad2a0e3924acc80490bca38c436491eb086a23046e5836906e60fbcbe38e31079e088401d80a921c240e48668679005602cc2a093ec8cf34bdc9cf8e39016255822f2d0790bca0ab43a290730152028c7978fbf23a24f24a39907480931b2427d8e31044219e40249684896f5d8c0e8406180c21a5c25b472d8ea64f4a2f2c5e520fe41e43a2907327921cb23a4c59909e64dec3f48615290a269a2f2c5e50e923cbc83c80370da61d148398e511c9e13a43a080a30a563efc00692d700a2277484a907500d241dc84092e7232659dc24086bd0c9a1aa429286eb20fa4c7c2c389a120f62cf4a0d45e58da6179483a874520e641e4006875e8bcb41e42f290810e923cbc3a290730086394472790950ebd17963a48f2f09fa4cd432692e70ef241dc24080430e8a41cc7288e4f0e6a144c3f78fbf25ae014483c86a900d259dc2748e8f161a15f429289a1135254846bd907d12ae179429847ef8e8a41cc05190788ef31d1483994f920f21d7e0518fbe8e931d1483980a920f11d1683c82f51f7e1d1483c877920ea139423f829b0ebe41c417a8fbf00ea542401b907f2672194c83b84bd2c9224d449689311352254c3f782ad0106337c280814d06be5bcc83d902721021b643a447efa0f21d7c838950920fe1de483a829b006e4ce483b84bd1baa42048db93728ef34d4c3bc47ed80ae579a3bccf2f05ea3efc04e90788ebf0bd47df90790e8a473c280907b285e41d49c7814d059e0a3401d95b12fb246c403790270c9a093c083836909411d262868733292a54823a2c09d1e5d1cb60548f2e8def0034be246f387c60d2a0a0c045028117ae06585ea8ddb2194a5046b7a426496a323c43b2709190e21d968c8c571e2c1b645498a6603242a4442b81de043a088c5f108560444a20896b13e118a63cc83c106f9040e0819546821b03bc08645ed81de14cc0648569242a04322f5c78906de240c44b896113ca151c3af87ee8bb71f6c91887028b73468c4e045978322564a2c6c58d00aa014c6fa458d80d201ac14591a48817143c2868f1286cb1af428d894c84a30a3c128435784de0d941b1840b057a0d5a205c26f05ea102c6f6976104dd158625e85c4888709bc1ebc2f507ae102e98987771cee026471243d7aec24d4c6f642ed902e5c62137c2ed1d5a37fc369826f2a9d0dfe3f481708673081c048404786720f5c1bf8047055a110c746856108163a822b0c047055a0d941b086731cd9110e1eb83391d5a1ddc1bf8ebd008e0ab415a8ddf030a0c9c95e84710eb50f5e02382ad1b96110c1eb8339008e0ab477482b11bb6384c0068e971d221ddc0c2928688870f5c02382b3055e3a2c74e440b801a384a1ebc047055a00ec14a96ea870b0104988437f9d16011a19cd71b1dd20ce402382ad06ca0d8cbb08e97056a37b41abd5bf28790ce602382ad26dd09363ba876b06c60d84206840b0312204a023c339008e09346f682bd067209346f6803706ca0d8cbab424d8672011c1268e0d1d2d093612680472e363ba435e872f06ca0d8c1b0802d05760a8c1a0840d08161f8cb35424d849a3bc419cd761008d0c7e2be849c830f097c13f4047849a1dac1ca83930ef2011c18f8ef11d5a061c1878e252a9e0b9c04f8e77006e4bfc76e86a9052a464c74b8ecd2eca391c2b185411a52194ca358ee8830f0c7c0c343298df220e457e431f849a011c6ff86d30eb61aa4194831f1bfe0ce4aa786d304ce09ba19cc7771bce0e541c9830f0ed6030c3bc877725fe158c1b2836306ce0aac26e8e0f25990ca66ff86d30eee0c7c194954f2eca38f41ab837e86530034b448e40863f5cb48c9954e808f011c9b08776808f011c71281879bae0c62023c24d008e3bc41ca839301120c3c1948edd1cfa1d6c19c8e970076) (q (ReplayFast.packedGroup 6 0x1ab435586fc98eb2a9419b8ab493c327841f48c678592319626e84cf0e061aa4be343e989ba00941f483ff055130d626e84cf0d5a1aac38049e1890e009400c89e1186a011c37c86f514ae29d412983fb14ba08d4749880c986b30d454189e1130e29e44208a7f0f621b4c2438c64986b27843d9880d07fe372a4f0cc35130e2a04633874b13c229fc41c884f150629cc219882f1066559c3e687df0bc617ec51c8a6314de03c463a83bb14ba554ca5d4c75a4ee076410681a9143127864c38c3518ce2a0436984dd099e1a843538a770e0a29d432287870cae26444f083fd07ca286453187d10fe617042e18a730b0a29b2633ca810032007c53c884d1076214c53f8a8314e60f1c633855298e729e41e18af698e3214442b8b4098df283c4288a0298db137401282c9054931ae048954a98d32a0441f8a8298cf083c0334c65901a318e6ff8ecc98c31ecc3ea92c88c570e9c3154c5f89ba133c40682c90e09316e064904498b32c4c58a88391631315e5e88aa498ab313c5404c538d56093a628cab5156e213455c4c4b98962d62627ca6910a229fa625cb5710a22bd2623caeb1626214458a4c358622261c3aa8c3506ae261261ac4dd099e0b5438187b10f6630d46178b6316ba211457b4c3587d230d2622c4db099e16242c585d6988730945af8b5d10a22bda61fcc3f16822d0c4268b3e988328d4518884d146530fe61f8b5f10b22d9261fc853109e2d7261ccb07162a214c5874c37985e2d8c4228b5c986b137401282bf055130be617884910b62d9a619cc33109221545b44c3396c620fc5af4c2f95fe210457d4c25984a2bf44268afa984b216c42a8b649843216c5a04c1d8032007c0344c0989b63022305c4db09aa5384305426984d21a624c3c987183a0b7461048c1803e135446042dd984a0b7417a8171015602a47aa4c25813a02847aa4c21930e30747cb90e9014a02640b882f505b9261e267801901060af46108987183a43a46128171001a027c80f4c259842121c8b34c21984a3082614c4cf0032020c1fe8080984b261c1888c1d090e02ac86b800d014624624c2c4dd099e0b544c24c1d983a4c4c0b841cba34a072a610c171099e0064a184c1d803e308460e95131f2d30766108c1d1c12382c00c801f09aa028c78a8c23aec61632610c0a91dea3bdc00c801f09aa026cac6901e983f026c80f4c1d899e53d260dd1c70b9530568fb96171761304e1c792689823015c25a4c0f9f1e3d34be780ab05ea3daa606cf391e46055c7c74c0b9aca0c846974c09804605141f8814a98070f7416494da97ff15342eb4bf98a1656ca533ca672052417a2e6c4ed0b992fde27694f326812fd61a1806e97e35eb40a44bef89e64b9c8c9853d0c9a4a6c2e54bed860e1b341ec82aa97d337746ed8f5b1eb22f9601e97a691b3299c46c8f6a97c710a41918f7297bb03245d84bdb87860d2493b4bd993ce077c9294315862a0e9c14c9211136d2f5e11082c12bc12f5678e815d1ed52f4655c8851156d0dde844802106ed02f602980bc8c1f0f142178643074603e43074bcfa4f211525e6c0ed083a241a5e5c42f067a11ea189c78b045e0db4a488312978b0eac4dec0c50f1626f22f5c963118604221c1c0ef070505a66c685eb1a7a05a41f88d450812363c6b18851083254c44e3891323ed1fc64e595308bd7100c0b4c1691b1a358c3f88d8f0bd634f4428877f07661eec428877f17da0ecc4e489d3130224a45e58b790b0e35e42e1962f1a8a0a7c5e24bcb90a20ecc4e9892903d6114c20c83eb1a8917ae6c6816917da1fc42f58d8e978b349419089b68bd7358c42883b3178a35e42e185ea978b21443bf95310766272447e836f018a161c5bc4ba583da11523f8cbed02d236346b183b3080a34f45e28d790b0e1fc42c3857916f235f40778ba4978b36346b184051a7a1e145f683b313ce23f44e487bc8fe307ac5bc416982d2339c5e58d3d080a05a46738d8d179634f45e689c91302358c6c1885d1b1e1dfc1f584031a8a2fb42e0962e82d336345e58d3d179a274c49489c9130223444e389131ac6360c42e8bcf1b1e05a45f683ed1a8a07c620c91f682d307c42e084550fe20c9415986e5194605a45e28d86979f101c5f681f1065611525e6cd631b0621741d987be979736346c18d6310ba54c46b18d8313a624a46c6885d179607e422a4bcb9b1a0ecc4e9892910ba07e4229841b083234946a2829f0656339a5e3c929177d224e2868892978b030caf94bc38f1e0db25e0c7810f752efe190841b08ad26de20d84508e8f1c3cb1489b70e8d2eee35586fe86270c4cb094165ac0a0594469891a97731ebc1c4896b0ad52ede81781551e75059e0b2815502cd06a609781a897630eacb084baf8b8640ba5d6c0cb018e27fa5d4d24f02aa2ea47a34bab8f1e08cc13f4ba9829e3cd25d3c7ad04c203ea5d2c78524852e8639382710e552e7627d849c9737106c12e83af28012e66361874b0e4d2e5e07a97a4972b09248f54b91855a0a925c7c6ad0b252e2e3db937e970f0bdcb304b8193be42da586cdaf1b6221446b24af98c7a57da0aacaf902aa05340ad85e514ce2c345c046958d2a4a8a5c0c63b1cbe39745c084ff10224f342ee82c92d052e0698f90972116003404d8fc8961b299c0ad8155254e179257cca6702b605542f292a714fb) (ReplayFast.packedGroup 6 0x28c451b840f2b5647fc3f4879720be03245134c9d943a162c5194a1d8e420cf45118329130e136c24380250032007c26a80230766214442e884510b628d45158a37146252f4a5691990faa56ac91d879d0f3e025c50e8145142e28b40738a1f193a33060f3808b1231327620d84cf090e00640ec80812a160c84045844f1e0e3f148028fb3124a166c47f829923911c8619e8a23130e12342458721193a28cc422885b146e28c43d98cbe993b0cf45118721130e123424587b1193a28ac42f8a31197f011caec4c9d867a288c39087b1091a121c245863b18d738bcaec4721930e136c26785dd146a177c428858514650e465ae8b6310722d7a19ec33d0722261c26d802308da1c8463583f707fa0f941ff8149068630a464e4cbb89b61e5c1224c9d890e327426d84cf090e17740a38a351973214c5154c6b867a11b4243801f09aa247c6358cb9067a006401191bf09ba00949d68cba997b3904aec4cbb99720cf448f872108da0ca44c3848719762a744298c9d152532ee71d8413090e0f7c65d873f0dc23d948258a3507ba055265dc487004a006476991271efa4b24157910f0ce2095a65cc4dd004a3222390c33d08da0e4426e80251972247c65d8c890e4132ee243801f09aa31ae0ff8c6a8e4311b448f8cbb0032008c06f87209977121c00f84d5040631aa390c4dd004a4eb448f846d08260f743904cb9867a11b41c884db00460fdc1fe83e507fe05241a18c290e4328c426d84cf090e051c64e85dc8687261c00c802301be039c1078589187d0cf61c8872119720cf41a1895c867b1374243802515320a94154833d07c60f9c53c8c2919762b34518822f00f63d6265cc9870652121c65c84dd0e4200945c34cbb851e59f265cccb90e7a1cc48b24cb9a2c61cdc8b54ba98dba2a524c5c4cf00320202390c391130e136c243801900461c841fe83f707ca0ffc0a4898b08f60f1c1e28c4101be30a45d4498b89ba00944c5472189ba0094390847b085e0a92390c391130e0f1c1e283bb197230a43904cb989ba00949d6472189ba121c012801900460aa41f383dd0e4132ce54e8caf9536213454c439198520e42655ca9314e62ab4563831316850e466578cab0652121c4c384db0032008c6498cad04860f141dd839107fa0f941ff814901be2ea451a8a33107232dc51b4391995632b412183bb078a0e441948caf1926011c4c38cb1153632cc54e8839153e32de391875a9967123424380190916008c20095d91436037c1434cad995a0f945c94caf8032007c9364cab99561ec4023845d00321632655c329090e011c655891f194e11b46588c9d195d32c624384dd004a006464a8d7107c648dc1274caf88ba247c1948987091a121c00c848b00462a6c5498a1b1086213c54f8a9d0f6652843ea83fb2bb2595c40981470f3a039a656c4dd004a0a92655c3470652121c4c3875b19560ce4614954a99570f941ff84dd004a3234654c7230555329e26e80252f09324e26e80251925328e2ff920e993f137401282a8993b0ce4aa54c9b890e325c64cc1470c762ea264bc0190046037c2c380e6992b35d49ef4c93868e0d041524c919a623df2533cb4d0dca2d7a0a3ca67028d323e26e802505920aa2646cc8d191e2d2441c8b42991f210c4278b68991b2d945b3883d16810ce600f84d50671322e1fb8c8987c60aa2643c2c90e0532160768bc48e43037c5d48c4087031e742b14283891a1224390918e84fb0a0c1c0827c99075b3411782311591320657e898718862bdc34e885315ea31f657884a70afe2bba194c32918db09dc4ae4c69961e1a9c6234c63986e2da44258b42986f215c41f8b48986b215c42e8b64973331c45b2885d168528e626e802513c310149fd480d8032007c90046578b1601b2194c3290cae1ec46eb880c8caf0ca4636848d091228e432b94ad131b46443574657947226341948c6d13c21b4c4c3848d091230bc5cc80470e96463c32b8b571626203424384890f6e3b2c2538b308caf0ecc4228b5316b61e0432295710cad2e6626e84cf0e0231f45ae4a39931a0ca44f089870dea30dc19486d3090e122c3d987d518c649324c6c32918da27844c384dd099e122c5348a39186a26343d994ad0faa1c046e5924c931b2bec3698c2f15fe2bdc42186f50d462bc45798aeb15ea1e043228657131a25e44cb89c9173131961dc965497331e043de83810772565450184a70b022bba51cc9e114d20ca44c3848709aa122437c8af7147230bc57f86a5108e2bac5cc8af515e21c342bf915d184b129c5774a3993c20ca42028abf0df62bcc3c78c6d0da6123424384890f6646443ea8af50c8a195c4bc89c929762bec3c98c6325910ca663689e10da6261c51c8c6518ee310c3a586a90d46311c6258c2515f60ca45798afd18f2580c3c38645109e29042f1865715e226342fd91f515de129c078856a984b261c4f08a3918ee30946328c6918fa31fe5b3883f16c931a651c898713c231dc62186a9008e1ecc62f4a3998da27843698987091a12245348a8118aa31a442a8857232229e45398a770e961a9cab3960314d629d451c85e30bf61e1c3228a6f0cae129c078898d23ea15aa194cafb185e2bfc1948af698fb21444228b690df22d8a63dc98718e2214441f956716cd31e64c38afd15f620e44278aff2ace2bc263bc4dd099e))) (q (ReplayFast.packedGroup 6 0x4cc390848d0916102425495d919063a4a23ec84315fd08de1948487045a56ac13d81330e420cf44c386e5151611f457d8839109e2bfc578865b046e29a232dc72109ba00941a283f10556278c252c43d0e46420a23ec33d065208b413d81330e4208dc3568a68846f121cad586e5151606240c88cd1215a3d6404c8fe71182029487d422d84f604cc390833d0652261c243848915ee11f457e8c430dba456c8878237067a08b44c3447d89ba1234012848b0ba62bc4423885915fe2bec3c991ff198509ee3908025003209ec252847d080e102412b44a58e4209ec19e8af30652121cad584a9157e1e3c2528c7115f512a6203840315fa1b9454544a595e608a40128019157e0954b0086a312022bd44c88cca88fb0cf413d8af315fa1e1c11481330b6e1c844c38af71886214c36e8af10afe17445778aed0a66196c4c989610a8909ee11481330b6e1c8419e827b0812100c1f882cd04922bf455f8ad514d21e2c3e883a906da23f444b89c913ca1fcc23e8c710a962bea23ec33d130e121c2448af70e7e2bac640911e84f71c8419e84dd04f611f41f68d7088fb2bf44c384dd004a006412786ab15f6310c41c8aff198a2e5213dc4dd07ea35c2099c72104f6137419e8133186a2bf2099c487130e0ca43388cdd158a0cf40998cd515e608b411bca69046608c464e422d8d5a1a9457b8af515d6214c63e4133890e261c194867119ba2b143f1833d13f211f42448afb188620e4ad58aff0fd229dc35186a915ea2bac57984a7094a12a437286d70dc62bbc54581cd08060fc46048a41157e2b5484c8237045a04c4099936694ef0cf44c38afb109e2bc441c8aff0652121c3f18c432b56313c6688af315d61a6c53b8af499a31b941198c9d9516100c55f4a77867a0ca4243848b091219fc25386b515de454c9224671930e0ca456287e3067a123401280190916122453b8afb18861ea441c877f109e2bfc57882952126313c57586710d360edc8ff8af515aa097c2538aef039a1604520957b140529de53b8c71804a006435386ad212529de4c38329158a1f8c19e84dd004a2bdc4298af10afe2bbc53b8bd18806334253bc33d15d6009400c8c81094e09543528af484f71c8413d8c9d08062f441608a7697a332742438987065221443f1833d18e2310cad587e919a647f4460833b05a640145e88f790116026452882012961334e4c38329090e1f8c19e8c432b561fa44288c7f18e21134a58818513c65dea53bc487130e0ca466e8ac510ae215466a8a77167e2d34566857f165e08cc6698a7899bb443c3f4910a99a71a9458784a716a92b16243848922b61fa48ac4a77865233544c38857090e1224ad587e922b2442c3568cd30d422b141198a7314ee29ac253857f14dd2b165638acb1582129c2bf8ac499a72cdc32bc019003e195a64ec98710aa0ca46718cdd19ce1ab466a8a99169a334c3728c9d1599339e1948cd5090e339c53c8a99169a1b94118910e99cf0ca466a8987090e56ac3f4910b19ce334c3728c8314e9339e243910b0652335400f8a57190647ec3144ce38032007c671806a99cb162c9c64ce389ba009400c8cdd0d56334412b4cdd930e21443f1833d09ba00946218cdd18fd09ee26e827b0e4230d6204802507ea0aa213dc27b0e42261c5b2884516d20cf462184dd004a30d466eccc50549336e3d1867c998b137401297830fbe0aa261ac98716ca21145b48c3516860cf4621801f09aa181c1a28cc5087a1c8c132956719af02441874cc589ba00941f882aa8c0f261c5b2884516d230d45a1833d18860ca43038a110416278c62d8bd11982294c21f80f50bfe075262dc33b196d278e00f84d50122024c39195668c0f041c00c801f00cd09ee3908cc504f6100c2a48987090e0064011848915a2181c35686a516be2d6458a885f1686162c2c2857f1422278c5938b3301930324253905a8c0f2b441948cd516a21e3c2438a810466442c62d898709b6121c26a858b1686160c30a8623221a42b40fe860698b7121c2458a1118b615ec3cb85631666030c07794cc98b72844243801900462c9c4f18c5a99ab12342438cd48a93261c00c801f0a921aac3538b5f10be333632b8b428a9308a4012801916a2100c56882550f1e33345a18585164e162c5088371120625842bf8549166533364c388e390be1ab45af427b998a0ca4243802500322a74666827b16a2094c356828f16be0cb436f912684f708a454e8987091a122c355869d0f2a1a9c5408b5918662d7c1d7832504be1eb48ff885f04f62b9c5a188e306b610642c5857f120e28440778b32999b1c84194848d090e334c6668cd58f2a19f2669c4dd004a33461f682a8999b33145a88a9d06521374243802515a21e3c14c82351202443c4c886df16be0a941418b591997191432c4cc58e420ca426e80250f26204c3ec8cc388120aa264ec4872b56443c11a8a98943b1234243867d0d5659f2390c33d0652261c5118721143a28cc64e8857109628d451b87930faa204a64ecc9d143e28745198a2b0b16008c00c858501c21ec41b08799259219dc3144c9d945628745198721067a288c19484870032122c0118369074e32744fd80df198628d43c98563102652f451387d9146e1e4492d8a2128fa23ea661c369143a28cc390833d14460ca44c3848d090e122c3f18855107e) (q (ReplayFast.packedGroup 6 0x160c3718b33164e2c545a18b59094e16fc8ac47218e422d7c42f8b428e43215442b8b3e8dc7215c5628b2b160e129c59d4671ab9e18a212ac1470192053426780190046162c2c280e10c52573c12a464f8dc64c120a3c33d130e13742438025003e051c621864f15f62bf441c884f15fe2bc433884390fbe328c4179783054a598497a82c72a9519c6064814d067a193c4c3814715fa2bec4278af110722bfc23e8329090e310cad587e90fca13740128671148232a463c467195aa053426d84cf090e04bc1ea90991236177c469816703b6195e2c38a028c9f03240a684cf00320204064814d130e051c5cc818708fa326c064814d130e051c5cc818708fa0cf4621832904aa18ac2088c5b030e2e6412a8b930c571234245837b23fd11f626d80230292328c0a2418798fe21444228b68828f051c51c818684ab121c64c41878192053400c8023030e039c2ac825484ff1ecc3ea804725910956064814d0032008c073879d067a0ca44c38813192e1f54371847d15e1061e064833d090e122c12a8abf075a1e140c394bb139223f44f3838115d9061e4c38329067a0324303827f15fe210c57885cf15da032c0c34607890e011c7688af70ba71cfc1ab427f8f66193a12ac987091a121c245885d108a216c12a879d0ac6173c3718b3f0f661f54023871284ab095413f45498192053426d802304ae0524b2b920e84ff03240a684cf090e00640c880c9029a136c01194d284af121c0a684cf0032064212ac0c909b6133c0a685d9091a121c2458023101e061c11687b3233247fcaec8145008e3964527812f15c508b659480cb15a5061e2468487091608b20a3c0c9029a0cf44c3848d090e0064245802315f6061c0a385cf164a28e456780e7019608b67218cbc828f261c064833d15f6061c0a6832909ba121c012848b028e1e74ab485630fb2095c64b41478652261c064833d15f6061c0a684db099e121c00c802304aa2d7461794bd23321e7c0a280e7045a051c1f9808684ab032426e802504aa1f641168257880a0aa2116c14d0032008c073822c84ab2c9419480c9029a121c01280190046204c91d879f169e2b3c07380cb045a0fcc12b8a9b046a4112116c487029a136c2678019004605240c8c081028d061e0a684db099e121c00c80230dc62d043d987d512b6011c964879d0f3e17640738b25159e16fc099c0cb20bd032619e8987091a122c3908133045a03240c3819104aa174c37187b304fe2d0465f895a84ff261c19e8721026608b40648187032209542e986e30f661234245885d10b632fc59f42558452009400c8c43173217442a48c5504aa0ebc34d8c4b04be09fc42889d515a109fe5678b2516ca1e2413f454998861aa43518c4b0a9226544bc88971392181c567862b16c9181e42894bb15a115262a48851164e2d4432287830cb115265a78b650f0e332a2a2c67110be21245a441878a8a08b44c387210cae03240c884a90a9221541148133004a0064849869d188a31c45068acd14f22d541d8878b030d1516064872118e21aac11689870e42195c06481910952152442b8855045204cc2db8acd167e2d343c7862b0ba215fc4818b23165e258429985448953009400c8c5304ad032606481918e4213740128bd0819308b40998721067a0ca44c3848d090e122c064864d0952238c6218b992b5617443d3860716ca2b3c63f86e523fe2a6c4f18487031206444c98c4f046642b47ac80991fcd264e26e80251325181e25480c90c9a238c3908133130e08b45cc85d10f4e0cf462184dd091a00942458851108a2da48ff840d0c0e278c4c9c345094a0aaa471c4a9045a04cc39089870ba6238c4b1c95b18422cfa4adc85f10ba2d72471c987045a12a439081330ba61b8c3d9848d091632fa460c43905551b8e3718b49108a2d02371c85d10962d9a36bca7310ba29fa254c65709511a96539884b150519c65b1884b167d195e3d881330e421234243848b031231aa327c48d09165762254c0c9045a0cf44c384a915a20e9c3c7864f150208cc32b86a116b2191432c89950cb7225c1b64657890e122454082330c9a12346198b5f0d660ccc8c8835321f5193e3c7822d074e04cc2db87210c9e1744593857f166614cc2a28963112e311492d8a108c9f261c4718b428953032411681330e42261c42b84a90cae193c563465784ee195a327c487046618ac0c48901215a239c226827c895303243c3822d130e215c42a81330b6e1c842548acd167e15fc2e88b2f164614cc2a28963112e52cc2c58a0c895303243c3822d130e215c09985b70e420ca424395ab0fca1ab452e8a7306b217442bf8a6d14de1ebc299854512b6258c44c88970c9e18aa11bc58b1839032611681330e420cf41948987090e00640118489046e31b42548cd516a22b2453a885510ae2d3459b86a30ba215fc5a5858b163e2c245968a0b01ca0322254cc4318aa1aa45a88851169d08de24684870ba608dca36827b966e21745a74237891a122c3d88cd5166e217c65f8b4c845b0cf41948987091a121c13d822d0cfa454c66a879b0f462bec57e8c43157e20e435483ad29762bfc53489cf2f06239cbb98aa4845b04cc390833d130e12342458af3045a011c11b8afd0ba62bc42548a690d5a2bec4218aff0f665762254c33d15e608dc57e8329090e08b4ad5804704f6) (ReplayFast.packedGroup 6 0xcf64c381870882310c1568cc485c72e641058a510882007c26a82e286532e641058a51030e1104621801f09aa1c8c171cc57012e33020eac7d106b611044c388511732061c0ef810b14a2107462183b103c603b40ea890903d706ac38f87231896098462b41ab84b6261c621848d09121a64625826104be315c62a843d2c060cfc2f1830f011206ac46b83d283bf261c621848d09121eb43d78c4b16621c7c34c85fb073220ca0eac98710a2042c528841d122e47da085c987030e2e642208c4310a2122421f820118f6328c2ff81cd29521c8c5728b31189636a462b8d1f06b609840858a0f076203bc48489172c0a04b4099c9e3039d042e4c3844118862e640c385ff087e03d44f181d481b7261c42b885108820064011814d0266030c19e8c431732061c06d80df141e038431583b103d62b941ad84190216294421f8c7b0af217fca5487231662312c6d48c5701de0984906410b81da219448b88bd0215036e0a6898710ae0cf45cc818708fa110462180c310a2095452881df0a92107406d857d159e0ca45988359074e584457287af01e223ec47e87df241e241c46a89232f06178c0d5844f05c6315a2a4c1df0186053400c802301ce2c9431585c315ca10640978164867b0cf42c4858b0dda2c1a19ec0c3029a261c24680190916008c9f380e10b0a15ec631872114122e3c59591ff0d420ec40f58a730f5e03bc56e8b3b04be042c1ad841923550ca6061814d0032008c56780df074e584447d891310ca294412ac43f040a45220e9c43f2c7504ce0e98133067a05344c38b99030e11f442884410192122419482550c76161cb378a0f188e07ac25e903886530ca42bc8acf0b0e2cc450781eb01de2f1219ec14d130e2e640c3847d0882310c42884db099e177c59285c313163c940fd931320a2026c4f18fb88267074c19e814d0a9204cc267878f1602170c98a8f248f1f261c42a8019003e10e403546ed8192261c3908b1d0d4e1b8e2488b368873032435586ad08232d342488b22867b074c19e814d0266261c42a848908222e242e1815916462ca4350847d0afe2c84580902b094e2c6a208c14d0a9211042078415082210e40f6903a8873032421c8c77101910e68248e4b0f62009400c801f20de33543298b4d16a61a843568439053e578c036441181920b6c1669051013600347dc433d829a15243d8898709ba133c26a83610821074e0a6898709ba133c26a81d306c20cf43d8854908231e6433892c925a207ec20887210c0f1ab440644118c52007c672433d829a261c428844101922e640c3847d02aa09541948b250a82031c637833d0f462d3c1dfc491188d0cf61df8187029a1104267848d091647fc1be84112b9e091c1668c5506623daa194c4870916095e3d2856284ab05344c38b990882136c2678487003212242ef863b0b0e283c62381eb010248ba0e9c14d130e215c0e981330322162c116cac701962c720e9c85108822e6456780c5019631bc2c38b2483232eb456180c5140d051e59180cb159904ce2c28cba8193261c2438329067a03240a681470266074c12a81910a920a1c3038c332b56095c5b487e920be16141164257828e261c09981910c0e30cc35384870192053412a854903a6136c011883f083e2b445a883a70dc628440f580c5206a58b448188fd11a6248c12b844f025a05140d7978702c51b8e0a389870266064419e858b050d181e064814d028e064412a854903a604cc19e8329130e121c57f8afd157e20ec57b95ab0fd2417c06280cb14061624576428798c62bfc57e883d15e1064609981470f620cf41948987091a122c0c882870c0e5762318c54515fe211c57b4607808e151430342878322051c3d8848d090e122c635863b0323051c3c982550192053419484dd099e121c00c84d510264b440c8425583a6051c064814d0032008c2c141d389ba00944f08255130e04cc0e9814718661ab400c801f16d2212c6664255930e04cc0e984dd09b6051c3d883610f324b243f08c3707c209520e9c1470f620d843cc92c9026603240a6833d130e137426784d515fe2bf441e8af125a20952099c1470192053419e8329130e136c267848d090e122c011848903a60a1c57e81330f3247fc0a48ad504aa2bc42ee88530b822b1484c8af7025e1a845208aeb15ea07346124133828e03240a68019004604cc2c1d61901cd04ce19e81d3050e2afc57e81470192053424684870916152420791ff0f2e2bb42e1813283a7051c064814d0652261c26d84cf090e00643c987d518c2204c1b08393008e3b4437681d30c5a0d5c72085d90e7e16243714287828e03240a68329130e136c26784870032008c2c186310b12177c073878f10aa0a1cad591690b862c8a3c7c0c9029a00642c18023028e18c42c480e7099e136c2ef848715a22c9c065905f0b7e2d0c23e82568c6318c4064814d028e160c00c802301be15241948987090e215414395ab20c21b8e56680c51419152626d84cf0bba16142ef4287930e1fa40648583029a0cf419484870a92105414390cf05a611348fe4631819205342c180190046037c19e84cf090e284456881eb018a40d4207920f2cae18c412b4583828e03240a6898709b6123400c848b003e008c3cc91ff0292095439086ad0d4201b4064814d09b6133c2ee81470652261c24384890b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64011847b07ca0f9c1e183c51536021c5198a7f049e283c06f83a5045e031444b904320623c6c4f2815f05661fca07dc98710722b3c3e787ab09ba136c012802315ca10946498c9f07fa28cc0a480fb14fe0f0c12182aa81f7304c3c58359075210ac55b825d01f611ec2188a5107aa04bc48b85e511fe24240ed89e701e2283c592857d166103ee1ac838b078a283c062961111f603ec0e8890688570ea41ac842f0506090c5ab83c504be283c062961111f6244c48383d503a303bc5288b310bfa07421d2c3a507860db41178a7e86df061c04b898703d220e457d881503c60e4464684dd004a0eec1b7824307c60aaa1b7c9871072136c01181d9040e083c1068a51028a283c51980ed06de0f8c572436f8f9e0f5409781a9123617c44698b3102ce170c2bc8b2483d310ac593809715fa0dbc1dd8987030e20540f18391008e3234064848d090e007c0118c5909222d443d180d907f2152402d97bf07420adc1f181e88a93006400f802301c257cc036442b902a261c0c383af1919036626e84db073a10b406c436f830e261c40a8c8d06de2c9c1d7c019003e161c034436f95a20ebc5ac842b06de2a02215c987030e20540f1839101921aa45a8849118b10ebe0c38b6515a21e144c3881503c60e44351828315022ae412e831d24410dbe0c38b650f0a152c4e488fd139e239c1d694cb045e2a741b7809715fa032c1fe8a3483c7210441d8b64830f20544c3818703c610ac2c28549050e15ec56880c90afe162c5998b15142212441d58b510d3a0ebc5ac428786c20a1a2bdc9871076078c21585850a920324566857f0b162cbc5878a0d08220eac34e83af16a91526593883b164510ae215883b107a2cfa215cb5f108e2d0a0f1c6a703c62d440648019003e2c542488333164d078e3538987107a078c59b858b0783006400f831a875f129c2f641e3930e20f400c801f03c608dc58e83338b120c6e356806c83c7261c41e8047030e20540648491160e1a843568b0b14d60a1c56081e30afe2c0a0f1c2330752032424887870f9e14cc32d81e2850f1ec426e84db0f32096696483e30fc1078e32287ab0ec20d641ad8ac107c62b5a0c3c815012e03244c38afd050e20ec2c28af715da04f63538af30217124457540978192261c2208097102a20fc1438187186616143538b15164e12445a84097812e2da44c3810b173211045b283b3027a2d446238b650192261c2488b272caa271c4e9899723ea078cab38a5328722b9c12c8579166509663d480f1122207de4c3848d0912096c34c8c4b04c2129c62b856b0bc6580a0f1cc430e121c8c38f8c57189609844d8413d8882042c4ae89870d52310a085c09716d2261c246848b02161aac3ca869d0d4e2a048ff8b590e422d7c1d7833304be2b9c3d6857f0b160d6c20c8b33142203bca00410b812e03244c38b51021604f4390410b812e2d44064810b168604f658a84910b0a2c9a085c09716d21a845ac8b510192123424586ad15022c542488b270b121e5c50891ff03ee2b9c12f87ad08320d6c2c48a11076215ec59980ef235610aa06dc79703c5025e4c3848d0912215c06d810b012e04f45158c630e424644bc186a716761d9459b86ad14e60ebc12f8b070dda2eac56381e387820374638837c827b025c06d810b0192161409e81e30506100c2bf843d0e465e0cab388330f9a1f7c2f1858b0d5a096419e841d0a9229b45908a0716360c6c56c4549892229d45a58a0b165a2b7c18dc3af04be03bc253835b177109665358b01161228145818ad716160ebc12f878901de1ebc299835b083209620f1c13d130e215406481df88222c3a09ec98710aa1104246848b0d561e5434e858b0d4e30cc5918a79141a2d542bf91ff075e1eb412f8b2f15c614cc077835b08320e244b58569094e31a204bc0db0216261c42a80c9012e078c2c28549027a30cc0e9c6a7080504f64c388550192137426a857f1946559c0e987cd0b1604f434e86a70e5104f638481df161e29ac5808b0916062b5c38f87890a660d6c09e8b0a83bf104438f831b09222abc53a8b4b14162cb40ef8ade86372aa45368b21140e2c6c56c81df86361eb407781de8a931ab421c8b0e88072c645a984911651078e4c388570912318c3908aad039a2cac35689870e4229cc1d7825d06361a843538b3b166e2c1c2539595133e23ac140409781b6042c4c38857012e1c845568a490d5a29cc18d89870e42318c246848b0d422cec58387ad0dda16243cb8a0923fe03b456e81df86b62e6a04bc0db012e042c4c38855091a122c6198ab5149e16142bf841b16462cbc3d781df169a1aac3ca8a790b1647fc1d7825d0636283457181e306b62f3490241df930e21540648491161d025e06d810b0192009400c801f0046025c51286a7145a12442c28a26812f036c08581df003e0064194806b003e135404b80c90d56161419e8cc1155e1244554433d949612445224329803e135404b8aa71982290a0efc01f0032082c03441d596161a8c535410b930e21442208a331886061c0858ae50fbe5e0c0ea83f11535075626e80251721042e08589870882214426e8025079e1f440ea8c6f03be0e9c56782e388060aa20efc98706522e641ad8441030e077c528841d1886007c26a82e3087a580c2fd8b3101e20cf454d833b07a6245c484825b19ad) (ReplayFast.packedGroup 6 0x3dc8ff80db15f6261c4278af101ba288c0ca81dd02cd0516245848d010e025c57f80f723fe036c57d8987109e2bc406e8a23091207342c08a4102ce076c50140f7812e036c4c380c90f4a1e8c57683bf15e503764c38c47012e037407b8aec81bb121c24580dd0ba2095a07bc097010e2bfc06484dd091a0094245849115e61e8c8ff82e281b7025c064898701ee036c57b885315e216142bf858b15da2bbc5018aeb092214cc0778af30d561a746408a6915ea15a41da825f12d2267447386870e720a0206dc0c90d4e036c087c10b15e503de245848d010e025c57f879923fe031c4c384db0046288c0a4810f15e2214c07b8af6821f136c2678019004616142c580e10bbe19c40fd40f7812e006400f812f0635031e04b898701ee043c0638af110a6181c57b412f8d4e2bcc06485890217042c57640c7812e043c07b857f15de031c00f95e70b0a2bb41058a030f1207640978abf07561adc1c1412f803e082c0b240c7821e025c07b858515da1e242bf8aef03b2288c2e1858b14462bb42998a03018e17ac2a3410f81ee136c26780190046043c2c2820d041e0ce42ef80e108da051409787750c6a47720a2c4cf003202042c284db0bbe021c1438b29146e2b4c2e180cb030d04be236845d041a008c2c28019041e03841038339078e1ec400f857f020a0e8c12d8145028e04bc0b2d38d0c51051e011858500320384267808114022b6451080c70b865f320a2c4dd004a0f94a869438825f008c00c80e109b605140a38a3d13fe287c561812f018e2eba0a3c35b0046006407084cf010205940c881870b86281c5228b1b075603b45d88423028d061eb218f2482cb0d6c5138a1713f628a421183ab01da2f740a3c7af2359043e22e846d01ee021c4c381d102ca1dd402380fb10ce043c1fe8326821f011c3b5836109b60064baf8245021e2cfc51885c1028e392a0b2c0f70032008c0b2818707fa0fdc2c183fd01ee32ec1f286a708da021c26e802505560b240648cb70805074626d84cf031217720c3c0f708da247c35397c7010e137426d84cf004a0aa41f183e703a212a42ee8a3716922a7c5698b530b8208d4880416589ba136c267802502ca0aa41f385dd030d06ae54988531531061e26e8025191213742678703123e261c04380fb01ee008c20984a90686483c66a8cbb2cae061c4298a9914622d345c486e52151059623680f7130e136c26783e507fa0fdc2ee8343197606ac087802309b6052459f8acd15c6059451841ab8f6206a600c801f01fd061e59f8a2b045a2cdc5c486dd20dd05965919227149d043e4298a2b045a2e24832874320a103ee5b18853169103de0b2846d02ca261c04b8c4301ee1d4463c40f7812e03ec4c3884f15e2061c50181a915aa1f441ad83b9010e2bfc0b283110f52076452080ed084603dc0d5842301da0d6c1dc87a90712225408740f798861c24391871f18ae312c04580f68353021c04b81a915fd061e4c380fb109e025c578808715fe05940ec84dd004a08141058167170e50e20b2c98701f6213c043809702ca2bfc5788187035318d49074187930e03ec427809702ca2bc40438aff18861ea40ec848915aa0d6c0c38c79039a0814391871f15de280c62b8c4b01de0ee4210826126be0e220c3c09702ca2b544c380fb109e2bc40ec8a4102ce082c0c38a02821f0ee4087418781da0ee43e887a9030e22e4087418781da108c1ad8087012e2bfc4c38c43120e06ac391871f18ae2e9c62541678046136c0a5809714822b543e88987109e2bc451183d5025e245c48d88d302ce170c576865708460d6c043809715fe261c62180ed03d6558a0b2c98701f6213c26e802502ca061c0d48a2b03c70ff41544187810e261c0c3820d146e0744620418787ce28aa0b2c98701f6021c0b28187191a074461f418783c60a7c10783e3040e078c4c3884d03b2061c0f48a54830f083c0a6801900460f8c06f8339099e02044c38187195e2b34506807b018a5aea0f4ca13077203b450989bd15a5078e26e802507ca0a920b2c98701f6213c0b28add0353083c60e418788660ce41078019003e1c8c187826500cd0596011814d09b605244c384dd004a327c15583f702ca323461f8723191e1d6a0b2c14d130e03ec42681d9010e121c00c848b0046081c10780df02ca06a40978865030e245c48d8a0d13fe23fc4699783075a58440b38765032216dc2b141a9840e293c3918635253d061e3e88487091604bc43280ed123606a446985e302ce4a7c5d185b70b861c8c3b28563164505965698a55142603142118c1481f7025c26e802515f6322c04b8afb159e03ec0c38165141e2ec40628ca7146505964c38c3f1682025c57d808716ce076426d84cf0032008c101820914a2051451985dd010217040e88ae5084604bc5db80c302c9074626e802503a1061e4c3809715f6021c5b38acf01f630fc26e802511f6244c0c38a0f040608245288a3310ca2b940e8c7df07ca5e0c1524187810e2d9c244818701da03bc52881cd1661061e4818895159e0eac0ec810e810f025c4c38815030e32340f1839103d220e457d836f159e021c07dc1d9040e083c1068a51141e32145194087930e20e456781d10f9e021c07d41d18f160c441a3834106922a6c55b8a7f04ba0ea4117836d1202239c13c4087885a2b3c3c584cf004a)) (q (ReplayFast.packedGroup 6 0xdbc1da8aef094e1c1c4e3899723ea1a0434282e504b60e1c552856b046e0c3c21d8aff0be229021dac7b7012e1ab435180470032122c00f84d500d20a2c1e088ee87230a5404b87530d5a1224351804706de0064245801f076a0e4457a8aeb077601a414583bf094e2bbc3db80f90aee0f06a128581104e22121dfcfe9014644421dac4870032007c26a800d01225d8c74980fe87230e4414a80970e9e1d4c41b86ad06de006400f83b516260eec1908ab704ca08dc187829f110a2d9c20b843b15ca1f3c528806907a624542c089eb166217c4afa43bb890e122487f90fd097a43ea1dac6ad068e0ecc3dd89d31252273c4c889c712265dac35486a30032007c1c583a915422ac45578aa70c8a19642488aa90dd201a21d4c265046e0c3c14f8417087647dc57483a588a65b040f38a3e87230a5404b8753106e1aa435686a306de2d645b28b510c8a0ecc3c087bb138e273c4e98913132224a432c800d07162ae411b829f16d25b04573438b86422efc87f80a11fc90e261a284dd004a53ea04bc09700ca2bf21c1c065010e2da21b7c29b12b90d664e9892908a10d261a48a9d17522a621a4ca670dc21b7c5a84347891a121c3be87870efe19f45a7434380ca20dc589891d15810d060f980ef117d0ce636e918483a316940e843278c2218c218dc86d13c50c4e3648c0285c7375c62f428783122be2140c4f3121d09e63c889e684cf0b54af7425984ce0d5a12bc4f327b9095601793c4848b147c34a42438f06152a0b9c03f02e5018628f806080cb1f8c0324237867e1292116ceeb0f8d08260ab957e83ef3bac41241eb853a513a0f4c0772751078e276937083bb00ac25841db8b4a59d20e8c7730ad907360198494837f13b4a7441ab805606fa0c8c4ef28cd061e26987d682cf5bf4984416589ea47220a3c5170b3d03ee279870a81b713bcb4840d989025ad2063c2b111c10196032898701b6036464680c7187e03ec1e29277004a090c26e966081f70194063898701b6036461f8c8d0032007c5ed806681b3036c03280c7010e261c00c801f01b203ec219814708f60f0c1e2806c828f036c0a38c6d053629fa0a3c0d90032007c0358065018e261c04380db01f6025c3bf884d028e0c440b284dd004a2f2cb304165891a1224639922104ba097c628919116a9051e4c3884d00ca021c06d80fb0866031c04b847b078a0eec6398a0d159a4874a5d8cb313920ff447e8c41018a2ec207dcb67109a2d8a06cc0db00ca031c04380c9008e25741e1834917b61a8c5e5847b16ce2d6c55d8431085a03643d4877f04c2295457486a908061e9456983ad2af603ea09ec3e5055503ee2c38a1281ef320c53a8a5d046a295a06dc23700ca0f1c0638087130e036c07d85530536019409e87970b12031c1e38987010e036c07d85530f620c441ab8985091a12240a380f702ce32ec1fe81ab143a1acc8c8816510a6283453c8ab507560c4a0b3c98701b6019404380fb027a16243cb8147091612348ff84dd004a006401181e301bd059650483ab1955051e245848d0f2e47fc26e802507ee0aa209ec98701b630e40638065078e021c07d85530f620c441ab898509b6133c01285d7027a335416686ab1c9a12a43ca84db091a122c01191ff07f205244c581fb197228c209ec0c9130e104442986e3163903de56388531599036e06d86ad18da29aa06dc065018e006400f80db01ee2f6c03540f78d4e011c3d88065010e032426e84db08062b4c3cb825881b701941e380c704861a9c04380c901ee14f42488403155e49dc5ed834714ea036c54a40f780ca0f1c06382430d4e021c06483c10b12100c554927717b60d1c5368a8f01b70ea41894065812e261c06d8abf00ca03dc578885315ee1a9c350812f15e62bd450183ab0d5a29a412f8baa81ef019404b80db157e2bac04b80dd0afe2bbc2c28aed0192124457986ab190229a42c583a90bda280a06ec58515da04f40644065812e036c55f878b06b2021c57f8987091612246218afb109e0eb457880dd00ca2bbc0e685770b0229042bc839b14062bb441994a924b61c8c62588fb174e315a032c987012e021c57f80db157e1e2c6218afb075a213c57880dd241e2b543e880f7028e31e412a8723025a315c210806524e9051e07b809715f6261c06d8abf0f16310c1d6884f15e2311c0648a410b0e2bb42488af30d36312c25389c3026725943de40f7930e025c063808715fe036c57d884f15e2037490780f715da04cc320414583421792099c5d1081d03de2b2853d0b21037604b898715f6213c57880db157e1e2c0438aff0bc617ec2ff8aef148203745018c47012e2bec1ac83ad01ee2b54099896b13a252ea099c09715f603c43d489871886021c57f856b094e2bd4abd871f03ed03de078809715f61ea44c38c43010e2bfc246848b0fbe47fca1c97830e121c7c62b8c4b084e09844858389133a25ac4d8856715e61e8457640dd812e021c57f898715f6213c57885fb15de17fc52080f10bc6036c55f83ad0b0e48d457640db810e025c57f87b3130e1234245836101b62bec4278af101ba288c07b92c923fe1f3456a814515de04cc2f185ff1482059c1ea80f103b6245c50189670b0e159c5764133812e021c57f80c701b62bec4c3884f15e2037423e8c43028e04cc520414789161234043809715fe) (q (ReplayFast.packedGroup 6 0x27c04d8f4a83f732b40fd42e39ed2026485f4269862e04f454c41ff899e0064134913f203a027c04d808b21ce3e540ff8a4e84d309a47fe80ab08e22462134c4cf0032028c050808b013a431c52781ff1ee1096e26a801f01260dbc2678019064608dc59d870f227e3ff404e80a101163dc48638a4903ff07fc04042378646137426d84cf004a14bc89f870f054a0ff42ee8a2f0b8244e2102c48d091209a20fdc08703e21ecc1ab8019003e51320f8cc7506420c8c57b41d58a5a2c520b4caf1155a3304524411187720ec457d40978e2a530a043c36f090e007c26a86a9012e05a404380650ea621bc0ea8b530222024c006829f2b561b9454f411180ca1aa4437887f0d461d3c3a9842d0221075604b808700ca21bc43f874f0ea605a421686a90d460dbc0ea8111a1060f9408841d5810e01943a9809702d20f0c023836f099e006400f84d50126024400687f5053e020c032887f09b6135443786050ea6133c2388cb107ce0f745488a93143617742f485c1214d021e04b8169085a1aa435686a306de133c00c8b5916ca2d4404388370ea61d3c4378b690e0e271c4cb88f115720994187829f001a020c6588a9c810f025c0b4842d0786011c1b78019010e11ec5b487b30b1905a61b78c9f02d21d3c3a580c900ca021c006899316d105a664f809707861aa435686a3008e05a441b887f10de07540f88b5916ca2d445738b430e0e271c4cb927111e2577caf88ab90bd2294c3fa8b3283e3025c0b484710d5a1aa404b8c9f10fe21bc0ea883709b6133c0118c2907ee0ff42ee8149046e07ec12d81f115ca2af41028a2084b7009400c801f00462d3c5648205145907ee01184db0292009400c801f068607ecbdc423796822b1c5158205923a07ee06181fa83e31ab429581f1146607bc2e090e083e32f2438341d5906e2da45b38ae916a62d243bf8707139226041fe962f0b8228da0b4c6a906de0194043875b16d21ecc17141118032133c04184dd090e009400f954b2a7e469c5c88a8d152a2a5c54f8a851526194c38a852b2231025e35486ad0d46011c1b784dd099e009400c8097106e1d4c3a782950222020c0b48a95152e2a6c545878107661eec4e9892903e2075415441f18032133c0418487003e13540498a852a9654fc329838a83ab2a341b7801f09aa10d4841800d01220eec1c384a7152105a626e8487004a325400693f082230a5404b8753106e1ab4351804706de007c26a839104b60444006809301225d8c14f83bb03aa2d6458a81691665075600f84d52ec60244006834703aa0ecc3dd89c7122607c45708ad702d22b6a0eac01f09aa5d8c048800d16ae2c4c5988169894e0e1a088c1d50722096c14a80970e9e20dc356836f091612241908169074e0ecc1d88acf16ca2adc50786e904ca08dc18783c10c162c945b3839b14a215dc0888b3082d307541c8825b06420a5404b874f0ea620dc35486ad06de08140b4892513960d641a387bb156e099411b830f086a2d9cb608ae4840b025c41b86a90d5a245c4e5820506b32d945e08b50840b24544f5891713960a5404b874f0ea620dc356836f068e1eec55b8265046e0c3c1e08b67082e29443e7881d076a17c4598416983aa0e4412d8321012e1d3c41b86ad06de05a45b283a9156d05a60ea839104b60c8404b874f106e1aa41b7816916a22ae43c08265046e0c3c21a83c10f762da420b8ae714a6271c1da87d324e22ccc2f8881c82d30dbc14a839104b607541908169012e1d3c3a988370d521ab435183470f76273c49f835907760f045588aaf15560e942538815110a006400f848900d2130426182050ca65ada1e0c2652ef10e963a9804709122ac45578abb155621b421f84a7155a0e1c295865322e10d6604b8837052a1ab43a983470f76271c938836f0722096c0ea83210e9e0d641d28237147610740f394a4874b0ea455d435983aa0e4412d8321012e1d3c41b836f2bea0ea451d85f1076a2aaa0b4c0970e9e1d4c41b86ad162a2c4c55383470766099411b830f086a1eec0b484170876271c4e9891312520e920eac39104b60a5404b874f0ea620dc35486ad04ee0dbc243835903aa2c545898b090f5a0d1c1d986450f76271c4e98929078207e40f381f3160e290c502886d0b0e0f141dd81691602028458187cf0a66385c44c43c5a242194c89e43c187660f1c5df841721062a9a1acc36f0032007c24483591fe644b40508069024e42f21acc39104b60a5404b874f0ea620dc35686a306de0d645ac8b57068e0ecc3dd89c713a6244c49483c107522ac21e0cb570766025c41b89b686b3121c1b783bf094e025c41b86a90d5a0d6420d83c101160eec52883c5078f0ecc22b892513961eec3bf878116a10f160fc81e703e629242c089fc8783106c41b8b3116662cb43bf83b30f76271c4e98997125223c422b8b3503f221b45954359812e1d3c41b86ad06de0ed45988b3315561dfc1d98265061e1eec20b835884b7025c3a986a90d460dbc5798af515d6096c1e084a7076a2bba1e0c4870912447c3299132877f3fc425e8ff48777025c24584890775096e57584890d462bd404b87530d5a011c1b7848b003e135412d800d01225d8c1c384a715de0eee08085770c66426a1c3c4870032007c2448ecb01fd096e3548af30d462bd43228aeb0d5a2bec04b874f106e) (ReplayFast.packedGroup 6 0x101435386ad14562a4c59b8a730696094c03d823108762fa458340d7848e2bc41a3812f00ca007c26a80911492079c20e80d70fb20d240b4829f067e0fbc5398a93008e1cbc24680250032122c563824f01ee0adc652877d0ef50d26032824707ea085a15bc3a70622123424382b681af091c5788a49083a079c1a3812f0622019424684870692085c10c8409080e035c5498ac7163a0e9c3c882b7889e249447f829906da2cdc114879b056d0d2612384d5003e02441a3812f09ba00940b4833b05510d1e0978311048e0194246848b06ae07bc4c38eeb0ff10bae5698269891a1224bdb881b15421c24386918f159507be123806503de09a41754087848e07c419b808686870d5c3fc43398f062b0a193c41f08322ba2191c48d090e1bd433e42eb92c62bc457d885915ed07be193854515e104be09781ef00c909fe1958337153109e6384870d231e2bd20f7c4dd1869074e246848b0ff104be60e824700ca0064011812f0f3a200c3c9879f130e193c07381d304f2288c5768abf03de16fc0658127207509e600c802301ce256c42e94ad164a28cc5678ab70b7e032c190905083a7091c327806515e228ac58e8b41158e07b41d9885b04f22cfc47e94ad12462ab41909232825f091c0978af1145607b40e98987019209fc2c48b1d160e124459b86ab12b909fe1238af100ca193c5a08c6110b6011c59f41d3848e2bc4032848d091620dc40382590ff231843d88b491682107c29d412f848e0194246848b03a6288c0f782eb048e01944c3812f0c9e2bec6308859008e2bda097c987048e01940978327066a31820e9c24700ca07e419189870192212c13f8589066a31840e98326866b049c73b427f848e01944ad827f0c9d0cc63d887b30c9d0c8e032848d09160bae40382590ff2049c031427d801a3dda134c79318c1035e06b879d090e122c2ea856281ef09dc0128019049e123424380f70f3619f437a8acd045e2a62132c3711202239c13e425b891a12243e687d917c62b9455b842513dd091e1f48064846f557c70d8de1013a3aba101cb412af22ab20ffd7a9224d0196032895c83f700347fe41d5801a3d920d4c09d1fc905263998f7081ff00bc9ed4097812e29e41988af6812f0cd419b8a6880cb025c1608064810f0a7c5714065812e08a40d4814901fe019441b808706921aac0ea86e1159a48645ae41d5950e486454d409782921b4c0fd8c2904b2025c132836f03f610bc07f806508e230a403181d483f703fc03287c502921b4c07f8065012e021c24684870912220c8c881fb0ed619f435741fb81fe01940438097110610f40fd826503a906a60a48087003e0ef40d4824703fe579c1be41ff810e03fc0a481a90da6091c0ff806507ee025c24684890f82263444141ff891a121c66d41a989ba12341a4824b0f460baa0a4c08709ba133c64384cf00325b5c0ff81a9077a025cbc0808701fe01941e5888b06de121c00f84d52a7e02440068201029106a604b826506de133c00c8203012e09941b782c70351080e04181a883ff025c132836f0786319c61481a9890e06a4a9f41fb8f621ecc44141a9801a3b4c7748487003e1354048800d251a052689395b922c503fe04b808716be052419b8afd085e135426e80ff2a5209941b78b150a5a006400f84d500d230a40ea954f1bda024405281a883ab006400f971c829303fc0438b5f06de13742678487003e13540a487270d3e2c5437e8b510a5a0f148d390fe82930d5c04384d509ba03fca9480970032007c21e944c827b00348b140ff89aa007c1b78097091a12248c78b59010e2d7c09e870d16d210f484180910f6600640a48739065e0cdc4c38a9d15fa0ff44388a35168607bc07f80690353080c73b414989aa007c1b78097091a12248c78b59010e2d7c09e870d16d210f484180910f660d5c0d4413d810e2d7c1b7813d162a14b489f413d810e2d7c04b826506de136c00c801f09aa008c1978337153a2bf414f83c32cca02441fe8b1500d205242968b971de63bc4a0a4097810e137426a81fb0e5608141c18837027a1aac04b8b5f15722d645a8832303aa1d1a04bc4dd010e133c09e86ab0dfa13540fd872b040a0dbc0ff81f1012e2d8c5ad8abb06862d4a04bc08703f6135426e872b040a04f435581ff03e2133c37e8383106e0dbc3e7823704b62d545a682610e2a025c322868313d9096e1b7808709aa13740fd872b040a04f435584cf0dfa07fc0f882370e22454436e913f0a5a2c2211bcab515622abc386826883ff137426786fd07061354395836f10fa08dc0ff8ab5155a2ac4557870d0a5e0ce20ffc4d5003e024c1b7825b16aa1c540ff423789aa13743958b63169208dc55d413d83f60e0c043813d11050d0e38782698dba4542107c0a1218d04f604384d509ba07ec3958205003e024c1b78881027a2d7c55c834316b104f60fd808711020dbc41b84d509ba1cac102801f012600941078ab515762ac4386863f18520d1c197813d1509083e26a84dd0e56081400f809306b22d545ae8b6304c21f3c38a8429012e22c44f68269041e081c5069563149d09a626a801f012613740128c2904d20d1e7fe8347218d0d66102834306462d6c3888ffd0116293410390c718520d1e04c8f7086870c8c3878ffd011644fc29680a11486081c86341fb83f6009426e88c0861f)))) (q (q (ReplayFast.packedGroup 6 0x3dc085409780ce035c06580870192261c032885b066e0d5c04b87d518c203dc3c98b25025f2d3c2488b12812f021c4c38849019202041238c2f0b0a100a033c0d7010e261c040824700ca006400f879b012e0d5c6308c2f0b161aac033409780ca1e6c123848d090e025c19b832f02d22a2a06bc087130e091c032848d090e2bdc06b8b5d108a2d8c097879b18c20d5c04b827f02d30924719412f848e2bdc0328087130e035c5ae884516c61f5406580c903be03de043808100ca1374267848709161e742e785632ad2491c64b40d7810e0324040858503be0194040858b141a161459187930f62032c5668247091a121c24586ab012e29e41ab82650ef608a407b86fb22a5032e04380c9130e0204123806506c21e7c63080cb15ee2d8c4228b5d0b0a162c2bf8a0d165e2c3c20884390d3a29e45aa825f012e0d02065c0650f3e0d846308087130e02041238019003e48ac6174087810e032c0e983b3106e035c20f8451124a272c0974087810e032c032808110ee07ba06bc0870196074c1d9808100ca21a443b883716c60cdc06b812f13a624a422b81ed080e28da097c16903a5035e03280870196020443483ef064d021e0e980cb010201944348877106e021c5b18ad3066e54c44e9892913122ba41fa8ba5146d021e032808110ee032c06b827f010e1f4c20f81d3106e0cdc56683d30fe2245a06bc0cb083e04bc06b81d30196107c1d988371859035e06581d307660204032886910ee20dc55e81f101ae1d743dd89d31252115c0f683f5143d07c61d989ed13e6272c49481f0825f032c20f81d30102019443b88370fa604bc5668269076627b44f989cb125226240f8c45703e627fc3dd85870671074e0e980cb01020194434887510ee20dc5ae8b67066e1c3420f81f1159e07e457287d32bfa26220fcc0cb0102019443a81f1159e0e9c4348b67083e074c43b8b5d0e1a0cdc26a84dd0cfe1c9c41b848d0916007c1b187d903f20a7c0498ab704c2080c3bd879b169e1d1cb14899f125223d422b80a105dd080e24384890f6e3b1476b8ed91662129c15e93e11c0d07e63ec8363159e0e9c20f883709ba133c246848709162a6c2288925124223fc938829910362d3c3ae879b06da1dec1148ec504ce19f20f8c08100ca21a443a8b6703a621dc5ae870d01960cdc41b81f107de2b920f8c41f0fa6206c4f98929080e2e9451941d381960204032886910ea21dc41b81d316ba2d9c5ab833703e2096c2968b1283e30204032887503a62d5c3da848d091607c456783610f3e1dea0f8c08100ca21d40e98b570f6a032c43b8b5d066e21a45b38837091a122c0f88ae506c61fe20f8c41f091a12244c487d3124249c4b03881b20b22ada0e9c0cb010201944348877106e123424481d316aa2d8c20f81f1159a54c44e389c913a6244c93888fd125207e41018363072a2b8c34c87d32c3d080e032808110ee2b3443487b516c6032c246848b0ef61e6c5a6829915325b04043820283f3032c040806510d221dc5b1841f106e091c3e687d910362b8c3848989040a025a0f8c065010221dc43480cb16c6107c3da83b3106e091c246848b09120d843cf877b0f9a1efc4e389d324e224a440d84510e12463c0f841d383a607e4101c7b500ca1234245834283f30cdc06541ef880a09fa0b4c0cb076605a20e9c0cb076602040328869106e2d6c19b841f025e2b2c0e9844708ad074e0f68407145d05a641b87be825f0ecc61640cb80ca020443b8869048e20dc57b8aff10ea2bec06581d306c20d8c55f8ad5075a1e14097961d13d904be3e98425091a1224bdb881b04f22a92065c247010201944348aff10ee2bdc26e84d509121edc3da952915de2bd43868ed9094e2baa040c12f048e0204032848d09160cc465f81690196091c57b81ef0ba63ba20b4c08110220192065c12f048e0cc40408065091a122c065844d06ae5762065c0cb025e091c198808100ca123424595d90102062473b40cb848e032c0b48e77066a086a0b4c0650102136c26785d90f3a091c0978019003e31840f783330c9d04be04080651012261a065c1ed03f228aa040c0650032133c06580830812020206bc2eb1599032e6368347008e04bc1238065019631841c48a690d4a1d644c340cb868e04bc12380650f361e4c3cf80cb15f62bcc5348abf068a2a2c11a89d4819701943cf87930efa035c1a3812f03f2032c5678a5d10ba0ecc3dd833f13a62f1c55040cb81ae07e403287930f3a1df4097831102d2032c26e8025068e53f409740cb874e29b450c86d701962f3a0b4c06507ea01943c9879b01ae0d1c097816914c62b7c5728345067e21745448315154505a61d380d703f201943c9879d025e0c4420c844f124a272c0b48a7f14da1b5cab54169874e106406b81f9025e0c44227892511fe01943c9879b0ec60d1c023848d09160d143fc898710ba09ec14c8a9a81af0d1c097824700ca13740128af101ae07b451583f518da29cc1a282a881af091c5788347025e019406b8ac702d21df43cd8793166e08c45398233040508c61a2833f15262ab420d82b684072d04188921d04060cec5494169848e2bc41d38047062201946308b49083e113c49288ff0eb2261c32786ad0d4e29cc59b82331785035e1a3804700ca1e7c63080d7048e04bc012801909121d644c3864f080e) (q (ReplayFast.packedGroup 6 0x43c008808700a24acc0088139015a07b4054808700c6088a11dd1a72155088e00c90c7102213fc3bb82230e5e1cdc0b88eb70f8a18e44ef93cd0bae222c2a683fd0475088e25e82c9102213fc3bb82230ea618e411d946317fd088e4088171003213fc27586c9294e1c14861864d17f249ec12a41ed810e02a486081ed24ba40ca0f6c4bd00a24eec9e3892d2186468ca1a945b2a32179209cc0111ea204e40f68223002248bc09c81ed05aa13fc4088a5b1ea63d0c1af829b0eaa4fd4b8196711eaa481c39b8d3b19c208bc65041ed827200447a3922f00223d340f68f531bb21ddc118c74d05aa0a6c0389671069e046c17c41ed85365c0c7aa959706be3c6209cc011245e07b47a18dd90eee08c4043801900a200ec16d82210cee2f5c3648139004e42d405f866484633d1c04380511e9a00ec6ec877717ae56640a081390bca3c64a3081f1046507b60f692b5010d07b600c8f47006a3d142728f530e76021c0f684ff10220b2436494a7216a1c0c7a7864d0ea6125c7aa893112a62fe20f6c0511e8a3d4c39d8f4d24ba3c649dd959712623d544a987531f4e3d3c44785bd03262f9a0a0c01900a2088416291f1211205020f1c09d1fbd074e00c874b0d8613fc85b81d313be1d9c34495450c95077e17a975282770bd492b40dd804202dc74440ad9e8e02a485d4087af8a3d140518f00802303749a9801101ba021c04590ae810f004406e82d319be05e42f2950521b6432cba090370a8211fca8490dd0ca6515c3a2892d079e3a1499f90de802303749a980ad009a120403a80dd03da00dca8482d32a0a5d0466f808303be05340bc84d30bca08c40458087219e42b481a859b006202cc9b482f721aa0d94467801126d64bda045c2d319be0a341c283ed256d021e25e82d319be05e42f280370106134c0a695092a0a077cba0804d090201d4123859b03c604ec05982330b8a00cc97c93bb26d21844045892d05ee229449c951b010d04ee240974105a6337c0bc85e5097a541401b80832a12077c0a6824703c61ddc8188e39207e592499f937305ee24b41e783d907ce008400e8225234624e49a3834b284a53fc0ca813b0511091e25e84d3009a12042878075207642cc05980332c9224b449888a5234624e4446895313820874875966126e60b84877951b0e6651da118d0d321da40f425e823325f24eec3088613011624b487988a51272546a0f1c59b0a1e01d439986bd03c623143299030815b037418881ed00f23f5c05688af124e4d4ca828fd5097a54247ef850909020c447ed82d32e82337c7d6814d02f2179403b823103c620dc23786d908aa336206ec2471c320372123c1ed217a028c7eb40dd803207b401b8247014642ec25e824904a614040c69447262a020c81985e5029a0ab405982c3215659246ea892d218e468c36689c101b9094e12380a3217612f403a80372f62573481993bb0b8a24b486188a512720b1cb4f80830bca08cc97c86110116546a124c0a3006e51ac8624247ad3a3f549e48fdf097a142424080372f620b1cb4f8cdf010617940c584d100ee08c47d685c503c64be47ee86bd032a14e47f042439ec24e04ba14233897a5b6a118cfd51f5a3f8c25e89aa8417506406842038a82171a0b9c12302e507b633d92b51c3207b4369800d236a432c86a8037040626e48674205803214049d585250b460a8496042038902080cb4f85e4840700dc35e84e900ee166c4a688cf058e020c03f84cd03164aacbcf903483db38649e481ec83f30064a5341f385a655920f8d7151e9907be059936883db003486941df89ce13a487641d380321b0c29384ff17021fea0e2c195038a4e1c2f241698d920aaa097c43d0e4a47ca069d125001a3fe2067c0d30002033a088c4052ad9043e08781110152026c866800d1fb1044608790bf0dee42ea087c099014e02947fa9473224104367a58f471e8a028ca398f00821700641368273004d03de00c87dd2c8a20c2077c02b02aa01f206ed49f2185036e02a827481af015c93540cb813a3fca064c2ab07d60a9204bc4711115021e8c09023014243d2040c81f2499019e0c0862880cb05e4a3740258b32506c9ae4023a6161ae200fd45723a6036a00cc0810032007c9158023012e019c0438987010201940128b25108a2ca48cc94ad0636032c5228aa901ba1642012c3af0101008e29e8097010e03244c38081183a162c06b802308062114097402380ca020460e858b012e019c02380250032007c0119199295a31843be879f01de2c4c5218aa706522b041d9841d0642082c5ec97b881df0204033831b00ca52b48cc853d010e032460e80d7012e124419e8aaf01bb049c66040d780ce01943cd801f234e0c8a065c0870102019424584890faa491204bc0870192091c03280970f3a1e6c0874097848e019c043808101ba2bec0648065090e122c575809714d21aa4579849115da173c2b185790b0e030c5778a0301de04449118c64812f091c04b8af500ce021c04080dd15f60194243848b04ee0edc35a83230452532c47488eb112a274c1218aed0b9e158c2bc858701862bbc0868a02812f091c03380870102037457d82830d461a6c5528a6915e60c7412e87812441019e04380c90102091c033809715e6032c2c2810a8197091c065809700ce2bcc06b80870192261c0328c2f0faa) (ReplayFast.packedGroup 6 0x5af414990ff01363d72215c23706e10a4e04496bd0cd6552c01a80892d7a553c11b86c305920c0c149803906360f642c643038592547c21c4293ad7a114c04486c30e960b24af6954f046e0134240842b0136055489c908b0b3602cc9b482e1060e0c0c8d091a5227616340378293261510aeb5e8453011219acaa586c30e960b24af6954f046e01342408f8f0856303479c82e1060e0c0c05991a523423e44a60806f05524c2c1e781b70e8a596cbb7447ba1fe027c8584463a09e027c81c4457a4aa3dda171c30f05c50a0e3a595e72b62014c14e955d0505115604d913b27d6422a229cf230136413a228c5411f6d113e8d28070856f1b0c95982c9003a0ada0a2c19d0289111e028866b03a6550c12e8ee31cba4a2401c8e46884714fc2a1898e86d74c2cb27404f8a82468c015816109ea01cc2408e271f92166c05989d72d4e4bdc92580d1019a03b4211804f06d657fa21cc2c908724e942d885b3249910e60b78312886b18547cb40e7a9aa1a5c2ce85af0abe1da41bd85b5017205d4073442f8172009a215cf231f1e517c79c8c0d03df166c0f744298d8e1c4a213c37903025492212c295024e072c00a965c8217042c34c44218a9e12721b9c55d0246038a0e5c2950076049c9c6935b00aa11a41b981ca883f1b3414a803b17ae35c4acf83d926360c0cb27441b823a1b0220cc4ff2cc5090e0c7824288271d0c78a404586f2011411086cd058235c45eb959f2b360f64aae8269263619e4079810302091046093938d080f014c1b044039e1e37f49494361824e53dc1b0914b26a10fbe3e4888887d713942738f7884931b1c12440fb82a6166c07d43e98d920b24a2f43e19e0e4f947bd43df89f64cd21eacf6b263e3d921e9cf0d263e3c1a1e5c2f51e250f1e30f8f14852704640db829287830afcb2043bd85ee4f021ddc2f51fdd0ede17a8fec876b14f45ce41178622110c08b43af85aa540a165c63305950eb623185e687531d441888357053600f4b7e8872874f05544ed43a5824e12f431f94f7273254b2090c18102410e567738a7c87230144611438b835e23b21c4c305070f06e4b6f43858da637fc0e94383a4723c3a074c18101d10dc627f863b102206249e686fc86df20241b6c47127710d8e36692ca86c3049c9ba435989a216ac9919334869711c48824349a59a4aec9a881bd22950d1e7328ffa84b71b3412d43458c4200421a1c2e111590d060c2946e867f148c19f42498b5a09220e8c52503a10cfe2d686cb0491090e1478242803308845eb916f00324bea19ec1791b29074e29386c30e9654a40e943278b520c9a198c75306610cee312861b1f490ce636482c921690c9e0be831283a318b42d192a909fe092427f832701020742199c29b11f10cc675b954928f50cbe2d1852504910ca6a4685d6864f202cbd541d183a24f62040c62d100a55f43a987c517d622042a680811d6d0c8e170973682931d040a4432185760f74ad6431d824602e40ba80e8863758fc154830706060c56a1294c0861323e497441158ae6045217ecfe705ea43ea177c2d329b90bae80482f5224d0b6e291952b2551005600a947485971d549a642c58a061b2416587008243044c1d181212aad0ade18482a4854f148ca9491b904910a861e783dd25ee3cd214cc8070ea61c0a13fc07728f1004600880251e9209fc17a809d1fad0a0e36185230aa251c4394882910561a24926877b0f86008a05ec03d017909fe00880251e9202a485e427985ee0aec8d9963f003a08941ec971e83870f8492440ad859a5b82012c025015a1ddc0e1875105365bf48db8be505fa266c1a941c3804a02b400882f50cd609e404e8fdf1fc21ccc35e866b013a3f7c8db829b03863f4415a931f06be3f6c0a181610356276cb9f82dc83870a6c01e81c284f300440568279004909ee1ef82a884f3376414d803d04971ddc09c41c38ce64cf209cd6fb2f4d009609c80252f8902f62ae8123250601bc975824b01c900960128527015a1ddc05e8e6b007a563a05ec0a90271009609c97c5027202b424080110386018c05490c70d7a014401e84eb00e61ddc98f95e72182563481984cd0a4a058424e90c3018214f40124019803202f2139c01914c109b600c938284d3006432341038032040a131c01904c503ce00c80f284cf006477042658032482212fc019258d097600c929484b70064a4f425580324a3a124c01909c1009e00c8026838704e405680a90cd6431209cc011010e004409c8f450e8202b401e805100d60a2c0348f451bb21ddc98f942519925d8c2668525266a12740f885870d520c14605413b87b20c141534139802204e47a840f78c0203da09cc66b015b02b409c8249038604ea124c6d3021d04e60568011245e04e20efc6f32b7504e609c81df1bb21ddc1108bd72cb24c6c8d341df9e8e04e40ef8f530da651cc7808f432c9224b449c84af0cfe24c44a9829b0ea209247aa825388de5672124c4e90e7a2fe47a785232395077e36994731e023d0cb24892d127212bc33f893112a624d44d989a90ca613a428487330d7a375437382ad05365bec0ef8f5508de5a520efc29b09d21ccc2988dd90eee20f498c807105c246c406d942482731b4c08640ad83be02b409d813883bf02b40ef8138848f50949ad4223a1ee43c20f6c03902460de48c540ad8272))) (q (ReplayFast.packedGroup 6 0x31746b9841d01da0ec20cfc4eb0e6e186440b855b106e013c0cf83872e19067e27587370c32205c2ad8837009e0f0489183871b66067cb5e8f64833f049c5bf857b033e30622bdc1612d12412a0cfc1d902de0804106908718ba35cc20e819f07611326264925e870f20ccb0183868ad701ec60c44eb8af6013c53284eb0af6013c2ad96bd1f2a15ac2bf9119055e45948bd85990b024974835458182c24d0c8e382028aff4cdc2ad457b8ad61b4c6ff855b009e5af42bd80a91efe381c1b88743015200d42728e071f3a49749b08f2b14f615044fb8f8b097a5a8c5fc457b809e156c2b596bd01525b2c7b1456b8ab6013c2b583c1227d15b617a855a8ad70d5c027856b0a8e3b141b8456b8ab65af42858619009e15ac1e08f71228e166492e905702c24f1c10191352d8a25b22b5c2f52251159e41996032c1d0b1632682c48ac736cc94f8d6486e3062440884ff0c765a1c1b841a983523d5a2add3130aa7013c3649361024e53042a5c2c927e10ec61d8920a8a730b2429c45498b32136a2a3c4ff1022062416a946324fd15160b083bc8a771784b36453982de10e621c83128a67166c0b242b785aa5682142c595056e0a12297c599077913ae8bd861523010faeba5971307d63dda273c09b203903de26b80f6840713b41014359861e4b720e2c5ad06b105061328140837706ec0e2448d90aa123202fc05f272d13863a98a5e89bb046cb5c44a389fe1cb2187c0a3061d03ae13280ea8523142414841bf8da206fa012c4a30049136e27688e489ab5a642ad436786ce19e2268c733112509ce6eb827286cb01d41b241d784da075a23bc63b050911965c5826904310e362328477024e4d6a142c1270b25016e01d839f071a0a14acd805b26b5040e08185768983307c7cb44b780ae4802111c223096e1304b7a90e2899f05147108fd88987147c03084a589661292111c2232e9243a2260c61d0c2a438225bc62521ee186487544b1a2be18548b044af8c263e92254c4a90c2a187c89d44a9a286186489c40c18182186cb5f44a5a7fe51541d14495a77a069a248cb0d092236d442d8d6889232154429884d1acd123641d88531ad5122e0b880a301523c52171c55f01c5069e1718087810e5f1405581a689135074b0d86031741121e21f843b0e5510d67c784351f210fae27583ea84473724111447d82ba0ef2239c0170939115e0538010888f12dc048404fa56a013a171c2e325ba1fba217c45720050ef627683bc85a300e4217404fa97e013a11fc02d2e2e08fc29e92ee809f111c168804f08e6403c896809f21b111ce02782d10022111c20980ab1fe510ae050842a888f5424168804f088e403c7c1809921b1111ea848011082610ae0538f088827028400842d1a79252fc168440381363faa1e3c09b1f6d0ef69a0897304050e1680b92631f6d0c0e2a08bf685a3013c98980cb81964b4c89640cb81963c240518f66819702a406542918a16143c8094283807a153c5ce427b9fd602648584231824e53c2104c291240104560db811481ff13c407f41d3824e53c40b841bf859209ea077c4e7097a0822027c04f05a2013c8ea8231094606fc99b80ee837f5e4c027c3bd009e06fc032c03700c906fe95a84a3046203bcaa782370606013e9e4804f0462128c95a80ef8fde4b7406fc0ab0021013e335874b0d861b4c0278dff2d7a074c02786d31bfe1d2c36180ef009e12f41c296bd04621d2c1e38039023a060406f8fc31e0a3fdc2cd802f02b24bac5f380e10a5e14f40df40df8462013cb5e8385078e00e411b84bd0da637fc3a580a92f5e297c06f858d08260cac22e8d6081bf02a40c0811d00725af43698dff0e96297c14192eb080616342098f1501c2037c309845d19c236042c284052f1210fc6b743c7878e02a47e18ff7075e49621e3c4bd09ca5ebc77e8eff006608241198471078d0e16b5e86d31bfe1d2c36183850855104e0548412856f14dc2b141d3aa9603be29395292b89013e33582310e961b0c9e4804f0072047423981811fea38947858e291fd6400c7e482af005e13c4b18901702b2166c03e889f238a297c14192eb203e406407086152651013e9e4866b0462074c02790031eee448482e910922be425c29393e525565d2c1578e951aed013e11893c903a60adcb898ff51e16388c7f58fb7202e0abc07792631136227444f88b3238a013a0e9c74b0d8659ccaf681d3055a11f429392ab032a111a23ece251c520dc2239c0390a4e0144955952904ba29ec97041d39bda074c785423184620b442398231052a128c0509361002111ce11891d5052a4d8417142938142116a118c29304620284251845ba6260042149c2310946028400896bd0462128c0508011013a028c3698dff011208dc7ab829306063cca149c0890cd6552c01a80a3013a08dc25180a100221b4c6ff874b0d860a4cb5883af1e3a116c1418f6c88b7128c0508011013a028c1d78f1d023a00e40c0859b09ca12f404482370c260e940b8858d25d611740709789043614f421f85852b061f8c6b743af89ca12f4239823308e20bee30f81708527022411b84a3014200443698dff06e108c614983af2a120a4c1d782d506220d5c3a5829b06aa0d3c22d82fb08fa37c4118447d86220d5c04c8e7b2e490ebe9e482e285271d2c14982f7075d10e62d990f88527) (q (ReplayFast.packedGroup 6 0x17c01f805901ba04968718f91014a44ea06ec05f007e0374082c0a701563db206ec05900be00fc7a780a9218501ee27f881105aa3bbca31832880bf542401f807b00be3e4404c82f52031017e01f807b01ba017a078c0a11e1d0376053807b80b200fc7a790e3013a0bd47ee405f81420bd4787403f94ca016441b8641007e187402f804f00f6037409288170a2e04142818ec705be176c6d98b450e7244e4078904e820b017c01f8059106e190403d804f01ba049440b861d020a049428b88170c3a1ce489c82c91ed202647fa85bb02be01cc2cc91ef09b625b4266894900a2504c2fb41258c3a013c8bd913f25be16640278ec720d6057416283bc81bb187441b912122ca1ce422688170ac501ee02c88370c8200fc30e805f009e0b5403d8125102e0374a848f9481bb205c06e4125906e158c6d984412462580c2488bbb069901eea84807a810b5a7c267407b80f6016441b8641007e187402f804f033e0494103820b1f1e4654b978e5310663ce40a980848417187441b804f04164654b978e53106642740a880848417187441b804f02be46547298833010b021460342078a2e0c441ab82d5106e190430e804f0d92465441982071be23e3c7858599033a31342fb81cf12f610e40ba896f23de3c8a103c8371066190430e8099202e057c60391b705360aa41f38354824b013c092419f902e04967ca80dd81320bd480e407b85aa016441b8641007e187402f804f22ca457c40b851700f6140c76385db20ba0574b8c8c0702f2425a042c3e707ea12346db407b85ea10ba01fc05900be4334532804f21ce205c41b82230c8200fc85f87390ace36ca01fd0e10b3220dc3208223009e439c28b881700f6140c16b85db168a0b5c2818675010a00fc0a684db207101ee02790e7102e0bd416a88370c82088c43582d51e96013c94f8d0500f6594414d8c0704f632d41fc822f1a7d017e02f80ab024a205c02c80dd00be1d0c30c8837009e067c2cb8640833f140c41b819e824b016406e805f024a079e0088141806e2772092c04f0243028c7f040dd80be01640558777002203740bd95c881bb0c44043405f94ca017a032cf0701423d1a02fc05f0c32016441b804f0c82048403282f501ba04940a0419f9b660b7c2ed4125902e04166d98563106610fc0f38c4880cb186441b8105102e36cc2b18833253e580c21f8c4903ce3a1c7a28fd300ca0512082c1050249048602c805f009e1cdc090819b85ea05069e48f7082431cdc0908125841e3ff2090c737020b5424bce40f182ba152206ec777002239acae4405f94ca186402c8837009e190402f88170e6e36cc2b1883327664a7c41692312c060e6c1cc8417087e353c3b987711b6234bc624835b01ba475c00885770d32112c0cd81991b4e36b4b0287af04c25a6a06ec0791d0e021a02fc059009e037417a805e81bb016402780a70a69017e05390c680b329942ad838b00b2156c02f916122ee427c74a917709da013c8c08ee51dc620dcb5e8f91005e05641e0913b0e721b24164813b11ee20cc06e91a501e24454157807d177a344c44f8181107a47148dd906681e33b94771810481bb0b24b5e8f9102b20f0489d80dd222a0abc5de85810302419a06ed6bd1f2205647728e31079e4b540a0906680bf01642ad96bd00be3e6479e8f7b0c3e037492e8f2681bb08ccb6e96471f0d017e054855b2d7a0fac3698dff00b203c406e850d07821b24164813b2286449475d84a9211e23dc2cd8159234a017c2e382030a7a0484829405f9d7647144aa8531097a4d849858a7b25d6017c898410580a20b2447b86c9027638c411091f1024a00ec13493af2cb63ac206ec0590ab6013c06e40f180b2156c027873701bb0bd48a6405994ca0b940cf80f109d6156cb5e8ded1be214e4b5e8df1106e10d46f68739102e013c36482c9027620cc6898db3041a3064606820b059223dc364813b234a11a410383a301ba4ebc02c81051d6215e45d942e589d6067c078855b0e72205c41b804f06561b24164813b1066344c15791131c620ec460c82e5041a36ca195c739102e20dc02786150d920b2409d88331b66344c106856a85cb0f9c1fa8d7310ae370a106c20d04170cac6b94201adaa4c820cfc0f1033e0d5c2a38eaf06e1067e078855b2d7a067c1e08f68833f156c0cf835701e200bc1e08eaf095244e42cc85392116056492e9651209e43fc2c085412d4e0ef405982350415067e078855b07824482078c4eb102e156c41b804f0c321cdc0cf820105ca20cc9d9882d2c060e6c20b81b90ee61f348eb85770c7603c2172c41d0403156c41b804f070e0802078c8370ac6353c6978c491b4e11241ad82e50f5e03c444842018402067c27586d31bfe156c2bd8de70ad915ee39b8817097a362a2b6c737102e02a430c8db30ada3e146f4812700a25a2403792eb1e420a7453d85412dbe367c9e192fa8adb145c02e85212d9e024c33f82e10e3627dc25a89af032a15944be85f8883b5c3c27542018ab620dc0278387033e13ac39b86190da637fc40b855b1b6602a440b96bd1bca0b2429c8d13065635cc1068c1924ba32620cfc55b106e013c1c3856d033e13ac2ad8737102e049c5bf86191b661b4c6ff96bd0402306420e8de126c229ec6c589f7097a3d9a20ec737102e0ec603d82c91a2508060ec8201041a) (ReplayFast.packedGroup 6 0x4420c5c18b00fe0034b4e81a687031af400f418b801a01fc97f818b09810d6601d81270f8a4e3400e810283170dbc03fc2df00fe062c8b18191815602a405190d31efa379c804418b801a01fc0c8818b066f02ac3bc431b8c9a11f20b3c05502cd03ae093863f26a204643e294f7171615bc18d80ea86530b14011431b824e18fc5c587c5023252fcae1828b253206041944191801a01fc80d818b013e43920c5cf89001a01fca9f40eb87020b149be802280ff01fc0c582df01d60fe401b80ab014600444ee8fd4831701fc075818b0156568cbca80108317062c006807f01d602ac7c497b0831701fc3a0800d07f2037c02b94bf0156028caf38fd11f5a3f8415886530d7a4d62081c5950206164a03fc0eb05be01fc7c4808520063b3476780372db259da042c09f219901fe075800d00fe405c04f8f8921c101fe04283f9001a03ac0218359006e027c874829505b226fc03f903902f2133c2f28e6926f102161fc8043001a03ac01b818b1c4a38a47f582b103221cd419b901d0d9a5a7c1638085039e01fc61383e70635062e0068037013e11ec329969f058e133c2f2807f26f2062c81c43f99f1203aa1b6c9d92cfe011426993f086b338a471283590e6a107c80e436182465aba1accfd90c2e5a7c04281cf1f92054cb6e8b8d03163eda162c88b086622020c8cfeb05620b1cb4f808507f1040e29b810281d703ac23582df008606440548f811ef2184c055954b0022049cb768f5905621d0431f81271a020b14a78419181d61d04021846b08fe003405480a304b2032c043823709165ebc25e86130b323e9c4a8863f125e2cf4b2493bb09a23c0caa080451e2503ae235804301d600342088f8f034e5e4c2cc800d1e16146403a8f5d03223e547ae8653001a069c0938f970c7e37c46f6836d06c254b41ac8101265a084c791814d06051046075800d08d60b7cb94804305660964065810f013608dc80f9017092a104444d934325723eda208c09b202e166480f807327c6104480e4495801a026c80b85990196144411b8259056601cc2488feb0ca606441c2901d023a014c02a801d001a2fb498d92bb251605ac93e40eb88d60b7cb9480431eee457c8b3915700e60acc2cc954b021e03ac884802d091a226c9a195eb20ba056484b8471035e5e22246c59927c64ad48b240eba2ae0acc0398ecf01d645949f1889b26865a2482e446b85be010c235850b0e8202ac05480a3021a123400696b10916184c2cc93bd0c7e00ec59e8f03032252fc789448d815202ac086850b2a963de4309852129c63cd44fb81950b32572cb44897b2f223c7a235c2df0086015c2358105091a00340d384911eba3c2cbd780750a3216640c894bf1f29124604d8feb0ca64cb41c2448d84b2015cb948f771d9e552c087852113ee538cbb18195036a425c94492e320b911ae01d846b001a1252235c03b13ba552a225d5c30d3e4a8a194c889276e10fc10a42df85be112c19490c901bd112e20b82df86520b7c06f82df065253e404343d3891e028c1e942df865248e49df803d024e096411b848b26c20b7cbc641f18c3607c2224d5730bea475a117c1270c7e54b43e2822e88831334b1b442fa47254fa213d2db27e107de3fc81f6812f18f44048096883b13dc2798f8e86b70d6c7c7441789fa101eb1b940526690fe60e78c3087bf4cd41e0c4cd0763018cac7436d8fc60db21c8d1af28ba5a844d243299c320ca2130c4fd007a503c3e292e700a24b5cbc6828b284a161c66482608717018c84a438386b201a21adc09b202d0d361cd858c86530ca49df834c845f18fc01e84b70516015c3db857506d64a64130940f099a08ba1a6c329024e0d34bc6835980a64d8414e828b024e096411b931b069213021a6d23906510cae44d9342865300f41ac825900c60144ac7806900d6133408d9335281e1274a2c86ab0b0e33241308f97014a43a2130c8211111041615882b31eb9010e0218261020a034c04e8f6d006e0284ad290c2820b010c1308e191eda041491c809d1ff1098602182610152028c1948f8904f50ca602182612192028c054838285cb15e42be8b7a85bf1634145805306910b5e7b6809d1ff248e40694119823215d49a842c588e210249dc427b9ef600347874261808609840558daa84c30034021826101564342130c04329f2037a082c105218502be31c80ae845f1f142598c11254615bc349868b0ff2222c22f846b0949010e8c1804322c209ec11792ff04c109ee8bf827b045e44ec162918122ee458416b979322290b5e35e87350562194c00f93590a7a4e2483342c59dca3b8ca5f84072a2509ee1309160824b2fb49854043a306010c942812509f23b9477193350cbe19bc9868286808745fc13d90c922ee44ec871804309fa13cc7728ee3255e4cd488a92e70c9a0ac429e809f23be40640a68051212a4b5c034972b230209dc0839067235e00c446e427ba2ee049413d918122fe1af489d87351f220acc7728ee3007a026c80c96890722419c26681612e62127a13dc27b22750986006901904c244ea141c11d084d09ee7c8809b256a4062130c09b1f2108be89d9161001a406404f90e2841f1ff4103420d8cd6017a105c4fb266a501489542078506198c1ef419f833e029c04e82f51fc1067e7a980a1079503760aa8f9d02ae3d0202fd3c9007f))))) (q (q (q (ReplayFast.packedGroup 6 0x11c431b811e82f7428ca41906a82cf05bc10b41038206059c0b8836f2271059e081817b012e51240da8f931f2e3e3c98f8f771f2a1af439a81270f8a53dc29e801f02ce3d720dac103012e4f9460f809b06de405a0b3d38d052a059a081c09727ca040c0bd80970c6a512409393e5046206d489e913f225a3fd4279848103023b9c238904f2116166c1b288cf2a2e4e1a0dac23102f6025c31a9449024e4f940c08ee708e206d47c98f0b1f063e5479c84f30d7a013428a82e7090209fc4539517011906d61e384e7036a4d0c159953e836b54fc45089b31352226c27a80732a3a1f8c443881522ea403c7e4859b27c505ee04b93e50696040a07bc52304be0cfc36681150c6a0b6c093818104d605fc15380f7044e0a94aae846906ea48fc0bd978082ff0dec17140f7830209ac291825f067e1b3408a863505b60a9c1138bed01ee0a7caae846906ea48fc207817b8c020fbc40940f78a46097c36686350d9e4b2c39583e501ee48fa04bc0432d7a025a08cc05102f63cda081c4c102e1025e021866b0206025c0b881191f2e382c7048dfb091504660548ef71dea026c6fd901e812f040c02b8043009e04640bf932d012d05fe3e281270c7e2e2c4028881058a20d43ba968e82935c5c0aa92588207010c02786d31256040c6ff814902e205fc7c08fa51f56382c7c684e50e7612f4245936124ba0e1c53d8f2d187a184431d85312a223e7a0bfc14902e202a4081414989c2010a081c04302063bdc7cb8ef506e2459c77a8ef7230605c4093917d0b320524836809b203e014499b93612982446c53d82af012205b62c084d90c22084cbc282188293497460f4103824e013c08184ff0c7e0a1c23881890b4e26ecb844103809e0e6404bc63f024e1f1496682850eca1e741628e3680ff114480b4043812e01fc02181710292040c862816d227a0d5c05082091ff505b689e80a1068d040e97f8103227a4514893816d2a2a44ca0b6c61302da4244119905502fe08c20b6c16d0461052603f8097227a3dbcb74807f012e07fc7b792392a79025e0da931f0392010c0da8097029201fc0b8841706ae07dc104d1d123be014413092e72f1a1ec43d98587081222020fbc011014213a48ef814d09fa3fdc97393930a7a3ec49ce896d2346502cb4f8fc2839306d498f814900fe06d404b8043217e44e427991df029a13f497393930a7a413c9ce896d2346502ca2841b5808601fc0b88097029206d40e481f704120504050861b1fee511c31c81cf1f860664624852d18750826b4e90c0839307dc28584e900220824006911f224612040c6904b00a2511c84396a50d7a0722104c1f70022186c0508ff71fe60efca238639039e3f0c0cc8c3a83ef5a7489c41c9a56644a20dac097036a0504021807f012e05240da81c90c2616640b881f701423fc402b87ed1f6205741de8653234e3f920fbc3571cd642ec7e9847f00ea00dc02b87ed206615040fb90c72a4224b4a2b823a83ef015c034812b0a3e035c12284c3295e15bc22f81f68393166485f91210c2e1fb4827815d077a194cbca90fe836b13cc0218149012e01fc0da850b00220724006911f09024ad489486bd2d3e421cb52925d209507260a481b50022010c04b807f01423fc47f983bf288a5acc7d841b58292025c03f80432242003485f8ff5033a185cb4f908b2dba5acc827414980fe05c407580968207105c01b863f024e4d848c994c10d56040a075c1850461025e03f804305be025c0758f450c3637841ab8087001a3d94a7c8f67007a021c028978d076242540358107099a052499a849d0d3e161cbb382e51b5a129c6d340eb812e0b7c03f8357021e00f40d384570a420ec204bc07f02e206d49df835700ae03acaad8097045e5da20dac04300fe05c416f81b5039253bc7b541c985be010c03f8171036a3d9c1ab81c91eca378404241c9801a3c1403a8561073249620dac36f036a48e41ab8237010906d627481b50fda06e400689f7039206bc82581952d2e4a2484341b9813a01cc274850b2a963fdc92c847f0b32184c0b085410b02171c36c9432836b02741cc847109d20d5c31f812704623bac10c816f032a0fe40068051036a06e4825908725125a5c01d820887f3552c0658ff7077e496497c8fc2873304740c094f085bf01fc02182df1ed2043c98f91390b32069ca7c912d007a42fc7b484f700e63abc1ab83b1212a133489f849d27c614f44b68eda872713dc44d896d2bd6172c15a853d0c1a43fa08fc11f0302086a16fc07f1ed205c402182df1d5e0d5c04242dfa24200347fa836f224244e4118847f09ee05340c0816f209e422c22a86d925c908be26684d7050d062e3da84b8810b00f42c683990736049c117834880ff0b7c03f818b010a32448b192ff2b71079e0548f7c803300ec00c410d89b24fc2042c08500fe0e4c08692ff0156079a086c085031601fc16f80ab015204341b78f80872702140c5807f05be0e4c97f80ab01463f521c9c18b05be552a042c07f2d3a0b7c0c5804300fe459c04290030726043c7bb4393a5fe5ca47bb82b325fe3ddc31e818908e247b410b905d032a06bc9449096810b0b7c0c5808501120b7c0c5807f25fe552a0c5c18b2d3a01fa0c5c18b001a021c0c5807f001a53bc2454187a47e586c1c98187090d0f9e6028bfd0bd23062088d30f0ab2) (ReplayFast.packedGroup 6 0x124c3f195592d610186054804480b702a4b5840459f120184022904f1ed2448489e8eaf04de008c02d8731227e021415a810c810b44f4a398ff5020644e431d8189024e13bc757826f26c2498410d828b022a06b40db845480b7018489e91211ed20114827810322723abc1378085055a0ad487f8221007618ec0c4812724c2086c136845d00b60452042c061227a4484a398f69008a413c08191390c7606240938eaf04de02143f191030a7a53649b09261043643fc14583c5022a06b40a4408580c244f489080451ed2413c08180852271043620f90fe8207049c0b0854122aa03f6a6c90fe808b0184011811d007244847b4913d28e63abc137804501ee1cc4077913e81ef03dc11c913881ef060408e80390fd201fc04b90fe808b04740c0817f1d5e09bc15682b521fe088414181ed008a02ec21340efa9822fb42c640619f12018203fc653098e269497589312bd20382030c06100fe04f480d407f80c203bc0119729056601fc0c4823901ee18ec093800d27ca520482e909722c25c9c93040f78e7e0acc11c81890c763894714900301ee1f8c881853d01fa4bcc602915510ae3fac5f0845d039503f6881853d031218ec09385a92cce134c07e95891fd503f6ad38e291c4a007c35e901d04360f74234955d17e103de7db8085831218ec0eb407f80c203bc15980230e7e5ca4282807f00724ef4042407f804603dc03f800d27ca12c48af905d212e1fa4299407fa006405c7db8fc925e601fc3f4859b18364d0a07bc127004605bc07b800d22be417408196a881ef38947149003070a194c2128fea810b0acc011873f00e6049c0c0817f010a03dc00693e522be425c8ab91610fd2056424695d281ef20dc80190171f9200bc3f481592b02467c60b86150d7a204c80c833f20390216a41934f1daa106c8019017203214f40428fea81df09f47854061811254fc077944900ae01d404480232e521cfc07b809b1bda37c47bb8f9108fe1464088863b031207ac79c85a101fa1f8c881854d00c23e5417386bd040101860c4863b2892015c28f926b048a01840c38575022903f6a2480230e7e015c09381f7055a041401d89e9044212dc07e84b501ae04320fbcf911e7216847918ded285205ac7ca82150a3e49ac366927d090e12220f5c12725d6576a088cf910a323ddc23f8f232e5201d441b84351f1e1fa42a08599290e1af43478f9481ef1fb4077c0892a7e03dc04d80ef1f06145401180752e523ddc08881891bda18d40938213036e06f40c141d7824e06ce0b5821a822311fc791873f1f1e1fa42a081111dce3ce4606859b0db2508a088cf8f08fe3c8c6f88ded0c6a049c0888f39181a166c18194290ca63e5420f8f5c822306cc0b7816b0429040e3f4816a81ef008c39f80ef0c6a178c09381d9018603dc2db84bb022204145b78d010c4e042207bc0ef2906008cb94863500ea141404d8df11e723ddc7c78f830b3611fc3f4851501ee3e54a14811f020a11741b3828281df0224a9f810301de022409380230e7e07ac229809b1e723ddc7c78f911f0602cc31d81890342498410d927d0862586c0eb816b0fc6440c29e85570a9a07dc0198df11bda4b6c1048b6f018a331c1f18d7106f90826026847f00ea526c1608f5d28ae24b4452888d068654da0fbc12704363e4439f883723422ef41f382e129364a7ca6092ac83af041401d822103ad07ae077816f013637b47c7863b0b520c2c93095a70307049c0f5936082d705ac1ff83fb16de2ef40628cc682d72df46888c17018a0fdc6a0410381de040c04d8f8e820700e4093818281df0224a9f8103024e008c0b594d901dd05ae0118103024e16dc044883708a6552c04d8f91086a16641de865302c753647ae41038046040c39f809b1f25040e044953f0112049c011810302c60534aa5809b1f224ae401c81051eba194c3a4853d26ed058e74a87e90b6e0fac03a80892a96032c04d8f391f224afc0d0896d114a468c9f19537268e3e541708317079e4a9443d86531eb9040e3f480c30b6e049c41b81d9025a3b540b5855f0206305c5be809b021222ec46881628207167440940ef820a03bc0b08f771f223d742a0808481df026c7914097824e4e3400d8282810b194c3a440239f1207dc08180ef012e4f940119259046e05c41379449019608240428f6484134f947828033074907de04b93e501de08dc0b8863704de049c0fb803d26c25e34975826300a64aec94c81bd26361f24b8583c883ef025c9f2810301de5124065812724b205c431b954b036a008c04e809727ca05c47e183af06de3fda077c09727ca08dc011848b2a9e021407741c98b3602cc9c392f70b96033406884590756245c45e94c481df008c04b93e50916025c01180ef27ca02a41b796b081df008c04b93e50916025ca24802302064f9405480a32a96550406580331dce11c40778efe836b06cc11e411588d211741d141038046025c9f281b50915008e7c48103004613840b84023812e040cb39809703ee3e5c31b81031be237b44038471110e207c103809703ee3e5c08186371be237b40939449039200e408a85510f8a53dc2af82090fee49343bd86af00461a341a442098f8a4ee4162930b0719072609386371be237b43e284dd03920a120bdd17b02b205ea0fbc09727ca307c2708102839320043348328836b)) (q (ReplayFast.packedGroup 6 0x7c022805107d6001cb448753070e11fc3978127271a4d8435686a901523e146fb8df31e4a3e647ce8f9f1ebe12f440b8bf9162e361c6c68b7912a2253c32a8651077224bc0a387bd2a66108c4e4404580460374011800d003e01141f5800727ca5a243a9872f009e016c0338047024e4d8497594c10d520182033cfa51e4e01647c34061853a0a2c9f2804f00b60184b88859900ce35fc25e8de9012f0b241c486c900ab0154154406780a23cb46e88f21102e4a3425e925f2dbe1594a0b405b9f163e8c79584bd2a223e9a022c0a9003d008ea9a801f00b6008c1f5801f000e1cbc05480a32a8215040338f13024e53649b08f0329820e04022953e80cf1cbca5f874f1e12122c28484bd0c3e35fa030c61f095d008e00f805b07d6007c05480a30302047401c80070e5e4ef4a788f090916142425e80970c3e4bac781853101c200d4bad401f9f12001c00f802300ce018400388371d9e011cae2875a80cf54d4011c00700460034030c6c90712011c093936124ba530435686a905920aa402a87b70ec61dbca804055853a0a2c53d93af2cb659e2011d79300463e3c00f83eb0aa63d7401a8df1000e20dc0238f930eb61fa4082865326f626944d38931238a12649a081270a7a3c8c76a803900aa3ce407280e10b360534033945280474d8409394c100465e4c00f953f00c203a404d8feb0ca60e12074c007106e049c3ad80470072031611b80ee80c304141579116803f001c00f80610ea6459a030c01f000e018406240dd800e011c08c406180c24f9400f8127000e011c3a996ed24ba4d84a60917d1dee460c88d906d14f61664157816d255503163a98f9680c3007c00387530981007e1f58007008e031400f916322ca457c7bb82b30d7a01cca9a93e5023249748b0915720ba58f4195401f800e03143ad94f7024e14f439780611f263e5435e801f02c50186a39812700c2015c9c6953f28e604142484061a8e6001c062875b29ee18fc093853d0e5e018406e803b07050376a9d81b50806007c8aa86bd01ba05ea030d473000e1d6c31f835900c1031695a84c10e9e001a030d53f2a6a026c24a90188047013c0224007804648e4003802309f600f41a0954f046e1b24164820f0e05016625e95968047001c011805927ca154a022c6c90a95001e00390c9008a10bc0034045af26001c8648007263e001c9df8061008a001c91c81a9008a03147b38127000e018497594c1008a48e424080231ed61fa430f8de109d209bc01e858d2cba3ccc2cd80e924b223642e48bed12da3a147b840c5800e48e4093802300c213a4022826f007a0ad4016809d046e4bac7fb861f0fd21634b2e94e71f85018602280070046018407f931f018903fe39894bf227d0316011804521fe3da4030913900ae0ad4a5f932d227e413c35e81aa80c3001c98f8127000e011489692eb2982008c89c87e91ed213dc03990ff005a3abc137803d0b1a597484581590b360e4c9f18bed227d0116022800724720184aaa8007024e0ac49c580c48197143c2858f0e818b008c03080072472049c02284e9007a0f4c3f48259014608dc065978d29824bac240850900a65164b2e8eff00ee166ca148bed1e2502de2878f0880c302a402240558042005405b8124808b0414011873f000e07640939239263e01145bb8ce106b61cfc3f48d8908120ffc20283f317ce35841b98d3b1a86111406281091e4622e40ac891307a10116003931f24720d6c011873f020a001c98f87e9083a48e402280610c2218d402a814d02de3a540b285c91e163ce47c8896d016616e202ac007024e5e3402a94c126c248e401e816b0422096411b829d0b1a09a421b80d50555018609381b3000e008c41b9361053a049cbc68055298200f4030840907ea10041268465054501869b0829d024e2e2cbc68055298200f4688825929360ff406a846505550116011873f020a001c3f48127091e07642628941118624f4489810916de2df420483ff080a0fcc5b68b7506e62dc42228f2302b20f42003cf89000e07fcbc9800700c23d94b4b8ea3008a008c39e84e904de02747f893e501a6046492e95c5223e412c89484810d7a07740d590872da6448a030d473008a008c39e8007106e049c0308f051eae194c9b094c101fe02147b39449297e1fb416b8f7124b2205c35e8103055a4fc426c87db25461a7c6dc4103824e4bac7ab865308fe13a4375935913423dac18695db1e6503fe329873d0c2218642958f6d23863614a24892d0d563d9c49c956f0b250186093947308fe0114011873d09d2001c04e8fe5056a194c9758061010a032ca2494bf0fda034c7fe925903721af40ee95db1f8502162748509097a597cb244061813a51cc011861f0c3214ac7fb82d701fe08e41ca9258800f001c02281e72f52001e00380611bca378c02280230e8620dc0518f0707c24f942858619023257149b08f751efe0e1c53d84810d7a205c5b096df1b660b8431d853b1ef1001e030947308fe011427480230e86049c0038057289252fc9c6971101464d849de87ed25d63c0c13d8f1304ee00a477e82b10ca61af41c893590b425ac4aed8efe800f049ca6c806128e6011427480230e86028c06593611e06142425e82770562194c91e91bd1b0a02143f480070d5624ecb5884ad0aca11da042c4e90e86268c49784c726f6) (q (ReplayFast.packedGroup 6 0x20c156944901ae004405580a11fe63f941df8dd48387035c0e190bb014608147ea41c381ae02ac05082051fe106f607c80ef037906de07c81b901f206da0dec1b7037300340d341b781ae3d1c0bdc0d7010e02ac0ea40efaa0a03e40cf80ef05ea102ca2480f9022f0bd400881170e660b3414684e9085612f44fa82dd0c4a14c44a8892f0486050c01984970c9a3982077c0f9033e03e4a2482f500ca0a6c3998777002230ac050842b010a3734312807105ba046c2378809279603ba0b6c2f500cb035c032411781ae300207cc0d7254e007a06bc17b01f2035c0038777022e013c0b6801101563afc7648ffa82f7035c003816d02f506cea24971482f7035c0bd80d7000e004405581b3036e4ad408b41b7a3be05348e882ad01f2035c0038777022e013c70d931f23263fdc32691071ff2037443d816b02e106ce06b8007002202ac07c80d7000e1ddc08b803d07163c1207cc0a101f1060e2f7945881f3035c003816d0021035e08b91b3003a06cc1eb80d70a3e49ac951938b267603e414b919681af035c0c1845681af06dc08b80d70aea015c07483d703864cec0dbd35307ae0bd408b81b7023606e46e681bd038706cc14441bd85ea4d4c6e683d72df62f920dcc183082506de08b81b5a98246ca0d9c2bb07b24cfa0c1c3a9022d05ee003816d08ad045e98f817b022e0bd400380110366060c0559146830719ac0c141ad8492081a0c1c1b302f6045c17a80070022060cbe580ab181e3ad48a2873305ea001c00880ab2e5a06b4b6180c0836706cc08b82f502f6001c00880ab014e38647b841ad89fa014401e933500d601a40d692e68367045c17a80072e5a014401e81b328d6018c36482c911ee04ecb8f41ab83563db20d9c1831c3205ec08b82f5000e004405380ab068a3dbc39982f5000e5cb4028803d00d601a41d884cd266a12740d6c5870d3e1aa42be8da71b02129c6d641aba86a3cca0c1c17b022e0bd40038011014e05ec08b8e1905ea001cb558010822f06ac0c181ad1c56045a0d6c09d219237e408bc117000d06ae0c1817b0022028400880ab014e3fdc9a98c0e835351ac0d341838cd6060a0c3c20728221ff40e14117824e061c08b418382f6060c0c5c01103134c4c0034187a98259620c1c17b030602ac0508ffb1ffa3fcc24081d9034e474415684fd23be028405593350c9a1b540bc8fc283074d4c05380a103b200f414d8dcd04950606233970082f700f49c5816f2eda5014220416f80ae4db20b6d4f9082e021a0b5c74f00850476291811c80bb09542d4805c82c7202423787590f8a18e416293b6829301d435e929d1ccd04f6312919a826b24b49a04125a64e086208ec8230e9e1c9a073c0e707ba549a08ac50f0a16034a088c757100a5cf431c870328c62fac2eb8649085104363aa805e82131d5c40282b6820b50ec0084103af321052080c0b3034204d4b908e6681ff155427c940f27e6126a07ec759079903de9d9840c81df1d643178475045903a63db818a818b201c06240e186763d3c30c8f5481bb1cbc39e8042818b1d5c255409782c20574780407fa31a50649fe40679fbe013c7f0405d8a4201742ba8571088d018615f824080b7137ca6a405585921b2414c40458442384c1b64029816600cc2cd8153077a4d049bc81e523d1008e1bc837723c250dcacd8e030745001e0118029003e19ac00380450eb500a631b847127ca007c864803d000e011c11b858d038a06f4af288270432133418f86088047007c09380230cd600f400380470052011600f92392192001c093803d008e0312014c75b29ee18fca96854f17160d342bb4023803e00f400384b70d461aa495184cd2669007e00f802300c201147518007008e049c9b094c10d52025a011c0612792019c030804f008a4f94028801f000e011c3978127004601fcb44875326c201a40b886ad0d5200a425480551ee23d9c02d8f6a80ab049ca60936127ca5b1c27280550a6225444ab892f1366562c29e85910aca1edc53d96df05c203749dd91472286205c264932081bb414482b90530b32205c92f4055a7ca12f48978ea9209a0154898407f81ba0112033c01f1ed2007c00380610ea605c40229689209e4f9489d8eaf008e049c0119361227212a4a6086a900ab29ec2cc858125560ab426c813b00a9018600f804528e63a8c0038047024e57149b080610eb501160228f892a9501167c4804480b712f402c94971e3a4bac4a8803903025d6407040458aa6008c022801f000e1cbc093805b1e0a3dbc7b594d91eae194c0338f67297e51243f6875b1eda3c7411886130b3205341de4067806a0e9417d808480b7049ca6c8127008a007c003872f013a0d1c7fb8fe5056a194c9318fb100720604118837f00fd0116011801f22723da409380fd003e44f4003872f078a0ad4931904f01ee06040e9401f803e008e31d8127000e011c0c49261043611749b0818302022e3a00fcf89003e011401180a91ef1008e0118007008e0464022802300a2022400f8007008e1cbcb4480a91bca0f847ba8f1f0a16184c2cc805b009e1d4c7bf8f81102e0e2436482c911ee469403480172c720aa417082a1119a232c46389b312aa25ec38d9497094e17ca02dc007008e016c3ad8de5008e049c9b080618c7e29eca45405b9bca5712022c02301ba008c006804f27ca) (ReplayFast.packedGroup 6 0x1747b340d38102027417a80512bce034c25e8f6d000e3d14272800d01de25448b6872f14c903be78e80071e8a0034463940b064e3cca04ec00d09fe00fc3698dff009e035c6e68f050eaa0a6c02f8f1523820cc440286390222153404e852904cd0206069800d0da637fc0279449010218b40e8803f001a3c147848f150eaa4c4c25e80250e6e18946c040e180720ec206ec03f000e3f4a055c0ab05ea001c006804f002205047a9405daae6148417a800700ba0032069c5b7001a034c17a93c907a9034e01f800d01ae3fc4a848f068197003427f82f5007e042428e9024814700340278007218d02863ab947e807f028401f409d97d600343698dff05361f1438e888b058a1a4ca128bf4807f027401f4087844a04d201fc0a3007e034c0448086807f032c0698011001a1b4c6ff80d72a1237647a38f4f01ba3d340f8859905361d54ae1803f1e323d549ea96e50bca1934334865d077a5a2c0a6831281bb0034a8480d709fe1d5401f81091ea9032ea24818a81474f24006c00d014651cc0658311000e0cda065c0cb014e032c0519473001a03740508ffa81bb032c0519473001a028478880dd01c200dc17786211f9a08cc283901481c33c44ba08fba81bb3c44a8290208197028ca3980dd001a078c98980ca81bb032c0519473001a037401b81f305a60bbcba095b721da337c2f2903d1fbe00440a680b30a825124a0f90f281bb00349898f508197003400390c48147003406b80a31efa02a406b800d01463df404e82ea8147035c006819101ae003417595c101ae003401b95a9224d003600680a7001a034c06b810f001a032c069801100ae51cc05180dd234e3f4206ec0d30022015c3478fe10e661af414d95c31f5a51247ee847f09d20ad4329935903ba276c7ed85e5029a060a065c0cb01520032069c0d701a5032e00680d70146029c06580d3a626007a065c0d721760bd47ea40a3813a003204bd4032bb65744178801513e2190a042c63906b90036006809705864eac26992ed052a4adc1f69356801b003406580dd000e025c05180ef010a02ac06b8011297e05047ea8fdb1fa23f8423f865305621af41c086d526b214f42f281731f59021607780a3001a032c06e8007012e035c08a80c101a6038407880f928e602143298ff71fe6166402b847d2bce3ec207cc0f101ae3fc407c92b5225103e627486bd01ae050488f84811d46001c3bb80372b1e4974266904b262a5a940bc908681e3001c00881411fa5038606b82fd28e63f92051c0cb01c203bc0508075000e0044a5f80a3000e004402b84e901ae42ec86390ab218211fc35e8653283624b4af39341206503beb4e809681c3003406580a1011203ba065c0970116032c00682f5012e00dc283829101e2045c98980110c3607cc169974119be05340708fe920223ed4329852e81c35d04177803703e6186c14d82f5097a04f4b24808501f224b4397873d23460384a058fbc827b0bd41db81431f5d045e14d82f501ae4c4c08b88792015045e01b85070022035c17a9001090213a435e835f1f665a941778fc481e30bd401b850705220a6c06b90070776404cb2484bd1262254c9898011027a40943ac80e185a65bfa065c097006e141c149409782da51cc05b816d28e60034188829b06ae038407880970142373416680cb07961d448d3818106a9032e050861b03b2032cbca87091e1212f40cf811725722544786950f1df9025e07080f10c360a6c0b69473001a05247818097079652fc3a88f09010a1cf41298f14812f194c30d81d90536032c23f84e90d7a1ccc0428f0900ae47ec77e96a51dfe06e47868599012e0ef20a4c0a101c103c6070800d02da51cc078402382ea008a09ac69305e209d2070d31300225e549898011297e3d4c35e816d28e63c0403a8057001a05ec14d847f09d23d0c32991fb1e3203847a6941b02690386989816d001a51cc065817b002252fc7a98f0108fe13a40b180e11eaa05242f281b982fa060e14d80712efe046c17f9488829316840a4417ba6263d3a0b6c0d703123d1c0bd818902d903be0038daa81bf0c4405b40658622001c06f400d81de019400381c5289200440dc80ab289200340de80072892004401b84e90142386c7f984bd03063f9414a92b929b246c47d881070a8205740e683692561060e0039449002218843bb80850e5e1cf40b887c509ba18cc0c141b980ca001c0dc81c5800e512400880ab000e5124008877701ae3d9475180a12d863fc20dec007002202847fb40b7800e069a032c065011602dc032414385ea5b6c05082ef1f8103e68e1893112a600dc283829b05ea3f1c1698509010a04f439796ff1f9d00a62a08028816f00dc14d831106ae035ca75813880cb0bd4077806501f2303ca248011068a028421584bd016e3c0c1af89f502860b743f485cc816f12f417a91c31262254c0cf94bf002202dc0de419f85ea13a40cf840b1ad902de28480b683871d8c3b6867d0d61019617a80f900c906de2368efa81f30c441ab846081df03bc07c850104b503e60db950501f24cc407740f981de03e4a24816d05ea0044615801105ea10ac28484bd2c9224c44a981bd837a04f6274813c837b5bbc16e40ef81f203bc0de81c3038a00340e58121815604820e5d0c7014207ea0e2c0d721aa02ac89441c3a436070c0068501006e)))) (q (q (ReplayFast.packedGroup 6 0x35c13ec03b2ded070e0c481c3039a0aec14d821500e246dcb7d811b0256509414182f1044a083c1a782a30d760ad4329872f07ba0e9a13cc64d067106fe16481bf232a089400e971e8387062403c8089034e00f40c483d70536070a06ac2bb007a03540f7c1ef03fb0bccb2941ef85365e9a0e1c0992df60854bd340db81b6060a09fc2c90d9213ecb1c84d508e504961798287234a1f2409240f583fa04fc07a969282b305840ac8118836f05740e141b5814a030204ac3f1012a064a093c1b7024e06d400341b781b6386415580db0622110c0db821504f106de04c81b70156036c188844304f10726a4994428387054c08c41b7a6a6036e0e18007036e5acc06d41c386be036a0bac47f09da4d2a05cc12302ea05fc05c41b781b6037e044835f034d036e02794bf01b6037c003827c81bf037c0e181b70399070e04c80c081bf037cadb81cc81bf07140ea8481009a54140e9815d0d9a4cc417b82bd01be00c417781ef0241036e06d8007055e070c153800704d613bc003803305820b1406b81350ca615049a0892d1266468c45a91c52d3e17940e496a6858b0b04b4f82c5013e0b4606e80f10597194c01442c5813e07ea160c2c1000e39dc10a841e8583027c0448e1f03ee107a15bc2d9067909ee03a859b032e5cd20e1d69d055d03e69a08933238a1504014944301f1036e998831106ae1d4414d81c3236e01c4095811b05f20d4c06d899b2849036e34880da828b09ec0a242af800e0aaa13ec27d03990a9e107809f041105ae41b816a844f027c0ff40b9817205d4a6f839707ba0a9cb19876d044e1b3c21d82ae856701e415542afa6360b42155c089034d0a9e05c817507ba0e5c98383a1073a2fea152c15302be086a006c5b709ea003411d427b832e09ea150c4f3235d0a7e0ad8260819f057435e87310fd2510c4ba8971135222cc4cc86e7046a033a0e4c15703910116045804485330b2421c428589de0a12141d71b050509962cd92d48033099400c4225844a4fa2073c17701cd0a4e279836485235cdc26f8320850b11fc28d80750d7a0a12143c889276a222a142c94528ad0a0e36482bf2c724fa49cd4145828a078a13ec09f040109ee0ce810884eb57449d8940284df1cd41c0400d801a1072136c00d1d2909ae006846284c700346064261801a5b9a12fc00d0631096600694c884ab00348c24253801a397a126c00d1dd9092e0068ede848b00346f64243801a37aa120c00d1f2908f60068dee847700347c94237801a439a119c00d1de108c60068e74845f003473c422d801a3d2a10dc00d1e7108660068f96842f00347794215801a39ea109c00d1c510846006917e841f0034872420d801a41a2104c00d2279081600684be8403003489041ff801a44fa0fdc00d227107de0068eae83e700347c741f1801a45e20f6c00d1db907ae006917683cf00347c841e3801a438a0ebc00d22c50756006915683a700348af41d1801a45820e6c00d2199072e0069002838b003482e41bd801a3b3a0d9c00d20cd06ae006906a833f0034832419b801a3c8a0c8c00d2071062e006904e830700348b2417b801a46020b6c00d22f5058e00691868293003489d4143801a42fa09ec00d21d104d600690e08243003484b4119801a40b208bc00d1f91045600690a082230034851410f801a4212084c00d213d0416006909c81f3003485240f1801a422a077c00d22e503a6006906281c300347c140df801a442206ec00d21fd035e00690b081a700347ae40cb801a4462060c00d1eed02de0068f68815700346f840a9801a3eda053c00d2039028e0068fd8813b003480c4087801a3faa040c00d202d019e0068e2480cb0034807405d801a3c2a02cc00d203500fe006901e804b00347fa401f801a001c7a54011801a001c85f400d803e02a400f80110156007c1888007002200340278120803f007c0538011007e003436980a305ea4c4c033401f801a0044027819b002200fc006804f1e2654247fe401180b2029c00f82f5000e014401f802500221d7c032401f80b2029c00f809d00ba016404080a901b902060c580570bc600fc006875505360afc106808701023f6c7f195c3120a184c2cc8fad0c9a151200fc09d00b200fc06b8e2d0bc600fc00680d7003e1d5414d82bf041a51fc806409d80b2029c02c8079016e062c02b803f001a0a6c15f8087010204147ee4081853600343aa805701d21b4c6ff90b9089d017602c80a700ba016403c80b70bc6003427f803f0eaa042410693131fc5017602c80a7007e003402e80071fba1474008405d801a035c3aa845b0a3a017c0654059801a4f2402c831100ba015c07480b700cb1484b6795730d2615d400686d31bfe5d8cae3405d80ca016602e800d0da637fc02c808105ea148408c80e100ba016404082f51ed651247b6859901ae3d94ab985750aca00343698dff023203047a2805701d214345ea8f1d04060ef44b6864d129211242f98305102e4c2c8ec4081a89200fc00680d71e0e3c147868f0f0eaa0a6c98981b30b320834ae18f011e2a3bf418d96e480b3017406b805900a20bd40038f651e8a3dac7b38621097a579c78e94452db606aa02cc0d700ba00fc0068f071e0a3c347849313097a00941af8efd00b2511478a82cb1e1d017604e805d01be020204ec0650103020404e82f501a6) (q (ReplayFast.packedGroup 6 0x35e06586bd09e6026400280b103ce185c0ce85990156091428d80750bee45d44bd80b701b2250c070847f148e2d1c02b80c1087e00f4a6b40cf8132001405881e7008208b430b819d0b32032c28d85b700ea08643208817038625ec4bf896f134626cc4ac809f016e035c11d800d0d7a1cc43f480cf05025ce414d894310c20ba43c6922114e1035e0658005013202c402081e7045a185c2db86410432067428d81c312fe26cc4c188ab01ae0fa410d40d7813208b40f3809f016e086440b819d024e02241709603019e54dc626823b01c210ec105805f2cd25c8a067c6bd05450106065804105ce001404c9313016d022e9df80c08083001404c821b0162032c02086bd0476001c067821927220432020c0050132076405880410116007c067c6c9013218fc0558245024e0afc23c8757044a049415f875706a1022e00280410c7e02c4093800708f2022c39787c5050e4edc0d88290811701040658005013208ec003800d0162079c2cc851b011655dc23c80fc811702643e2863f03b2049c03a89ad1286007c23c8759050e2aca020c099000a02c40f385990196146c03a8219102e1854020823b001a1cc43f48719135a26bc4b780d9128625f44a582810906070c2f9886110c61e0c0d28569076604ca020c0050132086405880cb00821cbc39c805f272202da020c099000a02c40f382190196205c28d8719135e25f40e1819511d9001602095b70082033c0029353039900160658005019e052c35e84f301165a7c2f280b302ae166c020851b00ea11fc019854106ca243414288b7125a035c0689341059e0da43268250819f5a7c06d81b701160014020831106ae032c28d803726a6052c27986bd019e09ec129812105365e9c07480f90c9a194c08782cf1cc103a631981be819f11fc240944903a9022e00285e32d3e036c02080cb0a3601d40c88119019e166c27986bd26a651240e280e908fe013406c84cb114e232c15e943d2b5e03ac8d44005ad3e036c0458191036e04640d980410196146c03a80372a124d4c10681c509e61af423f817503d222ac46791a9000a0b4c04180eb89a604c2045d69f028a09b404585e5270e233c02080cb2a124d4c10780eb0399022eb4f814504da0104065808b02124e1c467950926a608440e880eb88fe0a4a045d69f028a09b40209353006e0b4c04184d32a12185c045822503fa03acb6e847d022a194c08740eb86220d5c0de972481b75d04020d6b30081033e0a581b280830104067809f000e4f2410740cf8082033c00380cb013e09ac70c81cd0a8209ba067c0070082027c06780d7056e1792067c0cb0d7a13cc020851b00ea04b42cd809f0322035c0ab80b305b247440e6810b08fe00cc2a089ad099645d445a88cb238a033406893871382080c2e580ed075620f412c40418196062c06d80dd00820b640758179030a03c40a1859b016646a446780cf04120a4c23f91d1040103ae9ab80dc81b75a7c0c58011006e001c11480cf04120b4470c8200819f02240d440cb824e032c08880992d3e0902065c1270132090406580cf23aa0952067c127038203bc06781ab0166055c075817b1382232c45481a10a32026412084f302c60b84046800927461b6c20b80da82c7049c06781ab0166055c075817b1382233c28c80990482032c0208217046601d40b1817501b613f421086668383049c075817b0342146406781ab0166055c0658099048212048d082e123aa095427993a302c71aec96240eb824e033c0d580cb0b3606240a5823709e6065c98088cb1152512407784810a2a027ca9b827b269207fa067c1270196085c04c824101120b0c02240cb824e032c04c8241019e4d5400340cf824e032c0e082368197049c06581ab02ae02cc103817b0342270446491a3126225b406781832dba071c8f7861504aa08dc2708162819f049c04c824101d60954a848007019d03ae09381ab0166055c065820702f627048d1896d0132090412b816309e64b9c29e939d01d608da103c1270356166c04c82410312052c11b81972602232449881c701b64d4c11341c78ca64d020e0c35f044d06fe3e287590759052e058814b027300dc1268189041e3ba404f8209053604e20a5d3c90161042e0e685e508fe13b413f40cf844e08da058c1890132022412280ab016203040d380cf0476037e103803d173a4e840df40cf811206240d380992892038424080b1018208b406f81270482146c055824509e61af413d821b0b5e033c085829107ba0bccb56828882172f94bbf83db0295033e0e381c105122f92058c1890556026406780d301be00cc2a084ed045a0574a2480b1116a22cc49989710932193416040b181320a3401d80330a8208b40ae8127050624cc8e282c10cda198411d944304321d6438e810b01624d9400a42c1851a0264b7282192886594411d42838066150427693630931033e0c482ab0452037c2a084ed091e02641168127048201c4083812b023646dc141823b019e086431987c50eb211bc199888a85070264055828281bf02640cd818901bd0acea2480e082630f3c098943e854f0c4400340e7a72613342ae844b2505026604c835f01cd026604c8e9f2626039e00382b280b7016c07341c38b32479a04dc61d05d9026604d8357031202640e1814285471cc499041c38312085414d82bb0386) (ReplayFast.packedGroup 6 0x45ca05809d0c5a4bf2046c0050006134c10980670256046c045c2bb044a07f41d1401b80d20224369850527f2006c722400391be022c002806900ba02240e58653056a498c054806102be455409180390a7a084c03392eb01ca08fc1b48375043a000c13b965926b5022e002806900ba0184040808b02b605440548177022d022e002829b00d2017415a802d2bd6226c8d180890396455429e80811352194c27b806103b2084c03382bb0116027404b81cf022e502c0cc80a9031e2e0a045c0050116096c053408b800a168c35e86ef0dd61f8c39885d70c5e00fa044c0050426019c06a4083a88e045a03ac0050c9a194c8c981ca80d3001403480872a12016401b806105a65d049a9956505de02a40e580810596045a034c005006e0a34a1797a1271e0b3c0e58081029a39848d8806f0c9a093c083974106d212840544061800a4c4c0514035805e00d4069404dad9208da020c005013a0164054811709e65dc2019c005015215040e5401f803e07ec00282f50101007e188800903e2001c09a97cb279207ca004c0050da60c440f6824b010251cc00381d300a204d401e978d2f96563c03581f30a4a4b9c8ef91d1232607ac2c386a907fa010c2268068800b007c0048311000a001c04f8134803f5a7400f800980125a740414009813202dc1af8009051e0d5c1668099015609f2004c099011603040cd803300125ca4989822d00820384240806103ce013404486bd010601d40698653011a14f424c8935125a24cc49b89a9114a22d404282750432086c398814f016608ac375408d8132034c04684d30132020c03081e70c5a02ac1ab82bb03fa0894a12858f0b2a15cca4e408d8012026404580c10ca6066c0199729262608b402080e10902020c03081e70b4618b402680890a3601d42ec942b0fc60aec042817d07ea086410d9325032e02cc4d0888d114a0874ba6808c8117026403081e701560d5c041855509f203fc3ff942a8083018404c80408113049c04c8241024e07fca8280838106001404c81f28107001401b835703f6092c169808309a607ba030c08900c20014045835f03f5022e030818d00c214640048127000a026403a824103e61af40bb8239263e086c11680c12e52168423f894312f623cc05782188113022400fc3110132007a044c09f0622001c0308005031a04d2034c61d0e7e3592030c005011601840e98089026a01a404f935303f501860048127000a022c0b686bd011204d403480610a3211fc27796a5020a001404f82ef03f5022eb4e8068811301a497f82a700d20014adb81fa80d301a404c800503e64a9c00340698012049c04c82410d7a00140f980610a3208b4034821b263e0304b94847f2d4901a6002809903e60c3c05b85e3011206e2030c00500c2067c03492ff0321018603080698132066a030c061000a067a030c09f2a0a062a004c099001208ec0308089034e0184003404d813201341594061800a026482381f2808351240f34009a79204e2002c5b70132049c065851b000a02c40f38599001204b40d0806901c2013404580a1018a02e413180611306070c10c82bf0081018628d88ab119e023409b82e1079e0182062c0a10116001404c806901c2120405881e7001206842cc80cb0a3601d411d800d01b20a4c4bd88cf03864e1c10c819b08f218fc08f40a18116001404c806901c2120405881e7001206842cc80cb0a360224116861702a602e40cd80b3270e04048d088cf043202841498757047502e61af808b800a0aba034c0cb01320014034823b0d7a003405881e700120684096851b0b6e02243f6819b04c64e8c04581cf03262852045c0050132032c05881e7001206843f6819b0a3601a411d86bd001a04b42db8263274611fc04540a1825a16dc0ec8617039e064cb8c8711171901a60028099019602c40f3800903421fb40cd9387055e0afc28d88c712f6070c10c8599024e0104116861700d1010623c80a12666031440395f301ed007e04f801e8013033c453896f0172015c04c8005001208ec020822d0162079c33580c123de027c0cd8e45016d02e604c80050162079c06788a7008208b44b780090476086c0558245024e022429494110171033e0028099008208b405881e7013e02dc004823b019e185c0ce859900d20384a9b82e1278101a63f6820b0336030423e864d2665002604c80050162079c020822d0c2e06742cc80cb0a3601d427986bd01ae01a44d689af136a250c4be88ab001217da06bc0050132010411680b103ce032c35e807509e6035ca0d896d0b320a4c455809f016e036c06091ef06be066a06dc0050132010411680b103ce027c05b8617033a086c2cc803d063a066c0ae85c70a7a127426684d3295e0384191953681af0264002847f09020304070803d080e1334a574069800a010404481a70132001405881e70196010411680d7103213cc30b8243047a01a423f8481090a120c00480c101c2229c073896f160a066c102815d127a04a43f5889880d3001404c8041045a02c40f380cb0d7a01d4279941b12da086c0448069017303048f780b9033501a606780050132010411680b103ce032c35e807509e6506c4b6846f01ae205410d831d0336057409487e30eb2221a004c09903ce067428d847f0902002406080e1011a00f402b871500d201ac59c869f02dd))) (q (ReplayFast.packedGroup 6 0x1c0288021007e0914060822d0156066ca3982c911ee017c030800901a600ec1108bd7003219dc71891f1004e09a4aeb80f304360f3c05f8b8516d619940f2833904ca007a030c0030066006c060947303360bd4003822d02ba002c20c81f280bf000c019801b007e0304a398021033602ac122854103e613fc40883391b22076c1334009800600cc00d803f018251cc36482c9027623dc010819b01560bd4003822d048a014c5da805f074600245ef8c1300530b2436480ab048a1d4c52c84a30532193400f802904350026001803300360304a3982f5000e08b4004832d0ea62fca02fcbb5000600cc00d80c128e602ac17a8007045a0e3c02f8bdf00120c944038103173d017e1c786f107864f5c5e9403f80a6006c00182f5000e0104010805300060bd40039473007e007c012806100c900fe001947300be014c17a8007083200fa02fc02100a600cc00182f5000e04b4005805f28e6019c00f88111b22029400182f5000e08541394067814a019602481910592333a02fc00305ea001c029801b008101669f181d48043014c019801b00060bd4003805900be0084001805100720974089803328e6048c071806701561b241ba806480cf000c17a812301c651cc02f80bb0042014401c825d0226014c003837502fe029410a93d900cb4bec0644061814a014a02fc03927ed01760038059836a0732011c0232cf5014e00182f500360804a3981ff0022010c0c580530292145c02b8a65083203c404d875302e1015e00194730d920b2409d88f705ea00440fb8357003e50948f7896d2346502ca60958701e1014e00182f5002200cc05b80430316056c00d820128e61b24164813b11ee07dc1ab800703f250d400f80f1032650942a08b6b03ea01160f096dc808749740014041814a073201fc0a50bc900ce0018033279251ca019d69d003600cc01b93c903ad00de0c1800305ea05040ea85130902074c0de8007039a014401b825d0d7a13cc92e81c52d86563c0e884cd2d4a4c540bc812080674ad4001402582c20982011c051060a0c041b5401b80065cb401e82f5000e4b9c1e0849c802b0a7c0ae819a8017002c11681550321002e005821b029e066a005c15502a20462004c0b7089a0862001c0050006001c051802300ba002400d808100164abc1b081cb01525ecc00280292d3e045a005c005001600fc3e280090046017400a80030426019c0438025014e05ac3a7910706110096002801500b2008c02e807500060094158801b010213cc0048007014646bc4d0969f022e01dc2cd93e300ca015ca1d95c300660102005c0050036020400a80590012008c02e80050016193403a88db010d00ce29e92e70065006e00280232d3a0172005c0050006001c051802504265a7c163811701f625d44d4800b26f602a41588045010d002e00281170b361fa439f883702ba03e40e592af17de0ac40434009800a008c02e8037001226e40404009800a00240538043002a0164011805d052a021c03a8003004a0ac400380a30d9a002c00d80a9006600fc0ae81c88017001401196b300b90026002801500b2010c0e584ef0046017414a808700ea000c01282b104ee00dc8d7826f018e268429e800b0012512403293e313720204019859b02e6045a004c0050006009435e84ef08fe0274a0d96e301060022021c005002a0164011805d052a021c03a8003004a0ac400380a30426019ca32931f25ce464c05480810a7a1aac354815d0392010c01f863309ba17bc9854023800a000c00380a3014a009200dc005053a0054001806702d61d3c08e836309ba0c1c8cb40158006001c9e481a68007001410980670006016406f8005000601643aa829b0426019c00a864d23821acc01f805f05aa3a6437f948f00e20d3c1aa8271025e183a00ac005002a0d7c0544015800a000c02c875500d201740e580610426019c0ad80152e2e498c29e8081066200fc02f862d00f50056002800300b2084c03382ad0d924654112972480070014034805d09ee000c043801500362284011807d00a600bc0e54053800a000c043801b114201a402e84f700c25c1405e80a880370014001808700464d8c00d4023800a000c043803b051a084c03382ad04424b0c5eb965900460e8c17881de804700140018087044200ec0338bd70426596498d828d01e601b200dc005010a02a4001808700360054034805d0426019c4ed872f004600fc39880a7234e0b34146801d00a60604af082f90f95008e0028003010e006c034805d010a02a400a89db000a1cbc4d48003010e0a3405680050006021c166801b00760a34034805d09ee084c033932f04424b0c011867717ae0bc43d1931b0746009c05f8716810b001400196f9010d008e146932f05720bcc32695850dd610b439787ca8037001435e9331014d0056002806900ba0184109806702b605440af80a9022e02042d482cd0045000e00180050112072c034805d005a0ad427b80610426019c45089352e0a01f4a2b80a9029a05440af853d0226045c04089cd0b5250da001c00500d2017404481cb0ca60ad427b86d30426019c4d480030a0a00541c7839b073e0a6c0428247007e005c8d994cf014d0056002808d0006006c0548089039601a402e806102b6455415a84f72e0a226c8d1853d0da61414269821300ce022c14b80152bb6) (q (ReplayFast.packedGroup 6 0x78c0058005000638641164003802e000c09a85990bc6004c10784f3001604f4117805f046201cc02493431142226c4d480070f8a08dc00693e32a3a121424187eb0fce226449e89c7040a1ee458840138006002c002813d09f60152005c017000604f402f8135007e4f24004804f24c619341648a5880134f2411640038312000c9e480130016010c00193c9005a000402d805f004a4d0c004800f913601048d1804c8017005c00f40038312005c001800b03e6012c09a40038006062402e4003801600440018027014a062402f40038fd2004439f800b0006010c0c48001009e08b40158025233e1af4007823680270004027400f80a2007401d400b802e00fc00191d100b2006403081d3002a004c27987e903a20084090861500ee055c034896d23464e1c97b8195079e006c00580310075000e1638017000200b41568043106e000c0238015006e003a001c2ad0086000c0a680370312002600b8837001200040f1805b00be04d49a184f50b32227c0b28581238a1fa403185c700ba00f41da4003802e000401682ad00060054007c0350082016c02f81350bca0654b054003906e0024164802d106e000c01d802e8007005c0228001005a010c602800f00060ffc1f28db10066014c01c802309ae00a2004c0170011000e00b80010086003c001805b00a7009409a4047802e06243204045805a00ec0334037802e005402b4033802e07cc3f4823a806300740294017802e00fc98f8062802f01ac31d8001042a29940168045008e01b40378065023604ac2c38017006e05a4b1c803300621be407a8d9080db2994354833880d701ac0c48001042901ae03584d704e501ae27f806d00d620442ee406ba79201ac2aa806303120004027853d029a09e4b8b406d89fe20442eb406b8312016a034c4f30b91016601f8004804b16dc012404f80b20042003c04f000d003e021800e80cf49040084065805a01aa031c1890009018602181c480bf010c0c8405d8002083a008c0010021016e000822c80b301241164019807e075a001c0190005015e04a8002800f001c0b54011800e0042029d3cf000501469788002809b06ec001404b800e5f2a022c1f900050106a2d8002807f51cc001403ba566000a01cd3d10005004e0098002806f4bec001403592be000a019c093000500c60478002805f001c3ad402d80a2000a014c0910005008e0d78002804309b40f585a10209006e4fb8002803306bc0b34015a7ca000a007c26302aa05640cf400d89e601340f1400b80b2060a004c1890445001e17a8002800307640018001279251cc70c80048003000400394350005001e00480a500120004011800305ea076406e8149000e007c98f832728e60012003c02d00060bd40fb8357000e14f40ec85b702be13d476d8977114601f415682b500b608240c5800b00ae0012004c00100060764055824500120014005802301a6001c0ec81e7001200142ae8021263e007c00a803d048a000c17a80b7048214f411d800d05624e744ba89a9054219341ef400b80a2061c09f82c911ee10f4b8f4009848a000c055800128e60fa41ee86c9059223dc1828315055100060118021000e0764000801f263e1564002800b006a002400780190335003e0ec931f000a001c2ac853d00060bd427880a501e203740c58149016616840cc940b13ae2324459893101a208d424c40098002007c00181d9263e0014a3984ff000e1494316832f0b46092436292a90e26006c1ab40018046001c29e800303b216dc01780ab048a086c00081e7001e00c40029473006a00240cd819300520864311804500fd00c612280030a4a0bd40ec8036801f000c29285b709c60fac0d6800c800300bc10d802301a6000c15285b7000e14f4028800107d615740cd80b3281600c446488b3019a041cbc640018c2e066401082410a2e01dc01180d3047a090c003853d03b24e74a10896d12e2000400780b3016a468c4a493031262051c0cd8e5b272a1afc2ae96c1000a245c24c8655128d00be052800305ea07641ab80f1005e05242928033006f00f41d8403380060bd4017814903ee0d5c0ec800528e60b2436488f702765094a30968e805f000c17a84f5000e14f4a1080b324ba062a011d3370005008600182f503b2013c293947304be001401e83b116e644da00dc0a5048900260f3800300a247ec055803904ba46244e2828b282a008a002c00505ea006c01080c1058e4f2410f800880430104100401ba56a0012004c03703ad001600281ca800f006c00182f5000e013ca39820100660172003c01b00a60024010803f00be05340c7817d014a000c17a8007005e226c8d19473009613c423f8073045e08dc02481910bca07e419c80b303c619342d081dd2812051cb8b92650d7e068c29f8543252100be01784f1007601f202fc00305ea001c020403f8042014c00d800305ea001c020800305ea001c01980090086064ca39802100a600fc08d812b00c6029419a92fb07d100fe00182f5000e00cc00480430326000ca3986c905920f74a6082a8807702940244021801200cc00d80c10042009e021819a8043000ca3986c9059204ec47b80ab05ea001c1228051018600640c9942507ba52641544019800651cc16486c904820bd4003822d03f20c9c0f3821b0a2e026c2518218801300cc00d800305ea) (ReplayFast.packedGroup 1 0x40018015000a08b40048e1900b1001600b8003002a010c03c802d000204d402f804f09ea0094015800f00f9000e00880010312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39828 : (runProg 6 (evenMask 217) (s39828,get4 s39828 0) p39828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,Z7128,(R u1 Z5 1)⟩,⟨Z807,Z4076,Z807,Z807⟩,⟨(R u94 Z1542 94),Z5171,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2424,Z6092,Z2424,Z2424⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3311,Z7305,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4308,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5349,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2615 u52 52),Z6332,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3568,Z7506,(R u91 Z557 91)⟩,⟨(R u85 Z1186 85),(R Z4556 u100 100),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1940 101),Z5490,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,Z6886,Z2802,Z2802⟩⟩,⟨⟨(R u94 Z709 94),Z3756,(R Z7810 u104 104),(R u94 Z709 94)⟩,⟨(R u27 Z1364 27),Z5057,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),(R Z5770 u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2948 57),Z7000,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3241,Z7160,(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4144,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),Z5193,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,Z6136,Z2450,Z2450⟩⟩,⟨⟨(R u8 Z362 8),Z3378,(R Z7374 u104 104),(R u8 Z362 8)⟩,⟨(R u85 Z1072 85),Z4372,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1762 u100 100),(R Z5378 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2678 116),Z6454,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u68 Z605 68),Z3614,(R Z7644 u104 104),(R u68 Z605 68)⟩,⟨(R u8 Z1209 8),Z4604,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1997 101),Z5530,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,Z6908,Z2839,Z2839⟩⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,⟨(R u91 Z1392 91),Z5081,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z5814,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),Z7028,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3269,Z7201,(R u65 Z67 65)⟩,⟨Z909,Z4212,Z909,Z909⟩,⟨Z1606,Z5281,Z1606,Z1606⟩,⟨(R Z2485 u104 104),Z6194,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z455,Z3437,Z7428,Z455⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4432 u100 100),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z5428,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R u37 Z2714 37),Z6485,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z656,Z3660,(R Z7666 u104 104),Z656⟩,⟨Z1236,Z4664,Z1236,Z1236⟩,⟨Z2135,Z5648,Z2135,Z2135⟩,⟨Z2875,Z6930,Z2875,Z2875⟩⟩,⟨⟨Z763,Z3837,Z763,Z763⟩,⟨(R u91 Z1424 91),Z5100,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z5870,Z2345,Z2345⟩,⟨(R u116 Z3089 116),Z7054,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3285,Z7254,(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z4267,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z5313,Z1640,Z1640⟩,⟨(R u116 Z2571 116),Z6276,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z507,Z3496,(R Z7462 u104 104),Z507⟩,⟨Z1148,Z4496,Z1148,Z1148⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5469 u100 100),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2768,(R Z6609 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z689,Z3713,(R Z7743 u104 104),Z689⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4717,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,(R Z5713 u100 100),Z2161,Z2161⟩,⟨(R u57 Z2929 57),Z6954,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z782 8),Z3877,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1483 94),Z5144,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2381,Z6056,Z2381,Z2381⟩,⟨Z3155,Z7080,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u94 Z3200 94),Z7134,(R u1 Z11 1)⟩,⟨Z815,Z4096,Z815,Z815⟩,⟨(R u94 Z1546 94),Z5179,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2431,Z6098,Z2431,Z2431⟩⟩,⟨⟨Z300,Z3315,Z7334,Z300⟩,⟨(R u116 Z1022 116),Z4324,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5354,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2621 116),Z6344,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3574,(R Z7523 u104 104),(R (R Z587 u4 4) u44 44)⟩,⟨(R u85 Z1190 85),(R Z4568 u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1959 37),Z5497,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z6892,Z2806,Z2806⟩⟩,⟨⟨(R u94 Z713 94),Z3763,Z7836,(R u94 Z713 94)⟩,⟨(R u27 Z1377 27),Z5066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R Z5784 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2952 57),Z7006,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z35,Z3251,Z7178,Z35⟩,⟨Z883,Z4160,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5213,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u44 44),(R Z6140 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u8 Z369 8),Z3386,Z7385,(R u8 Z369 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4388,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1775,Z5386,Z1775,Z1775⟩,⟨(R u116 Z2686 116),Z6460,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3619,Z7650,(R u108 Z610 108)⟩,⟨Z1214,Z4620,Z1214,Z1214⟩,⟨(R Z2009 u104 104),Z5553,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2855,Z6914,Z2855,Z2855⟩⟩,⟨⟨Z747,Z3816,Z747,Z747⟩,⟨(R u27 Z1396 27),Z5085,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z5829,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7035,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3273,Z7209,(R u65 Z71 65)⟩,⟨Z922,Z4228,Z922,Z922⟩,⟨Z1624,Z5294,Z1624,Z1624⟩,⟨(R u121 Z2519 121),(R Z6204 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z475,Z3445,Z7433,Z475⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4448,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1885 37),(R Z5444 u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6492,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3666,Z7677,(R Z669 u69 69)⟩,⟨Z1245,Z4672,Z1245,Z1245⟩,⟨(R Z2141 u44 44),Z5677,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2885 u52 52),Z6937,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z768,Z3859,Z768,Z768⟩,⟨(R u91 Z1428 91),Z5109,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2353,(R Z5922 u104 104),Z2353,Z2353⟩,⟨(R u108 Z3097 108),(R Z7060 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3293,(R Z7269 u104 104),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R u91 Z971 91),Z4272,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u94 Z1644 94),Z5318,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2578 116),Z6302,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z511,Z3514,(R Z7467 u104 104),Z511⟩,⟨Z1167,Z4512,Z1167,Z1167⟩,⟨(R u37 Z1908 37),Z5473,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2775,(R Z6618 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z697 u30 30),Z3721,Z7756,(R Z697 u30 30)⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z5736,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R Z6974 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z786 8),Z3881,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1530 94),(R Z5154 u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2388,Z6068,Z2388,Z2388⟩,⟨Z3172,Z7086,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u94 Z3204 94),Z7139,(R u1 Z18 1)⟩,⟨(R Z824 u72 72),Z4116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1550 94),Z5184,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2435,Z6112,Z2435,Z2435⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3327,Z7340,(R (R Z348 u69 69) u72 72)⟩,⟨(R u68 Z1029 68),Z4340,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1726,Z5361,Z1726,Z1726⟩,⟨(R u116 Z2627 116),Z6362,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3579,(R Z7531 u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨Z1201,(R Z4579 u100 100),Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z5504,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2815,Z6898,Z2815,Z2815⟩⟩,⟨⟨(R u94 Z717 94),Z3780,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1382 91),Z5071,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5796,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z2956 57),(R Z7011 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3260,Z7188,(R u1 Z43 1)⟩,⟨Z896,Z4176,Z896,Z896⟩,⟨(R u91 Z1585 91),Z5218,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,Z6161,Z2465,Z2465⟩⟩,⟨⟨Z406,Z3412,(R Z7403 u104 104),Z406⟩,⟨Z1108,Z4404,Z1108,Z1108⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨(R u116 Z2695 116),Z6469,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z630,Z3635,Z7655,Z630⟩,⟨(R u8 Z1218 8),Z4640,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2032,Z5570,Z2032,Z2032⟩,⟨Z2861,Z6918,Z2861,Z2861⟩⟩,⟨⟨Z753,Z3823,Z753,Z753⟩,⟨(R u27 Z1400 27),Z5090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z5848,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7041,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3277,Z7232,(R u68 (R u65 Z115 65) 68)⟩,⟨Z931,Z4244,Z931,Z931⟩,⟨(R Z1628 u30 30),Z5300,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2551,Z6236,Z2551,Z2551⟩⟩,⟨⟨Z484,Z3452,Z7448,Z484⟩,⟨Z1134,Z4464,Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z5450,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6558,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z673,Z3690,Z7685,Z673⟩,⟨(R Z1251 u72 72),Z4688,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2147 108),Z5699,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u116 Z2892 116),Z6943,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z773,Z3863,Z773,Z773⟩,⟨(R (R Z1468 u21 21) u30 30),Z5114,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2368,Z6036,Z2368,Z2368⟩,⟨(R u57 Z3112 57),Z7068,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3300,Z7293,(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨(R u91 Z980 91),Z4287,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1648 94),Z5324,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u116 Z2582 116),Z6314,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3539,Z7478,(R u27 Z531 27)⟩,⟨(R u85 Z1175 85),Z4528,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1912 37),Z5478,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2779,(R Z6622 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z701,Z3745,(R Z7773 u104 104),Z701⟩,⟨Z1331,Z4998,Z1331,Z1331⟩,⟨(R u108 Z2201 108),Z5748,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2939 121),Z6980,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z793,Z3885,Z793,Z793⟩,⟨(R u94 Z1534 94),Z5159,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2401,(R Z6072 u104 104),Z2401,Z2401⟩,⟨(R Z3182 u30 30),Z7108,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3225,(R Z7147 u104 104),(R u65 Z23 65)⟩,⟨(R Z828 u72 72),Z4128,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1554 27),Z5189,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,Z6122,Z2443,Z2443⟩⟩,⟨⟨(R u8 Z355 8),Z3341,Z7356,(R u8 Z355 8)⟩,⟨(R u116 Z1033 116),Z4356,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1737,Z5366,Z1737,Z1737⟩,⟨Z2646,(R Z6372 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u108 Z598 108),Z3594,(R Z7544 u104 104),(R u108 Z598 108)⟩,⟨Z1205,(R Z4588 u100 100),Z1205,Z1205⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,Z6902,Z2830,Z2830⟩⟩,⟨⟨Z728,Z3786,Z728,Z728⟩,⟨(R u91 Z1387 91),Z5075,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z5809,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7022,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3265,(R Z7194 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z904,Z4192,Z904,Z904⟩,⟨(R u91 Z1592 91),Z5233,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2473 108),Z6176,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3432,Z7410,(R u65 Z437 65)⟩,⟨(R u85 Z1122 85),Z4416,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1815 u100 100),Z5415,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6474,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z643,Z3642,(R Z7661 u104 104),Z643⟩,⟨Z1223,Z4655,Z1223,Z1223⟩,⟨(R u121 Z2106 121),Z5586,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2868,(R Z6924 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z758,Z3829,Z758,Z758⟩,⟨(R u27 Z1404 27),Z5096,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,⟨(R (R Z3073 u44 44) u52 52),Z7047,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3281,Z7237,(R u65 Z125 65)⟩,⟨Z935,Z4261,Z935,Z935⟩,⟨(R Z1632 u30 30),Z5307,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2565 u52 52),Z6254,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z499,Z3471,(R Z7453 u104 104),Z499⟩,⟨(R u94 Z1138 94),Z4480,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1896 101),(R Z5454 u100 100),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2760,Z6596,Z2760,Z2760⟩⟩,⟨⟨Z680,Z3701,Z7735,Z680⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4704,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2156 108),Z5704,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u116 Z2903 116),Z6949,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z777,Z3873,Z777,Z777⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5135,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2377,Z6044,Z2377,Z2377⟩,⟨(R u121 Z3138 121),(R Z7074 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z247,Z3305,(R Z7299 u104 104),Z247⟩,⟨(R Z1010 u4 4),Z4300,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1652,Z5338,Z1652,Z1652⟩,⟨Z2586,(R Z6319 u104 104),Z2586,Z2586⟩⟩,⟨⟨(R u91 Z548 91),Z3550,Z7488,(R u91 Z548 91)⟩,⟨Z1180,Z4543,Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z5485,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2794,Z6664,Z2794,Z2794⟩⟩,⟨⟨(R u94 Z705 94),Z3750,(R Z7805 u104 104),(R u94 Z705 94)⟩,⟨(R u94 Z1350 94),(R Z5020 u100 100),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2250 108),(R Z5760 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2944 121),Z6995,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z797 8),Z3930,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1538 94),Z5164,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨(R u94 Z3188 94),Z7113,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z3197 94),(R Z7129 u104 104),(R u1 Z6 1)⟩,⟨Z809,Z4080,Z809,Z809⟩,⟨(R u94 Z1543 94),Z5172,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2427,Z6093,Z2427,Z2427⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3312,Z7308,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4312,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5350,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2616 u52 52),Z6338,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3569,Z7507,(R u91 Z558 91)⟩,⟨(R u85 Z1187 85),(R Z4560 u100 100),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1941 101),Z5492,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,Z6887,Z2803,Z2803⟩⟩,⟨⟨Z710,Z3757,(R Z7811 u104 104),Z710⟩,⟨(R u27 Z1365 27),Z5058,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),(R Z5773 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2949 57),(R Z7001 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3245,Z7165,(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4148,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5205,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,(R Z6137 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R u8 Z363 8),Z3380,(R Z7375 u104 104),(R u8 Z363 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4376,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1765,(R Z5381 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2680 116),Z6456,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3615,Z7646,(R u108 (R u68 Z606 68) 108)⟩,⟨(R u8 Z1211 8),Z4608,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1998 101),(R Z5549 u100 100),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z6909 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z740,Z3811,Z740,Z740⟩,⟨(R u91 Z1393 91),Z5082,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z5815,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),Z7029,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,Z7203,(R u65 Z68 65)⟩,⟨Z911,(R Z4216 u100 100),Z911,Z911⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨Z2488,Z6196,Z2488,Z2488⟩⟩,⟨⟨Z459,Z3439,Z7429,Z459⟩,⟨(R u85 Z1127 85),Z4436,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5429,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R u101 Z2729 101),Z6486,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3661,Z7673,(R Z665 u69 69)⟩,⟨Z1238,Z4668,Z1238,Z1238⟩,⟨Z2137,(R Z5668 u100 100),Z2137,Z2137⟩,⟨Z2879,Z6932,Z2879,Z2879⟩⟩,⟨⟨Z764,Z3841,Z764,Z764⟩,⟨(R u91 Z1425 91),Z5101,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7056,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3288,(R Z7257 u104 104),(R u68 Z175 68)⟩,⟨(R u91 Z964 91),Z4268,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z5314,Z1641,Z1641⟩,⟨Z2573,Z6294,Z2573,Z2573⟩⟩,⟨⟨Z508,Z3508,(R Z7463 u104 104),Z508⟩,⟨Z1154,Z4500,Z1154,Z1154⟩,⟨Z1905,(R Z5470 u100 100),Z1905,Z1905⟩,⟨Z2770,(R Z6610 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R Z692 u30 30),Z3715,(R Z7745 u104 104),(R Z692 u30 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4720,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,(R Z5716 u100 100),Z2168,Z2168⟩,⟨(R u121 Z2930 121),Z6957,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z783,Z3878,Z783,Z783⟩,⟨(R u94 Z1527 94),(R Z5148 u100 100),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2382,Z6062,Z2382,Z2382⟩,⟨Z3158,Z7081,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3201,Z7135,(R u1 Z13 1)⟩,⟨Z816,Z4100,Z816,Z816⟩,⟨(R u94 Z1547 94),Z5180,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2432,Z6100,Z2432,Z2432⟩⟩,⟨⟨(R u8 Z308 8),Z3316,(R Z7335 u104 104),(R u8 Z308 8)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4328,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5356,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2623 116),Z6346,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z588 u44 44),Z3575,Z7525,(R Z588 u44 44)⟩,⟨Z1193,(R Z4572 u100 100),Z1193,Z1193⟩,⟨(R u37 Z1960 37),Z5500,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2807,(R Z6893 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u94 Z714 94),Z3764,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1379 91),Z5067,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),(R Z5785 u100 100),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2953 57),Z7007,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3257,Z7179,(R u1 Z40 1)⟩,⟨Z888,Z4164,Z888,Z888⟩,⟨(R u27 Z1572 27),Z5214,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2461 u44 44),Z6148,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u8 Z373 8),Z3390,Z7399,(R u8 Z373 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4392,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1786,Z5387,Z1786,Z1786⟩,⟨(R u116 Z2688 116),(R Z6461 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3620,Z7651,(R u108 (R u68 Z611 68) 108)⟩,⟨(R u8 Z1215 8),Z4624,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2029 8),Z5556,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2856,Z6915,Z2856,Z2856⟩⟩,⟨⟨Z749,Z3817,Z749,Z749⟩,⟨(R u27 Z1397 27),Z5086,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z5841,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7036,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3274,Z7228,Z88⟩,⟨Z924,Z4232,Z924,Z924⟩,⟨Z1625,Z5296,Z1625,Z1625⟩,⟨Z2537,Z6210,Z2537,Z2537⟩⟩,⟨⟨Z478,Z3446,Z7444,Z478⟩,⟨(R u85 Z1131 85),Z4452,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1888 37),Z5445,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2740 101),Z6536,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3668,Z7679,(R Z670 u69 69)⟩,⟨(R Z1248 u72 72),Z4676,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2142,Z5678,Z2142,Z2142⟩,⟨(R u116 Z2886 116),(R Z6938 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z770,Z3860,Z770,Z770⟩,⟨(R u91 Z1429 91),Z5110,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2354,Z6030,Z2354,Z2354⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7062,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3297,(R Z7270 u104 104),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R u91 Z973 91),(R Z4276 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u94 Z1645 94),Z5319,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u116 Z2579 116),Z6304,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z512,Z3515,Z7474,Z512⟩,⟨(R Z1169 u21 21),(R Z4516 u100 100),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1909 37),Z5474,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2776,(R Z6619 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z698,Z3722,Z7766,Z698⟩,⟨Z1321,Z4912,Z1321,Z1321⟩,⟨(R Z2195 u44 44),Z5737,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z789,Z3882,Z789,Z789⟩,⟨(R u94 Z1531 94),(R Z5155 u100 100),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2389,(R Z6069 u104 104),Z2389,Z2389⟩,⟨Z3175,(R Z7087 u104 104),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3205,Z7140,(R u65 Z19 65)⟩,⟨(R Z825 u72 72),Z4120,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u94 Z1551 94),Z5185,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2437,Z6114,Z2437,Z2437⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3331,Z7341,(R (R Z349 u69 69) u72 72)⟩,⟨(R u116 Z1030 116),Z4344,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1733,Z5362,Z1733,Z1733⟩,⟨(R u116 Z2630 116),Z6364,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u68 Z593 68),Z3589,(R Z7540 u104 104),(R u68 Z593 68)⟩,⟨Z1202,(R Z4580 u100 100),Z1202,Z1202⟩,⟨(R u37 Z1970 37),Z5505,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,Z6899,Z2817,Z2817⟩⟩,⟨⟨Z719,Z3782,Z719,Z719⟩,⟨(R u91 Z1383 91),Z5072,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5803,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2973 121),(R Z7013 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3262,Z7190,(R u1 Z44 1)⟩,⟨Z898,Z4180,Z898,Z898⟩,⟨(R u91 Z1586 91),Z5219,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),Z6162,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3415,Z7405,(R u1 Z411 1)⟩,⟨Z1111,Z4407,Z1111,Z1111⟩,⟨(R Z1812 u100 100),Z5401,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6470,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z634,Z3637,Z7657,Z634⟩,⟨Z1219,Z4644,Z1219,Z1219⟩,⟨(R u57 Z2067 57),Z5575,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2862,Z6920,Z2862,Z2862⟩⟩,⟨⟨Z754,Z3824,Z754,Z754⟩,⟨(R u27 Z1401 27),(R Z5092 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z5849,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7043,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3278,Z7233,(R u68 (R u65 Z116 65) 68)⟩,⟨Z932,Z4248,Z932,Z932⟩,⟨(R Z1629 u30 30),Z5301,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2560,Z6245,Z2560,Z2560⟩⟩,⟨⟨Z485,Z3456,Z7450,Z485⟩,⟨(R u94 Z1135 94),Z4468,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1892 101),Z5451,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z6560,Z2753,Z2753⟩⟩,⟨⟨Z675,Z3691,Z7686,Z675⟩,⟨(R Z1252 u72 72),Z4692,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2150,Z5700,Z2150,Z2150⟩,⟨(R u116 Z2896 116),Z6944,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z774,Z3864,Z774,Z774⟩,⟨(R (R Z1469 u21 21) u30 30),Z5118,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2371,Z6038,Z2371,Z2371⟩,⟨(R u57 Z3118 57),Z7070,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3301,Z7295,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),Z4288,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z5325,Z1649,Z1649⟩,⟨(R u116 Z2583 116),Z6316,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3540,Z7480,(R u91 Z541 91)⟩,⟨(R u85 Z1176 85),Z4532,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1913 37),Z5479,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2781,(R Z6624 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z702,Z3746,(R Z7774 u104 104),Z702⟩,⟨(R u94 Z1344 94),(R Z5002 u100 100),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2203 108),Z5749,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),Z6981,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z794 8),Z3886,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1535 94),Z5161,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2403,Z6077,Z2403,Z2403⟩,⟨(R Z3183 u30 30),Z7109,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3233,(R Z7149 u104 104),(R u65 Z25 65)⟩,⟨(R Z829 u72 72),Z4132,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z5190,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2444,Z6124,Z2444,Z2444⟩⟩,⟨⟨(R u8 Z356 8),Z3372,(R Z7362 u104 104),(R u8 Z356 8)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4360,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R Z1759 u100 100),Z5370,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2674 116),Z6380,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3595,(R Z7545 u104 104),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1206,Z4592,Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z5512,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,Z6903,Z2831,Z2831⟩⟩,⟨⟨Z731,Z3787,Z731,Z731⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),Z5811,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7024,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3266,Z7196,(R u68 (R u65 Z64 65) 68)⟩,⟨Z905,Z4200,Z905,Z905⟩,⟨(R u91 Z1596 91),(R Z5270 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2474 108),Z6185,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3433,Z7424,(R u65 Z441 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4420,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z1817,Z5416,Z1817,Z1817⟩,⟨Z2700,Z6476,Z2700,Z2700⟩⟩,⟨⟨Z644,Z3644,(R Z7662 u104 104),Z644⟩,⟨Z1231,Z4656,Z1231,Z1231⟩,⟨Z2112,(R Z5613 u100 100),Z2112,Z2112⟩,⟨Z2869,Z6926,Z2869,Z2869⟩⟩,⟨⟨Z759,Z3830,Z759,Z759⟩,⟨(R u91 Z1421 91),Z5097,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z5866,Z2339,Z2339⟩,⟨(R Z3074 u52 52),Z7050,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3282,Z7248,(R u65 Z126 65)⟩,⟨Z936,Z4263,Z936,Z936⟩,⟨(R u94 Z1634 94),Z5308,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2567 u52 52),(R Z6261 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z501,Z3488,Z7455,Z501⟩,⟨(R u94 Z1139 94),Z4484,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1898 101),(R Z5464 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,(R Z6605 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z682,Z3707,Z7738,Z682⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4708,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),Z5705,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2909 u104 104),Z6950,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,⟨(R u94 Z1476 94),Z5136,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2378,Z6046,Z2378,Z2378⟩,⟨(R u121 Z3142 121),Z7076,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3308,Z7301,(R u8 Z261 8)⟩,⟨(R Z1011 u52 52),Z4301,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1657,Z5340,Z1657,Z1657⟩,⟨Z2587,(R Z6320 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u91 Z550 91),Z3563,Z7502,(R u91 Z550 91)⟩,⟨Z1181,Z4544,Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z5486,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2797,Z6665,Z2797,Z2797⟩⟩,⟨⟨Z706,Z3752,(R Z7806 u104 104),Z706⟩,⟨(R u94 Z1352 94),Z5038,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2252 108),(R Z5764 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2945 121),Z6996,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z800,Z4052,Z800,Z800⟩,⟨(R u94 Z1539 94),Z5165,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2414,Z6082,Z2414,Z2414⟩,⟨Z3192,Z7115,Z3192,Z3192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,Z7131,(R u1 Z9 1)⟩,⟨Z810,(R Z4084 u100 100),Z810,Z810⟩,⟨(R u94 Z1544 94),Z5174,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2429,Z6094,Z2429,Z2429⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3313,(R Z7312 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨(R u68 Z1018 68),Z4316,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5351,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2618 u52 52),Z6340,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z560,Z3570,Z7510,Z560⟩,⟨(R u85 Z1188 85),(R Z4563 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1957 u104 104),Z5493,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2804,Z6889,Z2804,Z2804⟩⟩,⟨⟨(R u94 Z711 94),Z3758,(R Z7815 u104 104),(R u94 Z711 94)⟩,⟨(R u27 Z1372 27),Z5064,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2261 108),(R Z5775 u100 100),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2950 57),Z7003,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3246,Z7166,(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4152 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z5206,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,(R Z6138 u104 104),Z2455,Z2455⟩⟩,⟨⟨(R u8 Z367 8),Z3382,(R Z7376 u104 104),(R u8 Z367 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4380,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1771,Z5383,Z1771,Z1771⟩,⟨(R u116 Z2682 116),Z6457,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u68 Z608 68),Z3616,Z7647,(R u68 Z608 68)⟩,⟨Z1212,Z4612,Z1212,Z1212⟩,⟨(R u101 Z1999 101),(R Z5550 u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2850,Z6911,Z2850,Z2850⟩⟩,⟨⟨Z742,Z3813,Z742,Z742⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z5816,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7030,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3271,Z7205,(R u65 Z69 65)⟩,⟨Z918,Z4220,Z918,Z918⟩,⟨Z1615,Z5283,Z1615,Z1615⟩,⟨(R u57 Z2490 57),(R Z6201 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z471,Z3441,Z7431,Z471⟩,⟨(R u85 Z1128 85),Z4440,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5430,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u101 Z2732 101),Z6488,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3663,Z7675,(R Z666 u69 69)⟩,⟨Z1240,Z4669,Z1240,Z1240⟩,⟨(R Z2138 u44 44),(R Z5671 u100 100),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2881 u52 52),Z6934,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z765,Z3854,Z765,Z765⟩,⟨(R u91 Z1426 91),Z5103,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2350,Z5872,Z2350,Z2350⟩,⟨(R u116 (R u108 Z3095 108) 116),Z7058,(R u116 (R u108 Z3095 108) 116),(R u116 (R u108 Z3095 108) 116)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3291,(R Z7266 u104 104),(R u68 Z181 68)⟩,⟨(R u91 Z967 91),Z4269,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z5315,Z1642,Z1642⟩,⟨Z2574,Z6296,Z2574,Z2574⟩⟩,⟨⟨Z509,Z3510,(R Z7465 u104 104),Z509⟩,⟨Z1155,Z4504,Z1155,Z1155⟩,⟨(R u37 Z1906 37),(R Z5471 u100 100),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2771,(R Z6612 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z694 u30 30),Z3716,(R Z7746 u104 104),(R Z694 u30 30)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4724,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5734,Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z6972,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z784,Z3879,Z784,Z784⟩,⟨(R u94 Z1528 94),(R Z5150 u100 100),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2383,Z6064,Z2383,Z2383⟩,⟨Z3160,Z7083,Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u94 Z3202 94),Z7136,(R u1 Z15 1)⟩,⟨Z819,Z4108,Z819,Z819⟩,⟨(R u94 Z1548 94),Z5181,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2433,Z6109,Z2433,Z2433⟩⟩,⟨⟨Z326,Z3317,Z7337,Z326⟩,⟨(R u68 Z1027 68),(R Z4332 u100 100),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5359,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2624 116),Z6354,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3577,Z7526,(R (R Z589 u4 4) u44 44)⟩,⟨Z1194,(R Z4573 u100 100),Z1194,Z1194⟩,⟨(R u37 Z1961 37),Z5501,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2811,Z6895,Z2811,Z2811⟩⟩,⟨⟨Z715,Z3775,Z715,Z715⟩,⟨(R u91 Z1380 91),Z5069,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5787 u100 100),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z2954 57),Z7008,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3258,(R Z7180 u104 104),(R u1 Z41 1)⟩,⟨Z892,Z4168,Z892,Z892⟩,⟨(R u91 Z1580 91),Z5215,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2462 108),Z6152,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3393,Z7401,(R u8 (R Z374 u4 4) 8)⟩,⟨Z1095,Z4396,Z1095,Z1095⟩,⟨Z1787,Z5388,Z1787,Z1787⟩,⟨(R u116 Z2691 116),(R Z6462 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z618,Z3632,(R Z7652 u104 104),Z618⟩,⟨Z1216,Z4628,Z1216,Z1216⟩,⟨(R u8 Z2030 8),Z5557,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2858,Z6916,Z2858,Z2858⟩⟩,⟨⟨Z751,Z3820,Z751,Z751⟩,⟨(R u27 Z1398 27),Z5087,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z5843,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7038,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3275,Z7229,(R u1 Z101 1)⟩,⟨Z929,Z4236,Z929,Z929⟩,⟨Z1626,Z5297,Z1626,Z1626⟩,⟨Z2541,Z6225,Z2541,Z2541⟩⟩,⟨⟨Z481,Z3447,(R Z7445 u104 104),Z481⟩,⟨(R u94 Z1132 94),Z4456,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1889 101),Z5446,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6538 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z671,Z3670,Z7680,Z671⟩,⟨Z1249,Z4680,Z1249,Z1249⟩,⟨(R u108 Z2144 108),Z5679,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2889,Z6940,Z2889,Z2889⟩⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,⟨Z1446,Z5112,Z1446,Z1446⟩,⟨Z2355,Z6032,Z2355,Z2355⟩,⟨Z3105,Z7065,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3298,(R Z7271 u104 104),(R (R u68 Z191 68) u100 100)⟩,⟨(R u91 Z977 91),Z4280,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1646 94),Z5320,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2580 116),Z6310,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3531,Z7476,(R u27 Z518 27)⟩,⟨(R Z1170 u21 21),Z4520,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1910 37),Z5475,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2777,(R Z6620 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z699,Z3742,(R Z7770 u104 104),Z699⟩,⟨(R Z1329 u30 30),Z4917,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2197 108),Z5739,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2936 121),Z6977,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z791 8),Z3883,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1532 94),(R Z5156 u100 100),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2392,(R Z6070 u104 104),Z2392,Z2392⟩,⟨(R Z3180 u30 30),Z7089,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z7142,(R u65 Z21 65)⟩,⟨Z826,Z4123,Z826,Z826⟩,⟨(R u94 Z1552 94),Z5187,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2438,Z6116,Z2438,Z2438⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3337,Z7342,(R (R Z350 u69 69) u72 72)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4348,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨Z1734,(R Z5363 u100 100),Z1734,Z1734⟩,⟨Z2632,(R Z6369 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u108 Z595 108),Z3591,(R Z7541 u104 104),(R u108 Z595 108)⟩,⟨Z1203,(R Z4584 u100 100),Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,Z6900,Z2824,Z2824⟩⟩,⟨⟨Z724,Z3783,Z724,Z724⟩,⟨(R u91 Z1384 91),Z5073,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5805,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z2974 121),(R Z7014 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,Z7192,(R u1 Z45 1)⟩,⟨Z901,Z4184,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5220,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2468 108),Z6172,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u1 Z424 1),Z3417,Z7406,(R u1 Z424 1)⟩,⟨Z1114,Z4408,Z1114,Z1114⟩,⟨(R Z1813 u100 100),Z5402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6472,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z640,Z3639,Z7658,Z640⟩,⟨(R u8 Z1220 8),Z4648,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2086,Z5579,Z2086,Z2086⟩,⟨Z2863,Z6922,Z2863,Z2863⟩⟩,⟨⟨Z755,Z3825,Z755,Z755⟩,⟨(R u27 Z1402 27),Z5093,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z5850,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7044,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3279,Z7235,(R u68 (R u65 Z117 65) 68)⟩,⟨Z933,Z4252,Z933,Z933⟩,⟨(R Z1630 u30 30),Z5302,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2561,Z6246,Z2561,Z2561⟩⟩,⟨⟨Z488,Z3460,Z7451,Z488⟩,⟨(R u94 Z1136 94),Z4472,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1894 101),Z5452,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2755,Z6561,Z2755,Z2755⟩⟩,⟨⟨Z676,Z3692,Z7687,Z676⟩,⟨(R Z1253 u72 72),Z4696,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2154 108),Z5702,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u116 Z2898 116),Z6945,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,⟨(R Z1470 u30 30),Z5129,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2374,Z6040,Z2374,Z2374⟩,⟨(R u121 Z3132 121),Z7072,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3302,Z7297,(R u37 (R u1 Z207 1) 37)⟩,⟨Z985,Z4292,Z985,Z985⟩,⟨Z1650,Z5326,Z1650,Z1650⟩,⟨Z2584,(R Z6317 u104 104),Z2584,Z2584⟩⟩,⟨⟨(R u91 Z544 91),Z3543,Z7481,(R u91 Z544 91)⟩,⟨(R u85 Z1177 85),Z4536,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1914 37),Z5480,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2790,(R Z6626 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u94 Z703 94),Z3747,Z7789,(R u94 Z703 94)⟩,⟨(R u94 Z1345 94),Z5008,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2205 108),Z5750,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2941 121),Z6992,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z795 8),Z3890,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1536 94),Z5162,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨(R Z3184 u30 30),(R Z7110 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3234,(R Z7150 u104 104),(R u65 Z26 65)⟩,⟨Z830,Z4136,Z830,Z830⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,Z6130,Z2445,Z2445⟩⟩,⟨⟨(R u8 Z357 8),Z3375,(R Z7371 u104 104),(R u8 Z357 8)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4364,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R Z1760 u100 100),Z5371,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2675 116),Z6390,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u68 Z602 68),Z3596,Z7554,(R u68 Z602 68)⟩,⟨(R u8 Z1207 8),Z4596,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1995 101),Z5528,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2832,Z6905,Z2832,Z2832⟩⟩,⟨⟨Z733,Z3789,Z733,Z733⟩,⟨(R u91 Z1389 91),Z5077,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2287 37),Z5812,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2978 121),Z7025,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3267,Z7199,(R u68 (R u65 Z65 65) 68)⟩,⟨Z906,Z4204,Z906,Z906⟩,⟨(R u91 Z1597 91),(R Z5273 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,Z6186,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z443 65),Z3434,Z7425,(R u65 Z443 65)⟩,⟨(R u85 Z1124 85),Z4424,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1819,Z5417,Z1819,Z1819⟩,⟨(R u37 Z2703 37),Z6482,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z645,Z3652,(R Z7664 u104 104),Z645⟩,⟨Z1232,Z4657,Z1232,Z1232⟩,⟨Z2117,(R Z5616 u100 100),Z2117,Z2117⟩,⟨Z2873,Z6927,Z2873,Z2873⟩⟩,⟨⟨Z760,Z3833,Z760,Z760⟩,⟨(R u91 Z1422 91),Z5098,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z5868,Z2341,Z2341⟩,⟨(R (R Z3076 u44 44) u52 52),Z7052,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3283,(R Z7249 u104 104),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z4264,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u94 Z1635 94),Z5309,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2568 116),(R Z6262 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z504,Z3491,Z7458,Z504⟩,⟨Z1140,Z4488,Z1140,Z1140⟩,⟨(R u101 Z1899 101),(R Z5466 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2764,(R Z6606 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z684,Z3708,Z7739,Z684⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4712,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2158 108),Z5706,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2915 57),(R Z6951 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z779 8),Z3875,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5137,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2379,Z6048,Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7077,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z272,Z3309,Z7302,Z272⟩,⟨(R (R Z1012 u4 4) u52 52),Z4303,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1659,Z5341,Z1659,Z1659⟩,⟨Z2592,Z6326,Z2592,Z2592⟩⟩,⟨⟨(R u91 Z554 91),Z3564,Z7503,(R u91 Z554 91)⟩,⟨Z1183,Z4548,Z1183,Z1183⟩,⟨(R u101 Z1938 101),Z5487,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,Z6884,Z2800,Z2800⟩⟩,⟨⟨(R u94 Z707 94),Z3754,(R Z7807 u104 104),(R u94 Z707 94)⟩,⟨Z1357,Z5052,Z1357,Z1357⟩,⟨(R u108 Z2253 108),(R Z5767 u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2946,Z6998,Z2946,Z2946⟩⟩,⟨⟨Z804,Z4056,Z804,Z804⟩,⟨(R u94 Z1540 94),Z5168,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2415,Z6084,Z2415,Z2415⟩,⟨(R u94 Z3193 94),Z7116,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u94 Z3199 94),Z7132,(R u1 Z10 1)⟩,⟨Z813,Z4088,Z813,Z813⟩,⟨(R u94 Z1545 94),Z5177,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2430,Z6096,Z2430,Z2430⟩⟩,⟨⟨(R Z298 u69 69),Z3314,Z7333,(R Z298 u69 69)⟩,⟨(R u68 Z1021 68),Z4320,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5352,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2619 u52 52),Z6341,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z565,Z3572,Z7511,Z565⟩,⟨(R u85 Z1189 85),(R Z4564 u100 100),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1958,Z5496,Z1958,Z1958⟩,⟨Z2805,Z6891,Z2805,Z2805⟩⟩,⟨⟨Z712,Z3762,(R Z7817 u104 104),Z712⟩,⟨(R u27 Z1374 27),Z5065,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2262 108),(R Z5778 u100 100),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2951 57),Z7004,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3247,Z7173,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4156,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z5211,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2457 u44 44),(R Z6139 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u8 Z368 8),Z3384,Z7383,(R u8 Z368 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4384 u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1773,Z5385,Z1773,Z1773⟩,⟨(R u116 Z2684 116),Z6458,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3618,Z7649,(R u108 (R u68 Z609 68) 108)⟩,⟨(R u8 Z1213 8),Z4616,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2000 101),Z5552,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,Z6912,Z2853,Z2853⟩⟩,⟨⟨Z745,Z3814,Z745,Z745⟩,⟨(R u27 Z1395 27),Z5084,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z5819,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2998,Z7034,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3272,(R Z7207 u104 104),(R u65 Z70 65)⟩,⟨Z920,Z4227,Z920,Z920⟩,⟨Z1623,Z5292,Z1623,Z1623⟩,⟨(R u121 Z2516 121),(R Z6202 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z472,Z3443,Z7432,Z472⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4444,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 Z1876 37),Z5439,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2734 101),Z6490,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3665,Z7676,(R Z668 u69 69)⟩,⟨Z1242,Z4671,Z1242,Z1242⟩,⟨(R Z2140 u44 44),Z5676,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2884 u52 52),Z6936,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z766,Z3858,Z766,Z766⟩,⟨(R u91 Z1427 91),Z5106,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2351,Z5907,Z2351,Z2351⟩,⟨(R u116 Z3096 116),Z7059,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3292,(R Z7267 u104 104),(R (R u68 Z188 68) u72 72)⟩,⟨(R u91 Z970 91),Z4271,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u94 Z1643 94),Z5316,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2577,Z6301,Z2577,Z2577⟩⟩,⟨⟨Z510,Z3512,(R Z7466 u104 104),Z510⟩,⟨Z1158,Z4508,Z1158,Z1158⟩,⟨(R u37 Z1907 37),(R Z5472 u100 100),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2774,(R Z6617 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z695 u30 30),Z3719,(R Z7747 u104 104),(R Z695 u30 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z5735,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),Z6973,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z785 8),Z3880,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1529 94),(R Z5153 u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2385,Z6066,Z2385,Z2385⟩,⟨Z3166,Z7085,Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u94 Z3203 94),(R Z7137 u104 104),(R u1 Z16 1)⟩,⟨Z822,Z4112,Z822,Z822⟩,⟨(R u94 Z1549 94),Z5182,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2434,Z6110,Z2434,Z2434⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3321,Z7338,(R (R Z347 u69 69) u72 72)⟩,⟨(R u116 Z1028 116),Z4336,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨(R u116 Z2626 116),Z6356,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3578,Z7528,(R (R Z590 u4 4) u44 44)⟩,⟨Z1199,(R Z4576 u100 100),Z1199,Z1199⟩,⟨(R u37 Z1962 37),Z5503,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2813,Z6896,Z2813,Z2813⟩⟩,⟨⟨(R u94 Z716 94),Z3776,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1381 91),Z5070,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5788 u100 100),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z2955 57),(R Z7010 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3259,Z7182,(R u1 Z42 1)⟩,⟨Z894,Z4172,Z894,Z894⟩,⟨(R u91 Z1584 91),Z5216,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,Z6158,Z2464,Z2464⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3397,Z7402,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1107,Z4400,Z1107,Z1107⟩,⟨Z1788,Z5389,Z1788,Z1788⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6464 u104 104),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z621,Z3633,Z7654,Z621⟩,⟨(R u8 Z1217 8),Z4636,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2031 8),Z5568,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2859,Z6917,Z2859,Z2859⟩⟩,⟨⟨Z752,Z3822,Z752,Z752⟩,⟨(R u27 Z1399 27),Z5088,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z5847,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7039,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3276,(R Z7230 u104 104),(R u1 Z104 1)⟩,⟨Z930,Z4240,Z930,Z930⟩,⟨(R Z1627 u30 30),Z5299,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2548,Z6234,Z2548,Z2548⟩⟩,⟨⟨Z482,Z3449,Z7447,Z482⟩,⟨Z1133,Z4460,Z1133,Z1133⟩,⟨(R u101 Z1890 101),Z5448,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6540 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z672,Z3689,Z7681,Z672⟩,⟨(R Z1250 u72 72),Z4684,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2145 108),Z5689,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u116 Z2890 116),Z6941,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨Z2367,Z6034,Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7067,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3299,Z7280,(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨(R u91 Z979 91),Z4284,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1647 94),Z5323,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u116 Z2581 116),Z6312,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3536,Z7477,(R u27 Z522 27)⟩,⟨Z1173,Z4524,Z1173,Z1173⟩,⟨(R u37 Z1911 37),Z5476,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2778,(R Z6621 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u94 Z700 94),Z3743,(R Z7771 u104 104),(R u94 Z700 94)⟩,⟨(R Z1330 u30 30),Z4962,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2198 108),Z5747,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2937 121),Z6979,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z792 8),Z3884,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1533 94),Z5158,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2398,(R Z6071 u104 104),Z2398,Z2398⟩,⟨(R Z3181 u30 30),Z7090,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R Z7146 u104 104),(R u65 Z22 65)⟩,⟨(R Z827 u72 72),Z4124,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1553,Z5188,Z1553,Z1553⟩,⟨Z2439,Z6121,Z2439,Z2439⟩⟩,⟨⟨(R Z352 u69 69),Z3339,(R Z7354 u104 104),(R Z352 u69 69)⟩,⟨(R u68 Z1032 68),Z4352,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1735,Z5364,Z1735,Z1735⟩,⟨Z2639,(R Z6370 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z596 68),Z3593,(R Z7543 u104 104),(R u68 Z596 68)⟩,⟨(R u8 Z1204 8),(R Z4585 u100 100),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,Z6901,Z2829,Z2829⟩⟩,⟨⟨Z726,Z3784,Z726,Z726⟩,⟨(R u91 Z1385 91),Z5074,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z5808,Z2276,Z2276⟩,⟨(R u121 Z2975 121),(R Z7015 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3264,Z7193,(R u68 (R u65 Z62 65) 68)⟩,⟨Z903,Z4188,Z903,Z903⟩,⟨(R u91 Z1591 91),Z5221,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,Z6174,Z2471,Z2471⟩⟩,⟨⟨(R u65 Z434 65),Z3420,Z7409,(R u65 Z434 65)⟩,⟨(R Z1121 u30 30),Z4412,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1814 u100 100),Z5410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6473,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z642,Z3641,Z7659,Z642⟩,⟨(R u8 Z1221 8),Z4652,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2093 121),Z5584,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,Z6923,Z2867,Z2867⟩⟩,⟨⟨Z757,Z3828,Z757,Z757⟩,⟨(R u27 Z1403 27),Z5095,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z5852,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7045 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3280,Z7236,(R u68 (R u65 Z118 65) 68)⟩,⟨Z934,Z4256,Z934,Z934⟩,⟨Z1631,Z5305,Z1631,Z1631⟩,⟨(R Z2562 u52 52),Z6248,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z498,Z3465,Z7452,Z498⟩,⟨Z1137,(R Z4476 u100 100),Z1137,Z1137⟩,⟨(R u101 Z1895 101),Z5453,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,Z6564,Z2758,Z2758⟩⟩,⟨⟨Z678,Z3694,(R Z7733 u104 104),Z678⟩,⟨Z1254,Z4700,Z1254,Z1254⟩,⟨(R u108 Z2155 108),Z5703,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2900,Z6947,Z2900,Z2900⟩⟩,⟨⟨Z776,Z3868,Z776,Z776⟩,⟨(R (R Z1472 u21 21) u30 30),Z5134,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2376,Z6042,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z7073,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3304,Z7298,(R u37 (R u1 Z212 1) 37)⟩,⟨Z989,Z4296,Z989,Z989⟩,⟨Z1651,Z5331,Z1651,Z1651⟩,⟨Z2585,(R Z6318 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z546 91),Z3546,Z7482,(R u91 Z546 91)⟩,⟨(R u85 Z1178 85),Z4540,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1915 37),Z5481,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2792,(R Z6628 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z704,Z3749,(R Z7803 u104 104),Z704⟩,⟨Z1347,(R Z5017 u100 100),Z1347,Z1347⟩,⟨Z2222,(R Z5755 u100 100),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6993 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z796,Z3891,Z796,Z796⟩,⟨(R u94 Z1537 94),Z5163,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2406,Z6079,Z2406,Z2406⟩,⟨Z3186,Z7112,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3240,(R Z7151 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z859 65),Z4140,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z6134,Z2449,Z2449⟩⟩,⟨⟨(R u8 Z361 8),Z3376,(R Z7372 u104 104),(R u8 Z361 8)⟩,⟨(R u85 Z1070 85),Z4368,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u100 100),Z5372,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2677 116),Z6393,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u108 Z604 108),Z3613,Z7643,(R u108 Z604 108)⟩,⟨Z1208,Z4600,Z1208,Z1208⟩,⟨(R u101 Z1996 101),Z5529,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,Z6907,Z2837,Z2837⟩⟩,⟨⟨Z737,Z3792,Z737,Z737⟩,⟨(R u91 Z1390 91),Z5079,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),Z5813,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2979 121),Z7026,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3268,Z7200,(R u65 Z66 65)⟩,⟨Z908,Z4208,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5278,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2480 108),Z6188,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u65 Z447 65),Z3436,(R Z7426 u104 104),(R u65 Z447 65)⟩,⟨(R u85 Z1125 85),Z4428,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5422,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u37 Z2712 37),Z6484,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z647,Z3656,(R Z7665 u104 104),Z647⟩,⟨Z1234,Z4660,Z1234,Z1234⟩,⟨Z2126,Z5637,Z2126,Z2126⟩,⟨Z2874,Z6929,Z2874,Z2874⟩⟩,⟨⟨Z761,Z3835,Z761,Z761⟩,⟨(R u91 Z1423 91),Z5099,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R (R Z3077 u44 44) u52 52),Z7053,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3284,Z7251,(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z4265,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u94 Z1636 94),Z5312,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u116 Z2570 116),(R Z6264 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z506,Z3495,Z7459,Z506⟩,⟨(R u94 Z1141 94),Z4492,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1901 101),(R Z5467 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2766,(R Z6608 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z686,Z3710,(R Z7742 u104 104),Z686⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4716,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2159 108),Z5707,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2924 57),Z6953,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z780,Z3876,Z780,Z780⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5139,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2380,Z6054,Z2380,Z2380⟩,⟨(R u121 Z3144 121),Z7079,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3310,Z7304,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4304,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5345,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z555 91),Z3566,(R Z7504 u104 104),(R u91 Z555 91)⟩,⟨Z1184,Z4552,Z1184,Z1184⟩,⟨(R u101 Z1939 101),Z5488,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,Z6885,Z2801,Z2801⟩⟩,⟨⟨Z708,Z3755,(R Z7809 u104 104),Z708⟩,⟨(R u27 Z1363 27),Z5053,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),(R Z5768 u100 100),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),Z6999,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z806,Z4072,Z806,Z806⟩,⟨(R u94 Z1541 94),Z5170,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2418,Z6090,Z2418,Z2418⟩,⟨(R u94 Z3194 94),Z7117,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39828 ok39828)
