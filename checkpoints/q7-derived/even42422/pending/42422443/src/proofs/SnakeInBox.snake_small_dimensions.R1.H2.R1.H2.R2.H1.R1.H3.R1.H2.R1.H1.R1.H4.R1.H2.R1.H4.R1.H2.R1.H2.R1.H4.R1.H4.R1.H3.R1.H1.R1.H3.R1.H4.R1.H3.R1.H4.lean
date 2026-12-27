import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s35800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 9445624766435030515744) (lf 57349)) (node (lf 53330676293663) (lf 7084333443002902364200) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1112479277309526028) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8559982881516640485388) (lf 16443580645) (lf 16443580645))) (node (node (lf 122891) (lf 3211609) (lf 8707863105269526151228) (lf 122891)) (node (lf 7046766629) (lf 6641611587432091074604) (lf 7046766629) (lf 7046766629)) (node (lf 15705260238) (lf 135800424169504) (lf 15705260238) (lf 15705260238)) (node (lf 1941613) (lf 666610816082149390) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 1144006672784883723) (lf 10268893319) (lf 10268893319)) (node (lf 532521) (lf 8264979113515059462196) (lf 532521) (lf 532521)) (node (lf 66526426882133) (lf 7305541231908302716936) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 8707863079980758712334) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 9371954879332323426328) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341499) (lf 9372062998708729348180) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701915) (lf 846751502642413576) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224768221) (lf 6936696432321592819738) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335431) (lf 3244315) (lf 8707908125872637149216) (lf 1335431)) (node (lf 123708011454621) (lf 7822257249148155150376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620096901280) (lf 1153057303689166860) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407143297191) (lf 738667310608580620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113261375774854) (lf 3342687) (lf 9445795924111591833670) (lf 113261375774854)) (node (lf 15772016813) (lf 9371810775139363586092) (lf 15772016813) (lf 15772016813)) (node (lf 16040714439) (lf 1112519960850972708) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 8781343811501069385742) (lf 16980484269) (lf 16980484269))) (node (node (lf 84628054252200188107210760) (lf 8486204919017992585240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 134702859460773) (lf 9371846811632964010042) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769369) (lf 8190993954647226564616) (lf 66526963769369) (lf 66526963769369)) (node (lf 991351) (lf 8707556838504631844884) (lf 991351) (lf 991351))) (node (node (lf 121506840682645) (lf 7084360458003596869660) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 9150621013826612281444) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 1044909887320686600) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726655) (lf 8560136011600552755226) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 990882084149723172) (lf 11074183301)) (node (lf 55528894341157) (lf 9371810772940340330536) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1112510063769780238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 8117459182130410602508) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403111059) (lf 3162479) (lf 8781650099156684619868) (lf 10403111059)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 1044943977214443590) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 8191093037137563779086) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590957989897477251082) (lf 8486258962213521129496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 9371954901322555981888) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 9445399573259522048008) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445145505848) (lf 8560027921910960783380) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52229017165851) (lf 9150593952646429409308) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 1112477078017802248) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 8781713103371979554824) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023808577) (lf 8781641055673546145818) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 891816086218522684) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 9371909852132142661672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512009) (lf 1153019920830693396) (lf 13490512009) (lf 13490512009)) (node (lf 16712016041) (lf 9445723834631716569100) (lf 16712016041) (lf 16712016041))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468943) (lf 7896071250339426730030) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 1112519964743286878) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 8560181040999756775438) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 7896107267041817853976) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 9371954905720602493000) (lf 8120639513) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 8117288043145546956808) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816747) (lf 1071938082557329428) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218043535) (lf 9298023791147809767454) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 1112516660436992008) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 5682263784414951669772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 8707601881097975398432) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548869) (lf 3326221) (lf 1062937480238137376) (lf 548869)) (node (lf 6509830169) (lf 8486285992607378423848) (lf 6509830169) (lf 6509830169)) (node (lf 70922862567457) (lf 135799081992204) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676901) (lf 6051252709085342334988) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3178845) (lf 9445777904215524180028) (lf 95118293049477)) (node (lf 128104447402121) (lf 6862999537914772619308) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1112516662047604768) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 8707529813608332689422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 1135030259721961539) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 7896107282434980642868) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 8559919828922833928200) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852564533) (lf 8781695092272004923406) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223397525) (lf 6641584557038233780252) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845873339) (lf 9371954913417183887446) (lf 16845873339) (lf 16845873339)) (node (lf 69825364451359) (lf 8707709954294892953608) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527069) (lf 8191075029336124031002) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 9445795903220870905888) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 8486340035802906968104) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14295834757) (lf 1112473779885522958) (lf 14295834757) (lf 14295834757)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122893) (lf 3514795) (lf 1062970465587003480) (lf 122893)) (node (lf 102266259734690) (lf 9150485875051465343020) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714383) (lf 990895284127760444) (lf 16040714383) (lf 16040714383)) (node (lf 69826438324327) (lf 7305631307199385174030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 88520954929289) (lf 8264852997332330070040) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9150485886046581620800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 9445372551661757775880) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2040055) (lf 7305631310497920057364) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 9371810766343270563868) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 9372081032898448162936) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8191345235418162102280) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985919) (lf 891797394520850458) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1071946878650351652) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 8486403086197690269736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177416278150) (lf 1112516660839645198) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196222757233557544) (lf 8781541968785162420236) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 29139004497941) (lf 3309935) (lf 8781713149551467921500) (lf 29139004497941)) (node (lf 12684992677) (lf 9298194935630231552044) (lf 12684992677) (lf 12684992677)) (node (lf 981902380739747986) (lf 135804584968280) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1958125) (lf 9445471634152094990350) (lf 1958125) (lf 1958125))) (node (node (lf 120407194837147) (lf 7895981166252251250712) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 9298276011418640646208) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 7305604282303086018568) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 8117414150532183326740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357615255) (lf 9150620974244193681436) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472877) (lf 1112492471180820488) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976450695200) (lf 5682236762817187397644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889394241) (lf 8707908122574102265882) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4899151881) (lf 3227975) (lf 990895278289256508) (lf 4899151881)) (node (lf 11745435815) (lf 9298167911833444024360) (lf 11745435815) (lf 11745435815)) (node (lf 15638012041) (lf 1112497969947000858) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 9445732841830971326476) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 9371810776238875213870) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1071984266676387944) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 990869989521817614) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 9371846792941266337816) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9150620998433449492552) (lf 16711622837) (lf 16711622837)) (node (lf 121510733455517) (lf 8781370829800298774536) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 8781641052375011262484) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104918) (lf 6641602578033813061672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1071955126732570632) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171569856) (lf 846764696781946912) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 8560280130087163756576) (lf 286731)) (node (lf 88521357631641) (lf 6862999535715749363752) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 1112511163147206668) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616163) (lf 8117288045344570212364) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 11544002701) (lf 3293533) (lf 1044943972181147718) (lf 11544002701)) (node (lf 828755251310133384) (lf 7896017206044386557996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 1112519960582537248) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 6051225688587089690638) (lf 15906726117) (lf 15906726117))) (node (node (lf 1253401) (lf 6198808653873847435288) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 5460875831733246869512) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712114389) (lf 9445804900524521013262) (lf 16712114389) (lf 16712114389))) (node (node (lf 86322065875085) (lf 8412471988117571960860) (lf 86322065875085) (lf 86322065875085)) (node (lf 16845856923) (lf 9372081014206750490710) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 8117459179931387346952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131196) (lf 9445453626350655242266) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 8191201135623248773156) (lf 2483200005)) (node (lf 11208532131) (lf 7379562412976084877352) (lf 11208532131) (lf 11208532131)) (node (lf 15302459524) (lf 1112479277443743758) (lf 15302459524) (lf 15302459524)) (node (lf 57731273498697) (lf 846753701665669132) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 106505) (lf 3309929) (lf 1062971565098647640) (lf 106505)) (node (lf 128655344124066) (lf 9298113870836938735660) (lf 128655344124066) (lf 128655344124066)) (node (lf 1843401) (lf 1044938479656304700) (lf 1843401) (lf 1843401)) (node (lf 13503584176538449985582) (lf 8560009904213916385294) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 101715631349897) (lf 6641584554839210524696) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 8265105220901695832128) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 6936642379230459625480) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 8560009907512451268628) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 8486403079600620503068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899919622172) (lf 806222407751811080) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 9445723832432693313544) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 990876586591584282) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3195197) (lf 8781641061171104284708) (lf 10134560903)) (node (lf 125906229436579) (lf 7896161319033439420456) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 1112518859862933518) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 1044912086343942156) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 9445804944504986124382) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 9372080991117006307372) (lf 15906349229) (lf 15906349229)) (node (lf 51133264076821) (lf 130853897093208) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105581) (lf 8191201123528620867598) (lf 2105581) (lf 2105581))) (node (node (lf 120407194820755) (lf 7084360455804573614104) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 8265105225299742343240) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 8559982879317617229832) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 9445579723841686962196) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 9371702681051725103134) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971869) (lf 135798813556744) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212065) (lf 7305550241306580729868) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680481138641207360) (lf 9445795899922336022554) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 1071960072789884988) (lf 110512261243017)) (node (lf 15503515811) (lf 9298185926231953539112) (lf 15503515811) (lf 15503515811)) (node (lf 745549) (lf 1112518860668239898) (lf 745549) (lf 745549)) (node (lf 15906726115) (lf 8781713105571002810380) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 8265105211006091182126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 1153051258992459884) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1071934784022446094) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 8265105198911463276568) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 738665111585325064) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 8781650059574266019860) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1318945) (lf 8264916056523206393896) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1153057303420731400) (lf 12953575583) (lf 12953575583)) (node (lf 59930430972003) (lf 8559955859918876213260) (lf 59930430972003) (lf 59930430972003)) (node (lf 3383707) (lf 8707709967489032486944) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 8560289137286418513952) (lf 1106053)) (node (lf 123705863954585) (lf 8486313014205142695976) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305118368) (lf 1112518859728715788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808365639) (lf 8781370831999322030092) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044522893318) (lf 3244383) (lf 8781641079862801956934) (lf 81605370723245044522893318)) (node (lf 1044936279962468488) (lf 7084387488397454164012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1827023) (lf 1044933530847346724) (lf 1827023) (lf 1827023)) (node (lf 130307900350637) (lf 8117261024846317568014) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 48930482233353) (lf 7822122132363240767512) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447589) (lf 9298194940028278063156) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 6936615357632695353352) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980549813) (lf 7305604288900155785236) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230797) (lf 7895981168451274506268) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 9371981940512506298464) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025195679) (lf 8781541966586139164680) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872510601273245884) (lf 7305757414586021543962) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122437) (lf 3309873) (lf 9445579732637779984420) (lf 1122437)) (node (lf 1859747) (lf 8412580081105698816040) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 1112497969141694478) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 8707709956493916209164) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 3244397) (lf 1071984262045827160) (lf 1812111379)) (node (lf 7315234853) (lf 9371909854331165917228) (lf 7315234853) (lf 7315234853)) (node (lf 6107619411) (lf 1153024870713393212) (lf 6107619411) (lf 6107619411)) (node (lf 17114718443) (lf 6936714440123032567822) (lf 17114718443) (lf 17114718443))) (node (node (lf 828750302635278472) (lf 7822176175558769311768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 9371909865326282195008) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8191020976244990836744) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943320) (lf 6936714443421567451156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414155484147122316) (lf 8486466129995403804700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399665325) (lf 1112470480947937288) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329689) (lf 9445732839631948070920) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023841401) (lf 1071941381092212762) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 9445732855025110859812) (lf 11208351879)) (node (lf 125905424130181) (lf 8412679160297501147176) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646791) (lf 1153057303823384590) (lf 1646791) (lf 1646791)) (node (lf 15638241481) (lf 8191345237617185357836) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 130303739076749) (lf 9297969756748374245422) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 1071977669606621276) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 9445579720543152078862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952629915) (lf 7896071238244798824472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 9371909869724328706120) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983244) (lf 6051252706886319079432) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114833147) (lf 8707754996888236507156) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421577519247) (lf 9371720695450234617886) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 1112510063367127048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821469) (lf 8559928838321111941132) (lf 17248821469) (lf 17248821469)) (node (lf 17249067201) (lf 738678305724858400) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7379454317793297612932) (lf 3293515) (lf 8707854098070271393852) (lf 7379454317793297612932)) (node (lf 1384489) (lf 9371981909726180720680) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855844362) (lf 1112492472791433248) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16846282987) (lf 5903624714399380570126) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309060) (lf 3309953) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 385065) (lf 8486529190285791756334) (lf 385065) (lf 385065)) (node (lf 1108007568553853078) (lf 5682227753418909384712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 8707854072781503954958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521685) (lf 8412724187497681911832) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 8707601867903835865096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 9445777882225291624468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214846489) (lf 9297933724652820332584) (lf 2214846489) (lf 2214846489)) (node (lf 17114325179) (lf 1112473779751305228) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 7305604284502109274124) (lf 15906676963) (lf 15906676963)) (node (lf 3260681) (lf 8117459193125526880288) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 990879885126467616) (lf 90117)) (node (lf 35736342732825) (lf 7895990182247599030312) (lf 35736342732825) (lf 35736342732825)) (node (lf 8657575999) (lf 891811141905858572) (lf 8657575999) (lf 8657575999)) (node (lf 15638241445) (lf 8707556834106585333772) (lf 15638241445) (lf 15638241445))) (node (node (lf 221195) (lf 3227993) (lf 8781650081564498575420) (lf 221195)) (node (lf 57727112224777) (lf 7895990184446622285868) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628109) (lf 990890335050367008) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429613) (lf 8117234003248553295886) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429659287) (lf 1135002771931029550) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474180087848) (lf 9297996781644673400884) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 48934106603545) (lf 630578720528236552) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566565) (lf 8781650056275731136526) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 7084261378811794538524) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 8486511197877514797142) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8117414143935113560072) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 7305631313796454940698) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3277083) (lf 8781695102167609573408) (lf 1335443)) (node (lf 123708011454617) (lf 7896044225443127574568) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 806225706689396750) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 8117306059743079727116) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113261375897743) (lf 3375457) (lf 9445804931310846591046) (lf 113261375897743)) (node (lf 12550774947) (lf 7896107278036934131756) (lf 12550774947) (lf 12550774947)) (node (lf 13893165199) (lf 1153019921904435236) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590573) (lf 9445426598155821203470) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107194376) (lf 9150287705672744402968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6936804533563976614036) (lf 9298167921729048674362) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426767385) (lf 8559928836122088685576) (lf 66526426767385) (lf 66526426767385)) (node (lf 1040503) (lf 8781343814799604269076) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638221) (lf 7084387479601361141788) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 9298276032309361573990) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 1062924286098604040) (lf 122610245099679) (lf 122610245099679)) (node (lf 69827243663455) (lf 8707709964190497603610) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1220741) (lf 3506485) (lf 999889283538681892) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 7896107275837910876200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 999897533097164814) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 8191246158425383026700) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14161240211) (lf 3211631) (lf 9445732885811436437596) (lf 14161240211)) (node (lf 59927477723173) (lf 8486529189186280128556) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 1062958375723958342) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 8560027918612425900046) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957988797898440714) (lf 9297915701458217795608) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 9371972915721065496640) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 5903651732698609958920) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283577) (lf 8781388850795878055956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 52229017165839) (lf 9298167905236374257692) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 806234502379896840) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313249) (lf 9445795890026731372552) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 9445723842328297963546) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8191246184813662093372) (lf 1122313)) (node (lf 8412526037914533249156) (lf 8412724196293774934056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 806232304564568090) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 8560289126291302236172) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 8486367060699206123566) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1153043562411065438) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8707754993589701623822) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 8265042148516679974936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 8486529204579442917448) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 8191075019440519381000) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816731) (lf 8191345242015231868948) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592719) (lf 8265042151815214858270) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 1062947927477813256) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483)) (node (lf 17249050817) (lf 8781388857392947822624) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 1071944679627096096) (lf 155655)) (node (lf 53330676293657) (lf 9150368779262130241576) (lf 53330676293657) (lf 53330676293657)) (node (lf 8657575969) (lf 990890333708189708) (lf 8657575969) (lf 8657575969)) (node (lf 16443547813) (lf 6936696424625011425292) (lf 16443547813) (lf 16443547813))) (node (node (lf 94568470126724) (lf 3195229) (lf 8781713131959281877052) (lf 94568470126724)) (node (lf 101716168319113) (lf 7084360466799689891884) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 1062947929088426016) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845393964) (lf 8781316789903305113614) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14429708439) (lf 1144037459110920259) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 8486403092794760036404) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 8707493781512778776584) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852433461) (lf 9445777878926756741134) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397517) (lf 7379454319987958022172) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 9150621006130030886998) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 8781496930589865377800) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 8560009910810986151962) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 9445804910420125663264) (lf 2483101701)) (node (lf 1008911880453079196) (lf 9150422822457658785832) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369576581) (lf 806232303759261710) (lf 15369576581) (lf 15369576581)) (node (lf 9076870067985174806694) (lf 8781388846397831544844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 122889) (lf 3178857) (lf 1071977664975962200) (lf 122889)) (node (lf 128654538801314) (lf 9371846803936382615596) (lf 128654538801314) (lf 128654538801314)) (node (lf 15101190345) (lf 1112510066856788028) (lf 15101190345) (lf 15101190345)) (node (lf 69826438291503) (lf 720654011610693646) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954912905) (lf 9150296712871999160344) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 9298059838636526469184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297449857048) (lf 5682263782215928414216) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089207) (lf 720657310145576980) (lf 2089207) (lf 2089207))) (node (node (lf 121506572181645) (lf 7896107269240841109532) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 806221308240166920) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 8560280116893024223240) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358756543) (lf 8560181047596826542106) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 8191345250811324891172) (lf 4764803079)) (node (lf 88255274414894044227608580) (lf 9150485872852442087464) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575462789254) (lf 1062927584633184270) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257893) (lf 9445624755439914237964) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801155093) (lf 3342703) (lf 9445777922907221852254) (lf 46732801155093)) (node (lf 11611185293) (lf 9371981911925203976236) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 127555362160728) (lf 1744981) (lf 1744981)) (node (lf 1958121) (lf 7305757407988951777294) (lf 1958121) (lf 1958121))) (node (node (lf 102814874558611) (lf 8264916047727113371672) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 9372062987713613070400) (lf 2023591) (lf 2023591)) (node (lf 53332555816989) (lf 693629115311538184) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 8191201126827155750932) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357615247) (lf 9298275991627431346204) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 891811141637423112) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976316444704) (lf 5903597691702104670220) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 70926620958785) (lf 8781695098869074690074) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 79791760605869319544422404) (lf 3260743) (lf 999902477678215228) (lf 79791760605869319544422404)) (node (lf 11342766215) (lf 9371954888128416448552) (lf 11342766215) (lf 11342766215)) (node (lf 15638012041) (lf 999897533902471194) (lf 15638012041) (lf 15638012041)) (node (lf 7315742819) (lf 8707908114877520871436) (lf 7315742819) (lf 7315742819))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452239) (lf 7896107279136445759534) (lf 16040452239) (lf 16040452239)) (node (lf 52232775720983) (lf 1153049059969204328) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 999877188910776334) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025429) (lf 7896161310237346398232) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526441) (lf 9371981927318366765128) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 9445453616455050592264) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 9445723839029763080212) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 7084324435803647606824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 1071931486091722760) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 666609716570521612) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8117414157129253093408) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 8707854082677108604960) (lf 286739)) (node (lf 106113677910173) (lf 7084360464600666636328) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 1044933529236733964) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273482311) (lf 8191075021639542636556) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 94568470126724) (lf 3342685) (lf 1062958370959065158) (lf 94568470126724)) (node (lf 1044936279962468516) (lf 8264952087519248678956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989263) (lf 1153019921635999776) (lf 6375989263) (lf 6375989263)) (node (lf 16980484331) (lf 6936669404126758780942) (lf 16980484331) (lf 16980484331))) (node (node (lf 18143619751945) (lf 6346382606463792283672) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 9298122882434240004148) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 5682236760618164142088) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 5903651739295679725588) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186389) (lf 8486258964412544385052) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 9150612004428334268512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 8191246156226359771144) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345000124) (lf 8117306067439661121562) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 8560136017098110894116) (lf 9463472261)) (node (lf 1351843) (lf 7822284270745919422504) (lf 1351843) (lf 1351843)) (node (lf 125358554284164) (lf 846775145766289422) (lf 125358554284164) (lf 125358554284164)) (node (lf 57731273498665) (lf 8117414146134136815628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 270349) (lf 3342697) (lf 1071978764487606360) (lf 270349)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 15034073288) (lf 1062952878165819452) (lf 15034073288) (lf 15034073288)) (node (lf 13503584176538181550126) (lf 8707583856803861233678) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 720660063086346376) (lf 6862945483724127797272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515699) (lf 8486466149786613104704) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 7305577260705321746440) (lf 6376087579) (lf 6376087579)) (node (lf 66528306077785) (lf 8707583860102396117012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117288054694580748428) (lf 9150485866255372320796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899516968988) (lf 639585921863368712) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051161) (lf 8560289124092278980616) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445881518900173848766) (lf 999883785980543002) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 8560289139485441769508) (lf 11208302727)) (node (lf 99517413531813) (lf 8265096200508301541416) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 1071955127135223822) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 1062926485121859596) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 15906218125) (lf 7084360467899201519662) (lf 15906218125) (lf 15906218125)) (node (lf 14832804051) (lf 140749501890648) (lf 14832804051) (lf 14832804051)) (node (lf 2105577) (lf 8560136005003482988558) (lf 2105577) (lf 2105577))) (node (node (lf 120409073901723) (lf 7896017195049270280216) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 8412679177889687191624) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057741) (lf 8707556831907562078216) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 891794095985967124) (lf 8389615707) (lf 8389615707))) (node (node (lf 105014166282383) (lf 6420241643651337650206) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 990866690986631176) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821471) (lf 639588118806249484) (lf 17248821471) (lf 17248821471)) (node (lf 17249067261) (lf 9445804907121590779930) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 756688309476966532) (lf 3195211) (lf 1153024867290513468) (lf 756688309476966532)) (node (lf 11745419399) (lf 9371972902526925963304) (lf 11745419399) (lf 11745419399)) (node (lf 876621) (lf 806234503990509600) (lf 876621) (lf 876621)) (node (lf 16846266603) (lf 9445795892225754628108) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309074) (lf 3178881) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362461229) (lf 9150593962542034059310) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951430) (lf 1153052358504087662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 1152999578523074574) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 8486466127796380549144) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 8265105231896812109908) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 8117306057544056471560) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492541) (lf 9445732846229017837588) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022470681) (lf 8412490009113151242280) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 806222408020246540) (lf 17114341567) (lf 17114341567)) (node (lf 64328745951333) (lf 8781316788803793485836) (lf 64328745951333) (lf 64328745951333)) (node (lf 3178761) (lf 8781496943784004911136) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 8707863089876363362336) (lf 1204357)) (node (lf 123708011454623) (lf 9150395800859894513704) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231151800) (lf 1071955127001006092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 9445453618654073847820) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 96217938911367) (lf 3277151) (lf 9445732873716808532038) (lf 96217938911367)) (node (lf 1044936279962452104) (lf 9297996777246626889772) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1958095) (lf 1112516662316040228) (lf 1958095) (lf 1958095)) (node (lf 139104127639725) (lf 8191048001141289992206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48932092846089) (lf 7895909108658213191704) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916265447573) (lf 9298276004821570879540) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 7305550239107557474312) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547861) (lf 693635712381304852) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730843) (lf 9150359765465805717532) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 9298276029010826690656) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 9445624753240890982408) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 846761398247063578) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 891802892078989348) (lf 10000375941)) (node (lf 1351717) (lf 8486367057400671240232) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 98415820865550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 8781496932788888633356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3260781) (lf 1071986461069115480) (lf 10134659219)) (node (lf 4094009357) (lf 8412724198492798189612) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 1153057306910392380) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791))) (node (node (lf 828750302635262088) (lf 7895963151853741735960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023609) (lf 8486511185782886891584) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 8559955857719852957704) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 7305649324896429572116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615890572) (lf 9150548916650155622428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399665309) (lf 806229004821676040) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690018337) (lf 8707908112678497615880) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841377) (lf 1153006175592841242) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 125906229502117) (lf 8486466136592473571368) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 891811142442729492) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 8560280119092047478796) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304812884109) (lf 7084387489496965791790) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832803989) (lf 1153042462899437660) (lf 14832803989) (lf 14832803989)) (node (lf 2023669) (lf 891790797451083790) (lf 2023669) (lf 2023669))) (node (node (lf 981886983818403986) (lf 8265006119719660945432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 8486511190180933402696) (lf 4362543129) (lf 4362543129)) (node (lf 105180088500219139439820828) (lf 6936696422425988169736) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 8781541973183208931348) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014032031887) (lf 9371729702649489375262) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 999897532694511624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101304993) (lf 8707502790911056789516) (lf 15101304993) (lf 15101304993)) (node (lf 17249050873) (lf 8117306070738196004896) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 900812294652502150) (lf 3277139) (lf 8781641074365243818044) (lf 900812294652502150)) (node (lf 2751782949) (lf 9298275998224501112872) (lf 2751782949) (lf 2751782949)) (node (lf 1794255) (lf 891811143248035872) (lf 1794255) (lf 1794255)) (node (lf 1958123) (lf 6051198666989325418510) (lf 1958123) (lf 1958123))) (node (node (lf 5838675991) (lf 900812289282998283) (lf 5838675991) (lf 5838675991)) (node (lf 532527) (lf 9150620984139798331438) (lf 532527) (lf 532527)) (node (lf 9076798001593970114710) (lf 5903588682303826657288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 8781641049076476379150) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477261) (lf 8486511163792654336024) (lf 33537319477261) (lf 33537319477261)) (node (lf 11584834534455804051482) (lf 9150593983432754987092) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1135028616763703452) (lf 8781388844198808289288) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 8781713109969049321492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749209) (lf 9371720700947792756776) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 806232303625043980) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 693631314334793740) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293449) (lf 8560181050895361425440) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 999887084515426336) (lf 155653)) (node (lf 53330676293661) (lf 8264925063722461151272) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575905) (lf 1112497969007476748) (lf 4362575905) (lf 4362575905)) (node (lf 16443613413) (lf 8781343810401557757964) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3277145) (lf 9445732868219250393148) (lf 1155085)) (node (lf 7046766601) (lf 8264925065921484406828) (lf 7046766601) (lf 7046766601)) (node (lf 6241755149) (lf 1112510064977739808) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944845590604) (lf 8191020979543525720078) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671546515) (lf 1135012667535654923) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 8265006135112823734324) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 8117197971152999383048) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566549) (lf 9445732842930482954254) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569877) (lf 7895918118056491204636) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001528627387) (lf 9150593984532266614870) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 8191201120230085984264) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 720660608680460314) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 89070240841860) (lf 3293467) (lf 9445777888822361391136) (lf 89070240841860)) (node (lf 864779649745649816) (lf 8264979106917989695528) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 680003) (lf 1112470481350590478) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 8191093036038052151308) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837191354310790) (lf 3440993) (lf 999920069864292440) (lf 927837191354310790)) (node (lf 15772115117) (lf 8265042159511796252716) (lf 15772115117) (lf 15772115117)) (node (lf 16040845519) (lf 891816092325429308) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 6051252710184853962766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520954929301) (lf 9297861658262689251352) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 7896107289032050409536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584173128) (lf 8707502788712033533960) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 974951) (lf 9445426601454356086804) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 9372063008604333998182) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 1071931485487562760) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 8781496940485470027802) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1351813) (lf 3522869) (lf 1044925280483475492) (lf 1351813)) (node (lf 88255274414894044227608610) (lf 8265042157312772997160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575865450695) (lf 1112511163281424398) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282128667113555558440) (lf 8560181039900245147660) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 8707908158857985982556) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 9150611975841031946284) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1153030368271532102) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8707601871202370748430) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421711769747) (lf 9371702677753190219800) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 9150620994035402981440) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 6051225685288554807304) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 9445471637450629873684) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52231030448159) (lf 9371954881531346681884) (lf 52231030448159) (lf 52231030448159)) (node (lf 139101174472885) (lf 1112479277041090568) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010280481) (lf 9445804897225986129928) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926889590881) (lf 8781650062872800903194) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 22541666164743) (lf 3162439) (lf 8707755018878469062716) (lf 22541666164743)) (node (lf 8412526040113556504708) (lf 8486511172588747358248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908937) (lf 1112477079225761818) (lf 1908937) (lf 1908937)) (node (lf 136904835670185) (lf 8707863078881247084556) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 9150449847353957941294) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721043) (lf 1153057309192093790) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056439) (lf 8781541969884674048014) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 8486403077401597247512) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 9150611991234194735176) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 8560009900915381501960) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8560280123490093989908) (lf 17114816699) (lf 17114816699))) (node (node (lf 7010483411371519295630) (lf 9371846796239801221150) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 1112518859460280328) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (node (lf 17249018081) (lf 9445471644047699640352) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 1153009474127724576) (lf 286727)) (node (lf 6510092321) (lf 9297942731852075089960) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 1112510063635562508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041039229092) (lf 7305631306099873546252) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10470137988) (lf 3244381) (lf 9445804925813288452156) (lf 10470137988)) (node (lf 128104447385737) (lf 7379508371979579588652) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 1112518861070893088) (lf 7449731143) (lf 7449731143)) (node (lf 110016824868412175078228012) (lf 9445399576558056931342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429642887) (lf 1144052852273938499) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 9371846808334429126708) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 8781280757807751200776) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980582645) (lf 8781713106670514438158) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638235) (lf 7895963154052764991516) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325083) (lf 9298194958719975735382) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664186958) (lf 9445579717244617195528) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 8707583863400931000346) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 7305757420083579682852) (lf 1409392645)) (node (lf 1008911880453079192) (lf 9297996775047603634216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15302557896) (lf 1112477078420455438) (lf 15302557896) (lf 15302557896)) (node (lf 1908841) (lf 9445471633052583362572) (lf 1908841) (lf 1908841))) (node (node (lf 270351) (lf 3211625) (lf 1153042459476590680) (lf 270351)) (node (lf 128655344124076) (lf 8265096202707324796972) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695945) (lf 999902483382517820) (lf 1695945) (lf 1695945)) (node (lf 13503584176538450182222) (lf 8117288046444081840142) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715631349909) (lf 9297870665461944008728) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 9371846814931498893376) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 5903624711100845686792) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 8117288049742616723476) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730837) (lf 8265042150715703230492) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 1112466082901360648) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8707854069482969071624) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 8707755000186771390490) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 8560280132286187012132) (lf 4764852231)) (node (lf 125905424130211) (lf 9298059825442386935848) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575865442438) (lf 1062947927880466446) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835916005) (lf 990868890010189836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801187861) (lf 3359091) (lf 8781713150650979549278) (lf 46732801187861)) (node (lf 15906218149) (lf 9298276000423524368428) (lf 15906218149) (lf 15906218149)) (node (lf 51133264076883) (lf 135805256138840) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105583) (lf 846754801177296910) (lf 2105583) (lf 2105583))) (node (node (lf 120409073885339) (lf 9150359763266782461976) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 9372081002112122585152) (lf 2023575) (lf 2023575)) (node (lf 51133398294557) (lf 8117261021547782684680) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186360) (lf 8707709960891962720276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014166282395) (lf 9372062967922403770396) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 1112497968739041288) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321437) (lf 6051171644292049518604) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421270592) (lf 9445777885523826507802) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 1044938474623008828) (lf 92919001325703)) (node (lf 15503532199) (lf 8486529186987256873000) (lf 15503532199) (lf 15503532199)) (node (lf 647245) (lf 1044933530176258074) (lf 647245) (lf 647245)) (node (lf 8255283307) (lf 8781695091172493295628) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 131403384938639) (lf 8265042160611307880494) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1071986465699643500) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1044913185855569934) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069845) (lf 8265096191712208519192) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 9298276015816687157320) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 6936714436824497684488) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607261) (lf 8560289130689348747284) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8191210140627843072142) (lf 7822194198753371848744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 1112519958971924488) (lf 12953575611) (lf 12953575611)) (node (lf 1053968771944571042) (lf 8117234002149041668108) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3514795) (lf 8191201133424225517600) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 8781641058972081029152) (lf 548883)) (node (lf 123705863954589) (lf 7896017203845363302440) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197728417) (lf 1112516660705427468) (lf 141300197728417) (lf 141300197728417)) (node (lf 61029942616135) (lf 8560009903114404757516) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171471) (lf 3162463) (lf 1071965570348023878) (lf 1171471)) (node (lf 1044928033423917192) (lf 8486313016404165951532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731087) (lf 846775147242684452) (lf 7449731087) (lf 7449731087)) (node (lf 15906726061) (lf 7305604285601620901902) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233365) (lf 7084252369413516525592) (lf 48930482233365) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 9150593965840568942644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 5903597689503081414664) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549861) (lf 6051225691885624573972) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230805) (lf 9150341751067296202780) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 9298185957018279116896) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 8560181037701221892104) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513899808129212) (lf 8560027925209495666714) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 8707709969688055742500) (lf 10000343173)) (node (lf 15235063971) (lf 7896071247040891846696) (lf 15235063971) (lf 15235063971)) (node (lf 15302557828) (lf 891790796242968590) (lf 15302557828) (lf 15302557828)) (node (lf 66527500755017) (lf 8191201122429109239820) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 270345) (lf 3178861) (lf 1153043558988234840) (lf 270345)) (node (lf 4094009381) (lf 8486466138791496826924) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 1112518862949941308) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 8781370833098833657870) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 828750302635278484) (lf 7084306412609045069848) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564857) (lf 9150548936441364922432) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 666607517547266056) (lf 14967087323) (lf 14967087323)) (node (lf 70926621024345) (lf 8781370836397368541204) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8117414157133615939732) (lf 9371846795140289593372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187757) (lf 1112467182413004808) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 8707863076682223829000) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 1044919782925336602) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3309885) (lf 8707863092075386617892) (lf 13355786375)) (node (lf 125905692598437) (lf 9150539916047970631720) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 1112519959374577678) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 1071933684510818316) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915460010125) (lf 7896017207143898185774) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785941) (lf 999920075568562268) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753462198504) (lf 8707709957593427836942) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 837756402579759250) (lf 8264952076524132401176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 8486466154184659615816) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 8781343808202534502408) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8117459186528457113620) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326799) (lf 7895981169550786134046) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 990890333439754248) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321377) (lf 8117206980551277395980) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002305) (lf 6936714450018637217824) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 900803497552822404) (lf 3244363) (lf 8191345264005464424508) (lf 900803497552822404)) (node (lf 15503581351) (lf 9150620980841263448104) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 1112479278651703328) (lf 876611) (lf 876611)) (node (lf 1941739) (lf 9445804899425009385484) (lf 1941739) (lf 1941739))) (node (node (lf 7822230218758660702340) (lf 3211649) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 385069) (lf 9298167915131978907694) (lf 385069) (lf 385069)) (node (lf 1108007568553951382) (lf 5239505895649074839560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 8191345238716696985614) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 9150548914451132366872) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 8486466160781729382484) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 8191093033839028895752) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889361469) (lf 8707908119275567382548) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342749213) (lf 8486276985408123666472) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1112467182681440268) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971941) (lf 5903651734897633214476) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211529) (lf 9445579730438756728864) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 8781650066171335786528) (lf 1335429)) (node (lf 106113677893785) (lf 9297969753449839362088) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231151776) (lf 1112519959240359948) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777095) (lf 6936714439023520940044) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95668115988614) (lf 3293535) (lf 8707908146763358076998) (lf 95668115988614)) (node (lf 11745468579) (lf 9150449846254446313516) (lf 11745468579) (lf 11745468579)) (node (lf 1695887) (lf 1062947929356861476) (lf 1695887) (lf 1695887)) (node (lf 16980484325) (lf 8559982882616152113166) (lf 16980484325) (lf 16980484325))) (node (node (lf 84628054144109948558278664) (lf 8264843990133075312664) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101716973625493) (lf 8265006138411358617658) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 639585919782993928) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547829) (lf 8117261028144852451348) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223348365) (lf 9371720694350722990108) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 9372063005305799114848) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862863) (lf 990866690986934280) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023825007) (lf 8117414153830718210074) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8117459195324550135844) (lf 11074117765)) (node (lf 55528357437477) (lf 9150449844055423057960) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 135799216209934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 9445579719443640451084) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 3309933) (lf 8560289170271767347292) (lf 10403094675)) (node (lf 7315365933) (lf 8486511174787770613804) (lf 7315365933) (lf 7315365933)) (node (lf 14430150867) (lf 135802974306374) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 738668410120208398) (lf 17114718439) (lf 17114718439))) (node (node (lf 32437673631771) (lf 8264898033328603856920) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9150593972437638709312) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 8707529810309797806088) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950812216) (lf 8117306064141126238228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 9298122869240100470812) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1112473779482869768) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 8781695088973470040072) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 8560280126788628873242) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8781695104366632828964) (lf 13355901063)) (node (lf 125906229436549) (lf 9150548923247225389096) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 1044933529773604884) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899561) (lf 8707854071681992327180) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062952877763625100) (lf 8486340039101441851438) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206549) (lf 1044957171353976926) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 8117459183229922230286) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 8486367048604578218008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 9150593976835685220424) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715726983196) (lf 7305631303900850290696) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 990873288056700948) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218076303) (lf 7896071241543333707806) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 1112511162878771208) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 8781289767206029213708) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 8191093047033168429088) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 9445723861019995635772) (lf 900812294652502148)) (node (lf 3825541157) (lf 9372062974519473537064) (lf 3825541157) (lf 3825541157)) (node (lf 1925327) (lf 1112497970349654048) (lf 1925327) (lf 1925327)) (node (lf 1925347) (lf 6936642382528994508814) (lf 1925347) (lf 1925347))) (node (node (lf 10268893331) (lf 900812289283219496) (lf 10268893331) (lf 10268893331)) (node (lf 368681) (lf 9298194936729743179822) (lf 368681) (lf 368681)) (node (lf 53332287348821) (lf 6051162634893771505672) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 9445723835731228196878) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521677) (lf 9150593950447406153752) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 9298167936022699835476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232471708) (lf 9445471630853560107016) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672121417788) (lf 9445795896623801139220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 53328528793625) (lf 6641611585233067819048) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 1112477078286237708) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 8117261023746805940236) (lf 15369789605) (lf 15369789605)) (node (lf 3326217) (lf 8707755003485306273824) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 1044923081460219936) (lf 286725)) (node (lf 4362346521) (lf 8412499016312405999656) (lf 4362346521) (lf 4362346521)) (node (lf 8657575997) (lf 98415686647820) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 9445426597056309575692) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 81000834017453136196747268) (lf 3293529) (lf 8707908141265799938108) (lf 81000834017453136196747268)) (node (lf 92919941079177) (lf 8486285994806401679404) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315496973) (lf 1044933530578911264) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590572) (lf 8559955861018387841038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 1135012667535679552) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 9298023803242437673012) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 8190984947447971807240) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 8707908115977032499214) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 8264852999531353325596) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107355) (lf 9298167937122211463254) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701855) (lf 8560136001704948105224) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 8117288053041151606810) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3326235) (lf 8781713116566119088160) (lf 1089541)) (node (lf 1008894837821505688) (lf 8412553059507934543912) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369674953) (lf 806229005224329230) (lf 15369674953) (lf 15369674953)) (node (lf 9076843046387410583718) (lf 8560027917512914272268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739465) (lf 3490145) (lf 1044956066809086040) (lf 1006739465)) (node (lf 15772115119) (lf 8486403088396713525292) (lf 15772115119) (lf 15772115119)) (node (lf 14966972559) (lf 103366106218556) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 6936696425724523053070) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 9371648634557661675544) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 8265042170506912530496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 8781289765007005958152) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974935) (lf 6936696429023057936404) (lf 974935) (lf 974935))) (node (node (lf 121508719763613) (lf 9298023790048298139676) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 9372081023002843512934) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 1152996279988191240) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634616894) (lf 9445579727140221845530) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1062939679261392932) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8412616109902717845544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583378350214) (lf 1044933529370951694) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13282196222757367775272) (lf 8707754992490189996044) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1220629) (lf 3285391) (lf 8781695135152958406748) (lf 1220629)) (node (lf 59927477723149) (lf 9150620983040286703660) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 120958292295768) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 8781388847497343172622) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008792731) (lf 7822194189957278826520) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 9371981922920320254016) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 6936669400828223897608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 846758099712180244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 9150611967044938924060) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557073053) (lf 846775145363636232) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450695256) (lf 5460875833932270125068) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889590849) (lf 9445732849527552720922) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2751668233) (lf 3211591) (lf 9445624781828193304636) (lf 2751668233)) (node (lf 11342766243) (lf 9150593959243499175976) (lf 11342766243) (lf 11342766243)) (node (lf 1646729) (lf 891811142845382682) (lf 1646729) (lf 1646729)) (node (lf 1925227) (lf 8781650055176219508748) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226767) (lf 9298023799943902789678) (lf 12819226767) (lf 12819226767)) (node (lf 48934106587207) (lf 1062977067421630568) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 9445624756539425865742) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 9150485864056349065240) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 9371972920119112007752) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 8707583853505326350344) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 8707854076080038838292) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 9150593953745941037086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 1071931485487259656) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 6936642381429482881036) (lf 15772459235) (lf 15772459235)) (node (lf 17249018049) (lf 7305757417884556427296) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 8191345248612301635616) (lf 155659)) (node (lf 87046201075363972919820312) (lf 9371729708147047514152) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691421857) (lf 999897532962947084) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 720652912099065868) (lf 1892455) (lf 1892455))) (node (node (lf 11543879812) (lf 3277149) (lf 990900775847395398) (lf 11543879812)) (node (lf 128105521160329) (lf 7822230229749414133804) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181903) (lf 1071955128343183392) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944442740780) (lf 5903651735997144842254) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7895918115861830975622) (lf 5829873772398985314328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 8265105214304626065460) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 9445363544462503018504) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 9445795893325266255886) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682651) (lf 8264898035527627112476) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845889723) (lf 9371981935014948159574) (lf 16845889723) (lf 16845889723)) (node (lf 105784551419033653416149022) (lf 891787498916200456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131228) (lf 8781370839695903424538) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 846766895805202468) (lf 2483134469)) (node (lf 1008911880453062808) (lf 9371783751342576058408) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14228717700) (lf 806234502782550030) (lf 14228717700) (lf 14228717700)) (node (lf 66527500755045) (lf 7305757406889440149516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214699017) (lf 3228009) (lf 1044957166320730200) (lf 2214699017)) (node (lf 128655344107682) (lf 9150539918246993887276) (lf 128655344107682) (lf 128655344107682)) (node (lf 1843407) (lf 1112511166368432188) (lf 1843407) (lf 1843407)) (node (lf 13503516619794991923246) (lf 8191075022739054264334) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094446217) (lf 6346436649659320827928) (lf 101715094446217) (lf 101715094446217)) (node (lf 516119) (lf 8486457142587358347328) (lf 516119) (lf 516119)) (node (lf 6376104027) (lf 6051198663690790535176) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 8191075026037589147668) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730829) (lf 8412616103305648078876) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 639585917299965960) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 8781641045777941495816) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 9445624763136495632410) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 8707854084876131860516) (lf 9597689991)) (node (lf 125905692565667) (lf 9371846801737359360040) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1062927585371848718) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 999876089399148556) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 9445795937305731367006) (lf 83417800140907063963435012)) (node (lf 12684992653) (lf 9372062976718496792620) (lf 12684992653) (lf 12684992653)) (node (lf 64327672078421) (lf 129754385449048) (lf 64327672078421) (lf 64327672078421)) (node (lf 1941737) (lf 8117414147233648443406) (lf 1941737) (lf 1941737))) (node (node (lf 102815008776339) (lf 9297933715856727310360) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 9371900862525073948744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 8191047997842755108872) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8781496937186935144468) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326811) (lf 9372080982320913285148) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 98415418212360) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 6936615359831718608908) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238152835136) (lf 8781713113267584204826) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 92919001325701) (lf 3342663) (lf 1062952873400926268) (lf 92919001325701)) (node (lf 11745419427) (lf 9150611973642008690728) (lf 11745419427) (lf 11745419427)) (node (lf 630851) (lf 1112516661644951578) (lf 630851) (lf 630851)) (node (lf 16040960235) (lf 9445777877827245113356) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 9371846805035894243374) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151126) (lf 1112519965682810988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 1062927584633487374) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 9150539907251877609496) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 9372062992111659581512) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 7305649318299359805448) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889558109) (lf 8707863083279293595668) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8191210140077751713934) (lf 7895981175048344272936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1153019920025387016) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8560136014899087638560) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 9445723845626832846880) (lf 548899)) (node (lf 106113677910169) (lf 8264952085320225423400) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 1062947927746248716) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616103) (lf 8707583855704349605900) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3154370575) (lf 3211615) (lf 8560280150977884684358) (lf 3154370575)) (node (lf 8560118005452542083208) (lf 9297969755648862617644) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695943) (lf 891811143516471332) (lf 1695943) (lf 1695943)) (node (lf 139104127639781) (lf 693632413846421518) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 48929945329673) (lf 7379400274593406222360) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025198314593337364) (lf 9298167918430513791028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865737) (lf 6051171642093026263048) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549845) (lf 6936669407425293664276) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 7379472334386467536924) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9150621011627589025888) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 8707754990291166740488) (lf 140202833862875) (lf 140202833862875)) (node (lf 9335178535360133824700) (lf 8707601877799440515098) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8781496945983028166692) (lf 11074084997)) (node (lf 1368227) (lf 8265006128515753967656) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 891811142040076302) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8560136003903971360780) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3195245) (lf 1062977062656868440) (lf 1204243)) (node (lf 3020201997) (lf 9298122878036193493036) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 1071960077420576828) (lf 5839167571) (lf 5839167571)) (node (lf 16040943847) (lf 9445453619753585475598) (lf 16040943847) (lf 16040943847))) (node (node (lf 828746454143238280) (lf 7379454317788934766616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515687) (lf 9298122889031309770816) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8117233999950018412552) (lf 14832853203) (lf 14832853203)) (node (lf 66527500640313) (lf 9445453623052120358932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939724) (lf 8265105201110486532124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 806225706286743560) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 8781650052977196253192) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 1062934181703254042) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3326269) (lf 8781650068370359042084) (lf 10134610055)) (node (lf 125906229469349) (lf 8265105207707556298792) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745161) (lf 1153019920428040206) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016101) (lf 1152998479011446796) (lf 16712016101) (lf 16712016101))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304812884133) (lf 8486313017503677579310) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916693) (lf 1112518865097424988) (lf 14295916693) (lf 14295916693)) (node (lf 1007733) (lf 8781496933888400261134) (lf 1007733) (lf 1007733))) (node (node (lf 981871590655615122) (lf 7379562404179991855128) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 9150548940839411433544) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 9445426594857286320136) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 8560181044298291658772) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365609119) (lf 8264916051025648255006) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 990866692798906376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 8190993956846249820172) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249067257) (lf 7305649331493499338784) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 900812293645844612) (lf 3260747) (lf 8560280145480326545468) (lf 900812293645844612)) (node (lf 15503515783) (lf 9298194933431208296488) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 846775146974248992) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 5682263785514463297550) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957683957892) (lf 3277185) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362461225) (lf 9371954891426951331886) (lf 4362461225) (lf 4362461225)) (node (lf 1108003719927611542) (lf 5460866824533992112136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 8560280120191559106574) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 9371909843336049639448) (lf 33537319477269) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 9150548947436481200212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008927827197329564) (lf 8560027915313891016712) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68726792364093) (lf 8781695095570539806740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53328528793629) (lf 9150359772062875484200) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 806229005090111500) (lf 12819325087) (lf 12819325087)) (node (lf 15638241507) (lf 6936669403027247153164) (lf 15638241507) (lf 15638241507)) (node (lf 3227913) (lf 891800693055733792) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 9445732852826087604256) (lf 1204359)) (node (lf 123705863938201) (lf 7084387486198430908456) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119008) (lf 1153019920293822476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143526599) (lf 7305649320498383061004) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 113260302033030) (lf 3318163) (lf 8781713137456840015942) (lf 113260302033030)) (node (lf 12550791341) (lf 9298023798844391161900) (lf 12550791341) (lf 12550791341)) (node (lf 14966972615) (lf 1071955128611618852) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 8707556835206096961550) (lf 15906676909) (lf 15906676909))) (node (node (lf 84628054252200188107210772) (lf 8412417942723020161048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103915996881045) (lf 9298023806540972556346) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 8117206978352254140424) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443416757) (lf 8559982885914686996500) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638229) (lf 7084333436405832597532) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504365) (lf 9372081019704308629600) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 999873890375893000) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 8191201130125690634266) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1155205) (lf 3391797) (lf 8560181053094384680996) (lf 1155205)) (node (lf 55528894308389) (lf 9298023796645367906344) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 990890333842407438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 891789697939456012) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161191059) (lf 3342701) (lf 8707863122861712195676) (lf 14161191059)) (node (lf 7315234829) (lf 9150593961442522431532) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 990900781685899334) (lf 14698586323) (lf 14698586323)) (node (lf 16040911023) (lf 8117306060842591354894) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 8412471985918548705304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 9298167925027583557696) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 8781316786604770230280) (lf 16846151899) (lf 16846151899)) (node (lf 113643491687329514818043960) (lf 8191093040436098662420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18144022454287) (lf 8486511165991677591580) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399599773) (lf 806232303356608520) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313305) (lf 9445777875628221857800) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023808609) (lf 8707854079378573721626) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9445777891021384646692) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 9298122875837170237480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 1071955127537877012) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 8781641047976964751372) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 7379562416274619760686) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 1071978769118249054) (lf 16443416725) (lf 16443416725)) (node (lf 2007267) (lf 8191246159524894654478) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 9298023787849274884120) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 9298167929425630068808) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726917660) (lf 720650713075810312) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 1062930883168370708) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592731) (lf 8265006123018195828766) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 1044933528968298504) (lf 4362592315) (lf 4362592315)) (node (lf 17248821409) (lf 9445372553860781031436) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751809) (lf 8560027928508030550048) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 106507) (lf 3178841) (lf 8560289152679581302844) (lf 106507)) (node (lf 2751766537) (lf 9372080988917983051816) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 98417028825120) (lf 1925339) (lf 1925339)) (node (lf 2056427) (lf 7305577264003856629774) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 1134999473395925003) (lf 10671562903) (lf 10671562903)) (node (lf 532525) (lf 7084387492795500675124) (lf 532525) (lf 532525)) (node (lf 48934106603593) (lf 6936606350433440595976) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131093) (lf 8560289127390813863950) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384602653) (lf 9298167903037351002136) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 9298276022413756923988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 6051252716781923729434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346527) (lf 6862972514117985091624) (lf 4362346527) (lf 4362346527)) (node (lf 17114325151) (lf 806234502648332300) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 8191048000041778364428) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 8781541979780278698016) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p35800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc6fa52539c2205bc7c352518562008486f511d8e524472927c4f70b51493637686790c4e1b1a925c0a30d8616aa924c5c30abd47f68fe80a2a48f02c46b3524586160e4a921c2eb0cf60aaa920c7730eee3bf291fc7730eee405a40ec81d01a2237c408523d8166343291dd1e11af548e633f86f8a46f0b2c91ac233055d48ce2d492318a7a13de39784f69077216441d522f8456089c1b6841aa45b12f437c48cf919e1b62915c03b032202f407b522982ba489e00f809ea40b0bac33d920483f327840fc895ea44b483c37c52238bde1a22910c0ff2345470e0ee91c2a43f02e490ec06b01a2486e3fa881391c2204a90cc3450831485690a8574a42f13642699206a42b1364909c4d32411475e2d2872f021613da40ac8d3102946f68de85a7013e12f48eb52118466098a907c67d0901483633f867d0df1464e29a9192a417013c0198076a413481c240517f8e5e45fa903c6790cee1be2902c2b1004202928e0c1cf238143c62ed84b2916f43c445b52038a820562900c239056147fe01b8131051601f28fec6bb090147ee05a80ad1a3547e601e82cb012547d633d91f4a3ef19ec24051f58596455a8f9c0a91c1947c60c5808c90a3238442851ef945a0e5c50e51ed809e02828f5c5b50abd47a602790dea3cf04ac03a51e584fe387a8f1c467234947861659130a3bf00f411991d2a3bb22ec1d88853918e214a8edc2bd0576391a404c8591011476617580a09117238444551d780ae13da8eac019013d474e165825ea3a30bac33d9156a39f1c5c3c851cd82fe157a8e5c03f0c0610c28e4c0bd0f31471e027809ea38b19ec15851c3817a47062a08156a37f069404651bd8e5e1cac2d751bb8e5e1cac2d251b9867e1bd43124823918e208a8dbc23305b946d611982b0a36707542d551b180aa117422451af859208cc13051ad8d1646ae45e88908823104420b834ea3530c3c1868024a34f438c3454839913e20e28d2c04309b610ba8d1c07700ea0dc409a51a183a2074c1a7519f890e00b404390e30d1122f644f88bc8b5b0dc409c45a98b5a11ec2d4519d88fa11fc2d346b98d821ae4240519b820e13d28b3c72b07f2459a3d8c72b0f6146661b98298a32f0c240718367064d465619c833503dd464e2e885788e931ca43a451238e52448a3fbc8d30fed4646394865f22591d36394874ca31f238445b50fd8e5243f28b4d169062d23b61ba90fc86ff0c1c09e837e91d723b4475518d8a66071c09f518b868a107a8c4c2210839461e43288b4a30b1e342bc5183827e460687387fea2471994891517f897a13da430c86110c623a2420c8d9108145f60658316909323b442446bd8caa45f214dc72b0caa1af414d517d84da189a8bdc7150d3a1e3a8bcc72906e61c343308746908b06146fe47ef8fde211218bc305062d45de39587590f5945d6350879491af236446b432b86120caa0f5c83f11a9079e0f3834503d545ce0b68df49e2f3c5c0b88f48a2e31c643c9516f8fde21828b6cfbd1cb6058c80848cd8e521c4c1b487468fe31fc446686d8a2d71794313516990ba20fe473883ea2cf1d943d8516584ea1afc314516382fa3c4a8b0c71d0651206e0b881631e591fb63f6881a864b0c24192432986120ca28afc75506fb0c1c1be487d91da21f28aec7590f5d456e33a9156a2b30684117515784660aaa4a6c94d0a26251a40bc8c7102d1e6629d815686470c2419147958f321b743ca51558e5e040c25e84f4a2a71ca4387896ea2a31c543cb914f8dda18328a2c7292289453638b8796a29728f45198513146d446e394911aa2931cb413885eb0c49108651e8a350a0228ca09dc6dd0dde1382099c13b067204ca20ec421066a10728a3ca41146e1efc51e514586e61c443a5429786e204e41a48296a287068426d8576a28302f40ab513f834a44f601f808ca2770dc414c5139827204dc89bc19d116144d607288b1807602323f5c7eb116144ce16c9131807a023a897c03b03560232896c36f0e9944ae5338729127a44745335129807e10c2893c7292245449601f808ea2470dcc3a6511fa23e0d143d9512186d60dc411645a18e5e1ae424084c30b421d8c27a83450f61447e39584f50dde1eb214dc26d0c510a5614a8337053525be1b9874a92db25b44b7897509fa25f288ec3750e99446e1ba874aa233446452e8a6709fa295288cd11914ae140452951198a0e144c528496da22e25c4280896ca22f141c289896aa22b09d42f28624a2271c3c3a2511191721a22887c55f221b2014447c8c7111d442e25f86f8a2131c5437c51078cea1202337c66f0901441609580ee9067227c41951038c9618343648624a203150424050ff8eee1a3287ec70d0e9143ee169808ea1f3072c04f50f780ee01d487ac371052543ce47388ce90cb237c43250f191c21fd2877c021003a01da4fcc77713f143b600e8430a1d70a3403b480b91be202a874c129069d439e46f881ca1cb207c470880ca1c722f444f8806a1c3200c417c8d3105d437e24e80a0915319a42fa8688914f11f425944ef865a0cbc20644b79152229a070c4b709dd036606c80e1004943761fc8765072509661268259004901c61b8810309ee434c09b849f00aa01c422450db86da087409a50d984ea18aa86bc26d0c4943561a9830504820e9c18a50d3820613d239cc7210e71) (ReplayFast.packedGroup 6 0x16dc87392b4a6c31c54306535f8922211a40cc367064d0c4640c8892816f008c05b82630622033a9aec233059a098292dc2e324b5131626284f6a5d716dc975535b837a16ba9acc2df01414d5e29a8574a6ab02fc9a9c4f109910d563f88355107a0c129a8c33503d14d3e0e0934d8a6604fa926c0450a8a150c950843483b7123492641d983b6076298fd31f09014d2e0979284a69302dc06853478042098a9a0c4d126814d1602f834ea68702e40685341822a034299fc6690d114cf611c85eca67718248de533985560abc13483f505e123e625088f8a66f16d42ac53358bfe44a2999c81510414c2e389930aa663071c463532f8bfe4a5a996c4e926414cae30a8b54a6530dac149532783aa129c8e3532589d24b2498d9320a64717742bc5321891a185421d531f8ce619c437c531d8e3a0caa98dc86911194c66274843ca62f49e437c867309014c5631d8994a6270bac158531190e6225a987c6f309e94c362a2839102b54c2e1b4874881f3182493840f381f2006c07953098a7214ec92253078bf2181421392790af61a5c24053058a861be2981c78924f21202980c1cb255d4b5e0b492d6a5ff00cc87d52fd8946028297dc4a923b14be601c92e0a5ef0d9438f83268ecb0114304843487f30fe43b287b4a5eb179431252f3813e015c1a752f1897a13d2977c033011d4bb64118478a5d714bc2ad50e9826243a2964c52f25914ba61fa9244a5cf163c972c89b10d51e4e38b87928fe721943f952e389820312970c45d00aa01d296fc0b902da04fa96ec76907254b6e1a792d9820a042401252d7817204fa96ac76b0d194b4e24187710d1d4b4600f8074a59f187422252cd82be44f2965c5f50c894b262d9855aa58f129488052c5a48a4802961c42f25831c6c30652bf8062092c06a85ef099610d295ec05500494aee24187710d15254e2748952a57303c438e825b06ce0c9295bc87b11194ad6444855aa5674a1403952b18e461b6447752af83124502956c40d10962172955c531028123c626b86f8909f213c47852a9830600b404352a7808610d2952c68b254711dc2af511f8312447a950c5fd0c161be294fc70f0c9a1794306529d8026091a21fc60f087d4a6e46486aea53300e4947c05508ba01da935d0e70a6204fc00a8846a4af02e40a1524d8c2a0c52925c315240b1abc8fec8c910d9474e0959256a37b010c26d8434a36f14cc463519f824a04b41a7518d8942111a430c8610ef5460e251805b0149447e05e80f0a22f14dc29c85fd0df1440e33d91c5236e0ab2358c66905c21ac247cc61d089123de251805b013d239e02a928e91cb0de4470c4a92409237e01e91d291b312a492546c1894e46f22d0c6c10b41234e372924c91a301fc8cf4071897a01c2467c5e52205231e016918290c712a48fe481b810646323d3c16910351e96395911e8e4f148488b437b860e0dea070c72701c11cf6390873c8e831c843a0473b8e421cea39fc7210e7d1c8e39187a688831c8c3d2443f884611020a1c0830285050604181408877108c21d4315884610fa09fc083027d0c1618283148133020404c443d884610f2043c07f010d2166253926a909f218c42746d991b21b6242bc85910ad20d642c8834904f2164413481990b22062407c859101d21ce4708872905b238441648c191ce233a457c8e711c9212e473884a913f227c47c4855913e215225dc8c70975225646388f6910b231c442488391a622ba43dc8d3110521a64698868908f237c423487991be230243bc8df11291b6646886d8897721ec25d447990ee11e243ac87508f121ce439847890e321e423c484790e211e2198c84706614a5e01c843091db1ca447651918fce464235ec72d0d79466e262919aa2bb1cac8ae51658e5a45928b5c72d22d5444e3949112a25b1ca4896496f8e5225ba88ac72d22291eb639587ac8f6b1cac3da47af8e561eba3a5c7290e951d1e39487468e8b1ca43a247b38e561eca062c30f01890c9e18483268c4f1cb431350d98e5a4362315c72d0c55188e3968622a1ab1c2486a50d78e5a435a312c72d0c4918a63968628a1a71cbc86944f38e5e13ca27dc72f09f513d639784f489f31cbc27c42ed89520bb28dcc6eb237145e624e91c6a2b71f6c8bc5153859a456a32ec65d22a54a56462889b918e226a8c1c07f02d202e48c18086a5271cd43245291808a13643058434a4f314e493c528f806e08cc012528d89d211e421e887311c2219a945c47b0aed232644f88c8a51317dc30086f8a50f1e7c358528580a2014c1a752838cd21ac2321c6150c851ff6019808c80fb21643fe407b80f6006403e52818e2a1e4293fc7770abd43ce19886d921e6211a176c05905da028293ec7150f2d49ee25f854683b307641a752798a6e1be293bd1ab0d190a3e147834e903f238440f52018cfa4802935c54103ba49aa655ccab1c1637dc0b38e32995732ac0b1817d1f3932ae7f581711f0120064708800995332a4655834ea4eb095414a5273816a3622938c0450861437618590dca4df14d42bb526d816234a2935d22702ad49a63b187b0a4cf1ddc3455265816239a2931c033237d498653d8a690f7e29fa92fc4d116f949761508480a4b70b9c1a75259809e495e01a8072a4ab393c39a8e6287270c2c1fb8392a4a7494c0bd816502fe37f2929d253030e)) (q (ReplayFast.packedGroup 6 0xafca0353e7a7ce1fa2a0cc2810626092aa0bc28104fe34eaa0ac1070049503e186823924f150365b293e70459502e38f8328a80f0aec15b9034a803387471c8523856a38a228fc3fb07ee4712286c50d0a3e148c4b1850712cd148e287850916b9147e2868b5112c214845ab450d8a1a147c4b8851d12e9147e291851f17091436282850b0a1a25f2070c58301c14ff6026848f01314e1e14282811af1387615f82b9057a3872474c701270d1fbe3f788e8a71f01742245385808203ba976c0bb01dd4b7e2748b0986262c224b6c96d0e4e2dde5bb85090a062dea5bbcb770a2a2e12393c51b0e4e143c5b952599cc613a472251a7857e1a2a82fc1710a6204fa82dd10d0ab5414e02a84469fbf11fc0a982b09163042407f807483c322c47ef81e128193b0e24e84b29c4f1e7c2c84d77803602320f0c8b11fbe078405a80ad1aee00cc761804f22f2119c91048cf890e469c04348b19162389c467940ea09b063c3cc504589d240fe026843c919f00e44674f958a82073c2d34c9b84da0a4a4c2d28500ed233e4588e271936119c94b842f119e261403a804f2801261681f871b1162389c094917f130a1274a004985a08a07849fe90f1096613842ea821f0432130425f905322f2055c2748ec31f2a071c4c248cf88ce125c02a9297089210bc03b871b04da233a819c53125bd3d0633a82ae916322c489f904d0906416c4f0c2d3224922c6458913f209922c60f08f41116235dc01493fd007e023c046818b034641147ca903309a2045c05c853101a2205444685610eee0b4c82d48b180662784458505d89a24b224f0c9e11d86013c0199179011a0844a0349e1a4c641342418681006607847a093fd010202340c581a31f2a40cc05c85310eee496423389e10966126424b849b20a640fc82e881b084619a497649e1a066175410a85df0442414c82f8795038e101c4f052598912124c2479053207e175464cc461096507860f0938f1fbd0786a05803b03c222c687d905a83c307840568ec283c3502c897904d090650546bb938520a600ec64d8c99009e129c050809f05be078404788b1056606a48198777080a0bac92d905d025e19a492c868b04f222fc41d8302a82b502c89b80b51fbd502642b8892a70b4e14822538fa26e502a9c2d40b226e3f7ca048467282a502c45881911f2a44dc7ef81c1225e41342d9852f00764ff4217938f099640fc2ad848b27095056a05803b011e44bc826848320b6504634f8430a817389ca088e272802389c0588d77006a04aca0554138ffe021aa08c0b31fbd503e0588d76a817013ca03c46700e94e162749384a80302a476153fda7fa35dca00815f0162501a9fed40102be501ca058fdf280202a4761849d238e072c7ca816f27fa40caa05d40b281b02cc713540ba802057c45854079162389aa00c15f2802389ca038fdf011a00cca04c0b51aed501ea008e271e82057ca03904d02da3e543fe808d1aee00640558ec321f3127487c5407a802389c7a0815f24c602346bb801b280a40cc0b58f950f32072c0558ec2a80b0b3c0485403866e04daa00cf4102d205d47ca8fdf016202a46bb8ec327ff072c8bc53fd82be326c64c80b1015205c46bb8ec3209a176c095804f24b21274050822f04d2104c8d0431b825e0c6c07753fb80460aba9fcc04b08794fde05e93f5870e056a9f9c29d00491996332896e8e731bf439c53f18d7e4fbe13a862484df00948d4826f069d4fb63ad875d090123e600c802104c90bbe17781d30145118e231805511f14fae0d28576886719748a28432a7d31c0439f53e787da491297ec05b25f94f963a88440a04b4084812877120214f8e3e983fd0d8645729f0c7190ebe491419a83f522a60c929efc7bd232f0f8c20643d187a2465a9eec5130e792d960a3839296c72d8c5258a490c5e291a5b1cb650c7a18dc5b14b6596d218cc5b247598eb21ec29edc49708be10b4217864b003211228f5c52f23d54f6629a84a509014ea621193a8a7af18549eac6450fd621b29e9c75f055d4f461ff87b4a79f1dac2ba53cd807a46fa9e5c5770afa14b43b593c9908e22d434553c788fa46742d283ff0f5d4e9e29a93a6a78b063c9e1c53b0aed23c626f88f0a7831dac2bc53bf82e214c42ad53bd88f24eee4478558a28306240e79140a77310f49b6850901a14ede25381d5013d4dc6964852f26e14ed616f80a2a76719cc33893b189b24ebe26986f8a75b045c06853ab906a22fa9d4c1db0cd221d29d3c4a70b4d4e962988872a74717a42f280250896112424f919aa743173c2bc539f893e45529cec49f08914e6e2a081eca58f19ec963522b807e48aa9c9c71d27254c4e33d9312a53720bc1234871a53621c29ccc1e1013d4e5e29f867f09014e5629f853d26e54ae645e887090eb21a443a522b817a48ac95c8092a727096c192532f88d24cba9c8c19122794e3e01d845d25f244d4217538d80664e2e0cc808ca7131dc42e18562a70f0d6439d53858b1e21dc44453838af215dc38b875b0df14e0605c934ea6ff120c99f937da3564baa9bdc48305724cfa9bcc88510d54dde44792eaa6eb15142a193738bf2181437c5371911e11e29b7d18f267d48869108074a6db144427e843ca6d7066489e53698c06098a9b3c86910414d964048086a6c7042c27c428f85120a3a95ac531269e) (ReplayFast.packedGroup 6 0x104a2d5073832a4722833c45d252d40e623392968cab117401990390caa01da829c82f222140e624b94669feb14ec0cd857a9c7b073c2a0818d02ad238e47194e91c793e9e34e86d49ea316ec274848b0b1d3b662d88ec29b1b00d48f34cbb806e43aa65cc3750e91238e81c8d8d08ce238c7fa93f3207236340198cbb197253743fe48e391c63e9c81c8d8d24c641f42989073211200cc65d8cb90ffa44dca3f94dd1ea24214a5e8ed92066124c2d98821103e21a444b90450b1e419c2719052a11b125c2235089a0e640e46c6803329b23fd4046908d2112114483384971932087c97c54d983e240e46c68033211a1ff4844845120ce468c21780e525f14fce0568ed8a34700cc02a84972345238e4718ed927e6062ca6c53f3a9da238e81c8d8d0ffa40e46c6849d238e00cc02791ed028a4fcc89247f182ae11ec04f477b8fe2238c3bd4199833214ec24e808d0122006c0ad82a509014e060b09380a68705849a154eda9da3b623a2c7110e8953ee241888b231e156c23b8688a413134c2b29208a8af119490ec60324e140e681c80b11c7940e689e91e102be40e4015827f016a3fd489b818b227e3d447d3907d0172515c227845920e6419c268811700964872a2bc03f016a3fd489b8f5101563b6424e913f227a12cc894842f28fe087ca2b871b210a41cc270906708a6045c27484bd12c153e6211852f0916211aa7bc455275153d62f7842ca28315048a054f388ca17fc21854f18cea0aaaa77c03908ba10ba96ec15325b953b6046803301563632a74d4e901523b62a75c4bd09e553a60598ff529ce02c46c654e7809e45e401c84671d86539610c8074a6bf14bc9af54e388aa076aa3fc49928fd4236a718cb9197600cc3fe846b29ba3b6402a9067211a5362a71c46b0066538603b865b288d423665c8cbb00661ff423594dd1db21b2c846815f226e062c7a88fa70172538c2ea94e0a9c71b2c84684b30932538684294df85c24392a6ec04f22f247a403a8211025d536e05c90e4a9b302b47fa54d7893a028a220c3e70eae0df4427844083d7532c0f588e8a9ab02f40aa531989164c62a69c1830302360a9cec1030269494e3aa877a99571c2418b4819a4a632aa1b0c71f01d220621afc6fd0c7a0d7c39d411f86c24e7207dc0fb023d5346424883ca99f1c1c18b54cd8cc2449aa65c701060953261b194c78e320c923efc7df06de43f2a62c7351cd5530e0d394b4a9831484a17c701285d1c363868744a97f0ff43d947238ea21c8aa5eced9038e4212a5dc13b230152e6387911aa96f438412454b58f0e15e2a59c7570e4552c60e18fb28e270d9438e825706510da63898368a95f02e406a436986d21d2aa56c3690e260c92a55c0a9016234720dfc1bf1d56070477541bf838e06fc8025185834e4612a54c487010d529e0b68dfa88870434221917e825f0fec03a8077116248840978269069d414e24b9052a94b1c4488d41d78f56075c2d554a38d664a542c654a1a23a449c03d549f901e2282872c1c7103643949fe549d878e10723e6c4070eea1f32a4dc03706320a2c12f53f58a764fd2a4cc78b0df1523e29a8499291d525e1a7925b07020aa2a4ac53d0b49524e1c38154a7ef064c9fb549180b60092a47c5cd0b5552361c38158a917065c0485167a2ce4712049c03d0125522601e82d5011d024e16a8092a90f0dac20f54858596023aa2fc40728bd520e0de80a2a903128c02d88f7088e06f4271858ea8ff1754259547d8fc608baa3dc367064551e602681daa8ef134429354758582021aa39c615149124de08b8936a8e31f0c594546f80424524224546d891a0c52902c48d240a0c52a35c79f0b722e72a34c79f173946c624b91b0a8cf01542245465892e43c2a31c5e50c455186035921b019d1fce3f9806a952b0c4c54a5167a2ce1b1aa2fc7750761072606081c902ad51761b28322a8b70c7c12f51578592455aa2cc193238508c6143823104bd181e16b8675288517ee30385fb0df1515e10a88f6a8ab1ddc33488cea8a70b3491a42db85b60242a28c04f244245e2a27c453009613a4973843ca89b05fc2db852f090649faa25c033059e023aa24c1bd2769511e2349296a88b1164216544384660e1c157431580960c52a20d2790ae950fe2e684b2916f22dc035543d813e08b402b8059082150ee08584f4a873192c88a543788b210ba8d1c46100ea111c08191a2a86b030c264505ba0b6021aa19c71709c150c62ca84b2865b075447b41238a6a441a08ec123065a0472a17c3590e794d1602e9344a853101ca1453c383324f0aa16c03f086950ae1198264a853102c7f8535b8f364d6aa13c05b0946111a967c4a1259d509608184f6847b08f411f83b2a68f12642594073a68e01ca331c6630529508e01c8434a07f123c81f5421893a027aa00c1ad01e54e7628d86ff0e7946062b687170f1d167e2cf83ff0f652ac60d78092953713dc9ce84f49533039c06d8024952f4a84547c0450869050e05c802d028646040434a8b89ea1132541d40728011c163828ab10e0e2a3a382c70b0e0a2a5a4e9c9d3150616145424a8995122a7c54b839715352a265448a9907462a2a544c39d07522a22a05c0e928151a3e86e86c681fb040407e80248d0f1a1c239868ea83f1afc22442e985ca0ba41a7541d834e506e3c3857ca80f))) (q (q (ReplayFast.packedGroup 6 0x226440f88692bce04faafec6151c3d4e66447905c97f3129c9cc4bf797f22fdc1a755fb8e6a39a2afcc81f112e1642418c817106151ee3cf8e2c958b51ec03d4ac3958627cc31b8ac49f3b05a47ce55f799da33bc1a74a8b8dee46e45454f179e2e05bc0c38f1cabeb322c646834eabe7232435655f1858a57c2ad2c7872b4957c633488d0a9331e0ca4c55e3abc63ab40bd8eceabdf135405f80f0aa1f543c6a381691a6157b69cd815aa9db16fca7655eb896225b2846c05508c24232af4c349066e04d2af3c00b263109be1378273069d579602a84611b194f4e9e992e891db146c28a8abe8fbf23b43ef822eaa8b00d4aa280f7061e0d3a2e8c53503421742af1c17d030e3a9aaf0c77523d5577e27495dd8b721e7c5c455db986e30e437c55d9846e0ac2937c5cd24dd575e05e818901dd5756247849320c5049e09392b2aba71e343524e27892a14cc0e38e26a69700d403b934b00f557460ba8086ab9f12642d755cd869a0cec09a55cb86120c3412f53f583364fd2ae4c17d02ea34da87ed0fd0e921c442bd558d81ea0c24ac655c782be05620f5c7b903d510263b98409076557162b98796ab870c2c18682b0aab31dccaac55c18ee25562adfc021003a01d2adec88f0ac1112e02a844aab772f845ef834e8e7f146c39f55b98bb615e2adbc6690ee21a12adac4770ab156ce2978d84ab6319a4ad7c7730302233aad6c181010d480e0e7818d070e480aad5c22f01fe08aaad4c4e927f5569ea80815ca2b304ac8ac5419830e5062924c7712491569629d819b0af104be02791e9025e45e2a93c1952a4d48e6158920124714d5e2e69356ab47008497d541382d2562ca0955a18922163aacfc5bb2a7956762f7942aab3706b42be541b835a506a114c415031a08a2accc1a10af9565e0c18771119d542624595089977013c65d559583b2460a11ac2350049564e1c382dc84eb09d431455918a7605729a7c163269d563e0d3857c91b3077446c558d86c60d3a3f8c7f123e1562e2489508ab13045c0b680d0ab0f19a44385585a3561a1a3f8c0190036072c0c587f0ab07027c00f80ef06c60892ac0c01925f555fe17594e8aafb1cbc39585a8aaf70af43bb8686aaf30a3c874807a8d1f0bac119868f23a155de3bb81730abd55d63ea915caae70f6c14f83d6aae309a4149556f80964c62ab6c66926bd55ae40f934eaad319a42468846aacf19a42468872aacb0af43bb93c8aac70fcc3d9468f85921a3c8e2555f8b86557a8ecc4a9008e4762045c03b03520b3c0455561838214cc2c8555f88161dc43e8555d846a17b2aadc81f0281477620391dca74314d49d055598cd21a2aaabc5cf0ae94a9615e877702fe4a9218cc23305920c641325555850a39aaaa9c4a90e561cb4aa8c2eb0cf61b1aaa7c52f1ea155361f883c70831552e1d481ea81830304012554986120c34131554784a60d941e68322951b0c4c5465545806a049c05d80f0aa870a2c143834eaa834bec70c553f8326056aa9ec4e90b1d54ee07f834ea0fb08cc83e5539804a02ec92d414f824e02ec087409d814211f4253802505620274082814ea0fb0b2483e5537835a15daa9ac2c923a150ae164942aaa670ff41f787e8aa2b128ca8a5531857a499a914c4a703ba48a2a95c5312a5554be44888bd25a54f2633493c8a3bb0af43b991dd0d15215e42b88beaa5b004c06a552b82ce156aa92c2332a4954a6060815caa4f14ec2bd5525870e0b24154481d82264e040b080b91039163e0e085330b1d46b6a2687772359522e167948aaa4714ec0ac550981065422a64c541299154869c1848091cf466c473551f85be4bf2a8ec2eb25f9546e28f81e8829f0fdc0a781e8a38f471c09791ecaa3321e445a5163809e00dc8d447a78f4e458c0ba81831f0d458e3d391631e394e6602b9398aa2f14c40b8855eaa2b1cb4397805b0899544e0e58158aa2354440c381831e4d54467f581811e59543e0b781811a555436298852f1a9d542e80881831e614fe624693f8aa1314cc42355078a6607040a05505861e0c2c0ad52278c2a1e7c2748b8e8f33063c0e592270f31540e11992e8aa03151498254ff809e3632974c2af25d20aaa1dec265077a1a928f3c67523cd50ae020831f285553f623f86a4a9db1cd429554e9894e075405154cb8c2a4812a64c0bd02b94bce8d092f2a6b3011c9ac54558e5e042c1a7414787aa051c1ed528789224a1aa27c0ff026950661639454a7bb00c4a0c53a38dce4e8a935c08324d51b0647b86c0a663122ca2751a7890e469a95ac5332661050e0b48142a45748aca16504582ce4ad2038c72f00e1195602a865483d70d640f541d78bae075a393c48f2089038627e80e08dff0444393431b806a0c6a25dc6ff27b9109621284baa9670d64a654231806e08c2a21c3e72965326624b8c98a83b0b24a2153e18bba50721dec3bd27c14fa61ac93e885df12a417752a9890a4aa21e2c3c52991514e33a94528fbb1f74476540b807e10ba99ec67d26791c661b3940a87a31c641e854dd820645fa8cdc72f23350c8637c832104c9536629d818f0af152f61f782f0a8b70a3403d53fb8a5e163a9f9c6690d5d479e1c393fb02a947263b886692779447e26580350256447a888c4e921d7114486bc73516ad422624b846121e142162f2865121ad17462e88576a0fb) (ReplayFast.packedGroup 6 0x3d348979031816238e27f6c04b08a64c64437807d0052045c03580b5016209fc7f88e39279a40d27cfc5b328ed3d2e25482ed05de4bca768c5d3195938d633484910d5d21d622988749b0b108cab44caf817e4a82656d6a320ea32b46c280b1015602d471a8ed11fda44dc3f8913d093a3d2c7cf815f005202e4835811709a20344408881721ce1fe481981bd013e23dc023906308a601ac13f82852062515c83f4cad995e32b4b0290391da202a471a92ef0d3e40e46578cad2c0a3b440548e3525de119c0568fed0ffa5b3c10f807b04aa00e421796a30e3644dc27086f30bbe238cb65805520c6108caea90752c8e3e7c29882b30102420430684830ee21b2c9e49082ad9f5a8c01c8467085e32bc65696051da202a471a80ad1fda5b2c02a90630846575483a96471f3e14c497782b3010240e42f796b12d8a126c84090832d9b120c95cc66925724cfab65d13725de40e438d8467007201dc12a96c509c2196cb64c6f30c195b1e15c8246acf7119c81c84970d9a59eab62c69f22515b0e01f94f2ad83102c47151a78cd2469ab5dc6f30dbe1382b59d1130e8a4a9ab51d6b31fda5aec6c292631c6a32bc65696052d455afe24b845921e15aeeb598fed227e5aeab5ec49d25f619ec17580210902028c96e91c4ad7702c471a56b989b65ade0219436ad6b11948d256b3ad6602d46c256b3995e32b405696051da15ac623384b2ad5f15bca0554398d7e50e2b56c01921bd4d8634e9360ad57042c0ae56a9888a5a9e9c792f0ad4b089c115836d026d1e6624e8798ad4702a476856a18b364bc2968c01b25a148d61649234a9cb45e402794e4ad3f04ac0cf8224a21f060c88792a8ad3b51e4b4dd1fd2d331854334848d0d5d5a5e29885b32d2b071c249532588a24c9228bc51109fe145c5c25425a84a1692361c6c307fa1ebab49c01b003e01dab48c2b7057e413ab47cef501523962b46c6f709ed5a2e1f783fb04595a261fa82aead0f0fec17856858f721efc59f558386821bdc27a553f856e02a476253f1988e02a4609530fa84e016c24e844911ee437c085930f27e14e8e04f80a3003209cc8cf958325e5065629d81950aed4c8e2a2953ea5cb419c22e80552746598a7a8d31925ca3d423c2c78526455a0e2f7942cad030b1c0c088d0acdf00e494b842f0e3659bab3fd3b3090159f624f967b80aa11248428076aa6f1734a9b567988ce51fab3bc4db0ba159d600c805f25ea10c2b39c467287d59c633a966f8cfa1832b36c29f014559ae3349531890654c2a1fc499287d59a6388874aaccf0f4c3ca5665811e00749745217a42e4f62b31d067258253bab30c8f71d86166ca135517890a545aa9cc197012517ae13885eb0c4d4a8e951868ca5cf08cca9c4493892613a4973903eacbf1754869565d897a1382b2dc7e70cae1d1ab2cc2710049552e3e3954aacaf195c88956558c1240e2a01c0a90162344a080c0ff0202027a6fbce331bce05b46fb4a85950a27c417a8a04950b0be417e8a84a5c719c42f641458692500a082c105028a0374971550b81420fec04f47578eae542c70a47578eae396c0ba8f648eaf05e40be8df08b3b1d5c1be45978b3a165c2405653806e09841b29543250a0302b28c19d0ff9593e3888748ac9b016c2518448ac970c2c18781cb03120552882c035220959263c6958e85b30c34184803d05b2097a16dc1a305b55246186830f2921591e0c587fcac8b0acc7a05643861a0c243048262ac8319d4ae149a3861a0c2c989406f80de01b401249a186160c244d189a0ac7f0b447a0c30d06163d02b1ec2cb055158e6167912485530cfc19e830d06160aa4157867b05e107f633a963883ef07dc0fe81f3134907de4ad81f7122958ee5f4827f193d325e5e5827f192d58e6186830b05a60abab1bc03f235109260188248a57b00cc95e5505827203ba9cdc33d06820c2c1878155273654129b4c30d06124da295ec30d061e4af2b1ac30d061e00d495e52298a8248a24d3c04f2c25268e4d383a3134558ce078836701ed56cead98d82a8f751ec71252d58bde4b542ba56318e6a1f42a9fc0bd071654fab0dc17f2c3558be24382c72ab14ebe2fb8601275d57ceaf9886cac5b02fc07b5307835a1e348d284db237a4c1c23d857aac570db409c5629808e10f29e7d291008a10d42f785fd0d0a49e49e754e38096538aaabc5352aad57e60e093810a6657e2204c17706260b0c3b98408ac4f1234274956f0f3e5896435889b0b1953260ee94c8ac4702f4a9f4315a7aa0c52b10c04b29ef1234a7b5365a6ca22fa43ac4230a5e21d4ab755c189065702a36c61508aa0a0c2fa93d528d9587e22a804b0506215e3f981da8813102442b8686ac3b076c8c38688ac371ddc2b156198e6a13a45c255d1805a5742b0bc7eb0c8d5816a7396048b1f163c9c0561583064aa4886905cac2700e48d45611891a1e7c2dc84e90b25583e89e803500ea0394a0548b382de51d241ac645106a22caa3ac02f28e9583688e8b96ac1706f48db54698e6a51a2450c73516d1163e2c78827904e2282935d26b11112c5672583130e6a2c52b04c313161d4cb6228932cac0f13a47a892e52641581601c8467025d580e2fa8ac2ac031bbc3c855ff820613e2af3cb610f4a2d42124c313049152de0c08313296e021a44cc4e90382163c2998165112e)) (q (ReplayFast.packedGroup 6 0x106c6198407160e2c7c18983a1184606744d056e9897a4a2298fc605263d5b9e32d8294adcb014c03b56df8cb6196487756238cb6107c8b9c3430525110635584409bc35b7c64247a78f4e37846fe8ded02c23842374c6e909c137866f091731bc537860bc81671bc11ce60599622896f12dc39c5691ad2202d40598d04ad2338440588d609c475a4471156e39c22588e0548eac9c47397415c8e22a60b588c9919304adbf02cc606516da2da5b7c700817d1f155b8605480b31d615b7e8b6816702e23852a53c0a91d314c562df85b31cd1271e6f594a71c99172e02c809e87cb02cc0568dd486ff0f941bf44b791b612dc2e549b38162395a4d7c7c50f7627324c8c63f135d262e4c589b28c7f264431f93149323271c320899096c714ec2ba49af96c626baac8c5130f8a42b27cecc1101622f7278bc2171bef0fc40f449cf8f7e273a4e1c9c113861ee44e24845908a37dc78b81831f3937de4228df69327112c22384a12291262e4c586350c82264a4c5c98b0c6e26c24e4c217289d26ce4d989950c7227220d8c1bb2b2206c2422d6df108a37840b98dec908b05ac42256df83023c5a5d0c7b914d52d8e4c5863d136518ee5b18ba10c6218fc31d8a7497432e8431a863914dd2e865368641174157b6af68154813b08dc02c809c96f3155c2aa8b78adbb3754b6dc0ab1a095b6639a8b9aa8430164a1056d7805a5062b6ac0ab1a195b4e0558d0aac8709acb2156d18da61784761558980521344ac456cfa7de1132b51c73514955a86228967d8e6a2db294ec48f038e16cc94e53a9acfa4ea2b45c459286e15bc259538989064e22b42c4830ffa4bbc0af82b32b0a158a362c47f0b5e467436283fd0ba61ebab3dc679090159962e986d4acb716fc3b89516aca31dc48f5541f80b6125ca0f92fca7c71b442e846c18b9a14d40ea94e9291e1b049f19356aa7b16eca9e477d84a61df207dc50f01f5590e13380248ec31d843d6561f8626001ab0bc26905e152c622c8d8e8cdf12a433747ab8f560fec2d5424b91ee027c02b84f8837f06fc7c294b11d2d091633a82ac800f092c0038244ac2b1da49745273ac2a49cc6b95615850209fc6d5489989162262ab5d135281554f629981c108a2122ca9e8f51112e002cab5514f8dba453aaeacb17072e2cfaadbc59b26c54a8e37986ed0a8d24b6445918f2545081eade88ba83ff122c43a41f983f207fc103892cab1b1274240556f892e120298fd395263d55368c786868d271a4c2404273893217540ea82ef04e60bb48cf5537808612642339039085e1c6c9ca84d7263d1a5e29a91bd09b61264a9b935709021c549f686970f21542602193730861528e24b845f21e151de010809b056109ce116809f0146007c00c827300ae5a2cac6529d89d240cc41393fa81a34a740685461858a23429f5c0b902d60342834c32d0eff129c0ea8bf929d2175483484f70efd4f3633a9502a32f15142a19288a2d3130425f815aa0d31bbc29e86c30b551dfe2d385a90a7e1b0a3bec365298d1b5e3be86d70efd2c0e1848365069d2bfe3eb86c293b30d4c8b49196875f0ebc2e8877120d10ebe3b9877521510e961d783a515fd275e1c8923893ab275455989d70b162b024eacb0313aa160c4ec4b038b0a161c55c439987320eac1d38b0282730cdc1a48138a753015422e803925f201dc8aa908508954e0e2fc9316a6d30b4cb325355ac2e21b2995c03908ba015403c522ba4564b9613f9273850a0782915cd87050235b27a4c17d02ea3d2290fc0392cf5479e3e09684a313120cadb508b890a5852843c4232a1141e6109954c903b00a440e4b7785a2479a37fc6ff16ed41be0c8922a8d6312543585065893647da81ac36f2cb540c602293688b3b0114b2143e787ce16727f8c9a72c093fb629e9354997711ac65d414f80a2053a262c10b2d41041e08384c49f471244a514f4d8052518276ac48d275102de00d80b69c7311fc9c14d898ec2120265ac7eb0ff5174671c8d890ba24faa42bd2fd287259322e8d0310ba244a401f842f0e36132c42b8e391b1241bc046913702be062c0d2947f1e9a13847d18cad005212f405c80d1102221940558ed5284e4194659c4532add174642b9031007e38e46c4906f089e11642329065210e012c14285d120f232cc7f8808d226e057c0c58f4d1f4600a4268921e996738e49394857a06238e46c4906f0232045c9958ff08ba3116483290311c7236247f68cad0ba21364a16871526ad174671c8d8908b241947f68cad0a6a126424085d108ca421c142804b089e32d4659903509b6134c7a692070052215c84550359c72362422c90651fda32b42e69031206a4faa818ce39206236222e8ce391b1241bc08b8f4d02323fc48d284db08b217448328fed195938e681c803928ee38e4977918920ca19549728255251d462665a8cb32c0a3b54a3b8e392312422c17087fd02be4f3465680ad1fe2591cb288fa329b63d329e6ccb51966581476a9679015a3fc28c4c7fd0072119c21784cb196a32ccb028ed5207241bc24d86cb2d62421c36685b12312114447191130e6a2ca49e694292cf232b2a3bccb5196658140548ed4a7d702d47f853cd89d21c9c9bc8524a65744dc7a650838056587a840c4d7251141fe27c907589d241ae228932aa0c71c6c27050358a6a4faa7f6d06f1fda) (q (ReplayFast.packedGroup 6 0x2b463d48df8d021bc437192632c8e068c3cb8cbf18ce32943bb84830a62240c9e446418c2a5a74504864106022bec3f38ae287430e84334903911be488a1d0c3a11169237e2438c032d3a114460343a190f25a644c542d58d020cfc19e82f111be5bbc19e833300661ff497782d5196e119c217807b01ca333c20c8c8f080a0e8246fc6810c5a1bd4371860d193e0a042fa8a06909718b419f833d05e20c3418582e12c820ac423e89a12ddd194e0ce83e3236207ac3168cdd067e0cf401e82f1061a0c2c6298c372c820ac4626847d1926584c4d0804717e6121c99f88b510ca076c2288c3a87c70cfc19e803d05e20f8c32996411899194e05583e3067e0cf401e82f12c822f8a1f1d6f9033a07ac01e8cdd067e0cf4178963d0c5a00f41f1865301562062329c03d07c61a0431686e30dea1834653884b140d0f8e340862d0dc61bd43068c53176230bca369139186d067666e833f067a00f417886f52372194c31586d30d9e0f8c0ce8497061a1bdc18592bd00aa2fcc22382b1016601ec453965f18550f8e01e91b90c9640e41f147dd8152305a1f1c03d2372192c32980ab015244a45d541eb867e0cf4199834103d60f8c36987dc87c70cf40f5833f06660d041f187dd988e02acadd43e3807a0f8c3ee884b85c202ac5f447dd867e0cf401e82f105521b3c05587dd059e5be23eecbe317de1bc4371833d06662f1c20d87912de90f8e3678cdd033b2ec41868309033a30bc46f96f6833b0aa45d88c57189a1bc437196f9016a0b3c6158791033a30ca0f5ccdd067e0cf401e82f10de20c3418581eb133e2b9c23586d30d9e1ebc15883e318ae01ec23588a70d9e1b4c23591b10de21f7401c842f29ba460442582fb05f2290451e87b9147d212eae1884b06021ef450743e3867a1bc43d7846b23620cfc1788c5d05c202b403d88a70fba00e421794dd2302570c425830107c6283a425cae315d22b7c5728ae10f7210e466247dd8dc60ccc3a443e386160c2418083e313fa27fc1cb835307ce212c42e840d27be1f0450687dd1415317623580ad2dde01ec4538c8f043e1ff2573c33f067a00f417896410dea1b8c678499f83d6337419f833d007a0bc4199899f08d61b4c20f807b044633024cfc99f188e00f419e833315ce1b4420f82db27e12b9e36a8415015a321a4cfc6f50dc60cf4199841b0da233c20f5d1b119ba00f401b95492b961a7c67481eb08ce31721d0c6f10dc60c2c1848ad315b60e8c1d08ae72b8a267a0f5c33d0de21b8c19986d30cae1ebc20d879104760cfc19e82f103d60be417d8a412c7a5bbc3558a3a83d70c2c18495c32a962ba45698adb15ca0e8c0f5554b860227f4aa58a0aab8728341808ae699d3337401b82c92b95332e317850719953376b788333067e0a4c66e825505513376b788333067e40e414c4cc1914e570a62ecce9188e330417093f1015a1ff4643815f226e47c4a3f8c5d18da536c66e56f1807a196cb78828d2de62fa40558c52ade700f432d86d30d9e5bc414696f329125be6b7b8bb101522eaab7bc0b101562fcab79d6f7067e0cf417886f10dc60ccc20d87912de55bde5f180ab18995bceb798bb117de2f1c17096f5880e1dcc57356f3816202ac8f08bf295e71ee43dd8af2ade30cfc199903905215bbe60d80a918a5552601b9548addb108c9e44ccf999e502a882c309061e4412b75cc9504fe2f1ab57cd850ffd47be185830914260e8c50f4a1186160c248f7830b06120e741d48a10abeb101c2058c76a27311648944ccf8dc61bdc93184e0903317bc19f833d06660d04add85f510322f0a649c5ef188e17d46178819808a552201ecc93007a1b2c89c88189317300c0548c36903320644d193f090330ccc37186cd0e8e126c19e830d0dee0d04185830f238a268c66786bf2bea00dc164903904aa119c832842f096601ec2b284e102560394af68819131557d65ff80a9185d44e636586e30d9200f437a823b19e3183481c4ccf93460aa2649c6c9007a1b2c24d89a188424bbc37a86e30dee40e4233860d04aa502c03d913509c110863fe96b108ce5aba01ec6cd007a10845d580a91341108605580b113462fca01ec03d084202ac36489a3189910863648be2807b1b2c199833f0532108401e8ca70dc61d1c19e8341199e2fbcadd8bc30bea324c5374ccf8d0200f436586f10dc602ac05a8ccf19e21e4489c89a3185e315c615819d8ee6067289cc9a3186533c601e8cf1059e27ca678c5f518e633ae0d1913c999f02ac4d18c46994f4b9419f833d06660d04add828117851086199833f0dc61d1c37a86f1067a0d04667860d29121e4420d842117c62f1c5f795bb0ee6101c5a48c938e6a2f3a210c333067a333c37186f50c1a522420d86f10f220d0405580b50842019c142830119d632c467387732272257a210c333067a0cfc14c8ccf0dc61bd4306948908361bc43c88341084257d46498c770ee6101c51f442186660cfc14c8ccf226e329c2104ccf8d3e4492210c3330dc61d1c37a833d0dee0d043068cf1189a58dc89f948900b6333c270841b0ba213dc2038420994f0ccc19f82990dc61d1c37a86f1067a1bdc1a086810c1a58dc01f913f29121e3c270842f286e12c4030877f09ee44643d88ca719a61dcc930403d807a5522611c4b112f926864d18bb0833b0cf4199830b0612) (ReplayFast.packedGroup 6 0x357a116c0f101ea0c7c0db41fd83fa014c028957883fb01d403b828921d106762dc84532c4d02463cf95f8807b00f41598f41045a06740fe803d051a0ae415e8bff03c2325401e82b30de21b8c19e833306160c243698090851b08b40ce81fd007a0acc37886e3067a0ccc185830919ce327460b86d3056a1744048c091035e068c3c7841f07a908b60ce803d057e0adcb228c9c833b08b40ce803d05660c34184828d0cb60114132428d845a40c40cec03d05660cfc1998299033908b60fe803d056600dcae5828d045a339c15f83a1182507f601e82b31e8207f4316803d05660cfc19982bf056e0f1c64e41fd8c5a00f4159833f066607f41d08bff078f0aa40ce916305310e8601e82d985664492116d645007907f601e82b31e8200f415981fd224a305a0fec2b9007906761868309008a097a044d4e30c2a11549ea403d83fa00f404486cf237206748d8964d09620f1a0fec19d134e022411681fd05b108b6044819d093a08b41d0809f003250447a043a1893a51fc87886f10dee072c2a39106845b06744d386f70682067404483a109f612c436783330dc61b443a3833f05321674653841b045a00fc2149119180e02c45e7441b81121a7c7a0422d833a02248d484b10da20cf41998341086a5904b1f809b083648bc11680e5026d0f1e199833f01121b3c14c86e30da21d1c19e86f1007a1ebc18581fd28a63d04b1f8ca70d42106c1e38791183d0f1e8a392610f7a1f1c3e48b9c87431b443bf4089833a02241d08c17134e02c45f143a1833a00f41d086d3237207ac04483a1078e110c0ce865301120e841e384430da6067401e85df0fba269c32047dd833a269c24e833f067a0ccc1a082990fba02c4add47dd8fba02c45e547dd8cd2121c03f80b10c2a123440c8bcf0d1222d443288791b0a4cb4356852d17b61e6c8d94443807a1b4c8dc819d0dc60cfc19986f70682306c6098bfb0bbe110c601861529ce2eac14c874b180e13dc1428a7514b6141c5324443893a0d0402d832d15150f1e0ce80b3134e110a1d0c19d078e0e8405986538162269c5df43a1878e121c01e86d5033a0e8467986690ca61bd43c8c0b117dd1bd624e86eb88d612ca329c03d19e601fc0ce84b10baa176c6718cdb19a6560c248908b284e318466294ff10ea2fba1d0c19d078e0cf4378803d0f5e127437b83a10b6212c42ea85db2b06509c058865319b233545ea8cc7197e1e7c27491e927fe2ae42a3925c8ca7560ca13848700fe0cfc19e83330dd60c243b88653234e22d445d88bf111e202495486f50ab2157c6c284cb02be2f2caa28c5a8deb14c42978bdb27fe31aa329cbe919be33440278d8d2116317a1d0c03d07421b52320c0b117d10e861d0819c87c7119425943c7807a1b54044819d1836307c1e382df07c60e8433485d50bb6303c605856ba50e5464ae043e381120cf4378803d0f5e307c1e38c1b0daa067424e86e30666107c5fd840b0ad612c41f1943f0e92301c60795830f3e2ce4596850b16950f8e60f840b0cd2127437886e307c6302c3c795c10ee222d44828907153e4d7c05a82a1181e2eac240859922f115ae259846b088702d45d543c7811200f436a819d23d22eac24e92fd0146300c23283c7037a0cfc19e8333068207540e58c0f17ee14cc24e84b30b624cc460343e3890e120c60542d985b22eac1e3c0b517f50b6605880b3177d0b5624391b6811358e4892913d033a0ccc8f0849d0de20cf437b83410112524416a80a305be0a8424082d90832106c3f885df034a1f64927854685b30f1c19f803d033a269c199833d06820b641f18cb7178e174465296eb192a51b41818cb1016a20dc3698c77231e238c0d295c119510f8e19f819d134e0ccc14883e323de28fa1f1c19d007a269c378833d06660d04653963b192e1b4c211848d0f5e0f8c13f8067016a32746518c730ee644dc09b895e87c714b45f18bef0ee62d34482879f27922f6c241853517a90b661e3833f033a269c199829105b20c0450843c78de21b8c2b5879685b300f40ce89a70de21bdc65b8bc70ba2329464a946d19621b4c47195f50fe206943bf854685ab00f40ce91e12c6e0cfc37a8089292218ac4d3833305221bc4371833d0616026ca3b90790cce0b5436987af0f220b641808a1111c657d410a83a188ca3b0a16cc30b06120b64b7582f915a62b6c1d195c285b30c2c1848a01143e28ec5098a41147e1aac1d18cb685ab0cfc37a862b0dc60ccc3068ca705aa0b6451c8a3b225250b42588443146e1d2c51a8ccb14790b6665382fb06160c2450389ff13fa20641cb8cb7194a3254a368cb085ab329c19f86f50c562f8c6738ced1986115430a920505f628ea0f5c4592c99067666e833f067a00f417886e306660d040ce81eb0c5a0f8c329884b05aa0e84afb86d10e8e33cc66896ef0e6a0b645058281193d0e8616a803d19ba06740f583e32362194c425833f067a0bc41d0898b0c5a1b8c199861514122a1c3ee86d10d3e1d1c57c863d15f50e8616a803d19ba06740f583e30ca6212c19f833d05e20ccc18583090ffa4bbc1d0861514122b7456b830115c60f1c20d86d10fc617441d18afc87430b540ce83e323620cfc19e803d05e2590466142d5807a33740ce81eb07c646c4329884b010218b419f833d05e21a0436a82d5092a0e843fe864111be))))) (q (q (q (ReplayFast.packedGroup 6 0x2d523d1cb9f2ce642245e38ba30f452f1ea738e9c9747121ca738e9b265a0afc9b78866973f17bc81c4b8fad364cb25c6c17502d216240c0815f08ce43c423d849b2b72186c7d246f58b7251a210bc0a9016205d40b485890dea085c74b94e71a951bd62ed8b8d0dea1b3c6a94b8d8d9e3a7a10bc16902ea162405882172112194c689421782d202c410b8d490f473a546338c692c09085e0b480b1042e354474e8c6d18de581210bc18102d205d42c480b1173e057c10b8d131d3e1e34adc847b0c43119c878421782ea05a42c480b1030200f410b8d5318e2581210bc5db0d82057c3c686c90da256e4ac785370a721d1427987ad09f6085c7e286211fa513ee314916504ee437a10bc61509f6355c7e3821722f113ee39a8ba3174a1eec5cb42178c2a13a45c78b8b17062e343dd87a30e661cdc29084fb12e6085c5994b9f9a8e3a4c2e890890d9e47a48bc93270d921b447cc8f9b1f424594a5f9363195a3e9491388e296ef19a43cf849116731854af994e29623134c587d2792a411cb6397872d0889186e3c687870da917b629b8539251210b426c847b08fe49e430d85ed00421122568cb9d173e1f1c5a04acf8c3e5572566d27924251d767ae81711e3507b619c833503d9033606683168eb746043ae875b153f12bc2404a9d959a2a7c3dc8a9c959b1f043de8acc95432b4455087c7159d024e0d4809295630b3c5584afd8a5e1dc499b4afb835e501211bc23705c653c257cd3ed239d2ba61a183350531168e2d1943a95cf06345bb4ae58a5e12449de4ae38a6a530a295c1150a552b8605c958895bf120c3b895852ca1194e22c865295bb132ca7a4adb80724ea256bc1131e8d0dfe3aa837e951709a41484a87827650b2507c269141e0a62190c04525420c8216cc75f05b2385a3afc2bf0ebe491c6458c8d2c0a02a47594a1fa0fa02ecaa14a138cfe0e2491a4905817e01040d6831f09aa03da3afc2b30ebe0adc30489049413126429e8480920b3d0463a80b101523564b028ea48ebf1d7c15b8904940f0e1c15782392609241605890391ab11d7e15982b7057624143af899f8c0e0ef24c5c98b139a1f0c4e0498b8f821f2c4e2475f8cea3f5435282330ebe099401b80b11ab51d7ea29875f0da245c2482c6751e821a94ae98fd518f208cca2993d3071a02c46ad80372ca609922c4c589056624148928df4877b19d4a2982330c1201141de490388b203e242bd50b03d118862dc96188b1316246fa8c650c423fc44c546218b12240c6fa45a189a64e0a2c4c62108ce350c4cf85891f1618842338d43050a113c42b8f83007e023c2d08f8f29c6185443687eb23c20b4c3228f7f0bea3e322d0c5a10d923e322d0c03f011a023c24e86211f0a16247c58c6518c61a042d0942d10c23e1c36684b11f221d1439a87710b7e599c5cd48cb99664c6c96445a18b1200fc047862108ce49d4213808d1f16350c1428f8509621b347c8949d22261cd48a5911914ce16843e18a7c8c43215c7c1803f0b123e2c894940b0bde132c4658d4308aa012c5038e8f093a0234259808f02be16c42b7869f1f0e3e34a7d886703b63e3c3668620940f281c465ca092816132c89485ef10ae3e0c01f8c6518c604bc9778e8f0d3e3e348f08f7f11963e3c24d86cd08425ac47c88f870b621dc4b4248cb8b123e2c17096991186232c8c7882d1076512c343800706060ea47c04a098b123e2c1408a08941f0cd4178485788b244a442b8e8f141e281a310cd430b123e2c7c28457050a3e443a28735149649d4554405f80be18842244a0f88b20154b0791a2920f12a44304589941e350c48385891411283e2c48f7f141e284616592ee941f16247bf8df5015232ec7474a09a3c23dfa503c0ab1a85268625f84e0920f02c46fa45898b121b3c7c64589920a37d448385891342350a500c52f09064b4c3b885b513ff4eec45d49a1889e26847c184531f0916264828df5120e19547c187fd089e08eca0591290e3616242418f872ce64694269856f035e3e24789832b1f0a13cc7c0831309d227f6587851d0cae2c422c4c9051bea241c22791290bde502c3658f8f18c63194019812f1d1e0b8404086551f06108c99f88b5101621e4ab493fd0d6214b40de879b0b123e2424c93972dd216ba483c9fd1f06241c6a1827f120a37d401f84650f2210bc2f784cb0d96449489e8f8f02be12340558e8f1d8616c42b786d30cb6195c7c38f91293a28c452594fb05f61f044619282920f241c4828df508d200fc6328c6313fe04bc74749ff8cd224146fa94470bde27f47c1842301020b844ff8f8709064cfc45a880b10ca21e4ab4935f27fa40fc358852d1f1206f4271879b2b9d27fe89e94470c0211a4a058f83047659cc8d284d3035e3e24789832b1f0a13cc96f8f8093fb24146fa89fd0caa350a4fec9051bea116c4d0d12910ae267e0558e8e920b24144c5c0b11a85241e3658f8e920b31946319605120702a474748df81fa04d243ac469243921862b785690ae64852425c66908a2587240cc4d924111f7681c85e52cc51e4623284308eff010c21a8fed263d1b8e304942a8ca75984987464180824b9a2cec36f0e8d13ee102855510c24f7a221c3fb25b5106e1fd953a878f1c1c1d4830487431c4465c433d806a01d2086c10d28290c3625e8a9a851b132cb4142898156) (ReplayFast.packedGroup 6 0x2d3c5b3825b0e3103ee283813716b201dc02a94dc819b0dc407e806f026d0326596830105f60bfc5278aef15560d6c08f87b7170e2d84066837316de1f1c5b886a10192176c3ca40c9965a0bfc5558301149e0bec577835b023e1edc2038b8716c203341b28b0d06e225a41b98b6f0e021f1c5b886a1027a20fc46a88430fda07c41e989b5044a032407d8b59098a2d3c079873f0a3618b408e806301620a54a448dea827b45f418b8b4f019215b4b3389b4819b2cb41808a4f05f62bbc17f8aab06b6047c5c38b61080e09a409e88d5107e0334149823b04aa094c5b38b0d0e120c12066c7b70cc2196c5b78b670f8e1bf45b886a106f62c341828cab0476031c148837f07a626d4066841886ff1e5493182dc827b2cb41808a4f05f62bbc17f8aab06b6047c5c38b610806101c3db837f0cc2196c5b787c716e20a7c590813d161a0dee1e7877c827b18b45b386a1027a2d3c2b691810276010c3c8413d8dfa1cfc4b4821f043226d44f2813d019a20f4424837a86ff2cb41808a4f05f62bbc17f8aab06b6047c5c38b610f6e09a4149829904aa094c5b38b0d299a2dbc3e38b710d421b543ad85db0baa12bc35f8b4f0f2a2daca3383d30c5e152c9f4850116b10d6e1a88c1e823f0d6c42d884910be235c4208b2d05f62bbc1808a4f05fe2aac1bf89690e760ce41b28373161a2dbca60811f285e2d845a7850f16b21754978473b8e7609a41498253161a2ef45e3473b8c5a198432d8b6f16ce1bf439d437f85f62bbc1808a4f04d20bfc5558371053e2c841bf8bbd161a094c62d8a9a977b0e5c5de437f86e200f4134839518be106c4f2837f161a2ef65de8b6f22b619845b8829304760f1a1bfc395079a0f3c4da837f16e1317e1b886db0e522dbc5de8b0d04a60ca462dc12b05212ef647494b30c5a08ec149435b965a0bec5778301149e0bfc55581f106b60dc45de8c1f86a60d745868b6f04a61984ab8435b965a0bec5778301149e0bfc55581f112d20d6c5decbbd178f0a7c5904bbd87be10341ca8397073a2c343be8b709537094ca2e4419969e15b4a5d435986d61062073c359285e12ec2908507169e25a45ac939d29ba1cbc08184bd01ce036c9a2834f2cb22a6a5ddc29f05ef0bdc5774ba385ee2c8414f8aee972b1c3c81a49c78a6a15e23aec9c702d21d721abc357299d2e1e3e487cb06022dc45b7915b149d2df60bc817f1bcd2de69cb922481ff03fc78b4b738c0650aa55dc04b022e01aa550c0a91ce12a7601c842e8dc702e4a6f40cb81962762306ca9d1541179e23d84b28aaf14c40b982c32b0a157a2a6c2690835152eaff95b7044903de0b48d2b1a96010c0af8c1f174635340c38d4701ee1b3c3688d511aae5acc2df87350dc6351414a82b7050227dc533869f04e712c421840f782d234ac6a5804302be307c5d18d4d030e351c2428bbd177601fc6a982bf04e6351418f94570a9a10bca1b92a701ee03cc25684b11a9217bc30585fd0bce02fc083911b0d0e1be445a93ed0a962e6c5c3850116f91536265854d2856109c0548ec31a2515366a982bf00862e8c6a685df0baa12c46ab8d4f086217bc500427382be05a46958c1f174635346a982bf0086121413984cb0a9a177c2ea84b11aae353c218877115fa17bcac2454d84e608ec6a9815f02d234ac60f8ba31a9a15342aa87711aae1b4c6a882950bea02a41408d1314c6109c761454d82d234ac13984d709be132c0af8c1f174635340c38d471aa60afc6a58043090a01fc2a687910862354425684590bea352434388b51176152c4478abb0ab22e541e4852d2a1a4fb43c7822f0fa650922a6c427178d09ce11d815f02d234ac60f8ba31a9a061c6a38d53057e352c021848500fe10bca1b92a7089e12b425884651a9217bc8a785570bce1a1c45a854b04e61c543c7841504560754a01454b884616fc2a58d572ad21b346aa427390ca108c6a58bbd17762df42a695691aaa183481f82731a2518362808503173652e44bf45e79aa235243b88d570d9a3554a31861516f1155e6a48d4b1a9a353c2d984e90bce18349b086e109e62dcc2ab8b868bcf4a8c2f3848097472ef45dd807f0bb6316c6a291bd09b64694b5c967718be17bcacc844f1a92353c6a58d530ed6108c2458487058a1a1c9e588b50cd221945d18d55263247646894c5f8bb646f426d91430c0a4a2c29b938298bb1b4c6a84c5b97762ef42ed8c2fa37a450c9489116983f02cc2c44c1b8e6a12c45c24905a37a2414950457b8a724fb42bd4bff8ed655325fbc7e927a208aa2eec5dd29690e161c283d697971ed43f44783807211a4a23842f0bee18042699279293215e210bc4e908a22d5a0b4c183042e05a40ba858901623534a7394a6842f02c40ba81690b12085c3c18d4a978f3b0ca01478388ce176c76180a91d2d085e10b868102ea05a42c480b1018e057c3c1950f1746344c2ed8ec30d82031c5e38bcb0f0e1054adc822b045e56ac29c93d1026e0dd43f44bcb88ca1b525e3c5db0d82353c24e8bbd17761b3417782ed0d96355c9798d510b72104c39a822f22764474533830116792e8e04a94028f471144393478382ea05a42c485db0302057c3d1846b1d8643c423d928b0f0656e25c6c4e90b721e7caf34783807a02a47498c290f064ebc81c47a382ea05a42c48217171a02a43d14b9fa8c6)) (q (ReplayFast.packedGroup 6 0x3bb262fd32f1e11316e29a84a70901307e3fa881300092f1e9638cac977b135c99192889777013c8e34ba38cf612949cb910b0901035e01882b501ad2e1e3bb803f281610c426585ef24ee15c20bbc7772399035e0bb80d696e304445b84b7d82263d725b8c31300092dbe20296c087670ad4189877507652d9e0bf81671a8d2d3e04193a4964f0e0c0ae4b2182e21622173c38105ce0ab2562c4e91c251496a2e8ac488eb1364300942c887714ccb4a4247887618bc2924017802e11d4829824696230af43bb832e961b58541574afd8eb24492577c28125952b8e97784a70a6a49748f64aafa52212a4218842f0bfa241c40c8b108fab223440a80048eb30b3cb5e43f387e61f543ac4aab8a6e134ca1a4aa5830e49fa54ec18d070e544a54dc18929a91946136865122d5080640a952c83f74b0c94b41f78ce212020fac1f7040207ec0fa891c925b1c6c9164557a11a46c481c8701210a45549954277890624b2124c7770aad035e189952d0491034e06980d7167a141459a40d78a3a142c59840d396522c9c2838b24800b035c00280d284e309c413b802495170ff413747b1a4d236243d849e5894e0dca4e4c02d02d2021a472c1bd11c9267e33d93d89327108c297928c930b36f41408d7a874f14d41d34969a07203b4380494d890e4cfa475c5df0da923a624b8459088e59d422248dda4de236e24c837286a70ea41a941a99da606a474347ef867248623bcd00902263d7a1a9c70706a61fbc3bc48d5882a1fa2457c36b06b209548b9489987a645d216cc2bd05b121f63f1841c90bf02c40558dc690bb196c7d343df83c2412430a903a86fb0f7c956837c8a471744a03852290b70ce41a482988b5713dc08585aa909302a467d484387ea514a3aac26929790df63aa83df073a0df2420c2692d0d20fe70887771c150b0601882c0907b11fc9e346a1858e1a82097c3ab025d1fb61d5945081c31eec07045dd834e17723bec48315f9173e2e78ae28eb701544c9409d85c602723a0c4832ca11cfe23394b08757539476143a587560e9239ec48b2b3d155601685548e770b5c4cf472386da27221dec2cd07791c062338a9c8b47130c2d1405f8942017a37ec3f32ae91b5e01694128d7f120c95246a388a2581a160c2c1296d1a8601695ae8d3300b4acb4661890646b232fd6c52249193e242910e8b2305e49a045718906586a2aac2c72b61154624192488a9b108cab3454b856a4f7228dc1c70b1113be2ba81b8898b166c0f444bb8cbe1d121e3c3ff22b90d4e1a983c6896f185418b4419816a386a121c0b3016235aa009c013048510360b48d408807145428d8a6687c3068c04643dd894e0f4629f967a86af457ca688356879f015402884f687730ce48c543ada6f2149a1d3c0390a7a4a5c831842e8737550c4c2437f954a2a8c2838aa886f70604a3a43738a6a13642698b7886c31b84b00428b8b762262128c0b51c2905ee145825102f605fc0bb8dec86bf02a4936435d8d3259ba07ac369228a03d217bc3d305ed0d6e0ad802305610cbe241940b2252132c2f795850ac10c9622d92ce862f1234925430586e21532070c58311d621f4391832f01c10bde2b9879285e7039486d429184660b24a4d428baa2209446f181851c2109764a685150a422aba12dc7d322b9094e145803700f643bc1b3825e84a309447a48b7d1c650946a888e0a8183014406042258c9e518a102c3f107de028a09ec6fb0f8a1cf209bc6d70fde0c12090d3110b21038e1e980e2823b502c076d6bb2581039e35d92fc81c715c43f0917481931a8c93e4071965a01c458680e701da2aac064811d16e20eb41ce89b51642038caa38bbb149d04761e8837b136a293c1cd8ba2819303b45558071161a039c1b38b6f165a2d843e580c907a20dec1e789b5149e0d849c98205169e2d9c28985510c7a12da064c0ed15562dbc0388b0d019223544578b2d16c21f2c5b887e90df6238c1dc83cd164226d42aa925281db0bfc59640e781ce293c1808b2c81cf2cb40388b0d01ce094c11240e780e22c341b28b61165a25a41058b6f0a42032446e916f11b61fb43e5835d01ce0e541918325298e1c7c5b887e9169e153cac895992019039e20684ef07c204845778063151503265968b610f960d7425d8b4f019225a4290873d0e821bf43168b6701ce293c389836504ae037c07680fbac860a4a073c35d0e7a1bf45b387410c6e2daca1c82f681932cb41ae8b610f9612ec5a783670e3203a40648a4f06be04745b38aab04a2097407e80fb06be2d9c1ae87410c6e2daca1c82f315dd0326596835d0f9612ec5a780e90e262d9c37e873d0a0e03245ac407196de2cb45b087cb06ba096c03884bb169d03261b88103019204d2038cb6f165a2d8409e89690f96096ca17850716b223a409b870106ba01c441f885d041a039a038c62d060a0c5c11d8281018e293c1b88c9b00e1039e59681370f960d742068b2d07be2c8418583dd027a25a43e580c90602039c1b88a4e84b72cb45b08b6f06ba04dc46e916f0f96083420683e107be2bbc590829f044b0bfc555413d826e1c043e5835d0a42530410588d511b6237441f87ed22de0c1420684ef04760f841ef812115de2c84031827f053e293c555829521aa196c5b34137874e0e5c5558b21053e0bec577411f8ae6453208ec4bb06be) (q (ReplayFast.packedGroup 6 0x452e3f483f90731451e8fe9286a24f0aec15f85d0931312f42ba4323865652b419183630dba2f2a311ca191312188c13a86ed281a48024ffc77713fe54c288bd2411d9d443e8ed85d1057e38ba885c4110fd143ce3f0947c800f0af418982810bea001a874c2b721151b7ea628e528db70bfc3e8438585c2418a039d11d2616449c88980728643284c19086db0f1d0c8611982c90552284c3c786e10dbe0c82111c1a7007210bc26992970bee1e0c94481fd2932088c1c250db8bea4b4a86ac7710ee63b3a83cc1830ee24aa434c880508ee56f281fc413081e0d3a415c4510bea152c1408831105620b443288ad207e14043245077a5aa10d2831c4512d39417e0c6822aa06b04ac81a4f8b80724cbc22e94ef20ce18147c584e0a0b7518c31196bb0869414e01782b7010d210e421935ca06b067c117503388f61772818c02d2b593f5698c931b15493e9e68a81c11a25049e1a68126867f0d0419f806123513e960b39561104e541a7d0c177235655ea7cdcd3d1b4604546b34e8f822e3cca374c6db0dd10a7614e8e8e9f333afc2fa8ef69f2307847b2831320ed330669185f51a2d074602d84a3007e1fc489b912525fa23dc15081d1053a33042404f8f850217d4b6348a9857222a27c6d3630495336e9728cda9f17015426084bd0eb600927c4cccb15c132be0228cae9f0f00e4a0596bb03f50e0e37096c882b307341c1815880bf53bc833912525322b6c12a805e9f0b4f5c9964f838a9a219c9964f81a2d61944b724f7f8ade44f27aac52f090616cc7aa48cb8906232a7aac7770ab10346015817902264bac448888d106620540684f49895247da7a3c31316253c6e0f6944e840306041004f1786262a42567d207159d13762f292c089ab137426a8b0e800f55ec9d580068943116c30e84a12d4e0c92789c13b1259339e906848099730354655c3110ac1325e22781da992b04ac1314c77a0ce2b6ca774b3998ee2ce46f94c7782d2397c0b68e048ec31d843d6876309012e8644588f4848b0fe4a5f824491db12540e38e27293e026212ec25d11d92d7e0a2913a82b306340ac4b399ed205c47914843a2a6210cb0b47478f661eb419a86dd0e8d2ab63a2876494f729ec55681691ea92c8ea8a9594963f0aec6734b1da9a632e2295c5c10a552c3629f8c9482ef120c0bb4b05a58e31da552c4831549261697289849603123459c46e58dde1b92263c30b098d286e23f8a1a95ef121464b4af5890632aa496c72f12592bce23f8b0c9577114c55d49d795e61c0243ec53d26a51c1e1e4887c845b010411641378e0e04da124c48304911b9637289d686af0e8c1ab45ed88b617b255dc02915752b6e2138ada8fbb1f748d846c588fa1b12579d2632d952b4610f807a955b29ec0b881691e312a2619d834b053129ee7208de902da37e2263c769098e1be2038c07114f6479ca384a7b96c22d7c3dc8b5c91db252c4768aac94371da4a8149cf95ea2bcc57b49cba4c22e8453349c387fe1ec24d7c9c3135e273c4e547bd95a2479c5cd87bd16791006a8081b6873b0e74aea8b22873b0e741d483a316390e76580839d16090e9653d8a2b0746286a1cfc233059a09921ccc39915120e94583839f163d0e662008399151138ce7198a369d1f4b6442b4e3394d21ef45354cd5830a578242bc857013d017e231805e916300d466a414f806a22c40a74b15962a38ba6fac2b705763ae202fc45d25f24a6402f90f49bdb010418f819f024a4bb266dccdb1a1126ee0c39475221a4b22267c73512cd133626784cd0db10dee39a89ba85830cac38f860528450806189837b05820804401483180620c4c2a5883101a9379e39a89c09a874ee42ad4cf389d22d5a28dc4850a6205c482d4127806a049a187c185080e1dd48f5940907650c26187830906820ccca8241c38386146a678c169136d13e608684f899db072c54d4ce9851e4d2a673c18728bd338e1c381ba99bf1144b4b4cdd8b7e545a66dd2e5050233f266cc0bf017a151a66ac0bd0049334e409882d002533461b59622999f4dd42404ccba66640ca663c5b3198b13a452b4cc38b8204644ad4cc1804a131c0624cbf86660cfc14c95ca99770c6492d9156997334c40c38d36943f05c407b430584560c141174263863e067c9c240e981d2098a138c2710c55262e4c589a4920b041c4b645fb89b615ec48242e98a6e17ea118c2d72ba5043e18f8041046619ec16492350522455c118838105d2110c9428a1f01fa04340874cb791e210ba657c233142650ac65780248d1f19ec3474cb18eea1742347c4a90d1d32ae298957698d319cc6344ca982ce14c42a84737898613ca295c4d10a551cce39b873321e5329639a8646994714ec8fb4c9f817205ac06a477b87461c1c3bd4c9da0be06f42d4437d873a0df2573c1cb15cd326e26c85f71599325e0c395e0992b14f49449446992718b4142898499170e2c0ad4c878a620cba5e3d48b178d31ee29a84a52376485a638c28518e131de25291f70cf62c32009c031030a0ad41898013056a0c4c95f471d8e3a50b2639c335064531c61408d2e98df33acb5e4c6d83164702635c7772b6a54c21e8c4a507a131a629f84808a4f1ddc47141f383e6149a633c67b28390a36146857098cb3a2c0c88ea098c7398c732932f1a0d23061c392288df71bec4604c61a65e) (ReplayFast.packedGroup 6 0x20c689788311827376405591e31a1120c62ed912f0d4e18544188bf317ea3c5c617928c906344bc8f192988fe7114402681db10d6226c43688c90c2a12543cf8e8f2c210c3639a8cb4858320c44f0883105821a9c6ea8e5b1c9a3904055861508a234149278e012d1d0b064f087f31c7e374470680ab0bb63404b39965508ce40e472185e70d3a1b44adc8e4b2942069c2dc82c106191fce3538c131ba6371c6ec84510c2a3c5c3f98cf49e2f37646e984512ce62e7c2748dd698271a9c0558c131c2a383c67d86152ce611447098e0189d22e7a609c2e101561a042ed8c131be23424b3984672072318c2f3869d1c01304e05586a70c2a304c9368d0328f221b43f5847919fa0a0432387350da2343a609c5db05c2304c227845128fe179c6f58e4f20721a749564c138c2a0b84246947910da21bc46487eb101e1acc9fe879b037a523c30a86a720722e7c2f7858b0da2190cafd8e4e906320c45458c131dba44940558d9105963e1a609cc131dee3d94808803f227a02ac17091f102be36ac7de96790172439485e4c1398263be48f08f8724a5304e05582e1152a36b48318d9c952b47847c34a8b9baa396c72e8e4d070a3902418ca95151644fc7548f291ff600fc892913d01564e2c0af81af1aba16247f38701207202e426585ef10620b2c7eb4a8b8d4e38fc6028dd11c1a300c05585db1a0200e43808467207259cc26984d929d6179c45386d50bba304c95091ff0f021d2cadc94d90a1a04a417980c50fd20fe454591b4982738bc88780391c8a37a43538e1f05ba112c0fd8281062617a499c89e8952b2a5489f8c131e623ac401f913d01560b849c5815f1aca1624b3980b921ca4062609d13f007e449489e938b02be06bc2c482cb18263c5c68a8eb328da3a9278bc0ab05c2359c8318d5e98271a9c3808467207259cc26594eb0bde518c6098e791d4a488c7534c1385c2304c79594db2009304e835906309d2406a54aca951c2e372c70a83851c1d2a5635385db152a304c7358dd91be2394460a80ab05c234243808467207259e426994eb0bce398c36a85dd09d238dc15e8f1725421e04700d5b929b2057ca6d8e009e2f078416e844b1e2d2a5654a92a524da4a6467a8dd31b8e1fcea71804b0052045c14287f2a54b4a442ed86a70e02119c81c967909a647fc2f3874b007a1b549528451181237ac6e98e4f25420b843c092adab7253640af94db1bf54a96353903928c6119c30a8b9f16b62da428392471ba649fe170969c952b1854353928d0bb6119c81c927f0bce518c22886d50bba37ac7188e2105ba2a0c2258a94a51b4a3494c8cf528da376a94cc0ab05c2342c8318d02a51b3734945c0ab19f949fe2ed84672072179ca3186d50bba0b745418aa6a4fb14d424c9106a4ef51e49968dd6973f1c04233903929d62e7a7c3c4671f0d32d614185f500d632d4324526d88aa114468152618b722d42929cd1f28da3afa927d6791c21492ea8a8c04a48f40247299263215145ce7f092631c5132e63a088e296ff0034000882d1f1d2c5618988ef8a6202e465c44cd899a23ba2fdc1ad0bf5213e4279442960b08cc1658b048fab1dc439a8b7e8eb7227c3e8445d89a20c4c08a87d4819f02e40b59173019d112e98e832b09b2508a186ce1f1c7e391458a8de88207117401c875b08964e7408183370c4a0c32225c44b248e4bd23add46f273e1d6a924ce970e6a3a8a923c33711bd2b6e22e912915b6502a920c77f12592de638d8b78a45f010c072842ea45b361c2fa8d6ca44f044c7a95225846602741648319292d459e33d9166a44702e4418521d8f7a369a90cd2190232045c79a52199ec2044c8054fa3a3760dca54dc1cb15364c040c4838d08f64e8a07bc16301ed0fd63078fa2873f514c8a9910707ea4c2211bc2cd28a6454c9ae839f046e0fd45814b67941e2d9c6ad521582de03da909d50f19f205ac67b46418082454c1cf831d0c8148260f4810b284d40c657d96bc99cf0c4c49845ed89a6116c39685ed19cd3fb640c8a8e904f0b1c818413f8172071c09f88271c4d035605c8031062605ac40d8821102a035428c80ce959f0f447f68ace8e3b0cac26c871ca40b0a0c64e51fd805600a479e51ef8a6a47da8f6c0831da947aeac588b4875b32cc27483aca39f466cb5584f490fb116c24f8373272e10bc216801b10fa4a227a6c4db2b35327605c816b06263d32567ca972542137c56788f083b3473c0ec4a0f82fe05cc2c44479808a454c30482cd0466283c130400b884614c403f866908f2208c2a688c310ce185476a93210d5a002c271879b1939479e2a495c9030634b27d3c1c31f4d46b62a091069d1f025c359477f893e4e5a3b3c76723591de63bc81191d1d07de634877f03ee23c28edc4d709e9476637692c4a39f02f4021930d11e258ca8e6c23905553fb626b8feca38f540495751c18ee2149a08ec11d225146de9f6811f22a250b2188d52b06224d0a192c45b225217dca05832509420f4449647d582f21f542b851b3a83a11fc9fb51ad8ed212028c5c719044545f6268932495e30be4578517589d258228b9c51501a945c608280248f531ea43f4430d88ba0154225830d29dd45be18984e9152133763ba8cdca2c7136cacc515f8172457639393671035456e05c882a8a9717d42a546d989ce1b62100c02d0401)))) (q (q (ReplayFast.packedGroup 6 0x478489b8465007e44f43c8842f19d651fc8f8815f0c024c7427084bd06fe0fbc0388f5d211e42943718fb080e3119401f842f226e132c89e815f23e251fc675807105e60f140558d36878b02ac1e243ef892e192c22243c58062360c6a683130172148a179c0ab1b5101c601f8465085e44dc3c8860109c212f437b8ceb227a4cd409d811f0dd247c4a3f86a70da6275c0fe87ad008e01c47b18f1d1ed60b842dc88ec80e30cd4b27805100620fbc32d84cb15a201ec08882f300e23f0c1e288e287df42fc65690c305c20c4c203877315b20fbc583437f9e7a412c7c982e101724394055903d0caa35ca0dfc0991baa38440df96db0d4e304a0dfc0991baa5b6c0c486cf013206243698e611c823754a2b8e5d1c9a388c0df924f1cb106fe1708669092a13a43cf85b9250e230c462918f113640e42c685ef08e24cfa04cc18901320dfc169837f037e3aa47558465225e50fc73c8eaf09d2141468a813308a6045c4b094eb281514167548eab08ca50fc75784e9225e39e43fe81af1d4e1414a2b940b2252112c1c88ea529d60c4c4fe450588ca1ff40d78ea71d523aaca1f8eaf09d244bc73c94572816112c75294eb161106fe89781bf02661194a1f912f007e502c894913d07224e2ca75815f0b121b4cb2b850d1fee3cac3719004837f1194a1f938d03ce16243fe81af006644bc3539457281644a41c884cb29d615cc36996572dbe196c20e807b00ee044446f8053066a1ecc17889d300e240140df82e10f3e276a038c0710f7a034c28287c90f862e424e9cfe511c6407c79b803107890e467bf940a86ff0dfc4e98dca86ff0dfc227943f1c26383c706845319f646946e582e120722ff45fd870109a64a2401c804d0da65b7c32d8e1b00f65a4c2dc88ed0b12237c1c8930d27ea07b40d8437f9b960dfc3678e1686ff0dfc4e9c80f071f40e432591b086ff203c706866908ca383c38082e1287e0dfc70985d90e4e451c70d437f9c1a383ca1f8e1329d61b4c27492611c35026689f837f03120e3c3678098871f374c1c78cf508a6528c6e8438f97ea374c5f985db089e1b4c8448ddf1ba250fc6eb85b909d21c0481c803929d6196c0fe95dd14ae0ff4578409983120dfc04c880d29460e3a406c0ab1a050e3ea2b85db089e50fc2f386d3071e20340d3857729d620c42ed844f0bce114c2748a8c901b274c16e880c93a7342c2298e46901b0e3c70e88310d4e114c2748d0f0f3e16e456087a515650e3e68384531c85026622785db007a50fc84486d30d4e478c38090390072515ca75865b00ee01ec02981310e3202646048deb1c9e491c710822305c20ae416e8e3113a60c4c20d8a8081331c04a2b844f0bb640e432d807b0e3200e403b80472dbe50fc84494eb09a6478c01e88a70bce1b4c3538aed0132069c11183c7180a3084aef8c10813317bc01c844f05ba2a4404c8c1903fa4a241c782ae813312543538e1d05c2274c0de8211013215e45ff880c93a7274ca5f89d4952716e45594a919bde399465682b906262a4c2828a9095db45cc7128e2d1802387c2dc822309d20b7470e8ab286ff44fc0c496b506fd2a362ed86a71a1e0f1caee437f86fe515ca5186fd151a2bb46e98dc71ba2375c6e68cb304fe21bc03e8aba95db02ac546c6fd19ea340c68396bf1a021b4c36787271a1e342c436879f11921ac237ec465287d0f1e2ed95b9078e1bf411543c5817205ac1e293ea8a47327c1e2d33310350dfe931846b0da6176c844943f0bce148c1bf81a1006a04ac8ac95b928b64b441e280ee8a471a9c6e98dd11bae2e346ef437f88d6176ca1f90890da6498c353837f1c7e392c721879f0b720b8457694bf16c10dfe23585db0d9e00f4a1f90890da6498c38090390072515ca75865b2cae01dc03d80530e320dfc6048deb1c42088c54182dd151a38c21bfd2630d4e3c4c1bf8223068e304417882e109d22baa1bfc2dd06fe0ae42914f138d4e3894a3d8e2d09d216e4af340d980ea51bc06c4e8f88aa11446af4103a362478ca779067210a1794081932a9bfb4834ab748318156340219ece4b08a2395a0c4c6a7031220c46fe8e8f1d5a384401d808d0156358402a91b108c2452406c833c9d1f579489b96dc80df01548d88461211a4a3c8a4943f067a466c0374dfd83125ae4418449f893e14d4240483183121a9c4188dfd1c0300f43f94dfd831220c43538dd51c2202ac6828c13acf2155a418c2d30d4e20c2545c0ab1a1120c622c96bf287e372c2ab880f815633ea3f9d13911d200fca1b86b3ad763c4a169c497007e5a2c89e42c18ec22e720c4c2c103121acc75690111c223fe480182e10076418c04782d320251ace8978dcb1c1a3854707849505c2013430a845103b621b443788c9101e1acc9fe879b037a41cca4781c31c2506261608831226e375472d8e4d1c822a2c05582e1009a114468281db10de203c9fe81890baa177cb4787f31cc106260de812b226e302c6ea8c0d044e06246fe81c72a6e3962418c6a7225e06842ed88310da2304c71f8e451ba2392c05587351a0245648968e011c86558ca354e018a6a12643499192982720c48978c13091a1b4489786151c02374c6ef84510e6a49f493b8dd710da1e7c2dc88c9113e1f3c17d86b29c031b4489780ab23c6340c68787f324fa341a418d12f1062374405591e31a01) (ReplayFast.packedGroup 6 0x1d2c2c68e6f0f36177c46a4ae5a8ae07b42a486a715ca2bfc4fe8e471bd2390c71784830cd2134429785b313fd2bfe353967910622bc6a2b804508b223a4a1b927109e2182c2704ae583da1a9c21b883f05e626ee7358e6508a218542748b9f25310bce2418423086e125404082e105e6418c29795651c6d20feb3c80ab253234222b5c0a902f506fe36985e082f715ac0df81ed02f62bc44078e130b6614bc5fd8bfd092a0204353932f0aae40e43808e171c1a132c2418669084615346c28ae5112e222441f95a9259206f40e1815f232e52322b5c0a90ad5241624289ba8ad705ec0df80ab19f607de7098e150d4e119c2ab90390e023834a318ad282f702a40fb81bf15e207b43698e1b0b7e203c3698e1b17f62ff424c90390e024cbc58685ef0bee132c70b84830ee2462445d888f0aba15640af8531272e2de42c488f122d20e1c0bd4505815635920fbc0a903ed0fd6b3284b283ef06fc57882e1101e38545fd8bfd093240e42f783f50da24e5470d87350a0a38340fb8f8a87eb385470b87dd20c638320e6c61526a903c6079890501e106fe5788aff015206fa086c10d23b506fe0f681bf07ea073436782e10da6273c0558d0b1a1e19a415c856a939f02ac68341cd88ca1a9c60990390e024cbc36985ef0e3617dc2659315139e07347218e47113b0ae450041cd85c24cbc01c8495084601340e6852f09d21e7c476858d112e2274445889f0efa1f3460b8c191c0617440fe950102b1073601c80630c5a12540408c0f1822318c0fe848305721dc48c492b9117614b4298888f1bfe15741c681cd2b8d273e24a80811ce639a424182b90a5e4ae42118e4a914f1ef4a5e89ce87eb06fc0f688a7052a02ac3538d071a1214bc2d982e105023c746858f2d0bbe343c3cf8def1a021164474852509c60fd2796cd070d4e281436894bf1a1e1e7c5354f1d850212540408483057217d4542d2b9002f002400b48a78d4e304c23390390e0253ac0f6803911d6229c38d8691095e1a7c542812b00f656fc99c4a8589c212fc24048a78e36229c01e86d12cae1a7c286812b02621ba427084c101f643bc03b9285262a5a2454248eb98261c04a75903908ce25a4095807b0cba23ac28641bf83da4a2c71285b30a5e125404086a71826119c81c87011c3e132ca758423037e4cbc3698e291c5a120c8e441bf9c3e1a9ca3181be95ff2bfc232947e95ff3c740549679052a3cb494580ab093259e42ea8d0905c20a043688d0f0b7e1cd45338a050e1a44b46348aff1c653cb605596791a16342417090631a023cae22c947e9e3b02a40f6477f9b2e366c3bf8d929e2f46ac8c446058c0a137c9534f138c2a11448358b690a1e259226ec49708b250dc21884dd2d51397672e845708a6425a72ecdab08a236426f7c495078a13a4b12477f8efe4622673cd091cd6398c72284830cd207fa641c4831da9307e6838e4328da3992600cc1f00d52ffe274886b110a3e7a3bfd1ab0ef9116e22d8043085e10c43bf9080919b15849b6855e8ac744342aec56308e21572079c8cd0e8a03ca5c8d5df1a81030e0619498971b1204585c4d32419209e243882695e31524054809895db205464f4ad3a9d641d2560c2c729512a9e05680709523043427a4a81a3c202b45404a8d823204546884a8195022a3405a8d22951b2a0454680b51a392a365408295151a0a040f880b5225e44f46888133035e045468c871d19cd2a3654080b51a2d2a060f886a71502078477687fd0206478cb3984670e0206bc770871d1d0e53ac77f83911da616ec8ba4a818d4e2a0454687fd271a478c380903902be06bc74b8e81099617bc9118ecc951b1a9c540803f03e20a043fe938d0206478cb3984670e0240e40af81af0e3a132c2f78f81152211445464a919cfe3b2c9118e94951b18547c28b0b195a0c4c7424a8183e23af43fe938d020659cc0af8e911d7654f476041ed83da0f940384525892e1124b548019286d14162288505078907b603881ed0a4a236a4fec49708b249c402288e9286e17f425e89db89ea274e1a48625271d0bce1798e428a4b515c29246438bb25692292c0ad2caa1a9c2928642938f227c3e741ed80e207b446dc0ad016a33d2371c6d31a1d167e23285ff08590e2e1c58d0108ae39121c5c45308a23422186c02b061907b603886e30d9e1b8c1c780ad1bb637345fa8dd317e61b8c0f886a71ba21234b5a87012072371c26985ef022a4a2446d8dd729d616ec274858f1b921b4c6ef879f0812373c0cd838b0f06548c2cf81ed289e25da46dcbf517e615ca3d9c4af16a11b8e0f886a7015a040c321cdd90d4e374430a8f171ba115ce46d87008a4b125c23084b30bb21b52291c5cd138d01be01a806e8a0b21b43f58642878b1144a3c437f8c2a114455342f39cc6418c73241bf83c241d47124189917a4cfa038c189013206fc0388ead05c2119499a803f0f2210bc0558d6125de19547fc837f1e5a58e4179901286ff00fc23287912ad6196c03d42f39fd617dc30094571fb611946419003018e0c4c09d84e10a4a032449682f3201e13a458986d3247d0bce7f586d31412405c20e82a1080e2b4a038c189013206fc8f080711d7e3ba489b8e83187e119499a803f227a1e442178ceb28fe3be42fb931d0276047c7678ef5125a0c4c1f78edd09d22c4c369911680e3)) (q (ReplayFast.packedGroup 6 0x574151838d054a03041478a0900f63f747978b7119590a467eb8f291fce1b4c1d99000843b05ec8f0813f015a02ac6b3848305c22efc0bd81f70a9212540408d59057200fc10e8d5d0846418c6b284650f22502c2f785f702764cfc95c892d116a14b4297880b10f2358c9fe86b109324d6a10ec03f2272125c22c86b30bde111499f860f116a21e49f9417b815a02542b581f7027e1a9c119817b0cea0b348a9968926720aa460282f106960cdc10e813f015602b4424421d806e4aca0bdc13f0a9207dc14887a7036602b40558849012a15ac353903908ce05eca2b80a928c6385410e8e0c852302b404a856b027e02ac0fb8849006e08cc2a486a720721c040bd94570bde182c2fe86e909c21bdc2608025008e014c16c8a0f070e0a44a9284432b4d283e0548e0a85b302b409f82d90152385c7068e150906212a0fbc1f7007643ec50740d98ffa00ec32a849708c2015406c4a0f83ee02b4055813f141e02b409f81f70ffa06442c4853125de0acc0af944b092a020481c870108ce017c2f784cb09ae44d4b07807b079e325424182072572108c7f34c9588ce40e432e86a7210a02b409f8ffd1e26196c8104a0f8102359c241808b1ab60b64b358777116a4e442c48a0f0a620cbc6c28c6b88b235720fbc13f015a02542b580ab015233ec5fe8bfb20721c04a2b85fd03ee318e16d88f098334a144584c1782ea5182602d5e905e20d1419a8134961b010ca79422d8cea55ba05fc04323660b2483e942b142632fc42d8a890bfa4a842d688f1017e08b2583c0bd03260e1c9cd9305069a0d1caf64af1a5de40e4380846704aa44d403d49d7893244024d8c45308ae3fea4a6c483267d0fd624c83f489e31164278868c914f11943c8842f0bee180437484e10982569a418c45308ae427240dc4970e5a54046fe47ada1c625323bfc459092e1cb421693b30aca55ba359c459286e1acc2184749a8ae011424b845913fa50dc396837286574c74195871f28591a36950927085e73b4447142db89324e5a110c49914124c7a10ec61508a226c20bdd45715e227f209fc0a9027e07c404a817b22660bca0bdc13f03e202544f0817a83131b4c684413f831202540f88c05010a01c42a49137027e0b6c01f91f1044211943c8940b0c02138425e83ef043908862a486a71c0208760558d971aa636d494e8d3c831302540f88c05010a01c42a49137027e0b6c01f8ceb227a44948f8815f056606242328791281617bc30084cb09c212f41f786d3090619a424a80810d1a4dc49648423002a2244444888d0efe22f487388152b82206c5868f248313301489e815f007e47c4675809503e202140388549226e04fc3538e01106104fe6028189043a498c01983e10da61e5423586550ba21ff40af9647012a07c40428071226e0b6c35390390e02275c8e58601263a1ba4a75813b008e014c27087ad0dee07f419a8749044214bc2d988a71eb23eb409f90a0914f16cc17088a71e4223b47be48a789d24a747cb8fd106261dd4589422185b602543538f6f20aa433c17083130b7e101c3ba88a704422c1a10ecc05226e498c54a4189980a4bbc15987fd02be00cc1f09647012a07c4042807105b608743698188981f13441034189890619a481c87010bde132c34692c903122242346c483195a1ddc34688bb111e15742b085bf0a623f1a10ec09503e23014042807125de1ff401983e124c644dc241866905661a9c81c870108ce25a42f7860b04aa04ec8ff8ad10e961e5c03d821d0daa1a243f488b50f3621e435843c5815201c216dd679180a0f1424c8c0f18d20b6c608c67526d10f1604a81f1180a02140389679226e51fc608846519d6449422c85d1015600fc6dd8d3d1b2e0f144338813105a0b2c6bc93870025081e241966b0eee081a608c09503e23014042807128fe59e4607913708ca33ac89e845902be20c605582e11062361c8318d7e90630204b358777116a22ec432888f106214c46a483c51aa120c62418d8510621582607d1370baa073c2a0818b03930724b524c0583e2025417946f18cea4e5c88086f0980700ac65a49ff890627fa190c73b06412de62288f84961b00a49d643ef88be0fba54dd64b15352bfe3bc8f9a80e700dc039446f891656a2093c341024d0ece20383b2802f11bc00b40f3a23a03ca292c4590a491bc616693cc8dcb1bc437247338a8650d2390c7210e652b962418c6a959b136456649938916264a557c4832ac90ece0c283b294f7011455742f381520bca4ddc5351f4523569f6878e907f1d148898a8e906313446994479896210ba024c04d009234ca1cdd1770f5a1d8c2ba426184c24bdc1324385890a19a4163926685e715ac353945705e6595423c42f3a8ae07b4353839b05e60e144fe8e471c8619a429785b31062120c23387010256132c96889ff192a38ba1c2d679073607b41798f2b10610bcea2b86a7086e20fc4dd9457107e10dc04082f3070a339c2338c95003e36321cdd45703da152402284950d4e2b9446a8aff13fa300c7238e43180a120c334883108ce40e438091ff0c16138425f8a7b031a05640e4839a94f737a4268854914f637e496481c724d52356572945703da1a9c21b883f1376108c21b9457092a02042418669070a398c6f88ce70a5e16cc27484d108ce40e42a693bd23fe182c44b876b0ee2) (q (ReplayFast.packedGroup 6 0x49c45b6860b11a91b7e2d9852f090615246848d0f0ee21cd436f8559112222f444f87d1080e419467f880f19fa01146338a1324f650da407c2b921b51b7e26584d12d6e33da263c03d0c99085e365849b0192085c72c8621139d085e06482170156131a35bc74522265112263c49b019234145d68bab0bb6131c67c86b70716340421d85b903ed1ade2ed8bab1a122eb43668d0f0b721cd435b8cfd052a17d41408a672cae298a35bc4590936011493885fd159a50da10bc49b08ce1c0436694a121e239846058e5b0e6a193472094eb042d193601c95e50d6642322cac171005a134495480b90ffe200c4028865102a223c6a14505a29e45ea263d3c5087b0c6c33b8acc87774434552427791ce42320fbc6cd1a1d070e36f864883230afc83c40c9818202b40fb8b73019202b406081f701524bfc70c40c9815a07dc0608b7303ee02b406083bb2046515c7f19027191e32440e19015207217bc15c80a91c321ff432a815f1ffe03241e2808b03220b6c7f98589203a1ddc2d981c704ee225c23740c9887a02b406081f70776408c0548e190caa3ffc97790390bee070c38094571fc6409c64790151e6a04ec496944b1fe64c74064877706262c4c28584391636193458c443d818202b40fb83bb204602a470c92ef0ffa070c81c8465204e405436988990cb640aca4e877116560c0452643bb815a03040fb8b73018202b40fb83bb0c5a409c0e1901508ce1ff49778a9502be0acc04593911fe616243bb8c86877702b406081f713050c9647896b685ef0b4450341f78d9202ac17b81f7101d0bde05582f6859719ec01f82cb23ea08cc91b91f905ca053450d83bb23be099442d8a890bfa182c03084c700490bde05681f705ee41942968325038635846b38d5d091e01348f08d590bea120c89e963902be23346ad4325815602b40fb884885ef07dc05682f70d961412076d13908b2502c38d80ed09c21bdc19243fb807a44e422c940b0e3600fc24d84e10d6612fc35b844485ef116424d81c320ca0fec218801905ee111a1fdc3fb20ca18b422c849b141e12cc2ca8447088a00642f292c1286d0fee22c849b0e5a011493885fd286e182c507803d17450bdea188a0e83ef1b240e1870120721c6c83284bf09c214b433d84cb08ce00e424d80ad00aa0fec0fb86cb0ffa4bbca2596b1226a15fc16d86cd0b2e057c17b8f81056601eca5086c704f20b7c4ef843d2021277e2d889df0aba0cbc4489029107250a4181443da0263fe47f5901708a248fcb3e43fb815202b41fd80a9015a40e40e187010e36419425f84e100aa0254b7191f308a2119c24d86cd0879277e56c82d9205110f6b2b8e17087a386a466c7772af622d445d8865111e2332407c0ad101d024e04989de95231dc470d48758b7e5b620e1c0ad0182070c5488875093210845b94875838644bc54880ad018240745b98a91015a030479a81c3271a1ff48d1858902be06bc7ff80b91fe6457422880d5204621d47f14b73815635a2548c99f15212c1e36686b9110a16941b084bd26ad2a4605581c3225e070c01f80ad1522126c50884650f222efc5e08c9b28152a460e180ad160e28445df8bc11ac604cc696936b0b1202e45488d5d1d1e2dca548c49b007e116489c94370d9a444c2698acd103214342f48a9096e74b348ae4b07942235920e1c0c1015a070c4c1c0a91c31070e05481c2921f01140f0480f8d9635921fdc6cb1c29070e056880f0d9602a40568bfd17f6385424d90390e021c6c36684d30e8a386c903873506364f64056849b17f62ff404a81e71c26070c2dc881913cd0c6e29d84808417245c491850b1235080e25f91f683eb07d448782031305064e05e819306364e6c1c38b0729aa1b9c11c920107f63062101c1110416080a081c38f02052dc6366841c95b30b6465846b78d6e55ba56ac5c50b8236c2567d2e522310156b1a805493bf0b2c11991f923ee06445794987857e0af467f410f8cf648d4185810e843b126c10e492989e657fcaf7428d91161ddc1468276817f2dcc05f42039252277c10189869423126c21081f6941f126c22c821c910b173429a91d7291d04fe2748735027d21062748e4a906313a409f480b822a046467b46b18e6a25f22b5c49b194511a623494470bee23c4a0541f7893607dcb584529a3564e22186c457061903b601f913901da50da02ac055051d13c62708463897e4192221c6790cee23c421a433789a205e408a8336887b1dc439a8b6d27da45ea1e2c04308ca1e44840842e866f53b495b938885e300ac0148de485b31ddc3b882f28553423427887dc852320c46dd84511b2d015638084d708ce40e401c849b211a01543968acf21a6466c12c8078851f118c3ee421d896607de36685e082f734dc2e68d3882bb486408a8d3e827f10f443588850a51030604a80ad078a03044f0817a818305ec10e8a1103ee05ec10e87fd0a9204fca2581b525de468c05682e10d4e02547c390390e02119c2fb8601263a04ec374914d09c21bdc25e84c101823f847998ffd0ba20c4c0ae901b09d22b54602829f00f62104ad3415d93ae1b4c15090290eea2b62060c70103ee152481c860109c212fc26086f70dd2132c2f7846702f61ff409f944b036a4bbc159815f23460b8401980ad0906253445a88b91176202c40a8853111e4b2414893fd037a) (ReplayFast.packedGroup 6 0x1ddc1d8415983360e1c1ad40e9843e468a06ac049018103264cf9002818302b47074049815202ac060804901aa03244f08d0c81930304064804901aa304c23387012cf24cbc36894eb0e8a197c7248e671cda13a48758e7481ab012406080d501d2012406a80c10192056489f90c9007e47c47e791371ef631dcb3c909f253a433206ac0ab019203540ac947f08ca116401f808d02be47c41f09679226e01240608d3f1b1635546cc8dbd017220ac91d40d581560352135c03f227250dc19086012cba0fba06ac159007e012406480c1237e44dc1f091f10896515c3c885ef01aa3dc47918f691e9e3d0c2d9824881ab0304064804902b209ac2258465281653ac265803f0f2217bc1f0913728ae0cac04782b3011a057c8f891bf01aa120c3599057195a3f1401883130eee23ba359c04901822804359929d0da63f4a359c6d32145035602480c1218242647e0907b20a213a406a8b08889703240ac803f23e244dc060804904d646fc2258f711eb63ddc7918cdf1ed1112e0ac803f019202340af91f107c244dc060804904d646fc22591e11f0e35ec6c580071b79112e02480c12182431c84c8fc108a2457a135c03f237e2b6c5f4913722720c8435983ee847b483418d4159815205620e4c5db0a7607220acc159047901866f6907d195e09ac030410d8086116424b96b711d251bc086432193fa13720acc04901822a8419080c101920124b3c903908ce1c042658c1329d6112c0ac80a90bde399c6f98e3b1cbe04ac15e8a0100f639d432e85df0a190c8606480c10092112c0ac80a90e02132c81c85ef08ce59e47338df31cbe04ac968826311d638ac36982b9140239d20acc04901822a843809039018e03240248c132cf253ac06081590642515c98e87268643056438090390e36112c0648049182659e4a75846701820c8447541598e0240e438d844b018e138425f86f702761ba42f780c908ce59e40248c130072030436d88eb0da607f43c78335081e056419486df090e0e041ea82b31392201c45e878321824b4c86847838092030484592b51f811b7e02480c11c92399c72f929d1c091b6e38090390e36112c06384e109821bdc37480c908ce00e48ff86df0bbe1b6c25946dfa8ae012436a46db88fa08cc8ab82c9004a5a24942444b809203048f1844b015237ca225c04901822a8406491e30092304cb3c870129d6030436d86df08961c9e16e80a91c92399c7158e3b1c3a45ba36fc0c90092304cb3c870129d640e438d84670182515c190d1ff0e9602a4a318e491cce39b471d84e908a20af45ab8aa316aa18dc19046db8192176c01e8621009203040d390330daa1e0c0548c1c8a0b121c4e4423d80920304b6a40e981563702024c6c90091025e89d80e88093032404b8049226e126c366913f0d9633ac2e887950ac614142ea823d23c20cac0558dc31a7a35e43ba85bf06262c5a2b1d13f226e25a4292d125227a40e423396b104aa2b42263c745222650b211ec0ab1b59012604b80c9226e126c36684c7007e1b2c89f9125227a33ac8f88969236e03b4159815f0a4a120c282947f0baa113c33190650a5a1b6c3bb804909961d142b08891111a22f442a88150d0e158c2fa86df0b7e101c11e8a688dbf3de46df8ae11f99158e0f080ab10ea35f2024c6db0eee120ca1685ef2226158cabd88bb111e157c2b085bf09a214542898d411ef2012460146db91c648ac3b886da8ac707842b18f391e8a31c43bb86db8b7e29a22b1c1e109a21f540558d7c8a0b025c26380c9226e44fc01f91f10a0a50b4543927b20c9141689f86cb0a09149604b80c9227a057c89b84c7227e03b467586cb12d200fc8f880ab1ae6360c69b8dab1b22456c6a64505807e47c41c1914f0a8e419210fc0330ffa4b8410f8c98898f478404b449389a232ac570443b89a22c52190c2551485029e2688f54812f10ec053809701921b2cb3c83212da510ee04b80c90d9659e419080a91a150c860548320867b045c18643218156025c0649679067a175404a8d091a0a1b3468787350ee216fc16d83211a1e16fcb5987450e1a497c67b43219a0a343c3b88b9b0f2a0c848bd8cfd0bea2e4a1b2c18309a2158c954433d933e025e0558097067a02a4732433d8d96025c06480a91a1639ac81c84670e02085c366911329d6391c8888e7285cb4a4455586f8852700e4233862112d259bc0fd812b1b1a01ec029829309020d94aeb92a2812f02a404b4217a112131a04bc6cb012d043e30e8524812f085c04b8e63021e390c22889cf0a92126c81c84670d9a528473492550ee21f442828b6c821f025c10b85490192131c4e74097812e2a2c10b86df012e1b341c5810f015634046878cfd0e4e461c407410f842e1b7c04b86cd071602ac2d98d01175a2eac68787270876219c67c888b20ca1df4265924c812f1b7c10b85b30a9240e438085ef099653ac04b87710efa28044488889057a0ae444f8865021e387c3d181e0821f40e4380871b05ca305471b9065021e2682172c7350db5025e24d8467019200f481c87010e36132c01c8f810d9a52842d9852f090615240408c211c9639bc19e804d09d25a5c4c9872709262d5c5aa8e070cce219c0de80970c6e12042a185451116463c5758a4309c21a3457282e526525a7c47146df842e152406486cd098e02ac36f47d1907e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12541f083890d020124056887d24c60362161c0ad058516ae9d5868685870f841c4804d0152012404a80712155052e161961e80db01b432d90f701f655c40a595d88a4b4a542c9449587c20e2402680a9009202540f68e5487c301340548095154e0f8402480d90d9212521f0c49525fe0f8224ac04907c2013404a80a921522a9c85d849b08421492247ca8100e10f8605480491ca601340548049012a07b43648e54875f36cc30a8d9285c33c5c9c442898cd22c0210fc83d010216920e3d2ff28961742026c0ad00990236377853f010216ac2d240818a7e3622026c049009a023480380810fa90136040804d009244dc10f803f2d8633aca2b846523e23d7c2e8904728fe502c7db8313006242c426581c6843f0134040808d009202ae4f090b681030234026804907120a2404090b9015614c42978fb911d642ca055c38900920364026854900924bbc3fe86d308d60acc0af81a3075e0cba040c04d051233ac14483e105c202ac24a8483011a01342a480490102360483692ef043e1b4c1599061075e5bb2170c04d0512023402485310a5e02ac17043e1809a0a24046804901560f84298852f05c30b84b2388eb1b3d0f86b3588b5015601342418049010236141f084cb259a081a1f0c7011b1e0d6e01f943685c33ed46a58fb308d651fa144c049011a401c02682e11fee195414442e180920b84802808d200e013401f87910bde11948e58fd90d0221f43348483010253e445a937a85c30134024808d200e1194a0584cb007e1e442f7868110fa1264369900d0ee2462405588bb1abe223c3fe835b2d610236024862d10e21a041c4808d07c221f4247852f200a0b84b4e844f07e9123e438808d07c20204247868110fa1854211848305c2561a1f0c04d07c249fc227947f0cd2120c0248081007e449421891f1056617bc99f88b51b0a53e43b443e1809a44dc1c48681009221d4675907123c2001c82440d981563692046c871071218b402685490092023463f8ff70fe6036432f408d809a00fc1c4862d0a92012489b91f107c202348928e0102be0acc7d490610a621ddc19780ab0e7d21c6026804911da40248f08049009a44dc316854912d221c2476c9e1009921c60558da2901b2e843e647c78a5e21c22accd0d2312343a064c889116a462456e877c8183242c8bb8908809b012405480c10152012402680c91caa12547298669090602040558d032cf2155c81c8e4f1c7e17bc297854d29f2230c45a91891cae1b4c72882e10c2a4fca064c0a900920324729404d8d920124054880d0cea0124054804d1c9e302460380d5844240e2026c0a900921f1c4c9862d05c23024603855901aa15fc33a82d10da2091472b879f0b6a02ac6818217007240e42338e3f1f02013430a88ed173212bc6678dfa8f8f012405486cf1ca11d1e14a8cdb14d61d1c8bb956314ce29a43e38a368ab3012405485590da2395a2acc0d50a5e264c05480490f3e16d41708e310eea1f3447a88f3111621dc43c80ab1c4e4a1c6818dfb08e633542ac911f1bd5035605480d4932702a40248e54932333ec70694e31c29260e3349286838f071c6658c9e91df48348e686f891d7062c6bb8c6c91cf11643d1c0430f465422466c4af0ec121d6024887490fb01248048389201521d67b083891ebd212602192a72d6e0cfc9ba482b8366264224fc49708b21cb443e8373093e1d24a2293570cfa4d82048c5bd01211f5636790088fa3121433482c721fd1b9636e86e48f5b32e465647698a623eca320ca130d19180e01785268ae321ac44d93fa8777061c1dd4527858a17d43d6808682ef59ac8d58176894b15c48d5966a8623170418843ef822e114c5ff8cb287770eec560431f8c2a2992155c31f0086284ca15907d0592180c30585fd197e2a2437c88f12c59098624293be846f128c02d832d25fa23dc95185a32d9d01063b28609008a1cec166823304c201043208057046d08e6832878f04720aaa1c4c0a901930e2433d86810092032429384a527b20fbc01f86cb052a1acc3b4913707c20234366832b236e0ebc50e80ab1ae234d41898d808ed3032432f452781920e24024876907de00fc32f913707c21b340558d9d1ae234d46c08da709060c3c6cf43af8d020ebc29390ac8ed303241f78525807e46fc32f43ef8192012440640c98cf60fbc9ec84a507121a0402490652072119c380829313ae14b42f786cd09961494a2596b10ffa4bbc2d8815f05661da41d7832f015a03223b4d00d215a3e8447145259c42383c7268dfb1cae0ae40b386de87df0e243408293142203521c4c0a9009202543ea8389059620321c4d065093608cc29287d120721c04b3c8c09180e393430585fd097e0e24a80872707dd0b2e83294570936011433d963d246e0b2c3b484590e5a50dc25f868c8fab01248f080c08fa3126c31047a389ae10ba149c49b2cf21b2c1494389a0721c04b3c86cd0bde132c7278a011cad0aae33d82aa847343b411c92c085570aac8e282dd07120e1c93d45e58bca459a3c7d0650cf610bc216801d229e0e0c15591c52b26151a3c1ce6f0bea38b2393ca1318ce151a37bcd3702c2353236fd52f27111b6e0cb87fc8d674b946d082811ae1197e02480ad0511112e0be8b2087df0acc57941e58a3e4b640f243b1960a068c8fc435b82be16c42ae4321880a) (ReplayFast.packedGroup 6 0x300e0248d1697ff012475e4bfb809239ea5fac04918612fce0248d1497d3012475b4bd980923aaa5ebc0491bb92f560248dd897a7012467a4bbb8092377a5d8c0491ba52ebe0248bf49747012474f4ba180923ba25c4c0491ded2dfe0248efc96e701247434b5980923a2a5aac0491d012cde0248dda966b01246eb4b2b80923c0a590c0491e212c6e0248eb4963301247784b1780923bea58ac0491d992c260248eca960b01247694b0180923a9a575c0491d592b960248eea95bb012476f4ad980923aba56ac0491dfd2b4e0248d209583012477a4aab80923c02553c0491e092a960248ee0954301247544a9d80923b9a545c0491e192a1e0248d1094db01247764a3180923c2250dc0491a45281e0248f0a93bf012475849cf809237324c9c0491d8d24260248ec491db012475248c580923b22450c0491d7521f60248ebe90eb0124777487180923c3a429c0491e0d20f60248d28906f012468e47ef80923b023f3c04918651f560248ef28f4301245d8479d809231023c3c04918a91da60248c448eab012461e4753809230b23a0c04918b11bee0248c3e8cbf012461a465580922fca315c049188d18660248c568be7012462945f1809230aa276c0491875139e0248bae80f300e4219870f223601e2266c7871fea555c0f444b98a660704228873d1ea22dfc44b4321857a05fc190885510a6224445d86be892b1e5420e8a3e887f1e7c24885bd2bf10b1e41387ff10ca201c46488bd005a0604163848708a201fc3349699091a1854b178d85267e4cb499088cf0d5a1d4c25c85f10be60fa495841d9a4020554aec81d88873007c00c80ee87d7129c0ee966d29910f9603f8483071a021a1f1c2eb0cf6122c27485b3095214bc432887708de16340de879b014a1b1c023843e871b122c27484830b6614bc3ff880510ee53e4447846f0b1a19ac33692c90e82157c1f584cd27c90e261df9312866301249978eb084fb01249978efe84f70124630423780924cbc77041bf8e8a2282071c0491b62347c56a85b907ca3582056c4b120d502a60248389046e36b468f86a71b3a0e346b09691092a36440548dab1cba185401f912523c20b3c04e8d7324e60a546c186290bea29242028a6d0daa12c451d8383084e1f9c3f784f7223102a602483891a3e12741f18389096212546c88d9d0c56139c276838d1ac206fc2e98db108165a4411b8dad01522f4c5eb9457015a44f489291291ae620dc46180e3293a192c32b865b04f60be451d8439146109ee246928306064fcc3d0879d04fa09ec21c861906622cac37d8b288c5701241c4838d1ac206fc2e98db10816347c5fc84951b221234b4882371b5a02a4258940b015a44f4892912922fe230c071949d0cae196c59a8b37146a1ee417c9282837f0e340df80490712347c24e84951f1a36446ce8da909d21a9c3698db10ec2577224ac04907120e3468f849508be5984b68449580920e243298d1e871b01241c48d9d1a3e0e346c8805b065a43e46d48d4d0a66194c02484910712347c97e82df046e36b4334845f2c9a183c35788c5113652042dc862a871b01241c48d9d046e36b468f8495008e437c9db82df1b522e3c1c68daa8c571b4c6d84495809210dc1c48d9d046e36b43348d1f093a2f545ec86a7071a36ac72e861503b60c5c43682df05f60be43f590df29d2028c3238019004201646d484f923421cd431484e91666105c6d8438d80920e246ce82371b5a02a468f849d0da636c48348da907da0e3468280ad807e02b21f6c89711865844a248982871b01241c482371b5a121c03f80a91a3e463c2a695590a5a14cc6c18a9d1a9908de02483891a3e0e34368823707cb41a46d4423780920e2468f849d0cea120429682371b2212343688db10f3e0f94023805700b20fb42278d9d0b7213a4b12931887db15fc1c482371b221a9c3678dab0c5241fc6ce43e5809215fc1c48d1f093a19d424082371b220e3435390df013e43e495190d907ca1b3c7618dab2b6e41d46ce43e580920e2468f86a7093a1b442bf87611b621e7c11b8d911b3a4d8c2dc84e909622e2211bc0490712347c1c686a700b61b3c87c823704590e361c489e12d210e261c694e707110eae2588b5887130e2497f8de11fe20e321c4c38d0712335c7f8438d80920e2477c838d1d5a4bfc1f2438d80921a9c77486cf1dee40e4b2a8c772cf217bc75f8edd1dea0a045bc4389809219a41c4849508d60eac1f68c3f1882375475682bf090e1b4c7748efd00721c0481c864d2cf207f438d85ef0bee3b7477a8689116a21dc84396111d3206f48e3838d114d0eae042803300e2013c24e83ab235232145dd449580920e243538495187e3bdc7568ee90e02119c81c864d2cf2518c76e8ad31de912561c483eda9ce32147f84389809202cc1c4803303e2119c1f6804f22f2583c91043ed80921a9c05983ed0d02119c1fa8ef500923bdc3538adb1dba40e42f791e11d7e0a045bc8ee887db012423586d307da1ff481c94570bde196c03d920b245e3bf475f8e830812512c76743ed80920e261c48dd487c318ac84296e4871330347f842c388d600e4a70421f87da1d5415840d98072119c87b40ad811e463c3c885ef0da61a1c6d882cf0ee6360a054c2b3057e0ae468291311ae5025610f8480809b14cc6a54049809a02a404a8aa70586)) (q (ReplayFast.packedGroup 6 0x120c0ed831710ce0b7c8c78b4f2cd6314ca928c38866f00540f683370caa0114a1b845924e217f4a2b924113f90cdea2b88e883db1b3422d8015008a11e40f68cbf1776116c01b85e1066e0054039849b166e515c5ea8c9b0ee216c441f8bb10e6a040c2fe8655175e318a19bcbb1002a515c5ea804500e62cdc01b8c9b0caa2ebc6658337089e115c228842f17a630d409d82a888b7116c24d84b288b707b465f846711b507b6365849b0d9a2ec45ea8bbb0e6a00dc64d85bf00e62cdc3b88015107e040c30581ed071f235413bcb9b09622db20f6cbb1006e195422b845117a6193461a4103951e49c425881031735043e9f6918082071c5c46a40738c3a005402286090d4e210c00a40378a92040c08780150d9a2ec441f8073006e2f4c24d90f103d901ce3668bbb021e2f5439a803717a60a1413b8c3508aa005432a8baf00e616e42e28b35197e59dc6658abb0ff61fac32485ef242e2a3a039c4b117a6043c5ea8285002a19545d78a67016a32fc6178ccb16be045c4be403784ee30d40878bd5002a00dc5d88451133e2cd427486cd17761cd4039846716ae57fcadf84f884ef267c00a838f04ee2f4a1c7cbb10d9a2eec4cf8b350936043c5ea80150caa2ebc2dc873508ae011422c883f286e20645ae42978e8a1c349ab41ed816a32fa078c577079615d200ac015186a19545d78bb1071e2cd4274845b17aa11440f68bd709360a5c64d80f117a618843808467197e53ac2dd881916a103c622d8bd5139e0a0414b8c9b03da2f5c00a8c35176211441c78b35009600ac659886f00fa01ac05a8abb022232fc66585db0d9a010c26d81a101e10a5e0f68bd7002a30d45d8845b17aa11441c78b3509d2273c14082970e02119c01c94eb148610cc5ab87351a290a5e22d8bd5139e07b45eb838f166a2ec400a8c3517a632cc433918f0d9a2eec364829683db005461a8bb108b62f54228838f166a13a44e786a703da18545cf852f17a651b40ce8d1688b711845e9932f166e119494b85ef071e1c042658b350d962f5c0f689cf0572280422d4461871e2cd43658bd703da14bc00a8c351762067422dc6d317750e3e230838f139e11843678b3705721b4c5dd845b09322ec432a8baf03da57042df87711176223c9cb83c5199613442ae817902da32fc9018c5288c32ec400a8c35139e2f54228828108c22f5c0f686150dbe2f4ca3694e3166e21b436887eb194a2eea36fc015186a2f545eb861508a219545d796790e02119c94b8cbf0e36518cb3885c116b60884b324461939e2f541408015186a2ec4228846117a659e42339297197e1b348898bbb08161cd45258cd11651118624c8bb100c60a5423085d50d922cdc36f91ef19351b7e5ea89cf0bea0a0424c8549272e1b345dd85bf0ee2298c8bd8a6888c3005461a804b139e2f545d88cbf02321b345dd86c9061a2cda22dc45b193607b44cf8bd688b712645d889cf0caa2ebc22d84cb09a21c046658bd300864a9c217846517aa0a0c14a8461272a441a230c9cf18720ad42a48b3705ba45444fc445b987212645d889cf056a116c65f817f016a2f4c2339297096617bc23085d3166e1b7c5dd446188ce00e494b8015186a1b3c5ea86c90d3e3e041bf8bd688b7273c61c82b5002a30d4b3c947f17a61194331827f17aa116c59b86c90da22f5c5dd94e30b7e101c3ba87350eb621b222dc6810bea0b744f9842713d90e3e3658bd6852f203c59b410f8a921b2c081c1ed17ad005600a96bf002a152422c943f03da2f5c08786cd052d00564e78c9b071e040a007c483002a003cab6438f88b2125c32a8baf0d961b3c2598bd727b61b4c59b85b10cd2132c5dd82b925761dc445d888f0efa157459a947f08b632fc0bc8cca8207040c5e989cf17aa0a0c5d8845708c20a54368838e852f2ec40818bd3197e04645ea8457139e0a0c22c86b717760e3c39a829712cd118664d8b3709062f544e785f502062f4c5d884570506116414a82b911fa23ec1c786cd17ae4cfc45a956d07ea2cd21c7cbb117aa116435b96a31775040e230838f0fba3e2c3ee84970c421b24081446188c2346230ec6c917ad1186230849728ce187432a8baf08b6155a68cc7dd0d9231da68bcbbb0da22cda68ac6cd177532de0598c668cb31204907867f2ce2196465b45298a525702645d5011915168638d85a0951b14bc103404980922a32689c04924913446024911699eb012486a4cc180923302673c0491f31337e0248df498bf012462f4c65809231920d4c0490351335e02495e299ab0124aed4c4f8092313a625c049189531360248c4c98a301246284ccb8092371a65fc0491b95310e0248c429973012474b4cb580923a8a658c0491a4932be0248d269957012477c4ca380923b8a64fc0491d65326e0248dd4992b01247464c8f80923a22643c0491d0531fe0248e8498db012473b4c67809239e2630c0491cf930960248c2498b301247724c5780923b5a62ac0491d25314e0248dc8989301247504c478092344a622c0491d29309e0248c26988301247484c3f80923a7261ec0491d3530a60248c28987701246244c398092373a61bc0491d9d30d60248dd09867012473f4c31809230da616c0491a3530ae0248eda9843012476e4c19809230e2606c0491a3d302e0248d18976701245d94bb580922ed2602c0491d71) (q (ReplayFast.packedGroup 6 0x121c36986531d8635946ae844f091a002c460858890371d7c2e9866917e6469c46788b50002219436986531d86359464b8d5c8fe7057c22591c323cd1f9e243866917e61d7c34c8d2d0fce470ca64945902be0de48ee8d5a8fcf1d7c33492bb1176223c2c4965b1abd1d6e3678d67178212bc258803d28ae10bc2188d5909961c6c2f7889d1ac215945c6465d8a5e120c6c280c8829743840a543858cba1d6c2d98385093a1eb636887d48e2f278423e43858eb616cc24e865d070a1f5223ec0b100290e1636987170b62122424e849b092e1d6c2d9852f0f5a005443a80b1090a2c6403f8c2b1b0a20dc45a842308fa15243f386152b0e0b7c1c28b1522ae105481a89688fcf1d6c2d9849d14d91f760588cb08f5b126c24e887500262c623adc49d0932126c59586df002a125c56e865d154e02c456986d315ca2b542288615173e119c81c8701007214242838f810e36259488d8b688e2f127424c871715b217045724717893a16cc2db8bd88dbf27840098aaa8cbb12642da849d0b7e2b9232ac029022e30022eec1a70bb61b5430d85dd2742105429c85e717ee11860d39191045e4474a5293e08507118498c8f571e760a0c699446188c234e2328c5ef20723302251c4a32a2a59fa326c3fd0f6118762538c688b3b4f443da848f87fa028a230cf6d05063cfa1aec9cb0b3a38ca1adcfe7016a35fa18bc0a91b5d05ce05a8b1a823b29043dd8a3e820f30dc15a887c81af1b3c50d406d8a9202142474013802602d4009810700da17bc894406d80f201b40098173020e0ae401b8483267e22e445d8815105e223c08e8a87281658e426580d7181504769c88c4719520d72036c01302e6041c15c803700f219a434086a7023a01b4543808b181619841fa8ad2823b05cc01b8013018e08ec08385490d0204720b9c07908c201b605a8013806e01e4353806d007e47c45f985f1002623b4a2b953913be2c04b3588b510ca538c550943711d2116489c84bd0c1617f440d401380da522c036803f23e22c043a985f100f22fcc01b827f2cd622e445d8815105e223c0098c6720de2f6426584d709be3d5490689d715b101b601b854900f21a9c0368173188e16246138c3f226e33ac62a966b116a2194a7187f3188905ce036831706b600dc29889df0906020c03c8bf32c422a842f881730a921a9c3f9435b806e01e41ad8a1b19d613ce605800708c34784601435b806e05b4298808308c20d6c6758b0486b700dc241966b040e22d42658d8506b62a92230c03702da05cc298808309061524353962119d6118410384cb09a200fca1b8c2a88c31f9c3f98b08862f01b40b980370a62020c241854900f21a9c5438b732c4238046194173a26e00dc241808300f22fcc29889df2c422a8434086a7021a11641fa406d806e4784b1c8317057201b43bb846109ba14c40b9833689bb162489b8c6c88c300dc8f09639062e01b4b3588b9105e205403c8461188e00fc13f801280db0ae401b8079181609fc01f84650f2217bc00b806c88c300dc0b6853105721ddc19bc465065d0c5e6208c0502e614c42328b10806f00dc03c808500e20c5c540833728ae300a1aec6d310790cde04280b500e1041e2278106806f021411d83370c5a01c454080a91742115c01b433780f2021403880d9062e02d401f87912d6a17bc54386d3107a102457d8c0a862f021403880b5015107b605a8aea80f34784042807900e201e4a258467225217bca0584cb0ffa057c97782b3010a120c4a688bb111e07b418b8b0080f307c43fe86a715b64bbc0318467281644a42f7807901520cdcb5a856f09a659cc0d784f30da6595ca4e8b6f01a62ffc5aa87d508122c5203cc467225217bca0584cb0ffa057c97782b30d4e2b6c34084830a52253445d888f25d6512c1ae956b2c1e135c03d83cf04f2194432e845b0fde2b745728aa7195a3c4c369807888b7119c894865b07e90d76a2592ef0566119c89485ef129a22e441788152816132c3fe815f0a5215243408f870da6231447180d719290c5e0388bd90eee157496485b1268e2b620f6c7fd02be4bbc15980330d020214675913728fe46fcb238f8700e21b4c3d68777065e14c42978c3c806f00dc08381e1057202d489485ef2816132c34086a714360cdc3fe8483129a057c1fa88bb26ee2b5201bc6a7006e07b401b862d020e0ae42fa80b5062e1a0435387fd15b6057c1fa8add2816132c9bf8337950202a218bc1070c5a02d401f80370d021a9c61683f509b9041e083803708b2119c8fd41ed91422b6c05a8c02820f02d408340db81b623b2083c46708ca286a06dd13717f5036600a848f171101e601f966b11722054417801316e644dc4ef85c1094901b62418669180a2c0415c91f128fe253462a91eb195900de8f08615006e076c43687eb15de21bc03e8867231e19a418b862d05f219142f7942d20722ffc6608abb17f6022c26d8c052cd621f201bc6150c5a1a04023804b23c200dc601803f25de1ff4a25903908ce01dc03a80d906ba453c1b8834304d257640369244806f000400682810bea20d47c74015802a00dc0f68bd7066e30d45d8804528ae2f54119845b008e012c0128bd3020e40e4380846700f2518c30584c11e26036c270445b97620cdc61a801528ae2f542288073166e07b45eb8615091a108c33480371936) (ReplayFast.packedGroup 6 0x1a94367883d0ec21c34a198a1b0f3e1cd45c040cf995e08b429d8c0d090a11fc5da87a10afe2c34302810d1092286c41b8c2d09964c940c382f7181502b624e86cf058201cc36485810f320c5c24e86d1015a2b9c13040738d92033c206849d05821b3c36880730b020c5c13080ad815a369c28f8da4815b13ec2bf849d1f1a16cc2be8dbf1b3602b46e2457d8b661dd457b8891113e15f46de84072c6115f63cf87cc84c336046c38d7f11c609846c540cf881a12742bf82c11f1a1b3c36880730a82176c36487610afa033c6c08d7f11c6577c6c5457d97c22fc45f68bd10b721cd43cf8592819f103424e857f0da21b243b085810d9e0b0427d803d0bb63e34039859f0eca15f423f85390a6e4dcc21a8019003a027c05092e305be49e498180cf2b3234d46998b911a7d15f624e86930ae9033e0de86dd0f120e4c2be857529fa084c108852d0566168406783131afa16e46b845a1873a0da44b6921c819f033c6ab85b91a95033e01692d7118e20944108473119220540678da7250e36922cfc4d909a6168499e9316881b1b3c6238073181614cc3688837143620f420385b90e6a1b2465784910f3e1f3c479886510ee4cb42c68c2d09c623a2130c5b30f3e0982160c6cf0ca501ce36482c105fe0c5c039849d220d0bfe2ed918480e71b24623883713c201cc657857f090a287c17f8c0328ae1d944fe8a1b09964c9461642ff906e16cc4f08073090a15fc01782b720a6146c845880509962a1c44782d10da2167c0cf96b32a2e091441e899d0f72266a160c6c9081a32bc368883d0f3e11ec2bf87610d9e286c4f08073106e1cd42dc82ff0152176cb24874505810bfe50d883d106e1cd450f82ff150e067cb5989cc85ff12142dc908b20ba0bfc4e38890881b1b2423d85810afe1b443b0852d0d9e194c7c6840d1b7a36fc6ca8da109221e7c27485b90b1a577444b84b10bb6200407c80a903c2121450f9052881b1b24367865309f600f436886b50b623b0c37985b90b662fc46e28d9b0152185427481a7260e10344dc46f38b62369c6d28d8f0f3e16d430a80a90f1a11845d387c517491ad636786b51b4e36946c7879f0c2a2e6425880f9052a1acc53c46b58d9e1ad46e28d990e6a13a422886f301f20a546498a428de71b3c2588b852322448c556870d192638ca35ac6b5015b185427480ad17051ad63678d9b0f3e1cd42c980f9052a35bc15b828105a227ea2c9c4b1173a4644891870d16820c0471945818da227846868d0f1a061e7c2dc86cf1a12194c1308d008a83127487845258f3e290228fcaf70b6a1e7c40645018f320be21acc6d30bb90bee15f8801231e52a48d3815f27810be60598140856302cc116c9e117a5050600581ab1ac605046b486d10d9e35ac6b2879f1abe16e46af822d028235a40d58d6317e612746358261892213a430a932d10da21ac464889b0b1a164c23b81bd276a1ad2116c00b0356358c0a08d6917e612741168d5d04c235ac3b0879f0d9e359427d86151d1e2daa130c6d1001508b65f99427001623dc2d1822c801705046b481ab1ac612445f98d671abe002c13092fd11ee509cb2682df037a138c08584f50de64fbc3698d6b0f3e16e4292898284c3357c0d58d631aba13a40a08d691ace2fcc24e8f8d00163b0c13094570da635646b587610bc20ae43cf88430eb646941c88ab91002006c6968cfb05ba4fd428242619abe06ac6b18d5d09d205046b48bf3093a3e340058d6509f641aa005cd5f028235a40d58d670cd2358c2488bf3093a098467d807f0016121c6b084591aba3e3421184e908ca359430a8b8f265a0b7c433886d10d6028c05088731192226c0de80590d5a584431485811ad617645c1426188b209842328d6484c3357c0d58d631aba13a40a08d691ace2fcc24e8f8d0c5a18545c782df227a028402c862909622e0c2d982f905f6358452d8b33035e2ba41ac41ab828235a45f9849d17822efc0d58cfb04c2358462d85cd287e199c22781231ace121c232845913ca23746b28d5d02be180c6ac93cf116a219443c81db26b25a620d5d13d2c722fcc24e939702be07742c48083028235a46ad8c111ace06ac6b081b50a6259ac2418207116a132c6c296b71ab906ae0a08d6917e6356c8f08d59035650fc6968663062600fc23282d3065602746b286291aba18541408a1883bb12740ee922913ae0a9c05141418cf62fcc17585011ac61b346b593d91ac2127497d80a3003200840de81dd0562490c2c486c906f20acc6b381410eb233ea0a0c4830a622fcc5fc8bc1177e1fcc0a08825104622f442a880525a62c7c82985ef1ab648946ac450197e612742bf9065091f0bac97d80a30042015c28f8fdf03d1098600586cf1aca2fcc3298d5d1d1e18546af87f30016121424e8bc1177e441c02085411ab216248298281100e1ffc40287eb10ca223c32393210a0e1404130400b9ace002c6b587e71035078e3d781e3091d002e005883490872fcc24e88c307da260ca8f8d5c906b358c3af852f0922121c334807f0d4e20d4ab6887325721ffc43385ef255234b402184310f22357c22c8d65265a357241acd63106a34b48458d5e906b108c6ae845917e607ac02184310c96043240dcd630ebe14bc2488549090e01fc35387b70ee21e7c2da93c90bc20302005cbf30fe6206c3bb8d5b0ba6)))) (q (q (ReplayFast.packedGroup 6 0x55f425382af065a50845fc968d287a1044115923103ae4edc0108019003e53a45fc81d528421b04137919f019a47841b3825f053e0b2491481b8855f07542eb957d094e169c29f853d055e00f454b42afa76e175c0ea84a70b4e16a4255853d0a7e46749d38f952afa015c0108019095a0abc974830b254232ea256c2c9007a1f64a1e822b01ca06e2255c01929090e661b58b0307310ba641e8ad30f3e32ba070c54f0b06038445185c683ff14446dc81ff098639a406990cb05d241642628f7313c233ac89f90cf11c6001c86141318bde5112069c0d3203e144425640d3895604c455385111b721b2c23286cf21a2150486790c30cd2034a255c5111b72528c25590c285d3130c8f08e6884630ba411844c3898614465538ce51fe113165538ce5098a3fc46dc44c583fe44dc553926529ce36e2261c0b11b7112b605a8db889572a9c02d90b521f223dc7e381bd1f123dcc89b9264881f010c32981eb0743192c3c841ff816a407a069d265154e42d484d84530096108c0ff87f1226e034c7b985310052045c5708811102e211c3fc848d00d6434414286cb219507fe2418485219e27847344131954e01fc0418e690fe23f1a069cfbb1f5e07fc7e3407980f24bfc4384071892e126403895ff095a01ea038c497093a2a7421187d509322a9c274847b03e212ac1d085b1070a2dfc03884ad00f65a4c098812b192a103c3678871057e19a424386d7196a41340c7872321fa0c04069440f953a1f543538a07294211448358b5728c618f45a943a18956127454e84ad093a1f5424c8aa709d218643a0807b095e2d442288a0728ae1c0401c932f118a0e840fe887100260ae41808ab301a6103c16e44ab893a2a743ea8499154e13a423d84c314ae12ac03d969315a204ac10c87fd131a32540ab81690029130e24e8a9d0faa126455384e9098611ac03d8a430a22147452883a114b9130e24e8a9d0faa126455384e90d4e281c30a8451173d047608e87c90f8629fa251c261002632ba206d53519f902b634080ad1d860ac2056c0d70562035c36484af13c203e4056840d03e2088427d80b309130a546848d0d1a020e2c66d947281af10340ed81f11b7632c424e8ec30442365c6d1845109121b342ec85d3062e035c6da44899b4636ec0f88dc308161cd41949125227a131ca4e8b28881b07c43678cb117ca127476180b31a16502c8948391077b1c6c89e803f0da6515c01e85e1077a11fcb1c865903690ef62408a090a7e4a22040c49d08fe1b1404085ae875f02cc00a43298166342a17bc2431a1d09864f08cb08443016c47b94272a16042c26241db988e12740f881db00b6116447b950b2cc248220edc2f71aa609846ab81f10816352c2e281db1a9a02cc241877119f2449489e82b3293a057c110808b1a8e1e5459f84b105a72e1c23b832e8443352c0f88d2b026606d408a83d312bd076e0ed82611aae352c2e281f10b9a1a5ca1f8d2b0266119408a8d51052e1ac20edcd4b1a92311c24e8d4f1f1a13a41698d4d03b6353c897822085a709846ab8d4b0b8a102c0f885490166178467c8b31224a527489e426184c202cc8f08cf884c3317405982d304c233e2169cd450bea18b41698d4d01660a0414a8cf9065216c42e98d4f2a1a08847d0808b1a8d0ca6623862d0d9a352c3298d550b82352427d831e85a7351462381f10da6354414a80b3050233e4169912f1a961b3427d8d491a5604cc6aa83258c2a04544a042f793c2076a130c9e11aa50886b1c8d47080a311c6a58d2b022a16ec24e81f1026644f40da82d31f1a3524274897112b2176420e41658846122c9b841618442059c0b081650dee2bec698422181ee33e40b08cf683eb34cc695953d1a75076e0598cf8815b02cc68140a5815a1274039814113c2016c22c81eb12065454a1382212d7200f436881db0efe511426c84d32766128c8aa84f50636168c2b4856706720ee4052832903ea55cc116d2132a1e33fa0edc69103b5088622c849d015a5454a13822d090219c43398459007a1b3c3488325288a12f4110422d815a1164a1381eb093a01cc23f84c303b6511421880430d9e088627a96bb13a5076ea8a85f90bfe44544e986252372460c1a18ccf03d1035e0b3953c819f04ec93d40ad8cde127424780738d9201cc05686d1093a41a436782c11b6e033c6a78db31b7236dc1d78d9f0e6a364c22889e11a0e0ef488382951aea14b41408647115a22ac40f886503b6011c04f80a1037a09d496b8a752d6634e2067c073015a1b4483486cf1b660b046cf8d9308a22f6c5ee89e11a0e43e43cc80471b52076c2428867100201045738a9b1aea2c7482940ad80e62b4c24c91ad015a30340398ad30baa1b4441b80cf0d9e20f42df8a1b106e20f439a822d176a1e841de867505a2088460186a5056e1c3455f40cf988e08b42428c0b077a300c4598805111e1b4441e8cdd106d02b6039927d15a501ce2bf8073015a033c23d849b092e32bc61680d7181a176c0c794d9278a20dc3c2917729d613a4aee883c81af02b441b80ad045a12140678497185a126c6578261150e060c268932501ad098605680cf092e30b42748385093632bc23d848900e62c349578a1b037a15c499640cf8d9202b403991070a762ed43d093750a8611fc0678a87195e3034116857f106e422c26882b30da2) (ReplayFast.packedGroup 6 0x134421d82071aa909be89b806113c232c42518ad3150e120c366830f107908a641b849d072a09bc114848084df20dc1378d030cce44f40af95311176223c17885b106061cfc7614303916a20dc24186670606367c03081ab03ba170c6a58da7010614c43668d851b490c0e45d888f116a120c3408837289a421c00587f11a950bc641b877709062bd42af8d4b0a5e07746cf426f89061a04333883700fe09bc0178d7128ae54c445a80b30ca6002c6c7806129f2367a137c1870eee0af433388ce845320dc23f826f04524b749284229845209be6c0826f1b4620dc16f82eb1b4a59ac45a887906060bc46cf89831c6a369c47b8d8f0da618546d043039b0209bc6d1883705d63694b3588bb111e22d443c866905be120c24e809b0b460c0c6cf8e35289a183c005844d0396363c8438d4a860720dc6c0826f1b460bac6d2966b117e20ec45d888f05be14b423f82bd00c2275c0d58b67080a154405983031b4e340c36991e10d650bc61378da3106e0bac6d2847f13ae352c0418c5b1b3a120c29682f11b0259ac45a8d8511ee363a178d639055e340a163c07305f10abe03080b3035509be4f0807305f2340a114d4d7106d075e0588e0c839f1c5c030814593c20054059814118ee2a82066c0af154102563658a6c80c30254066967900c200544f0947f226e33ac23281451962286c2798a86828b03340308015227a057ca3f846519d623ac89b89e1012a05144298b73187e2c1453684830eee041a0a2c0cd00c2005489e815f28fe116467588eb226e278404a81f1050a02dc8f0813d09ba31040038c54827b004c09e80db16aa2d6463085f50d9a09242df8c94827b0a1409e8bff000e2c5209ec48315c2041c40b87770ff22aec58440b7991e2e8c651887515c2486c55d4061acf20184058807280c3018496380b70d9659e424c80950a92033415f80b128061b3450d883706be1dc4b2d85bf0e6a22441b288bd150e203c96996b3180617bc08140b7acf203343ee4061816259e40668cb1195e19a4b3c80cd057e025424285d5106e01848a081cf150e060c268802d20f24aa44689419107a200c2f78c0b0da608a440a8e3d0ca204440a2913b016d0186b3c80cd012a3cac6238531143e0afc5da87a1090a01fc6168423091a361455787ff1816414c9548c0300c22a1a083c5310925025604a85d7027a03340eb80150a6a06942bc8499090200f43e9867d020e16920ebc13d2ce6075c05880cd106d075e05881d7027a02542e79127019a59e436996771962302c50d8a8704b6097e3668cae84b7209c40388330a96300c45e84871766139c163933f185a17bc22c927083af1b4404a413d819a02540eb813d0029075e4f08cab0d9a004c58b413d819a04f2083c535093246ec93784bd1c710256083803d0baa126429a91f7012a0b6c8dd927d11ba069c24f81b909ee22141a287ae820f097c0668b7f03ae32ac12d86d5019a11f40668b89076244dc675887d19ce041c6438cf5186e16ac2a5425f819a59e4606425b819a096c05486cb162d096e06681d719561b2c0ea8b1683af03343648b170e2e02a209ed67902790756009847c83730d844c4413d81623032066d069007a07542eb84a7065a2fe4a7480cd0f560ff491940cd8bae07545fc957d2842104411584a7287a0444a7482df276e011c0108019003e1b04368832d03721edcabf93270afe09bc8cf80cd06a20dd41b381d71f2a169c2d4852d0a7e179c3cd844f0da6096c09e85ef084e097c15793872232368c8239093210642ea157c44f055e4b9488c839720923ee47b080b1193a0bc40d19070872f113c144903b211e0ae401588b712990abe227831709060b141579118858b113c6d2873f23da352a157c985050219a425b8d6e84bf057c0f881e1072e0b140d182b9055e097c18b8d3b09a2368212fd2e504be446424190a6872f42dc5678dba827b4594227815f05be07c421a84cb027a0e5c1628dbb074b02c473542c583c20e9403f8487005e0b14a5487ff04be36f46c28d94874b078472d8d0909060ae412f439785be0e5c1d28cdb05e2343467c8d01062e020c64142f185e201ac3fa87fb231e204c46484ab1caa37cc7028ae11cbd12ae14492831c3e11b445443a581620e946bd8985057217d4b01829f07390e96243807f0c063b546b74397872e02c46e083171a7a35e46a98d971b46121424682b70b290e5e7238d0b1c52420c738413d82be07c40d1808f248a0acc1578397027a17449c383a506160e743178a3b0752286209ec13d062e12ac1ce922d0eee0c2a255d22b0eee158444888bd0d1619a44c2413d850a04f41ce85f5206e0a24816439d947229c41be8a26827b0e741d2830b0eee47f42e4806b114a1fec46b8839027a141c18183a914290e5e236839709060c5c8fe927300d61fd43fd882d11924a0c828907b0a963da21cbc5d1073a4e1c1858553062e413c7b392051f7d0c2e5168a1d072e28fa157c1e1055e0b2424185d11b763dd47e492e519390b2618b90a724e63d947c88654855f097c6de83171b0e081c6dd425f83c200ac972806b0fea1fec8c78813103e20e44648303055e097c85b90c51eea2b847e442afa18e42e47e58ae11eed097e33492830d1612341be8fab24ae3d5a0ebd3b700322fe4368832d0372537427b86d3070610d20dcc1d50bae)) (q (ReplayFast.packedGroup 6 0xde4190417f80e60fd425882af0062340c03081ab030a5a442e0808f1a1234340bf8d010c2a005427d89bf03a206dc0dd41d1855e00c46848d0d02fe340430a8d0300c206ac0c296910b82005427d81d1011e26fc46080bf036507460188cdb052a29920dbc031055e00540908061130e06dc1f58abc830b00c41578d091a1a05fc68086151a062eac5d6801500c206ac24c80730b9a0dcc9ab86d509f6186c3ed87e319fe101459d8b450a262cba0bfc031055e03fc00a4123808612c41c784df085d048603081ab00e600c419440ff88b2598207bca9b1a7d01366d0804d058902b62dd8140814b20f450d88370e6a311c5698031002a05040f38fa701ee54f461696b90d6e04cc024892a813b0504018801500fe076c7d3853302410246845883680e701cc0a080310da2029404e849d0122514c3b382cd1e8219d4ac686c9058e02b418b8231073d02b605680311a0e01cc0a08d0f0b7a102c3648d0d0f3e1244048945306f2027433a958d01fe3e9467c8607029a33fc20e817f135103fe04880ad07f2514a048c09100e603fc0a040ad80e605040488031015a126439d86f081ff00c4056c0b319f902960598bac81231b3c3688091024608ec01882c7002a33fc6878d050d92029403081ab0c3a023c2e1829519b6102c05680ff131e28dc1db83cb0cea0ab435286c3172a272a07fc031002a12c4681966109f61222052c031058e343c68380150d9234343cf849d0ec2342411d829519b6029468084fb0c2a29e2048c03100e60504364923d0da201cc0a080b3024600c467f82d10062048c67f809d0d9212740398675028200c4687840b0476336c14a8c5b063612043b08d0703b612443cf85bd012207043a38a4119ee27441738565083e03fc1b19400813b01cc04e417b98e60c8a091c2c700620054364803100e605041ca823b052a336c15a84050246341c368841d13d605ec05641238062343466d829500e612742bf86d11a1e1d8420e8524815b1b240188141247a05043648123030a00c417c80151a0e12743cf85bd0ec202b42588b41293a2712056c6cf0d921a5434f8123030a00c417c8d070f3e050400a849d0ec2120468480ad03a226a45a18b2d029218c405188f704ea2d1a0e8c41d293a081416b89b5083e0a541b7863e830b01cc01882f6824700c403082f70932048c03081ab0d2a275c05684b10d920c5c2e180610d2a00c44eb82d1083a06dc4d2417b80c206ac0af817b062e05f4047417b98b61a6c291408f8062005403081ab02f2023c67b416ba7da442204ec2b10281023e018815f02ce470c67c403193c24784047809d006231bc601409d811e44dc030803109461fc48f08ceb1af235c46978d7b1aea35146b6853302d6303c89f80a8811f00c40a0809d03a2022c9c880d703b606142e08531011e47846bc8d6d02ee35ea047c1d10076023c01891e102f507468f0809d2c72035c0a08031180635e46b98d2f1ada170426884a52d7a35ea0bdc7591805035e6ce8da30452360204ec09d23c200c48188c02813b47840a0803f2716076c89e81af02be128c0bd845908ca449424e912f026600c46b881e1178635ec6b78bc51a5e35b408a86152a7a02742028d750c5214d42e6837312ba1c1c2ba403184762784018912f01ae09840e8913f007e119422c809d206236ec14a8d9702662bfc3148dc1050218544a041d182f6098206bc03101ae0744251849b072212ca0e8c0d7006205ee1c88ec281af035c11d8465052a00c48978549227e00fc89e912502822ac49c5809d02be1d640ed871d093a1164314813303a234cc69a81f51a7e34eca0b861502f62994104894083a3050422c823b052a07449158d8b1b0e35fc1928d8083a3050422c823b052a113c189840503a21acc1408ca7022a36544a8828b09621c1c6d989bb26ad074649884b10412285a06bc465006244bc11d8a871982128c366883d007e44fc55881410812302a018c031181a2bf418b403183a20984018814113c208ec01f826f01164e4420780d71b465af404e8d9708ca17046e08dbb052a18a4140861509622992137d125227a098401889e1047634f416796bd0ba20cac0da831303ba36d4130849d1b462bfc099826b1f1a254c6cb41d1ac7209bc0e882b90062050411d803f227a057cb5e809d1b160b4c761846508b2198c6c08d87245618a46bf85c1063d0b4e6c584b10906502c89484cb0bde14a499f937d05e509be0e889e104765af489e8777093a0ae401881410452170422e826f05a6119414a91b714d22614a0b8177272214c40ed42d38b8212c4137c77702fe120c16941d1ac72302c3bb80310282302c20284a313c208ec3658a1b052a0a043668494806300c40e8826f19d6302a137c9e104de33ac2e8426f80c21fc4a86913704760ae42418ceb1a62351c656808302da09bc471877115be0cdc916426f80c232b415c823b0d9a1b4c6c5922d2456124454241d1806233ac6c14031872a00c40c2cc0d2d7a0c5a018c395226e01844f0826f006236d469e96bd1b8206146e183b30b6a1e7c42888f50f99061689b8d3d062601846da839504761b4c2ef8dbb052a0a041958da30b66285a018c06104de1fc4a8682b5072a44dc2418777006234e469596bd010634fc24893c90846074469940318eee120c03087f12a1a06140188c6f0452) (q (ReplayFast.packedGroup 6 0x2eac5d68073086e13a4a7584db09b2134c2328d090bba13ec30a822d137248342b4958c81ef023c0188d070b7607c40718d0d0922003c00a849d1756136c2698cf7101604cc07b8d0108b2509c27184f50b1e0ce41a48cf9164614ec18d82a7239d03de0078031002a12740718d0d011e341c21b84e929d625c42ec8d0f0ec21e7c4bb400f81c6132c047807300620c5c07b8d0b175a2eac6838d0d090614bc09081410b6e129467f818919ee340c007887f11124baca958cf926460f14684810d0716340427481f30d45003e07b8031031233dc68180e31a1a132c18b80731a1604840a0808f1a0e16dc2528cff09062eac5d68865001e411467c9323078a3424086932d1a01062601880f701c63434265831700e6342c0908141011e341c2db852f090605e42ad8889111a003c40a81610b22340a0b0c48300060024ab641218062038c07b8d0d011e341c24883170a5e01cc6858669090600542658d030b6627fc67f816119ee048467c818d02fd048604780311a0e16cc29780731a16120c00a808302da156c0b28889024234020b0c031002a340c24e8d0d011e341c0398d0b030a103c67c8d01010615341f688671a1e4cb40c440f781c60c5c047807300fe121407b816102fa287c0c3800b024606145da87a115a620dc605852f26460f1450d810d185a4cb4433854d196106166768a9b070e2f22091c073062e05f40058a1f02be048c58e817fa1f2072c00f949282c30be407b80e3062e1214265808f00e605846da8da32592222444988651012414c6bc945713fa36ec9968d9682c30afc07b866901c60c5c242807f0996058404387ff100a223c0bf852f29f24b242ad873f1db220da0bfc2bf090a021c40388c90cd2233c3b887ff283201fc0478ad3195a36e436986531b66364c29396991b0a35d416f95252a19058615f80f701c60c5c242807f011e0004004802f005a05845698bdd1a7235d46cf8a9b081e515ca868d931b66114476a41618cd2132c2978491040e4dc495c8d811ae2567469a40f781c60c5c24284cb011e01cc6e08caf1b6e0afc059800b01ee3694964908b1112224c69f88651012103c04390531b3200046bd931928ae11446de40f7995e2fb40188d0d062e060c07b8a1e824700c400a8183150d048643b84592901040e3ff880310ca21ec12340e381c60504059812081c71b34365817f095204840bb84cb011e01cc0718da31b3e36846d384870206367406b8191140234d42fa84d71ae21c9c8fb4103979e2f447a58339024201cc6d18487011e367c25481770f32176c26d88611a96048c69a40e382fe194c254812102ee023c03980e31b8636e45f78bf1090e3d2c19c81030f32176c26d88611aae3504091d60b2d49040e5f78bf1011e36e417784a90f620bb409081771b62422c6a084df09ae481c24082eb1536234c93d40e3811e05fc32994eb05de12a43d88745099601cc01e80e3020636ec6ca8db309d2048c6d5877d07c62222091cbe1095204843cc85db09b621846788d3a81c712a4090808f0b6216fc2dc80e317ba1e6426d84d909a6218469c920702d212042b389ae82071cd4047817f0ca653ac3a284a9024205dc2658073030a040c76181611b6a36a46c984870ee2064422881231a71058639a8073035605841488cf31b2d06ae72e8cf31b2105868458a010bde17d40b08431008634ba081c73500e612c42138b85172606ac2748d971b2217d43b881031add06ae04780731b6a36a42fa8771020635d20c2c03d011e05fc32994eb05de12a43d88745024205dc3cc85410bb6136c2c98b85030a2f7469c886102d227020c2c0730b1613a46cb8d3305aa35220bfc121011e2ed43d08ad3106e126c0bf8c0d0d9a176c365883d0e8a286c2dc873510c210f426d89c102d22a1a0bfc49b024201cc658808f15a605dc26586cd107a280436585ef00e632c441e8771011e2b4c41b85b30a921d1450d8cc10e6a040a0bbc07305660afc65891d1056e35e20b0c5ef24e1054e1fb815303d104860188d0303ee00c40398d0b02c234140478d07002a132c3be8121111217bc17583e31a02128422c9271047105860188015093a023c6838bab175a01cc40c8acd120e10f426d86cb0cee33e46818d090902159c3668d0f0e8a16e439a89c102c208b400582ef1e961ec420987bc824300c40478d0700e6342c50089870062023c68380731a16005444e840c81e354d4b5e40e7a22a07aa047c031055e005409080610356340c07396910b82023c2e98d0f01e2342439a955f11ea222c8c78ca90d7e33e44608cfe81e31b2c0bb408f82ee1b3415780311a1e0484030803101ce5a443b882af1a0606ac2e0808f090605dc00a86cb1a121cd4aaf88f51116157c654852d11b233e2073c177055e00c4681801500c206ac24c80730b9a14d462d86cd0d961ae40738d0f052e342444285a50e6a102c2e281b909a603c459e417782fe1bf40bf812100620abc6868d0300c206acb48808f0b82061467c81b70a6205dc67f81d10dc600c41578d0d024201840d587b71952224445e85592b8217bc15c942b19f907460d98133101624720c2c031055e00540308859118206140dd41b780620abc03081ab0ba6343c0908483002a126467c8083195214c44448d851a02117c110418580620abc00a812100c206aca2c94c919fe) (ReplayFast.packedGroup 6 0x15dc247861a817b5ad4953849d0bb64f84ac791430bba1e2c9b082eb281e179205cc0ad009a1274007808f00e600c45d68bab1a0e33e467b96b700864694b5a8d011a06342405c85fb035a33f466d8295125212e400584b1020502e6018804d19ee46942278d03001e5adc68096b5254e02b467c808f1a0e2eac5d6849d00e633fc145800b0bb656646178f8d2d7a5b9c36a87db19b64462056c04d093a003c04780310a76483c2808bad175633dc95396b7017a41cca93816b26c61322026c49d001e01cc018804d015a14ec90780c31a162f8c5f280b9224d030e01e82bf001e00c45d680b9130d02b6026808f0062030c15f8d07130e0ae467e94572a6a34244fe8d031a1a02b4680882110d24cb2061c08f00e600c46858be31b6a354c0bb912702d20adc6bc94570e9236ec6d18d972a7a1774005404d893a003c0478073006201346858db5018605a4059800b0bb61504b5f84651b46365c6dd80e31f1a13a4b5e8dc109f618545ba8ab51706145428982dd12e62e2c948911a81c701cc6d185db011e36d400793e1034e563c6e187df0b72379a061c073009a00c42808d0a81733fd406193f4809b1274007804d0f320c6c0a08667017200b40ba88cf11a21dac2f78b63096210b205cc04d001e02e4a2281eb0c96194a05cc0c70f3204cc0188d03011e341c5d58bad093a0c6c33f853b241e050400780731a023e3439982e50312483416e878b1fe9013624e800f011e00c40268bad175602e48fb85370a722a5c07180f70bb6150436596bd1f1a198c6818cdb0207118488c40f7811e127424740e3893a47dc175943700b611648c1801d231a15040858153262502e60188cf9011e341c00780731a1a19a424880ad104a208440f88bd1192225c05c9445286e11640f585ef008a509c2a0860f253e1a1c27181410d5e1ab43b595a1087e0b7c3cd85b11a1e460c3f4810b1bed02e643480311a1a023c6838d010172050439e8d028173023c0188d070a821194681932d1a1102b60188d0d19f202e40478d07018e1274039938100161504b5f84651a06340468485dd171e08b416f94832699013603f848702d2141440387ff117a439c05680f70206048402680e28243003c6aa8d85267e04c46a44103801e01cc29685331aaa076c8d3800b0ed6176c2ba40f7890e003c0478db7267e17bc547842d1aea11943018db281c7563433380b921ce121c03f849d001e01cc96b80e3037a4d3c00585db23aa41da026c0b90a0a1ffc43290e7100e22f4243807f093a003c0478073006214b429b853925ae06f4071934f0016176c2a096bf0496167404f844f08ca00f44ea80470bba013498c82dd179a2a5a071c00f011e36dc6c2933f0262364a056c169093a47dc29680ad24ae239496b40adaaa6268c24e808f00e6353c0ed800b0bb6150436686cb05de3d2cb5e8d4b1aae11843d88413034e16e44c5400f801e050c21b80f701c6023c03984db09b2134ca7580ad08da11c4239848719622f8c5f28db51b82368c69e849d036e13a42328dbb265a1854433886d241a207c464958d06361ab42b285691aa605a44db858725ad02b600784d9028610dc0718073015a199c0818cb117c62f94ac681b724f2119421384fb2679040e056866708ee023c0a18437001e53ac26d80f70a92038c26582bf0cd219b43358caf1b6e2fac5f38da51a7e1274ac684e9005a060418d85650ad2159c3ff8803100a05a46aa89b7137a439c40a80b9295e495c2dc84250ef502b600784db028603dc07184cb00e60484227846502ba122c0c68dc1195e369469f8dbd057e13a40c088070ffe22f484386891aaa040c3cc80ac831b050c090846502ba122c00784d309b2108c07b807f00e606346588be317ca368c6dd849d265a219c906818f10e50636090846502ba003c26984d909b6050c21180f7057e06345da87a1106e2a1c50d86d7171e096c62382df181614ec0acd20d02b1063607b82bf0242057400784d309b2136c0a18423093a06345e78bd11a6a1b5c11e8d4a831b127407b82bf08ca057400784d309b2136c0a1807f031a06045db8bb91a764cb4433920d0a9a063e2968480831b11940ae800f09a613640a180f700fe1ffc4328d85265a14b45f08bdf241a56320c0c0f7001e01cc4e495d10f32002a0aec00f09a6136426d814301ee01fc071808f00e62b4c6da8bdb17ba36dc69c849d057e483418d8481139214b4b574121801e03dc047812103562b4a090c08f028610dc00794eb09b6038c0db818d024232bc6d2854109d20504099815d12c104860db818d01ee0afc0478143086e003ca7584db084601cc090800b0bb6150441b8a8709d21b5c5a88c470b72063c41e89ab0c86060460541b7801e03dc03981ab1961063600780f701c6063465781ab8a820be20c6c0f7057e003c26d8143084601cc090800b0bb6150441b8a8708a200b436b8a1b188e14ec0c782fb112e072436981bd2c2220f20c4c4e9022a25220a1c0f705f2023c0c48d93185a003c3cc8d490a6615040398d9701c6366433480f7057e121c26584db08ca34cc2ee802d02d227240a18d7f119e200c1d18aec831301cc090800b08b251940074121816603de01880f71a0504361d595de81ef00c40398015001e03dc0058541021a1164680410d811e00c46838015001e1e642a080e31a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x13a46068b51170a15ac23080a4804f005c000883d0d96286c832808f15a6003cb5b8c2d0e6e20dcb599618802f000441e90650a5a00c400a807319620afc0078017181a1dc43278a87008611e200bc0010d96023c2b585db014900460398001196220f40088669195e005c3658a1a802f18b4000883d002201cc65887730062005415f800f002e2a1c4138807117a1a1c2f78a8f0ca1005e0008073196219a465790650c5a20f40478ad3001e5adc0218c2d106e5acc39b842f09d216e460d401180e600046588773080e00c400a82bf090e023c569868b117622540088a1b106e16e4b1840118002023c5698031002a01cc65884870ee60afc34588bb111e2bdc60686a12d6a2a1a005c001006200540398cb1011e2b4c15f80908007072c82f4001801e00c4000800b19ee000c2328043085d002e008815f006201340008d05014e01cc0bc816d001605fc67c400380620004039804d1a0a023c683800f1a0616cc00b8003052a336c68682eb0f1e419422c87371a0213a42588a56802f00440af8031009a00046828bab175a029c007808f2a6a08cc50982ab008a2a5c4fe8cf709f205b43998cf8802300c403980011a1601346828483011e341c05380271a1a340c00894571a1202fc4fe8cf722fa3402008c03100e6342c241808f1a0e003c67e82b900061194216842f0bde010c4a68cf7273222ea001c03100e6342c67e82b9011e341c248852f1a12336c2fa8017129a5b3445c801100064a6a013c087000200c4681814105d60134682808f1a0e029c24e800f2a3a009c0518d0126c633dc405813309d213444b5408785d600c402680011a0a023c683852f093a547497d80a31a02008468181bd03964c4c2d9846f19f20de4aad8896804f0bac97d848f0146008402b93f72a350006043848700fe029c026800f011e00c405e831701860afc07180011b6e2fac5f3802701ae36646d2838d2116414c69f8d7b017f02fc0cf82aa804f023c6db82bf001e119421780431a7e422c6d24001857e121c007800108ca10b421785ef004e4d944a640018cd20afc16f848700fe003c04780d701ce040c54785ef129a22d445f8809295200040b080f68207023c6b78d7503c2108c24586150f8d039e334848700fe023c82986030ffe3654a7c8db281c7013418b80a7072a01cc0be80e3143d035e07394448187003c06184652d5a10ba061c00f01865ab421a40c3809a02f418b8087090e1274007808f0bde030cac6920f0cce19fc32990df0146167400f8019008e016402b842f26c6132406b8103007a12c415f8689116a042c6db80f781ee367a085c48700fe1274a7c8bcd02d6442c17c410380e61b5206bc7290e1e1d2c199920c81870134053808f00e611fc8ab8383229e151c1c39250817b1274007808f05d6547497d86cb05da006401086cd086a45ac8b3408780e6368c039808f1b6a02f46e08177009a36b48458d3d014e54d46bc802f05d619ec2428be517c6003c83292a72d6e010c6cb842f07c611943ff8383229e021c2a38cd902be0e1c0ec40bd80e6023c6da80a7001e02f495396b7008617bc6cb8da3085e11946dd8b7904f241f49c340bd80e634f4353804d024636b4242808f1b6a003c05e82b71af2515c0228dbb286e365c8be8da2817b01cc69e804d1b5a023c6da908b1b45029e026808f00e6030c05480a7017a040c6da85d10216035c69e410b811e01cc6da86a7001e4a9cb5b80430bde365c6d1842f09d216cc23282251b764cb430a8b7910ce4e1c445823315ee13e40598dc31706177c0054103817a01fc054800f011e040cad98cad0922042c95396b70bde35fc21196cc8217023c65680bd00e6035c6984103817a02a408181210215035e84580d682431ddc334848528321a2c0b088b48217023cb6b8d38820702f40548485001e023c03992a72d6e010c2f780d7085e1f4423288b5283200040b080f79b66212c6c940a78152023c03980311a162eb46838cff0cd2261cb3586611176002c44780d7014e16cc67b8af5153633e2071c123030a002a061c0730062038c68580c31b81038e026800f011e00c4b5e83171b6e362c686852f01c610bc0138ed90775038e0188d0d030e0af40478db70a5e2f9c5f5844f08b236646d283e50b6600047ea40c385f20bac881849d2a3a0bb405181cb21ba0e4c36588d2817b01cc89340b9a4860f0498940ad8bb2506a026c49d001e023c0398031009a02b405c8d0b17c62f946da8d531a7a5adc02196b51b2e368c6dd84e9018617ec0d68295017a4e1c494814102c62632061c08f00e636d46d1800f2d6e365c27491a5089e2f945f180311a16127489385d102de0a2c00585db034230bc7c682dd133102e605c82f9001e038c95385ef2d6e030c05680b9057e121c03f849d00e6176c0d091432b325af401e857b0a5a1dac940871521e61a1c3f1812d024a22d4115839301ee2fb46c28bcc81ef14dca07925b2471038e06180b9090e01fc056804d011e01cc69c8d2b0a6602cc00585412d7e5af42328d351a6634fc7c18d3a818702e406182f9011e013469c849d001e01cc2ed854127c2069cac796bf1f1a11942ee8d351a821f7c69d95350dfe16e439a8c71052a44aa061c00f011e01cc95396b5035a0aac06185db2b1e02f437393608187003c04791a5096206b4b5a849d1e9a) (ReplayFast.packedGroup 6 0x2e8a048c02d091a40e42f7870109b2134c016801701d202cc3a985f115b20cc44ef9289193e515c29c8669090e23b4b4082b70da62c04468868917d205a445a879f10f24a0c16f8158805b005c074800f16362d643c385f31656155c380903908ce316426584d309b253ac2f78b19091613a408a85bb0b1e31249c6801502ea00b4038845118be28c454594570bee4a24243899320a608044018c57102a066c9a48c8a80e32d442b789aa802f005c038800f18263162038c54903e20264004801701225afc450929100e218b42a481f1013230646188c2b013a25bc02285db01d21c0481c84672caa0a1c26994eb0e26093412a868d0a1a03f436a85dd0f0210448a58b08813b01142ed80090e02119cb2a91ff00f601dc26994a50d1a04a402992850daa1e0420887a881235afc038862d002e03a461982810a9207c404c8c2b0bb60024380903908ce1884a7585ef013a5284048409d8da240cc65180e71611024656e86d5153a1a7c12280be80e315240f88099002e176c074807104760024b5f87012072119c11b8c1918622a9461594eb0cae328c369850d23160242038c01700e22284a2b8aa480e3176c0f880e9042e0004085812128ae1b4c0388bff17f6027408388c4824327f40f0410b88b210bc9ed890e820f045c2dc879f0f4a45544c0407188b2125c223844500320e8200bc107002e01c430a862d086e07c407485490132042c63f8b5509d202c42288b9f0001042e2a481f10132185431684370bb602c40008701207253aca31810b08a241ac5ad85090a0e2594a528b688217176c2f390390bde15240f8809902161b44b2a869d05fe1a7ca5087d519be2b1c55e87c51591042e2a481f1013221d42ee86692d022c52083c01703e2152423380d980120262038c0170a9201c4232846700120362038c01703e2152404c810714da0024a2b875509da2d542a481f1013240e401c862103fa4cbc36988750cb60cd4038807b22c215541118b14820f152400b81f1013210dc2ed80e9020e310c3b48c7f15aa515c0048701207200e4310827d03fa1b4ca7586570cb62aac19a80710a1a45842aa82231959041e2a4801703e2026400484e90a92005c0f88099086e176c0748701207253ac2f3810702161b3c36896550d3e0bfc5038cdf1525042e2ed85e70c4240e427480850216214c8938120820f176c2f390390bde005c31084e9010a1a0433482bf0216041c090d03928ae1b4c32d82dd152601c2085c5db034e177481983c70cb6577c0384017886e176c0f880e9001e2d643c385f31656005c380903908ce005458c84cb29d617bc085845118be28c454594570cae121c4c9850d04021c641118c568217003c2338b1909d207c400b80150916188401c90390f6616e459086d120662a2c8938c571546209c16e82550ffe01dc4329628820f2dccb408b048207114c22a8a6c81ef278401b887481d303dc0598499002a03a421080a681d300544f080f701d2004207bc99f00c217c424c85cd0a6a46ec2b980a681d303a43fe81af0b9a14d424c8b0681cf052c41340e38bb6018402983430692068409591d3044e099c45881ee81af0adc45040c38d9a2dfa060c64b207102fe2dc879f2bba2d842858b9c817b02a458b40b793c20eba053c029001e0004053847d0c5a278401b806d195502b63678b88814f0184014800f014e5b8406c40a78002003c36781d500c2009a052c06117d21b4c4ef409d8fde01844764091961230cc2aa8a9c811f02bc5ec40878e2e0002039c0af13bd00a6014804d80120052018c767247100a689e89e1001e004c014818b226e018400091e1121209fc4f0854904d602da014c00f00262784013c011193d003e0008009002a27845458027162e120c58c800f0052134408b8031009a315c0d1819716360c44624404d82be278454584830eee041c624818b02e500c6004913d0029003e00480150002003c5ac4027801200540088017a27e2c6a008c0b50001003e89b8172801744bc00a4009816200060008031002a002454382f90022002c2ec8001001e4f1412f8031000200540398cb1090e0afc4e48807117a1ffc0478ad3188e14cc03f800f267e36142f7944518590026008800b0bb20004018801500e632c415f807f090e023c569800f015a06546059215002e0684acc876b0d9a32bc3348491119e00249e54017800200c417c801480170004606803100020054005808f15a614bc008807319620afc03f800f2d6e4a9c61685ef0846122cb66825e801700040058a868023000441e8031002a005c6578011004e30342ed82f8804f023c0008ad3092201cc65886690062005415f807f090e003c29787710d324f2454384232d6e30b2008c08f00022b4c00b8caf09220ba441e8031002a01cc65882bf00fe121c0138011181a14bc3b880c127910046013808f00022b4c00b8caf092201cc658866905d200446058031002a0afc03f8487001e0e6c48593cb0336069c04e4027811e000456980271079005e000883d011e2b4c00b80278b7220da00bc001107a1b2c50d906500e632c40188015057e023c569800f002e009c543883721161cd46068537009a116435b8b5d16f6145c28c90d312f901360008c2d004e2a1c00b883d0d96286c8328011181600c400a807319620afc0478ad3106e1cdc845873508a2)) (q (ReplayFast.packedGroup 6 0x134465184830596228413f82b90d962a9400385f5161203446758aa0817f024400440738122000423e80910002012401f82cb00e61fbc56e827f15761fd44098cd315c22f1c61e4091802e1c0481c871b09e101e624d8563142101b600b80290aae00e403680c120b501b60368b2b005231fc057855715ba012403c8aab0cd21b7c00a8c7f207217bc15f88d080f3119c380932f04fa185422886d1037e2a9a036c0290aae012438094eb0072119c00b806d012201e46198c8f09d24cbc82d906b16e501e6048806d009200a4380801720721c6c27084c1097e155cb5d8039017e005413889e1194613a44f080290aae328c024870129d6119c835885328ae242400b90390e3604ec0e3963906260cac3cb8b130eea1b4c03c40bf805202bc81c85570e0253ac265803908ce01fc242908b07c202fc65180f901ad02fe964888910ee12442d9852f09d205942c686670d522a7c5c1409180da0124014846716b22a2c4f080f9002a43a44c9406d80521c0400b80490aae53ac09d806d16b2316427480bf0122005205fcb590d0200a438087fd2c72478408f832b18ae264c3bb8f46815f057c0c1809d8ffa0052036c483009216cc29780290e02005c81c871b09c2130425f85570026005403f806d02be060c0b88c3318da15340ab8897037a11ba036c013002a120c0148701009240e42f784cb2592224445e806c81230afc845408f817a00dc23e4087a3c2264a038c0b3193d01260248ae480db0afc4a64049802e2e84024806d0052155c615406d80da005c507807080e7005c4f080ec80e30124615406d809230ac024806d00e201cc00b80b107f60052039c001042e30aa038c029182630aa036c01717410126036849b0092005c09d8071000202d45ec80b1002a00fc8f8927b23ed01c600b806d0936012481c871b04061382036c0490996108c00b8ba116322d54014852f08ce01b443a89e1002a12140c180710ab616d43d6407193c2005424290390c122ffc449880920a501b629784830026005403f81832ada22242ad85b1070a12ca01bc9e1162e00dc655404d815e2baa024c0170e0201240148ba08093005c016801513c250b4892913d0d9a17bc159815f0faa2e8456f8874805b1c04a554017802e1b2c0168017093601cc0389039000201342ed8049183230c40668aa0809301342ed807300e240e4000806d002e040c0248087011e02fa024d0390002012c2ec85db0b62005c24d80e9009202443a985f11fda0272048d039000217642d8849b0122310c3b480cd903202bc05fd42d0029024681c8001022e012c24d848b09d202bc2c78831002a1cd4689803d285a1d0421e40498002012c63f8c67192a122c024813e809b01cc0389039005a02440264099815e1d4a048d039000202640748017093600fca16833f29d6024405f913d2716057c4308c290eaa1d4ca9e8768817f132c24d8c1915ba2a8421e881d18890246074813318fe30cc5aa8c6709d216ec024897080e700b400b849b01d22dcc04880730c42000404cc0b1227e0052039ca6d154a2b54274848b187618ac24d89df0b76163c61f843d27861c0400a807300010246074801714da00b45528ad509d2122c61d862b16e6126c2d885db1032277c380858f000230fc057936b002901c6036802d00e2176c2ec80910e02000404c802d007e011400a808f019a012c057809d98ce23b45f4833d193d0266016807108f2024600b80e90122176c24d84d309b253ac2138565010e120433c867719aa114401e88190ed230943a984e9022a2582048c5db093604cc38095cd10320d041998134810f126c2768755103101c600b849b0966119c215800100e204cc8df847c80e3005c24d84b3084e119c07486cd2cae00b4038896d0e6e47da038c0010162005489f80b517b101b6364801680bb119c043402d802e1b24016845924e217f40229437002e126c396803d159900b622c80e9002e126c02e940b00590176036801900ba10c497892c10c3e1112036c72d088e1124ac1861f159900b600a8017051e002200bc01708b2125c016854900e200544f0806d006e502c23a8c4d0bd901c607480170aae002200bc02d002e01c42a480d880e3004400bc02d002e40e42f78091154230cc0388237154a328ca2b80130cd2228460b801480e302446198017154230ac08a80e915ba16ec38094eb09b2119c81c802d0c5a01b4a31801502ea01c404c856f013a52948a2896312f618e449e409d802e02445508467005a1c0407484d918562b742dd8c33022a18b4036801502ea53ac81c946300e202642b7856909ca13ac6188c190cbe134c28695e91e3602742858b5b13c6185c3088637038a291439090f50e9e1a3204ecf1b18562a8456e85bb16ba2e5c4f386390382162c5338c45173a0dc41fc9529026902663168c2b013226b448e850b2236270204cc62d15ba17643a28a9d0e6a1e7c46689cc80e318b46158071013217642b7874506f62a7204cc62d12e22e0c88d863517090246074870129d6119c81c802d002e0244316946301322b6483a8bd8813300b4048862d00da0eba048d0390bde00b400b8549013202445368bd901ee09eca2b801510ea2ffc0ba95f0813340e4016801718ce2dcc2ff8c8f00260eba048c02d091a03a42a48091002a02644f086df006e4e342dd84e90b1e) (q (ReplayFast.packedGroup 6 0x12016c005002a44dc006804915d600dc5088010801700340028ba1001600345d0800509b600b200bc0170029009e24c800501260052009c0050bb645640d0812b044e0fc48828061006a5664a6c95b9232a07bc23d8127069a02ec08484d5046a4ca2006c0130c5a01c4002804d002a00ec89b8027001a512c3fe92ef15e2119c380960f03f64e440af82b32ad64b4426b83cf00f610cc07d850d066a4764b0b849b142247dc2bf852d05b20cba006c0270906004c0388005009a005489b80c7000200a422b849b00220a140288b010eee024c8fb80db0a5a17d4015957b117222ec3fb882f1106223c7c78649001a44f4035815f0a42157a028c08b0009009e002804d002a44dc64f8011000a013400a9137193e004c31680710076512c97784670e0240e402f960f0ba255ac26b8ca3079e101403d8451086622bc5928b290a1e255a009c071000a013400a9137002631346288c9f10a60f1423286ef004e1b2ca258adb2c1e17449c8956b1946008402883cf080a2e8c33f82db00f633a455581e7043e070427489dc804f004c002804d002a44dc013401380f2013400a801300e2001489b80c700fa1b2c01485f316361e1ca258adb0ffa01cc23482b90b82315c62c8c6505b60a3459588970382553a03ec079009a00540388005226e031c4ef85c100fa30fc89e81a9016a08ec328824880fb013400a9391000901e602680150026001403c8a3103c2126c049407980261b2c0434071809a005443a801316320254026801510ea001489b8bd9002200140098b19093644dc5ec944b162a4e4465c853101262ffc2fa8fa10b861b343ea404d816600140388079193e018455580b10002119c38090390256579426b807b194653ac274804d00fa515c12a885308a22a8a03ec0790162000423380050e02135c02680b3193e04ac03d827900e2579465190390bde132c0308aab0b6631446268909052600bc4828a8b0a3617445bc8ba3177a214a026c2bb009a54fa03cc00900e202cc2a480050e0240e426584df0bde01e43b885bf00fa1d7c96988bb111e157466b8193089501f638084cb2072119c00280610256579403d82790bde0afc9698a0111722b74441865b15aa11449494079a07217bc002870109be119c03880b3090a01fc2a4807917d20afc030812b2bca07fc03d92d1153a53ac2978423091613a495c8b2109360a4c46a826304aa470455b407988ce01c405980790932174c2594079800a010c233870100f201f490f8aa080fb2b64297875f207217bc233848500fe1524211848b2572087458d4079800a018409595e50da6177c03d92d129d603d428640718166121403f800517b221d403082bf15ca14bca5595e50e0240e461584cb0bde108c2458a0125721f543668b18809b313462886410ba101260058004802f44dc0f64005802e001403c8b89009201845758c8700e2000408980a7009a00545d0813300fa030c3db85c50e6a131c611407d802e001403c8b8900e200045d0845700920184099804d002a2bac6438113014e1b345bf84c7099d01e6024807100f1013602480710002005c0308005009901c6002801700c6024405e4005811e012400280a700c21b24366807d17d201c44ef8001002e02c400a8bd9098e0fec892913d0e6a16fc4d8889904ed023e0088005807a01240308005011e1d4c33a80d4811f02dc002c0050092174c24c96b0810b5b8400a407d993e1dc45f4407382be05f404e4005807a01c4024801708ce1c0481c800500e630945b98c950ee22d5409d87450e6a0aa48bd8b6d08a230ca039c005015e01cc81c85ef0e02132c233804900c20e9c3ea8bd905c2419458c4073809201840388467000a1c043a280170dd200f409d82a9207245ec042896900fa01ca042c9df17d22a843b896a080fb09348774073822a119c02483a709321c0401c80af00e21d1401e80172d7640e409d892d0902199c38d84e1098225a437480050bde0094028805300e601f454a801480fb00f4030808511a206ec0d982b329360d3c0ef8b2680e7012403087fd002a2344159825311be082a002c70120721c6c2f784cb0072119c01e8071009212640308017191e214c64f8c511896313c43880af0b8604ec43a89690e8a138415481150e6a08ec25a8ca308a214ac1c78f811102221c3b6876f0eea2da440987eb0c2600141aa864880e30124030808f002a01cc367807080e701cc04783ae80e701f40248073011e0054242862d0e0202942658190811f012403089e10d96023c58d8013193d023e03e92ef056611ac0248499007a1bac2e985b100661b2c4f08073015e018400b83a7281644a422d848109961ba42f783bd00f60a9436d8111114e2dbc0de820f1052222ca7d855d10e21dd40e3407d80f20122039c073002a01240308cb680e7278403940798d96029a039cc8f00261b2c5ac406d8d962e22024c01700da023c00b806d190e01243648073002a01e41fd8c2080f32b043658b8900f20004659886f00fa0a1455d4073802e01b43ce86fb01620004380903902765aec38d84630df101b603686c9012200040398c8f018202fc00a803f059602d463386cb227a58e48f88b7302be04f463640c180e60244000885f002e0fea039c01720ca02fc00a803f00e644e4a1b871b134101ce05f801500920244000807307de) (ReplayFast.packedGroup 6 0x39342e1840b011d018e81c80010b8a0464031916d1cb6102c66180e51349018e3a290390e6a299c5c9897d19b618cc09c80970bd6018a048c9b31cde386c7308e0702320a140b385c1131e039449e408f850a28da045c00520721b2c03e8459085200dc26f84d70e8a0f740308001093a0a54544808b01ba1b24b2188d505320ccc1b584430df2557414d808504861062045c00500c240e4365885b0b5a2a24574829500fa11641ee830908861be4aae826d160610e4002916521bd01f636592c700c240e48949271086210b4366829500861d1401e8c7b004e01f43ae882a810b1ef404287c50f7e1f2c5a64085810a1f0c3e48ba8810b2d243dd8b4a80eb00144d38039009e04bc81c870106760d2c03a90f7049a2a6446f4081958a3832019c00500fa02147288081034a066424e808b22f247a497780050066013c571829c811701f40428e510102069400890068103021489e8e5080fb00140409007199a01f2040c00500c242bc0428e510fe23ed404080aa810b0014666808a8103001485385310906020c675906d057a1ddc32990910846122c57e93c9217101f67f88010802f005c000808123f201f40588e5080fb02c403e4017800a12747c6801680fb001404091f91c7e37ec6048e4f180e0a140208455010614cc72980851caa538c30a807d05122ddc334806d10da1e6c72b82df0fd6176432286470bde1cc4547807f2b1a46d48ab85390ace4f9a042c0f10009005e002849d009e005c23394e70109020689e8081010d022e7f88008810f001424e8e3f1ca230247278e211fe20a040008295010e3954a3686151ca61b4472b87610f3e13ec53c4087800a38fc7288c091fe2000404384550502301c24e906505de1b347a592fb05da5af417586c90cf649a472b84130042394c36380b90bea45ac08e8a47096238ca043c00518123fc40264081800a44f424e8f8d01020134027801708ce02160a7885681030014a73800880ff1364585407d80963934728848329ed01ee951958c80f30ce49a84073890615748d5868480e3399c60f8e6280df000408c811724322bfc7978f29171e3cc2036c4552995018eb06897a80bf1e7c22984e90219017608c8b7c80ab18547fc40538c1217fc14a40519e463c5478f8f2128da3c6200ac00500c200540ee9489036900560308015036501360008049816a02c47074037800a00ec03080170002012405880371c1d012600b8010806f077401b913c8077009c89e8061004e00b401bd639036900a627e893a804f001401684a700c21e9c0d98037004e00a42658701026600ec2cd891b09fe012201dc0050996027c00c84788053001401380370ba62fe4030802d03661e9c01484a7002e03fc09989192d7645fc01d85cb013e028c00c80811412165c2709433124e1c6c3888925123e1e4449187b90c4e39bc3178920807701840168017005206f401d40498962245a01dc0012d2202d42c48f891bc5009e0308029004d00de0308029007600dc013c02f004d00ee00b8132806f00145fc8061005a06cc3d38029094e247400b80ff1d8600042328037123245fc48d850712461c443a284e10fae525201bc4fd0a26246c49184f723221b8448a8665041a244401ac2851c2900be08c81171bc500b60ee8004805302c4013c001002f001423380390fd9005600280612452338c42c40138162386a007cbf909ed003670784531c19002e7258e6f1c5a420c73a400580161b3c0058005001a00f430291e3237a469426d933b000217e49b084b122c615d493c800b13c2026400a400d801e002c02e800500161b44b59860500861b2401e800d086e278400a80f9086259c4a3185f926c21a7c009801716321f545ff8615056e2b1c5648ba1005203543dc82451595005e00586d10d9200344f0801508a2005c59089930e6a0adc5544017801a114400586d113c2005430a837f16d21cd415b88c48027002c364800d13c200543aa878717ea0adc1bf400f8016278400a800514da30ec3158b890d921b440148a072072119c38096550b7e1a443d184cb03c200bc15b851b187e275c9918ad5120a2c12006c00b0d920034009800b001e308411b80288027003c006800b000a004caf280290159004e0068012801f0034007800b13c2005400990890011004e00586cf00162784042400f801600343678aa4801b002c364800d0016003c62c81cf0aad0036316800b0d4e003400980170052018c0a240178d4e002c002879d0df6308405488e7092e23a422c80630dde1bb405389da8027002c4f080150026085c004401380c20034353862d0016278400a8005184230ac01486d108ce1c0481c812b2caa5acc54e8d8d00f653ac450850d00a64ca415b84af10ba1a7c3b0860c801b001400681a10bb60184316800b13c2005400486d11932038c8ac8a9d01e630ac56e801307e61bd2006c6a70c5a002c4f08015000a002403780b31541002e00b80050016478c004400b801a00b405e806d001600340138ac1006a3084274802d00021c04a7580bd2072119c22886cd2cae435c5bf4035801a00b400080bd00aa0012016c0b1002d009e00680610e72005e0028043001a005489b80490f3a1bec655803715d600b401383d1078a005c00084670e0240e40fd944b0d9a1e4c96385e916e255ac68881e503f1005e0068049002e)))) (q (q (ReplayFast.packedGroup 6 0xec2668a8280a3001400e849d285a3b0c2328459207200547c6808b052a2b3c000401d800a10d400c90df05c6127404f81bd2a160074953942d1d861194004845909f64cf481c8015052a1b543db803d089e00041b491910fae1f6c03c806715060e54ab983d502be0de4153807b028e1d9cac683510e861be42d192790a7a06cc0f8807d1c46022c08b8051255620844348093012a01941414095942e29ac5298a370e162762049c29500c60212045c45908ca40e400080878162021a042c5150a12294203ec29500fa018c49c8931127e250c120854f0d0604da03ec95512f224f44ad897f130208fc341875106a501ee002829500024bcca2a802f009a01ec031893c80f74b94014c029127101e61ba841a80cf001436a87db1d86464414a800100ce01e401792e5125d01e600281cb045e2bcc2774067800a1b543ed83690e0a1f5c7619191052a1edc000839507aa0a9cac685a300f207c41ac807b010a01f403389f0810b019c4f6407d8a2a00cc14289e913d6032c4fd407b852a24bc4a5894f128e153c9394079800200bc4a4894b128e13f4026403184ba00cc1428ac313ee18bc4fa401f800a08140184015808a00548d7801e806354cc3f483ff0145007e0028015151e01140048ec308ca127436a845909f600f481c800123c24844119933d06d21c7c00f831d06c60094240867f00fe1e5c3f4859d00c200ec0244025897e49e4270401f800a1c7c19380df0062009402b925a802b001424e801f014601ec010903900123b0c2328459008a2a3c011829906320dac89d885b22fe451457486d509f600f400091e1267a00c400a822f0092009c03c86e505ca1ed48a687e8802b001424e803d151e01ec010801f1d861194004845909f64cf401880a320720114011829906320dac8a28ae90daa01f48da867f00fe047c00a8bca80fb1d9c5b2403189ae137c01888f0803f001481c8ec308ca216c5748023160601ec47c801f001211640228a8f05320c6427d803d01360a7c15091e1267a4484ac6807d036215a426f840080fb001425f90391d86119401182992242002424e845909f64cf4574885b007a000404581550092009c06784d9161d009e46e802680f7001481c8ec308ca008c14c836b10b62ba45818a8f008a002424e845909f600f404f90df04664cf4132802505421304082958d060a054442b80c5011a23c2011c00500b209a486f401382762f2a004c0052072002403e86cb00260bb4329803d00f60a54544913b05322a3c890836b039608bc48380230d7a1a3a03dc0052d7a01ec02291ae80f7001403d95a3010901ee00286cb0d9a01ec002849d2072002403e86cb0126004c36686531f1a00f417787b10d92000404a809d014e02949728a66814f07fc05380b11081029600282ef0f621b2497280a481530db459840a5a232272c53589f115f21f04052409d8002027428380a70f7e4b9453040a7a5ca02c40538a58813b000404e92e5016229bc053c7831ce5027600282ed000216e47ce92e51e9627dc53e833905ba1f0c81f8a3c812b001424e9039001201f4365809300261b343298f8d0d9200040198285011e26cc04e8a5d012a299a04ec005093a1b3417787b10d921b2c04e89cb14d627c43e082dd014b0f2451b409d800a12743298f8d0d9a0bbc3d880950f7e298204ac005093a1b3417787b10ca616142c189fb13a20b740e592fb002e00841c4408f8162393a042c0050566490a040c2851c89018e972800080270014049807d0d96002481c8001093a3b0c36686c90ca6113c040808f254e137cb5988d50132004c080962b010a018a009c00501321b2495384df11aa132cb5982ed0002025403380051f1a012400281190026021404b8205083e0dac290850914b9026600289c30c9a028a04bc005010a0d741029486812b025c0268099127a2ba414c836b0f62021404a81fe812f00040248001013225f44bc897f0c7a02d4812408f800a1b2c366808f00f71d1403d408f800a40e4000807d0d96024c329802f02660204004849d1f1a1b3417680972d76189c0248099011e027204cc0992d21027648e897b12fa25e43178756813316cc2df81fe812f02640004081800a002424e807d012e020424785768103001481c800100fa1b2c0498653237a00bc0998009093a3e3476186cd097602c405a8e0f1c2a020470d873512e9025e2b58005207246f40998009093a01f436586531f1a1b340498001012e10d400c809f00f21d3404cc96d0091025e002803d0ad2241c431834d068e07a204ac001012a16cc1d680b52001025605a901681272bf40024091a44e3fda047c1bb036600141c38f490292238203ec67b00f900be02480b1005d01f6002958d00fa12742ef8009091d022e14a913b16064e1203ec005001212c4218842d0032010c86f86bb2b1a159409d85e121f249ea03dd5810869008e002867700f500260048023008609ca031c0b10831008e2e6803680130024953899f006d00263668009007a31ea004c00515fa001481c806100120ee4b15841d00fa10a401b8063293a0ed41e180ef00464c4a031c005006e137c00484d707ba0184002849d007a081420f833b05d623ba004c08b20724b1c365807d08b210a401b874500c20004004809100c638547078e110e6a16fc1428a6680c740e400080630066) (ReplayFast.packedGroup 6 0x127481c8001052a4b9401984530962001489484310032010c05a80b1013e37c470a8219126d000e002800920720004761844f08ca116427d80030e5e1ca4544801d002a4b940098033223202c405a8c15003e3222009c72b0e5e02d40588025002632846488cef0bea018400b8ce0804b1ca43978cbd004a446200ac005003a3b0c232903900061cac0048459089e278400a401d800a2a3c76184652072000c544800908b213ec2278001003a0a1405a80b1004a004c60e801f192100960028c7d2496007e89f91370dd1004e395872f002618545328a5b14f2141c2c18c8100c2332200ec0051d86119481c8003000202c48f08c148007001424e8009007a000c81c8ec3089e119422c89e10da2007c0208015800a1b4427d8001052a4b9400a801d136602c473a8e4b0016004c30a852114c900760588e6e802b0004972801500c200740588250803b02d405880491c32383439a8012802b001400092e5052a1b4427d849d1f1a009400a80b1011e395400e8e3e802b000497280b1052a000400a8e431c9216e43cf8746802b1cd400980151ccd0096002849d1f1a00cc0588e6d1c8a017c731401f800a1d8404681e2803b18543cf8a78802b16e46624013839a538a001c0051d861194004845909f640e400a801d0026000c8928063003e009400083a5052a000401380b100e2394c7238e7109d2185452d4027816238a2012c005003e40e40048ec308ca116427d8015003a004c001912500c60a540008025004e00bc15f8e2b1c3e19a417a806c805f27d405895fd1c55009e2fa82b913e5009601981e1057227bc0589258802f2964539858314c5000e0028ec308ca005481c800125ca00147618459093a00f4232800909f64cf400e8003002a0b7489e802f02be004c2659039052a1b543db8001004a07c40c5913f226e033c8db813b02f612042ce82a505420284051805903a6084410992f3004e0d441ce8051006200ec00b8509061628541d48a34807700cc2fa9041205e4124546904280631b549f1803b0062424a01dc1171ece16cc7b7403180663d7c85d90470c2a0c4c3114025800a3b0c22c849d007a119400484fb267a0074001801505ba44f4017815f0026132c81c82950daa1edc00080310dba1d9c9f6867f2b1a14b401285390ec61514063913501d6009c01d8047009a02d4804404d8232406c6639012808f3ff408c9092807700ec023811920c2423c1039094808f3f9c7fc82071ffd00ee211804702321624041804d091a00ec8088aaf1fdd013680e88cb2029011e019803b016a402a01dc66900da185414483e9145228641ab8a76806300147618459093a00f4232800909f64cf400e8003002a0b7489e802f02be004c2659039052a1b543db844f000223c42ce811f026605ec9d881b5006256340a4814d0146009c16f8779243201bc334803300da0242018c00502660a5400082a50542437c02380270ef2486401d8031195a0d6c026811915ad01367938fe907de3faa018c00124320a543bb80310592017402a8a28807729fc53b86ab141900c60009219052a1ddc1d182c900ba015450c4027804e250c49983a3126100be002849d00c202344f2802d11e206d2001c0051d86116400e8013002a119481c800125ca000a009c00522fe2fe4a754003800a0b3c1ca801d1d861194004849d08b213ec99e9039002a0a5436a87b7007a000c009801f005e1d3c9f6867f2b1a1d8c0188027294a0404b1587e8806300141ca8ec308ca40e414a80090daa1edc22c84fb000200c45128a6914ca29ac52b8a63060e0f9c38187250bc6012442681190db2075a018c0051d8640e400080310232046c284852114be288c52e837d232228d2018d039009900be002800111e216740178133004f251449e893b1266160c42783e6803f001400e8ec308ca002424e845909f64cf401e808d13ca23c401b4013800a0b3c761801d08521194004849d08b213ec99e803d20720e1c3b38381053e0efc15188f101464b640f480270099000e002801d00123b0c232849d0daa01841ac84150006004c152876724f65632009c00500123b0c232849d0daa10541ac806103e20b3c1ca801d2072005414a87b708b20004009822f079a0f4c0cf813b0b3a1fa4b348351073a014400f8087002f005c08b8509142a28d438489d8803f24cc49a837d1285005e53085091289004e00280091d86119424e86d5082a000c1ac8061003a40e400a829508b213eca528719002e0f4c0cf801f0025005e00282cf072a4cf43db803d0012127400b83d727da1f4c478927b09020a840328031131e2814532803b14d500c6018850714c2296c2208a0280cb265453a8a7d141600ee3558b388063288c2838a2a803b001476184652072005414a8009093a1b5401e8459000250b495384350032542c04f90df05c6007416e829f054256342d192e50062018497981cb00760dd41089119002d00ee1a8841700c207c41ca82950f6e000411783cd07a60ddc3eb803b00a20194033837d144628840708a2e80cf28d451980e11481019653f8a5f0b06023a028ca2514d20df451b403b852a0004014811701260252018c295000200bc099804d005300a449e401d800a127421a8019013e542c953942d1d86119481c8015052a002436a845909f6000400e805100c22fe409980490062)) (q (ReplayFast.packedGroup 6 0xf7c18a4013800a00240058ceb13c25af436a400f800a0024005913f0fe244dc89e89e100c23b0ca0585df042a033c43186d4801700140048061000612740078ec30bbe026400586cb05da507c009400b800a002c24e800900c2003c76185df0132000cb2b8541003a000405886d528ae180432d864b11aa59347c68017003e006400d8e46803f479413f8e2b1c4a017c716401b803239247218e411c96120c3b880c911fe006a00cc4531496293c5268a430f7213a406940179c7e393c7298e211cae3954726827f0f3e240432e400b800a12740048061001e3b0c2ef80990006595c00e8001016217bc340860900a617fc16086c90d3a005c7c6800b006638fc0448e54801700041c58a4b149e293452187b90a1e002a007c0050006007400080b108ca003c00b800900c2127422c8f8d084e0064735803300a6009200cc0050006007400080b108ca003c00b800900c2127422c8f8d084e113c2f7801900a61b240128e3f001a395200cc003003a00040588465001e005c22c844f001201842f78e531c8e3994659886d0fd6070c73986cd16f239c200bc00119b61824aaa400f88ca0074000800f002e0a1401940178962001400e8001016211940078019002e0024001911308b202043408061093a3e34213896d007a1b541428301182a398c7a584e90b7202a200cc0090bbe00f43668003003a119400080b1001e336c2fe860b08b2020403084270bde0a147368c151cc632cc433918f05fa1a1c4a6876b2882396a00bc2851cdd003e002800900c2127422c8f8d0006109c232801d001e005c0119199227657aa00bc005001e0024030849d08b23e34001842708ca0092007c00500061164232844f0012018400e8001016217bc24e80331c7e003400b8e54801b4f5ca714009803a0004058800d1c1e0014006800908ca3b0c2d886d300061b2c2ff85ef28160e4489e84cb02be4024805900d200619a43b88072801b001400484651d8616c424e86d3000617fca2b85ef001a4494a0583910bc200b41678589077a323463a8c85049231e2006c00500121194001864b2c9a195ca2b801d2dce1b2c00080b11c12383470c800d005609fc0258a4b001e22d445c88650fee4fe4287806a801f001400e800101620024a2b8e09000617fc70b82b908ca1b4c70d86cb1c32192cb268e0d0bde4cfc4a684711c220674a1f8e128013007400080b1000617bc00c844f08b2007c70a80351c1a002470c93d7132100260028009001e000c24e8027004200f400e80010162007c5fe801908b20234950853d0c1200d430586cd133e1ae441f8e1b11aa38442df80968013001400c8459003a0004058801f1c1a00d470a849d004e0084001800f084e17bc7c68e1300122de412a824d24863862013c00f003a000405891e11c1d00862588018803f4784007c0050032000c213801d00024b9414a849d08b2007c4f08383001e0084012c4b100110086002801f13c2006422c801d000200cc7fb90091fb251b457e900a80134464387911b005202140048a52801f00140078f8c803f007414a800125ca000c00c842708b202c47048e151c1e383400f84b10da21b2470d96571c321cd452a84032105007e00c801d000202c470a8e09052a4b9470b801d000202c422c8e0d28da38640258e0f0006109c25886cd1c36595c39a830d0806295200cc005003a00040588003003e006401f804521be385401a96e728725934706845514921854aa0401f800a007400080b1000610bc00f802100b6016402b916b22fe0094b738255227646648928e0d2486385470c8f131c1d0096002801f00b6000c02c916b085e1c6c761849d004e182401791e1003a00040588024804f001400f805b000601648b5842f0e363b0c24e801d000202c497296712b1a15940138e0d1c2a384422a8a490c2a386436486cd005e385c70d87711499009e0028ec300061c6c24e96712b1a159425f89e1227a4b048a78027014600c42a382eb07e900c600280030e3659c4ac684bf27221382013c5990061007e0028003085e1c6c761849d21be027ca1c81bd003e59c4ac6852d0b32159401389e1227a4b04018c1492545009e002801d0002593476185b10162383470993311c1d007e002849d085e007c00190df2872027c38d8ec3003a00040588609004e00bc012cbfd004900be3f0856d11a9009e892913d049e45c2012c00500061824b26803d003a00040588e0d1c2a00d470b8455149a292430a8e1914f61b345488e10803f001424e809f2a16000c38d803d003a00040588a8900465b9c12a825710b60a6412c85fd224a0dac26081050df205ac1ed87670732382a00ec005009e539c233803900ee0b0c03a401b8ee255b43cf890c802f1b341768099002745acaa880048013140c52b4003801211943c88043000650fc01b4003800a127400180090d9e119421686d3021e1e4400c90df007a010c00d912928ae40e400080130bc215bc2b2848100fe0a9c1a6815b10ad004e00290df093a027c2ed90f90436086410a80cf09020a9c15083d9150621144cb8069122500260018009096249c2004c00520720a540048653002e000c00984b1085a18ec3f28744802f13ec00240138026001432980032072000405884b12252391200ac005227a15bc89280610fe244dc10a80cf24ba028a009c0050006) (q (ReplayFast.packedGroup 2 0x47849724007800a003c22786530016278400e8001000617bc01980130d9a001c84990bb050a0032003c005001600240198653227e33ac89b80171ea64184847800723c240ea00bc005000617bc00e80010012194c007844f0066004c366800b227e0a14675913700c20034855907121663d84245800723c2) (ReplayFast.packedGroup 1 0x400e80108003001424e8009001600042328ec3002a502a000c0050012002c8928061003a000c24e865324ea3e340078427000e0094005801d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35800 : (runProg 6 (evenMask 217) (s35800,get4 s35800 0) p35800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u98 Z1932 98) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z7460,(R u1 Z3 1)⟩,⟨Z787,Z5329,Z787,Z787⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R u98 Z2581 98),Z6928,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3726,Z7724,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1002 24),Z5418,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z6324 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2753,(R Z7046 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z4309,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5591,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2226,Z6722,Z2226,Z2226⟩,⟨(R u57 Z2950 57),Z7164,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,Z5041,Z688,Z688⟩,⟨(R u85 Z1475 85),Z5815,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2385,(R Z6832 u108 108),Z2385,Z2385⟩,⟨Z3187,Z7296,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,Z7483,(R u65 Z26 65)⟩,⟨Z819,Z5354,Z819,Z819⟩,⟨(R Z1658 u88 88),Z6100,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2639,(R Z6952 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3757,Z7795,(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),Z5463,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1996 101),Z6396,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2794 120),Z7066,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z590,Z4916,Z590,Z590⟩,⟨Z1351,Z5671,Z1351,Z1351⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7185,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z710,Z5116,Z710,Z710⟩,⟨Z1506,Z5854,Z1506,Z1506⟩,⟨Z2420,(R Z6865 u108 108),Z2420,Z2420⟩,⟨Z3220,Z7349,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R Z7546 u108 108),(R u65 Z69 65)⟩,⟨Z901,Z5372,Z901,Z901⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨Z2667,Z7003,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z443 65),Z3818,Z7835,(R u65 Z443 65)⟩,⟨Z1112,Z5493,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z6586,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2840 120),Z7090,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z642,Z4947,Z642,Z642⟩,⟨(R u91 Z1385 91),Z5737,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z6763,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3077,Z7211,Z3077,Z3077⟩⟩,⟨⟨Z728,Z5175,Z728,Z728⟩,⟨Z1535,Z5972,Z1535,Z1535⟩,⟨Z2448,Z6881,Z2448,Z2448⟩,⟨Z3271,Z7386,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R Z7698 u108 108),Z139⟩,⟨Z932,Z5396,Z932,Z932⟩,⟨(R u104 Z1851 104),Z6230,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2691 120),Z7026,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨(R u24 Z1158 24),Z5534,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2166 u108 108),Z6684,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2933 121),Z7141,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,Z5013,Z672,Z672⟩,⟨(R u27 Z1404 27),Z5773,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2354,Z6787,Z2354,Z2354⟩,⟨(R u121 Z3142 121),(R Z7276 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z768,Z5266,Z768,Z768⟩,⟨(R u27 Z1558 27),Z6016,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2484 u108 108),Z6901,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3304 120),Z7408,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R Z7471 u108 108),(R u1 Z7 1)⟩,⟨(R u8 Z795 8),Z5335,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1622,(R Z6076 u108 108),Z1622,Z1622⟩,⟨(R u98 Z2586 98),Z6932,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z290,Z3742,Z7729,Z290⟩,⟨Z1025,Z5431,Z1025,Z1025⟩,⟨Z1958,Z6336,Z1958,Z1958⟩,⟨(R Z2776 u56 56),Z7050,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4667,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5609,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,Z6727,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z7168,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z698,Z5075,Z698,Z698⟩,⟨(R u85 Z1482 85),Z5822,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2398,Z6836,Z2398,Z2398⟩,⟨Z3201,Z7302,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,Z7487,(R u1 Z37 1)⟩,⟨Z826,Z5358,Z826,Z826⟩,⟨(R u98 Z1753 98),Z6108,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2645,Z6956,Z2645,Z2645⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3763,(R Z7820 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5470,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z6510,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2817,Z7073,Z2817,Z2817⟩⟩,⟨⟨Z596,Z4930,Z596,Z596⟩,⟨Z1357,Z5714,Z1357,Z1357⟩,⟨Z2248,Z6747,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7193,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z714,Z5147,Z714,Z714⟩,⟨Z1513,Z5872,Z1513,Z1513⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,⟨Z3241,(R Z7363 u108 108),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7550 u108 108),(R u1 Z89 1)⟩,⟨Z908,Z5377,Z908,Z908⟩,⟨(R Z1814 u97 97),Z6156,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2673 u56 56),Z7007,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z471,Z3824,Z7840,Z471⟩,⟨(R u85 Z1126 85),Z5501,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2112 u97 97),(R Z6636 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7094,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z648,Z4958,Z648,Z648⟩,⟨(R u91 Z1390 91),Z5750,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z6770,Z2329,Z2329⟩,⟨(R Z3101 u108 108),Z7242,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z751,Z5184,Z751,Z751⟩,⟨Z1541,Z5988,Z1541,Z1541⟩,⟨(R Z2459 u40 40),Z6885,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3280,Z7392,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3645,(R Z7712 u108 108),(R u8 Z159 8)⟩,⟨(R u91 Z967 91),Z5401,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1860 98),Z6260,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 Z2703 37),Z7030,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,⟨(R u85 Z1189 85),Z5541,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2175,Z6694,Z2175,Z2175⟩,⟨(R u121 Z2937 121),(R Z7152 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,Z5020,Z676,Z676⟩,⟨(R u91 Z1424 91),Z5780,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2362,Z6791,Z2362,Z2362⟩,⟨(R u121 Z3150 121),Z7281,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z773,Z5314,Z773,Z773⟩,⟨(R u27 Z1571 27),Z6022,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),Z6908,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3313,(R Z7437 u108 108),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,Z7475,(R u1 Z13 1)⟩,⟨Z804,Z5340,Z804,Z804⟩,⟨Z1642,Z6084,Z1642,Z1642⟩,⟨Z2595,Z6940,Z2595,Z2595⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3747,(R Z7778 u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1036 u88 88),Z5435,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1972 37),Z6344,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2780 120),Z7054,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z565,Z4905,Z565,Z565⟩,⟨Z1307,Z5629,Z1307,Z1307⟩,⟨Z2234,Z6731,Z2234,Z2234⟩,⟨(R u121 Z2975 121),Z7172,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z702,Z5082,Z702,Z702⟩,⟨(R u85 Z1493 85),Z5837,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,Z6850,Z2406,Z2406⟩,⟨Z3206,Z7306,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7517,(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z5363,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6116,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2650,(R Z6985 u108 108),Z2650,Z2650⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3799,(R Z7824 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5479,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6518,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R Z2830 u56 56),Z7078,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z608,Z4939,Z608,Z608⟩,⟨(R u27 Z1377 27),Z5725,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6753,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,Z7198,Z3052,Z3052⟩⟩,⟨⟨Z718,Z5152,Z718,Z718⟩,⟨Z1524,Z5958,Z1524,Z1524⟩,⟨Z2435,Z6873,Z2435,Z2435⟩,⟨Z3260,(R Z7377 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3599,Z7555,(R u65 Z116 65)⟩,⟨Z918,Z5382,Z918,Z918⟩,⟨Z1826,Z6160,Z1826,Z1826⟩,⟨Z2677,(R Z7018 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z481,Z3837,Z7848,Z481⟩,⟨(R u85 Z1130 85),Z5508,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2130,(R Z6646 u108 108),Z2130,Z2130⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7123,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z657,Z4980,Z657,Z657⟩,⟨Z1394,Z5761,Z1394,Z1394⟩,⟨Z2342,Z6775,Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z7247,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z755,Z5207,Z755,Z755⟩,⟨Z1545,(R Z6004 u108 108),Z1545,Z1545⟩,⟨Z2465,Z6892,Z2465,Z2465⟩,⟨(R Z3290 u56 56),Z7396,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z187,Z3661,(R Z7716 u108 108),Z187⟩,⟨(R u91 Z977 91),Z5406,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1875 37),Z6284,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2732 101),Z7034,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,⟨(R Z1199 u88 88),Z5559,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2207,Z6706,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z7156 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z680,Z5029,Z680,Z680⟩,⟨(R u91 Z1428 91),Z5788,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R Z6799 u108 108),Z2371,Z2371⟩,⟨Z3172,Z7285,Z3172,Z3172⟩⟩,⟨⟨Z777,Z5320,Z777,Z777⟩,⟨(R u91 Z1585 91),Z6028,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2542,Z6913,Z2542,Z2542⟩,⟨Z3341,Z7441,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7479,(R u65 Z19 65)⟩,⟨Z810,Z5347,Z810,Z810⟩,⟨(R Z1653 u88 88),Z6092,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2606,Z6944,Z2606,Z2606⟩⟩,⟨⟨Z326,Z3753,Z7785,Z326⟩,⟨(R Z1040 u88 88),Z5443,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6386,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2786,Z7062,Z2786,Z2786⟩⟩,⟨⟨Z583,Z4912,Z583,Z583⟩,⟨Z1344,Z5645,Z1344,Z1344⟩,⟨Z2238,Z6737,Z2238,Z2238⟩,⟨(R u121 Z2979 121),Z7179,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,Z5094,Z706,Z706⟩,⟨Z1502,Z5846,Z1502,Z1502⟩,⟨Z2412,Z6854,Z2412,Z2412⟩,⟨Z3210,Z7344,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3550,Z7521,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5367,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨Z2657,Z6989,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R Z7828 u108 108),(R u1 Z411 1)⟩,⟨(R u24 Z1108 24),Z5487,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u57 Z2076 57),Z6530,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2834 120),Z7084,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4943,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z5731,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6759,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3073,Z7204,Z3073,Z3073⟩⟩,⟨⟨Z722,Z5167,Z722,Z722⟩,⟨Z1531,Z5964,Z1531,Z1531⟩,⟨Z2441,Z6877,Z2441,Z2441⟩,⟨Z3265,(R Z7381 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7560,(R u65 Z126 65)⟩,⟨Z925,Z5391,Z925,Z925⟩,⟨(R u104 (R u98 Z1845 98) 104),Z6168,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u120 Z2685 120),Z7022,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨Z1140,Z5519,Z1140,Z1140⟩,⟨(R u98 Z2160 98),Z6666,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2929 57),Z7127,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5004,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),Z5767,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2350,Z6779,Z2350,Z2350⟩,⟨(R u121 Z3132 121),Z7262,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z761,Z5221,Z761,Z761⟩,⟨Z1550,Z6008,Z1550,Z1550⟩,⟨(R u104 Z2475 104),Z6897,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3299 120),(R Z7404 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z191,Z3668,Z7720,Z191⟩,⟨Z989,Z5411,Z989,Z989⟩,⟨(R u37 Z1888 37),Z6308,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2740 101),Z7038,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z511,Z3891,Z511,Z511⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5572,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2221 u108 108),Z6715,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),Z7160,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z684,Z5036,Z684,Z684⟩,⟨Z1447,Z5797,Z1447,Z1447⟩,⟨(R Z2379 u102 102),Z6803,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3180,Z7289,Z3180,Z3180⟩⟩,⟨⟨(R u8 Z782 8),Z5325,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1592 91),Z6040,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2573 98),Z6923,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3355,Z7455,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7468 u108 108),(R u1 Z4 1)⟩,⟨Z789,Z5332,Z789,Z789⟩,⟨(R u24 Z1615 24),Z6066,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u98 Z2583 98),Z6929,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3727,Z7725,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1005,Z5423,Z1005,Z1005⟩,⟨(R u37 Z1913 37),Z6326,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2771,Z7047,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z548 91),Z4415,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5596,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2227,(R Z6724 u108 108),Z2227,Z2227⟩,⟨(R u57 Z2951 57),Z7165,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z689,Z5062,Z689,Z689⟩,⟨Z1476,Z5818,Z1476,Z1476⟩,⟨Z2388,Z6833,Z2388,Z2388⟩,⟨Z3194,Z7298,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z7484,(R u65 Z31 65)⟩,⟨Z822,Z5355,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6102,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,Z6953,Z2641,Z2641⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3758,Z7796,(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),Z5465,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1997 101),Z6398,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2797,Z7067,Z2797,Z2797⟩⟩,⟨⟨Z591,Z4918,Z591,Z591⟩,⟨Z1354,Z5691,Z1354,Z1354⟩,⟨Z2243,Z6744,Z2243,Z2243⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7186,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z711,Z5127,Z711,Z711⟩,⟨Z1507,Z5866,Z1507,Z1507⟩,⟨Z2421,(R Z6866 u108 108),Z2421,Z2421⟩,⟨Z3225,Z7350,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3569,(R Z7547 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z904,Z5374,Z904,Z904⟩,⟨Z1800,Z6150,Z1800,Z1800⟩,⟨(R Z2668 u56 56),Z7004,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3820,Z7836,(R u65 Z450 65)⟩,⟨Z1113,Z5494,Z1113,Z1113⟩,⟨(R u121 Z2102 121),Z6590,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2841 120),Z7091,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z643,Z4950,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5742,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z6764,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3091,Z7213,Z3091,Z3091⟩⟩,⟨⟨Z733,Z5176,Z733,Z733⟩,⟨Z1537,Z5974,Z1537,Z1537⟩,⟨Z2451,Z6882,Z2451,Z2451⟩,⟨Z3274,Z7387,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7700,Z141⟩,⟨Z933,Z5397,Z933,Z933⟩,⟨Z1854,Z6234,Z1854,Z1854⟩,⟨(R u120 Z2692 120),Z7027,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,⟨(R u85 Z1186 85),Z5537,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2170,Z6686,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z7142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,Z5014,Z673,Z673⟩,⟨(R u91 Z1421 91),Z5774,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2355,Z6788,Z2355,Z2355⟩,⟨(R u121 Z3143 121),Z7278,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z770,Z5270,Z770,Z770⟩,⟨(R u27 Z1560 27),Z6018,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6902,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3305 120),Z7409,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z7472 u108 108),(R u1 Z9 1)⟩,⟨Z796,Z5337,Z796,Z796⟩,⟨(R u24 Z1626 24),Z6078,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u98 Z2587 98),Z6935,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3743,Z7730,(R (R Z294 u69 69) u72 72)⟩,⟨Z1029,Z5432,Z1029,Z1029⟩,⟨(R u37 Z1969 37),Z6338,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2777 u56 56),Z7051,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4671,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5612,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z6728,Z2231,Z2231⟩,⟨(R u57 Z2956 57),Z7169,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z699,Z5078,Z699,Z699⟩,⟨Z1483,Z5829,Z1483,Z1483⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,⟨Z3203,Z7303,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7488,(R u1 Z38 1)⟩,⟨(R Z827 u72 72),Z5360,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u98 Z1754 98),Z6110,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2646,Z6957,Z2646,Z2646⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3793,(R Z7821 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5472,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2042 104),Z6512,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2824,(R Z7075 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z602,Z4934,Z602,Z602⟩,⟨Z1358,Z5715,Z1358,Z1358⟩,⟨Z2249,Z6748,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7195 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z715,Z5149,Z715,Z715⟩,⟨Z1515,Z5954,Z1515,Z1515⟩,⟨Z2432,Z6870,Z2432,Z2432⟩,⟨Z3247,Z7366,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7552,(R u1 Z92 1)⟩,⟨Z909,Z5379,Z909,Z909⟩,⟨(R Z1815 u97 97),Z6157,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u120 Z2674 120),Z7008,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z475,Z3825,Z7845,Z475⟩,⟨(R u85 Z1127 85),Z5502,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R Z6638 u108 108),Z2117,Z2117⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7119,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z650,Z4959,Z650,Z650⟩,⟨(R u91 Z1391 91),Z5751,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2333,(R Z6772 u108 108),Z2333,Z2333⟩,⟨(R Z3102 u108 108),Z7243,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z752,Z5190,Z752,Z752⟩,⟨Z1542,Z5994,Z1542,Z1542⟩,⟨(R Z2461 u40 40),Z6886,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3283,Z7393,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z165,Z3647,(R Z7713 u108 108),Z165⟩,⟨(R u91 Z970 91),Z5402,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1863 104),Z6274,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 Z2706 37),Z7031,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨(R u85 Z1190 85),Z5543,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2177,Z6698,Z2177,Z2177⟩,⟨(R u121 Z2938 121),(R Z7153 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z677,Z5021,Z677,Z677⟩,⟨(R u91 Z1425 91),Z5782,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,Z6792,Z2365,Z2365⟩,⟨Z3158,Z7282,Z3158,Z3158⟩⟩,⟨⟨Z774,Z5316,Z774,Z774⟩,⟨(R u27 Z1572 27),Z6023,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),(R Z6910 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,Z7438,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z7476,(R u1 Z15 1)⟩,⟨Z806,Z5341,Z806,Z806⟩,⟨Z1644,Z6086,Z1644,Z1644⟩,⟨Z2597,Z6941,Z2597,Z2597⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3749,(R Z7779 u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1037 u88 88),Z5436,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1973 37),Z6346,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2781 120),Z7057,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z576,Z4906,Z576,Z576⟩,⟨Z1324,Z5630,Z1324,Z1324⟩,⟨Z2235,Z6732,Z2235,Z2235⟩,⟨(R u121 Z2976 121),Z7173,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z703,Z5083,Z703,Z703⟩,⟨Z1496,Z5840,Z1496,Z1496⟩,⟨Z2407,Z6851,Z2407,Z2407⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7518,(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5364,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6126,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2651,Z6986,Z2651,Z2651⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3800,(R Z7825 u108 108),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1095,Z5481,Z1095,Z1095⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6522,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R Z2831 u56 56),Z7079,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z613 u108 108),Z4940,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1378 91),Z5727,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z6755,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3066,Z7199,Z3066,Z3066⟩⟩,⟨⟨Z719,Z5154,Z719,Z719⟩,⟨Z1526,Z5959,Z1526,Z1526⟩,⟨Z2436,Z6874,Z2436,Z2436⟩,⟨Z3262,(R Z7378 u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,Z7557,(R u65 Z117 65)⟩,⟨Z920,Z5383,Z920,Z920⟩,⟨Z1827,Z6162,Z1827,Z1827⟩,⟨(R u120 Z2679 120),(R Z7019 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z482,Z3854,Z482,Z482⟩,⟨(R u85 Z1131 85),Z5510,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u98 Z2148 98),(R Z6650 u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7124,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z660,Z4983,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5762,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2343,Z6776,Z2343,Z2343⟩,⟨(R u57 Z3111 57),(R Z7258 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z758,Z5208,Z758,Z758⟩,⟨Z1546,Z6005,Z1546,Z1546⟩,⟨(R u104 Z2469 104),(R Z6894 u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3292 120),Z7397,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3663,(R Z7717 u108 108),(R Z188 u72 72)⟩,⟨(R u91 Z979 91),Z5407,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1876 37),Z6294,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2734 101),Z7035,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z508,Z3887,Z508,Z508⟩,⟨(R u24 Z1203 24),Z5569,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2217 u108 108),Z6710,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7157 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z681,Z5031,Z681,Z681⟩,⟨(R u91 Z1429 91),Z5789,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,Z6800,Z2374,Z2374⟩,⟨Z3173,Z7286,Z3173,Z3173⟩⟩,⟨⟨Z778,Z5321,Z778,Z778⟩,⟨(R u91 Z1586 91),Z6030,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2552,Z6915,Z2552,Z2552⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7480,(R u65 Z21 65)⟩,⟨Z813,Z5349,Z813,Z813⟩,⟨(R Z1654 u88 88),Z6094,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2623,Z6945,Z2623,Z2623⟩⟩,⟨⟨Z343,Z3754,Z7790,Z343⟩,⟨(R Z1041 u88 88),Z5452,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6388,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2788,Z7063,Z2788,Z2788⟩⟩,⟨⟨Z585,Z4913,Z585,Z585⟩,⟨Z1345,Z5650,Z1345,Z1345⟩,⟨Z2239,Z6739,Z2239,Z2239⟩,⟨(R u121 Z2980 121),(R Z7181 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z707,Z5099,Z707,Z707⟩,⟨Z1503,Z5850,Z1503,Z1503⟩,⟨Z2415,Z6855,Z2415,Z2415⟩,⟨Z3211,(R Z7346 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R Z7532 u108 108),(R u65 Z66 65)⟩,⟨Z883,Z5368,Z883,Z883⟩,⟨Z1786,(R Z6142 u108 108),Z1786,Z1786⟩,⟨Z2661,Z6990,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z434 65),Z3814,(R Z7830 u108 108),(R u65 Z434 65)⟩,⟨(R u24 Z1109 24),Z5488,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2086,Z6532,Z2086,Z2086⟩,⟨(R u120 Z2836 120),Z7086,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z617 u108 108),Z4944,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1382 91),Z5733,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z6760,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,Z7206,Z3074,Z3074⟩⟩,⟨⟨Z723,Z5169,Z723,Z723⟩,⟨Z1532,Z5966,Z1532,Z1532⟩,⟨Z2442,Z6878,Z2442,Z2442⟩,⟨Z3267,(R Z7382 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7561,(R u65 Z127 65)⟩,⟨Z927,Z5392,Z927,Z927⟩,⟨(R u98 Z1847 98),Z6198,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 Z2686 120),Z7023,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,⟨Z1141,Z5521,Z1141,Z1141⟩,⟨(R u98 Z2161 98),Z6670,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2930 121),(R Z7138 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z669 u69 69),Z5005,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z5769,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2351,Z6782,Z2351,Z2351⟩,⟨(R u121 Z3136 121),Z7263,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z764,Z5234,Z764,Z764⟩,⟨Z1552,Z6010,Z1552,Z1552⟩,⟨(R u104 Z2476 104),Z6898,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u120 Z3301 120),Z7405,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3703,Z7721,(R Z192 u72 72)⟩,⟨(R u24 Z990 24),Z5415,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1895 101),Z6314,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7039,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z4273,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5578,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7161,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,Z5037,Z685,Z685⟩,⟨(R Z1468 u21 21),Z5799,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2380 u102 102),Z6804,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3181,Z7290,Z3181,Z3181⟩⟩,⟨⟨Z783,Z5326,Z783,Z783⟩,⟨(R u91 Z1596 91),Z6042,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R Z6925 u108 108),Z2574,Z2574⟩,⟨Z3357,Z7457,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7469 u108 108),(R u1 Z5 1)⟩,⟨Z793,Z5333,Z793,Z793⟩,⟨(R u24 Z1620 24),Z6068,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u98 Z2584 98),Z6930,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z247,Z3729,Z7726,Z247⟩,⟨(R u24 Z1008 24),Z5424,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1914 37),Z6328,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2774 u56 56),Z7048,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4545,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5601,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z7166,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z690,Z5065,Z690,Z690⟩,⟨Z1477,Z5820,Z1477,Z1477⟩,⟨Z2389,Z6834,Z2389,Z2389⟩,⟨Z3198,(R Z7300 u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3447,Z7485,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z824 u72 72),Z5356,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6104,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,Z6954,Z2642,Z2642⟩⟩,⟨⟨(R Z352 u69 69),Z3760,(R Z7818 u108 108),(R Z352 u69 69)⟩,⟨(R u85 Z1077 85),Z5466,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1998 101),Z6498,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2804 u102 102),Z7068,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z592,Z4919,Z592,Z592⟩,⟨Z1355,Z5709,Z1355,Z1355⟩,⟨Z2244,Z6745,Z2244,Z2244⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7187,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,Z5141,Z712,Z712⟩,⟨Z1509,Z5867,Z1509,Z1509⟩,⟨Z2429,(R Z6867 u108 108),Z2429,Z2429⟩,⟨Z3233,Z7351,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3570,(R Z7548 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z905,Z5375,Z905,Z905⟩,⟨(R Z1812 u97 97),Z6152,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2670 u56 56),Z7005,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z455,Z3822,Z7837,Z455⟩,⟨Z1114,Z5496,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z6598,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,Z7092,Z2847,Z2847⟩⟩,⟨⟨Z645,Z4951,Z645,Z645⟩,⟨(R u91 Z1388 91),Z5744,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z6765,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7214,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z734,Z5177,Z734,Z734⟩,⟨Z1539,Z5976,Z1539,Z1539⟩,⟨Z2454,Z6883,Z2454,Z2454⟩,⟨Z3276,Z7390,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z149,Z3642,Z7702,Z149⟩,⟨Z934,Z5398,Z934,Z934⟩,⟨(R u104 (R u98 Z1856 98) 104),Z6236,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨Z2693,Z7028,Z2693,Z2693⟩⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨(R u85 Z1187 85),Z5539,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2171,Z6688,Z2171,Z2171⟩,⟨(R u121 Z2935 121),Z7143,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,Z5016,Z674,Z674⟩,⟨(R u91 Z1422 91),Z5776,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6789,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7279,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z771,Z5276,Z771,Z771⟩,⟨(R u27 Z1565 27),Z6020,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6903,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3307 120),Z7410,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R Z7473 u108 108),(R u1 Z10 1)⟩,⟨(R u8 Z797 8),Z5338,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨Z2589,Z6937,Z2589,Z2589⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3745,Z7732,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1031,Z5433,Z1031,Z1031⟩,⟨(R u37 Z1970 37),Z6340,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2778,Z7052,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z558 91),Z4731,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5616,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,Z6729,Z2232,Z2232⟩,⟨(R u121 Z2973 121),Z7170,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z700,Z5080,Z700,Z700⟩,⟨(R u85 Z1487 85),Z5830,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2403,Z6838,Z2403,Z2403⟩,⟨Z3204,Z7304,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7513,(R u1 Z40 1)⟩,⟨(R Z828 u72 72),Z5361,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6112,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2647,Z6958,Z2647,Z2647⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3794,(R Z7822 u108 108),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5474,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6514,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2827 u56 56),Z7076,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z603,Z4935,Z603,Z603⟩,⟨(R u27 Z1365 27),Z5716,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,Z6749,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7196,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z716,Z5150,Z716,Z716⟩,⟨Z1516,Z5956,Z1516,Z1516⟩,⟨Z2433,Z6871,Z2433,Z2433⟩,⟨Z3258,Z7367,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7553,(R u1 Z101 1)⟩,⟨Z913,Z5380,Z913,Z913⟩,⟨(R Z1817 u97 97),Z6158,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2675,(R Z7016 u108 108),Z2675,Z2675⟩⟩,⟨⟨Z478,Z3833,Z7846,Z478⟩,⟨(R u85 Z1128 85),Z5506,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2118,(R Z6640 u108 108),Z2118,Z2118⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7121 u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z654,Z4963,Z654,Z654⟩,⟨(R u91 Z1392 91),Z5752,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,Z6773,Z2336,Z2336⟩,⟨(R Z3103 u108 108),Z7245,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z753,Z5191,Z753,Z753⟩,⟨Z1543,Z5996,Z1543,Z1543⟩,⟨(R u104 Z2463 104),Z6887,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3288 u56 56),Z7394,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z175,Z3649,(R Z7714 u108 108),Z175⟩,⟨(R u91 Z971 91),Z5403,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1873 37),Z6278,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 Z2708 37),Z7032,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1193,Z5544,Z1193,Z1193⟩,⟨Z2179,Z6702,Z2179,Z2179⟩,⟨(R u121 Z2939 121),(R Z7154 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z678,Z5022,Z678,Z678⟩,⟨(R u91 Z1426 91),Z5786,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,Z6795,Z2367,Z2367⟩,⟨Z3161,Z7283,Z3161,Z3161⟩⟩,⟨⟨Z775,Z5318,Z775,Z775⟩,⟨(R u91 Z1580 91),Z6024,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2537 u97 97),Z6911,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,Z7477,(R u1 Z16 1)⟩,⟨Z807,Z5344,Z807,Z807⟩,⟨Z1648,Z6088,Z1648,Z1648⟩,⟨Z2600,Z6942,Z2600,Z2600⟩⟩,⟨⟨Z300,Z3750,(R Z7780 u108 108),Z300⟩,⟨(R Z1038 u88 88),Z5438,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1974 37),Z6358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2783 120),Z7059,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z578,Z4910,Z578,Z578⟩,⟨Z1329,Z5635,Z1329,Z1329⟩,⟨Z2236,Z6733,Z2236,Z2236⟩,⟨(R u121 Z2977 121),Z7174,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z704,Z5085,Z704,Z704⟩,⟨Z1500,Z5841,Z1500,Z1500⟩,⟨Z2409,Z6852,Z2409,Z2409⟩,⟨Z3208,Z7316,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7519,(R u65 Z63 65)⟩,⟨(R u65 Z866 65),Z5365,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6133,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2655,Z6987,Z2655,Z2655⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3810,(R Z7826 u108 108),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u24 Z1106 24),Z5483,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2064,Z6524,Z2064,Z2064⟩,⟨Z2832,Z7080,Z2832,Z2832⟩⟩,⟨⟨(R Z614 u108 108),Z4941,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1379 91),Z5729,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R Z6757 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3069,Z7200,Z3069,Z3069⟩⟩,⟨⟨Z720,Z5156,Z720,Z720⟩,⟨Z1528,Z5960,Z1528,Z1528⟩,⟨Z2438,Z6875,Z2438,Z2438⟩,⟨Z3263,(R Z7379 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3603,Z7558,(R u65 Z118 65)⟩,⟨Z922,Z5387,Z922,Z922⟩,⟨Z1828,Z6164,Z1828,Z1828⟩,⟨(R u120 Z2680 120),(R Z7020 u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨Z1138,Z5513,Z1138,Z1138⟩,⟨Z2150,Z6654,Z2150,Z2150⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7125,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R Z665 u69 69),Z4984,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z5763,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z6777,Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z7259,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z759,Z5214,Z759,Z759⟩,⟨Z1548,Z6006,Z1548,Z1548⟩,⟨(R u104 Z2470 104),Z6895,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3294,Z7400,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3665,Z7718,(R Z189 u72 72)⟩,⟨(R u91 Z980 91),Z5409,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z6296,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7036,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z509,Z3888,Z509,Z509⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5570,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2219 u108 108),Z6713,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z682,Z5033,Z682,Z682⟩,⟨(R u91 Z1430 91),Z5791,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2376 u102 102),Z6801,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3174,Z7287,Z3174,Z3174⟩⟩,⟨⟨Z780,Z5322,Z780,Z780⟩,⟨(R u91 Z1590 91),Z6032,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2554,Z6917,Z2554,Z2554⟩,⟨Z3352,Z7443,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7481,(R u65 Z22 65)⟩,⟨Z815,Z5350,Z815,Z815⟩,⟨(R Z1656 u88 88),Z6096,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2626,Z6948,Z2626,Z2626⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3755,Z7791,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5461,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6390,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2790 120),Z7064,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z587,Z4914,Z587,Z587⟩,⟨Z1347,Z5656,Z1347,Z1347⟩,⟨Z2240,(R Z6741 u108 108),Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7182,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z708,Z5101,Z708,Z708⟩,⟨Z1504,Z5851,Z1504,Z1504⟩,⟨Z2416,(R Z6863 u108 108),Z2416,Z2416⟩,⟨Z3213,Z7347,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7533,(R u65 Z67 65)⟩,⟨Z896,Z5370,Z896,Z896⟩,⟨Z1787,(R Z6144 u108 108),Z1787,Z1787⟩,⟨Z2662,Z6991,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7833,(R u65 Z437 65)⟩,⟨(R u24 Z1110 24),Z5489,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2093 121),(R Z6576 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2837 120),(R Z7088 u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z621,Z4945,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5735,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z6761,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3075,Z7209,Z3075,Z3075⟩⟩,⟨⟨Z724,Z5170,Z724,Z724⟩,⟨Z1533,Z5968,Z1533,Z1533⟩,⟨Z2445,Z6879,Z2445,Z2445⟩,⟨Z3268,Z7384,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7562,(R u65 Z129 65)⟩,⟨Z929,Z5394,Z929,Z929⟩,⟨(R u98 Z1848 98),Z6218,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2688,Z7024,Z2688,Z2688⟩⟩,⟨⟨Z492,Z3864,Z492,Z492⟩,⟨(R Z1147 u88 88),Z5527,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,Z6674,Z2162,Z2162⟩,⟨(R u121 Z2931 121),Z7139,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z670 u69 69),Z5007,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z5771,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2352,Z6784,Z2352,Z2352⟩,⟨(R u121 Z3137 121),(R Z7272 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z765,Z5260,Z765,Z765⟩,⟨Z1553,Z6012,Z1553,Z1553⟩,⟨Z2477,Z6899,Z2477,Z2477⟩,⟨Z3302,Z7406,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3716,Z7722,(R Z193 u72 72)⟩,⟨(R u24 Z1000 24),Z5416,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1896 101),Z6316,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7042,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z4275,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5579,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2224,Z6717,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7162,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z686,Z5039,Z686,Z686⟩,⟨(R Z1469 u21 21),Z5800,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2381 u102 102),Z6805,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3182,Z7291,Z3182,Z3182⟩⟩,⟨⟨Z784,Z5327,Z784,Z784⟩,⟨(R u91 Z1597 91),Z6044,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2577 98),Z6926,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3359,Z7458,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R Z7470 u108 108),(R u1 Z6 1)⟩,⟨(R u8 Z794 8),Z5334,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u24 Z1621 24),(R Z6074 u108 108),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2585,Z6931,Z2585,Z2585⟩⟩,⟨⟨Z272,Z3730,Z7727,Z272⟩,⟨Z1018,Z5426,Z1018,Z1018⟩,⟨(R u37 Z1915 37),Z6334,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2775 u56 56),Z7049,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4547,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5606,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2229,Z6726,Z2229,Z2229⟩,⟨(R u57 Z2953 57),Z7167,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z691,Z5066,Z691,Z691⟩,⟨(R u85 Z1481 85),Z5821,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2392,Z6835,Z2392,Z2392⟩,⟨Z3200,Z7301,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3449,Z7486,Z35⟩,⟨(R Z825 u72 72),Z5357,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u98 Z1752 98),Z6106,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2644,Z6955,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z354 8),Z3762,(R Z7819 u108 108),(R u8 Z354 8)⟩,⟨(R u85 Z1083 85),Z5468,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1999 101),(R Z6506 u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,Z7071,Z2806,Z2806⟩⟩,⟨⟨Z593,Z4920,Z593,Z593⟩,⟨Z1356,Z5710,Z1356,Z1356⟩,⟨Z2245,Z6746,Z2245,Z2245⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7191,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z713,Z5146,Z713,Z713⟩,⟨Z1511,Z5868,Z1511,Z1511⟩,⟨Z2430,(R Z6868 u108 108),Z2430,Z2430⟩,⟨Z3234,Z7352,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R Z7549 u108 108),Z88⟩,⟨Z906,Z5376,Z906,Z906⟩,⟨(R Z1813 u97 97),Z6154,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2672 u56 56),Z7006,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z459,Z3823,Z7838,Z459⟩,⟨Z1115,Z5500,Z1115,Z1115⟩,⟨(R u121 Z2109 121),(R Z6630 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,Z7093,Z2858,Z2858⟩⟩,⟨⟨Z647,Z4957,Z647,Z647⟩,⟨(R u91 Z1389 91),Z5746,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,Z6768,Z2325,Z2325⟩,⟨Z3100,(R Z7241 u108 108),Z3100,Z3100⟩⟩,⟨⟨Z739,Z5180,Z739,Z739⟩,⟨Z1540,Z5986,Z1540,Z1540⟩,⟨(R Z2456 u40 40),Z6884,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3277,Z7391,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3644,Z7704,(R u8 Z158 8)⟩,⟨(R u91 Z964 91),Z5400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z6258,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨Z2700,Z7029,Z2700,Z2700⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨(R u85 Z1188 85),Z5540,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2172,Z6690,Z2172,Z2172⟩,⟨(R u121 Z2936 121),Z7144,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z5018,Z675,Z675⟩,⟨(R u91 Z1423 91),Z5778,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,Z6790,Z2361,Z2361⟩,⟨(R u121 Z3149 121),Z7280,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z772,Z5295,Z772,Z772⟩,⟨(R u27 Z1566 27),Z6021,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),Z6906,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3308 120),Z7435,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,Z7474,(R u1 Z12 1)⟩,⟨Z800,Z5339,Z800,Z800⟩,⟨Z1635,Z6082,Z1635,Z1635⟩,⟨Z2594,(R Z6939 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3746,(R Z7776 u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1035,Z5434,Z1035,Z1035⟩,⟨(R u37 Z1971 37),Z6342,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2779 u56 56),Z7053,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z560,Z4904,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5625,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z6730,Z2233,Z2233⟩,⟨(R u121 Z2974 121),Z7171,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z701,Z5081,Z701,Z701⟩,⟨(R u85 Z1488 85),Z5831,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2404,(R Z6849 u108 108),Z2404,Z2404⟩,⟨Z3205,Z7305,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z7515 u108 108),(R u1 Z41 1)⟩,⟨(R Z829 u72 72),Z5362,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6114,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2649,Z6983,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z364 8),Z3795,(R Z7823 u108 108),(R u8 Z364 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5478,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6516,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R Z2829 u56 56),Z7077,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z605,Z4937,Z605,Z605⟩,⟨(R u27 Z1372 27),Z5720,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2278 37),Z6750,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7197,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,Z5151,Z717,Z717⟩,⟨Z1518,Z5957,Z1518,Z1518⟩,⟨Z2434,Z6872,Z2434,Z2434⟩,⟨Z3259,Z7369,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,Z7554,(R u65 Z115 65)⟩,⟨Z916,Z5381,Z916,Z916⟩,⟨Z1818,Z6159,Z1818,Z1818⟩,⟨Z2676,(R Z7017 u108 108),Z2676,Z2676⟩⟩,⟨⟨Z480,Z3835,Z7847,Z480⟩,⟨(R u85 Z1129 85),Z5507,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2129,(R Z6642 u108 108),Z2129,Z2129⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7122,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z656,Z4964,Z656,Z656⟩,⟨(R u91 Z1393 91),Z5760,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,Z6774,Z2341,Z2341⟩,⟨Z3105,Z7246,Z3105,Z3105⟩⟩,⟨⟨Z754,Z5192,Z754,Z754⟩,⟨Z1544,(R Z6002 u108 108),Z1544,Z1544⟩,⟨Z2464,Z6890,Z2464,Z2464⟩,⟨(R Z3289 u56 56),Z7395,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z181,Z3651,(R Z7715 u108 108),Z181⟩,⟨(R u91 Z973 91),Z5405,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1874 37),Z6280,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u101 Z2729 101),Z7033,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨Z1194,Z5550,Z1194,Z1194⟩,⟨Z2193,Z6704,Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R Z7155 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z5026,Z679,Z679⟩,⟨(R u91 Z1427 91),Z5787,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2368,Z6797,Z2368,Z2368⟩,⟨Z3170,Z7284,Z3170,Z3170⟩⟩,⟨⟨Z776,Z5319,Z776,Z776⟩,⟨(R u91 Z1584 91),Z6026,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z6912,Z2541,Z2541⟩,⟨Z3339,Z7440,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,Z7478,(R u1 Z17 1)⟩,⟨Z809,Z5345,Z809,Z809⟩,⟨Z1651,Z6090,Z1651,Z1651⟩,⟨Z2601,Z6943,Z2601,Z2601⟩⟩,⟨⟨(R u8 Z308 8),Z3752,Z7783,(R u8 Z308 8)⟩,⟨Z1039,Z5441,Z1039,Z1039⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6366,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2784,(R Z7061 u108 108),Z2784,Z2784⟩⟩,⟨⟨Z580,Z4911,Z580,Z580⟩,⟨Z1330,Z5636,Z1330,Z1330⟩,⟨Z2237,Z6734,Z2237,Z2237⟩,⟨(R u121 Z2978 121),Z7177,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z705,Z5092,Z705,Z705⟩,⟨Z1501,Z5844,Z1501,Z1501⟩,⟨Z2411,Z6853,Z2411,Z2411⟩,⟨Z3209,Z7317,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7520,(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5366,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨Z2656,Z6988,Z2656,Z2656⟩⟩,⟨⟨Z406,Z3811,(R Z7827 u108 108),Z406⟩,⟨(R u24 Z1107 24),Z5486,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u57 Z2067 57),Z6526,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2833 120),Z7081,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4942,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1380 91),Z5730,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6758,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3072,Z7201,Z3072,Z3072⟩⟩,⟨⟨Z721,Z5165,Z721,Z721⟩,⟨Z1529,Z5962,Z1529,Z1529⟩,⟨Z2439,Z6876,Z2439,Z2439⟩,⟨Z3264,(R Z7380 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3604,Z7559,(R u65 Z125 65)⟩,⟨Z924,Z5390,Z924,Z924⟩,⟨Z1838,Z6166,Z1838,Z1838⟩,⟨(R u120 Z2684 120),(R Z7021 u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨Z1139,Z5516,Z1139,Z1139⟩,⟨(R u98 Z2152 98),Z6664,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2915 57),Z7126,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z666 u69 69),Z5002,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),Z5765,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z6778,Z2348,Z2348⟩,⟨(R u57 Z3118 57),Z7261,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z760,Z5215,Z760,Z760⟩,⟨Z1549,Z6007,Z1549,Z1549⟩,⟨Z2471,Z6896,Z2471,Z2471⟩,⟨(R u120 Z3295 120),Z7402,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3666,Z7719,(R Z190 u72 72)⟩,⟨(R u91 Z982 91),Z5410,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6306,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z7037,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z510,Z3890,Z510,Z510⟩,⟨(R u24 Z1206 24),Z5571,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2220 u108 108),Z6714,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),Z7159,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z683,Z5035,Z683,Z683⟩,⟨Z1446,Z5793,Z1446,Z1446⟩,⟨(R Z2377 u102 102),Z6802,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3178,Z7288,Z3178,Z3178⟩⟩,⟨⟨Z781,Z5324,Z781,Z781⟩,⟨(R u91 Z1591 91),Z6038,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2570 98),Z6921,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3353,(R Z7454 u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,Z7482,(R u65 Z25 65)⟩,⟨Z816,Z5352,Z816,Z816⟩,⟨(R Z1657 u88 88),Z6098,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2632,Z6950,Z2632,Z2632⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3756,Z7794,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5462,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1995 101),Z6394,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2792 120),Z7065,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z588,Z4915,Z588,Z588⟩,⟨Z1350,Z5661,Z1350,Z1350⟩,⟨Z2241,Z6742,Z2241,Z2241⟩,⟨(R u121 Z2982 121),Z7184,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z709,Z5104,Z709,Z709⟩,⟨Z1505,Z5852,Z1505,Z1505⟩,⟨Z2418,(R Z6864 u108 108),Z2418,Z2418⟩,⟨Z3219,Z7348,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3564,Z7535,(R u98 (R u65 Z68 65) 98)⟩,⟨Z898,Z5371,Z898,Z898⟩,⟨Z1788,Z6146,Z1788,Z1788⟩,⟨Z2663,(R Z7002 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z441 65),Z3817,Z7834,(R u65 Z441 65)⟩,⟨(R u24 Z1111 24),Z5491,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2096 121),Z6578,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2839 120),Z7089,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z640,Z4946,Z640,Z640⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z6762,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3076,Z7210,Z3076,Z3076⟩⟩,⟨⟨Z726,Z5173,Z726,Z726⟩,⟨Z1534,Z5970,Z1534,Z1534⟩,⟨Z2447,Z6880,Z2447,Z2447⟩,⟨Z3270,Z7385,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7563,(R u65 Z130 65)⟩,⟨Z930,Z5395,Z930,Z930⟩,⟨(R u104 Z1850 104),Z6226,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2690 120),Z7025,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1148,Z5532,Z1148,Z1148⟩,⟨(R u98 Z2163 98),Z6682,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2932 121),Z7140,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z5010,Z671,Z671⟩,⟨(R u27 Z1403 27),Z5772,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2353,(R Z6786 u108 108),Z2353,Z2353⟩,⟨(R u121 Z3138 121),(R Z7275 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z766,Z5261,Z766,Z766⟩,⟨(R u27 Z1554 27),Z6014,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2481 104),Z6900,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3303,Z7407,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3725,Z7723,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1001 24),Z5417,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1901 101),(R Z6322 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7044,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z4305,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5587,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2225,Z6720,Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z7163,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨Z1470,Z5814,Z1470,Z1470⟩,⟨Z2382,Z6830,Z2382,Z2382⟩,⟨Z3184,Z7293,Z3184,Z3184⟩⟩,⟨⟨(R u8 Z785 8),Z5328,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1598 91),Z6046,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2579 98),Z6927,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3372,Z7459,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35800 ok35800)
