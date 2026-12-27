import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31943 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 90119) (lf 90119)) (node (lf 87421577519247) (lf 1080981567373705302) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115288719513) (lf 1022418279878557708) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976631447) (lf 8191147080333092323342) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1253521) (lf 3440941) (lf 1253521) (lf 1253521)) (node (lf 88859811120682653817520134) (lf 10603937822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 828747000475746330) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 7674566193072293806102) (lf 1876195) (lf 1876195))) (node (node (lf 14027202705) (lf 3490135) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 864791190053584950) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1026930679425286276) (lf 1022435874480783408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056429) (lf 7969786161343779700768) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 864777998933950494) (lf 14564139161) (lf 14564139161)) (node (lf 31339638464533) (lf 15301640268) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271347279) (lf 8191029985643268849676) (lf 61029271347279) (lf 61029271347279)) (node (lf 111830139851395718072385586) (lf 8191327243009885143088) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 35736342749201) (lf 15301910628) (lf 35736342749201) (lf 35736342749201)) (node (lf 94905178124557991190806554) (lf 1022408384407977998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 5903633724897170210836) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 10403045515) (lf 3211577) (lf 10403045515) (lf 10403045515)) (node (lf 3288670245) (lf 9371783753541599313964) (lf 3288670245) (lf 3288670245)) (node (lf 4362592313) (lf 1022413883174158368) (lf 4362592313) (lf 4362592313)) (node (lf 9003074085041039229092) (lf 8191183113528157863958) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801155093) (lf 3391845) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583311) (lf 9371810782835944980538) (lf 16040583311) (lf 16040583311)) (node (lf 127008023060679) (lf 855787289937690684) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 8191237162221244547104) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805797013) (lf 11543830572) (lf 10805797013) (lf 10805797013)) (node (lf 6936804533563976614036) (lf 131955220676686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191291231262545068174) (lf 8191147079233580695564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 8191327249606954909756) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1351813) (lf 1351813)) (node (lf 1581217) (lf 17046683653) (lf 1581217) (lf 1581217)) (node (lf 103916399665325) (lf 828743701940862996) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418639) (lf 7231862348601457147924) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 106115691421857) (lf 1130525562998865952) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 7674566195271317061658) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3441003) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686289) (lf 12885524544) (lf 11879686289) (lf 11879686289)) (node (lf 5973286981) (lf 1022425979815510078) (lf 5973286981) (lf 5973286981)) (node (lf 1974511) (lf 7010609514903689986084) (lf 1974511) (lf 1974511))) (node (node (lf 12684796045) (lf 12483354682) (lf 12684796045) (lf 12684796045)) (node (lf 105015777091763) (lf 8486529212276024311894) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595473) (lf 8191020979543525720078) (lf 132505178595473) (lf 132505178595473)) (lf 8523800631))) (node (node (node (lf 204805) (lf 3293473) (lf 204805) (lf 204805)) (node (lf 88253503491431971867082756) (lf 105563719991326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 1022418280549646358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827033) (lf 8560226080294565445652) (lf 1827033) (lf 1827033))) (node (node (lf 5435957263) (lf 3457359) (lf 5435957263) (lf 5435957263)) (node (lf 33538393350181) (lf 113261777895476) (lf 33538393350181) (lf 33538393350181)) (node (lf 14161584323) (lf 1022420480646676518) (lf 14161584323) (lf 14161584323)) (node (lf 1049465172316979368) (lf 8191291202118238208026) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3473785) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 8855464081656258527296) (lf 3959873587) (lf 3959873587)) (node (lf 1663051) (lf 1022435876628267088) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 8191210143922015158310) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044242358287) (lf 113258623828046) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361651925142) (lf 139653278580836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7010456380421731205134) (lf 1761367) (lf 1761367)) (lf 860217)))) (node (node (node (node (lf 155659) (lf 211114689167424) (lf 155659) (lf 155659)) (node (lf 122606218076303) (lf 14362402902) (lf 122606218076303) (lf 122606218076303)) (node (lf 864792845495992488) (lf 1022421578413490188) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 8191183109130111352846) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1646745) (lf 3244337) (lf 1646745) (lf 1646745)) (node (lf 15503532199) (lf 125354929586206) (lf 15503532199) (lf 15503532199)) (node (lf 12819292319) (lf 1022421579353014298) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 8191093041535610290198) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 113261912113206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834058006599) (lf 846777891659677752) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 7010591498306157215776) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707987) (lf 963857190736281630) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025196665124454420) (lf 1144046255204073548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465358) (lf 8191048000041778364428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 7305757431078695960632) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 1297071879269629968) (lf 1080990361923141639) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9224227824150620029082) (lf 1022420479036063758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 8191029990041315360788) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046832169) (lf 105564659515436) (lf 7046832169) (lf 7046832169)) (node (lf 35738222010417) (lf 1022420480244023328) (lf 35738222010417) (lf 35738222010417)) (node (lf 65427989127239) (lf 8191210135125922136086) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10182981059645284720644) (lf 3539301) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1071961176731369614) (lf 12482936890) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 127008023109831) (lf 891816086956720188) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 8191327234213792120864) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094669) (lf 1080962874132037639) (lf 10403094669) (lf 10403094669)) (node (lf 9002857884217955877012) (lf 14362001492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8781650092016033906830) (lf 8191183108030599725068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564565) (lf 8191246185913173721150) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 188423) (lf 3162391) (lf 188423) (lf 188423)) (node (lf 87650737709102135901454371) (lf 94568603549726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12953559221) (lf 1022421578950361108) (lf 12953559221) (lf 12953559221)) (node (lf 12913288357382309134366) (lf 6936768486617095995412) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 9961593097067841052678) (lf 3162439) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3959775267) (lf 9371765743541136310324) (lf 3959775267) (lf 3959775267)) (node (lf 106115288670369) (lf 1022418281489170468) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258185) (lf 7231916395095520575514) (lf 7047258185) (lf 7047258185))) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460881) (lf 113262583201856) (lf 12953460881) (lf 12953460881)) (node (lf 7047159881) (lf 1022439173955239998) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 7969876235535350530084) (lf 17114718415) (lf 17114718415))) (node (node (lf 846764701211852940) (lf 1080969471201902599) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 6493929531958414721038) (lf 1728595) (lf 1728595)) (lf 17114783975))) (node (node (node (lf 335897) (lf 3178789) (lf 335897) (lf 335897)) (node (lf 99517413531813) (lf 7896134291938117009438) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405495) (lf 1022424877619511318) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967054497) (lf 6936669408524805292054) (lf 14967054497) (lf 14967054497))) (node (node (lf 3288604689) (lf 3211601) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 12080332852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8338874188302428700867) (lf 1022431475763118118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 6789140497428692369440) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3359103) (lf 5972893717) (lf 5972893717)) (node (lf 12550840499) (lf 126456722931776) (lf 12550840499) (lf 12550840499)) (node (lf 6107521035) (lf 1022439175700070488) (lf 6107521035) (lf 6107521035)) (node (lf 1085498367919587536) (lf 8191183127821809025072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 52228882915343) (lf 13825515598) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 8559982882616152113166) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)))) (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 122608365592719) (lf 1089626) (lf 122608365592719) (lf 122608365592719)) (node (lf 864792845361676440) (lf 1022435872064864268) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076770979996205891734) (lf 8560136005003482988558) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 3424565) (lf 1006739467) (lf 1006739467)) (node (lf 127005875298467) (lf 139648580960286) (lf 127005875298467) (lf 127005875298467)) (node (lf 9371810785588751548574) (lf 1022431474957811738) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 107598678076773038304280612) (lf 6936768487716607623190) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 12819243175) (lf 8486529194683838267446) (lf 12819243175) (lf 12819243175)) (node (lf 98530627489893313900199942) (lf 1022424879901212728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 8560118000500578123808) (lf 1859755) (lf 1859755))) (node (node (lf 10671579283) (lf 1080950781048127518) (lf 10671579283) (lf 10671579283)) (node (lf 99517816152213) (lf 8412679181188222074958) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858267791) (lf 7674566187574735667212) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 8560136028093227171896) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319071) (lf 1144040758115811430) (lf 1319071) (lf 1319071)) (node (lf 1548349) (lf 1022435872199081998) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 6789122476433113088020) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416524455) (lf 113261241024556) (lf 12416524455) (lf 12416524455)) (node (lf 4362575921) (lf 1130507970812559392) (lf 4362575921) (lf 4362575921)) (node (lf 108203214782563847118798886) (lf 8560226081394077073430) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (node (lf 8486466157489772093574) (lf 972880880249536572) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523751535) (lf 8191147092427720228900) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269901) (lf 100064484294710) (lf 1269901) (lf 1269901)) (node (lf 34638441930775) (lf 1080989262411497556) (lf 34638441930775) (lf 34638441930775)) (node (lf 44535523155985) (lf 8191237151226128269324) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443539636) (lf 7674737355146901635140) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1237127) (lf 3293463) (lf 1237127) (lf 1237127)) (node (lf 12013854883) (lf 6863008537417445982238) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 1022435872601735188) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 8560081965106489327636) (lf 17114587343) (lf 17114587343))) (node (node (lf 10671480971) (lf 3293511) (lf 10671480971) (lf 10671480971)) (node (lf 11611234443) (lf 7600923348458071916596) (lf 11611234443) (lf 11611234443)) (node (lf 869299194305052832) (lf 1022424878559035428) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132506789404901) (lf 8191147086930162090010) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 12885590080) (lf 132504104607917) (lf 132504104607917)) (node (lf 15638012103) (lf 1022431477776384068) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913489) (lf 8191291207615796346916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 34636831121435) (lf 1144019867529101376) (lf 34636831121435) (lf 34636831121435)) (node (lf 135802102669463) (lf 1144039658134208602) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134467) (lf 7305586271203111387150) (lf 14430134467) (lf 14430134467)) (lf 16577781943))) (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 9371873817837565493278) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 1022439171270885398) (lf 12953575607) (lf 12953575607)) (node (lf 1712289) (lf 7969687076654419230742) (lf 1712289) (lf 1712289))) (node (node (lf 10805715087) (lf 3375445) (lf 10805715087) (lf 10805715087)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 55531042021443) (lf 1022418282294476848) (lf 55531042021443) (lf 55531042021443)) (node (lf 909387) (lf 6494001599448057430048) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 12282388643) (lf 688204) (lf 12282388643) (lf 12282388643)) (node (lf 44535388872717) (lf 7674485122781442850828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367650955440) (lf 8191201142220318539824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030431767) (lf 117656804573268) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362543159) (lf 1022398488668962828) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 7010483402019495477262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 1035953267547095140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178124558541550665770) (lf 1022399588314824718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106603593) (lf 8191291195521168441358) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 2751782949) (lf 98967589650476) (lf 2751782949) (lf 2751782949)) (node (lf 35738356260897) (lf 1044959918455324698) (lf 35738356260897) (lf 35738356260897)) (node (lf 134705812644037) (lf 7969786155846221561878) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161207443) (lf 3244383) (lf 14161207443) (lf 14161207443)) (node (lf 16040468623) (lf 131953610063926) (lf 16040468623) (lf 16040468623)) (node (lf 98531217821735768159698950) (lf 999900278990553144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 7674701306558673305632) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 1144001175831429150) (lf 12550627467) (lf 12550627467)) (node (lf 101716973625493) (lf 1144027563506221134) (lf 101716973625493) (lf 101716973625493)) (node (lf 113813078204559) (lf 7969732107153134878732) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 8191327247407931654200) (lf 1859795) (lf 1859795)))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 12953329823) (lf 16107044871) (lf 12953329823) (lf 12953329823)) (node (lf 35738221977645) (lf 1022405086275698708) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 8191075026037589147668) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9731940491) (lf 3359043) (lf 9731940491) (lf 9731940491)) (node (lf 15637749925) (lf 1144008871808548908) (lf 15637749925) (lf 15637749925)) (node (lf 4362543137) (lf 1022431475360464928) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266394310) (lf 6789122479731647971354) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84022336846697872777953286) (lf 3309929) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124835161333628944) (lf 139650460008506) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5436416071) (lf 1130525564877914172) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 7674674287159932289060) (lf 8523735119) (lf 8523735119))) (node (node (lf 1319061) (lf 12214919222) (lf 1319061) (lf 1319061)) (node (lf 65425170161703) (lf 16107044948) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448521) (lf 5534689832924518449166) (lf 14027448521) (lf 14027448521)) (node (lf 974935) (lf 8560226107782356140102) (lf 974935) (lf 974935)))) (node (node (node (lf 139271) (lf 3178785) (lf 139271) (lf 139271)) (node (lf 55528894275619) (lf 9371765731446508404766) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356211743) (lf 1022405086409916438) (lf 35738356211743) (lf 35738356211743)) (node (lf 122609976598687) (lf 7010609506107596963860) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 105565196386356) (lf 12550758563) (lf 12550758563)) (node (lf 4765294659) (lf 1044959919126413348) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388457) (lf 8191201130125690634266) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827363070096) (lf 9371909865326282195008) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14564335817) (lf 1022435875957178438) (lf 14564335817) (lf 14564335817)) (node (lf 7583965233) (lf 7674638259462424887334) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165847) (lf 139646433067013) (lf 52229017165847) (lf 52229017165847)) (node (lf 135802505322647) (lf 126459138850916) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972254741) (lf 8559964868217642598414) (lf 48933972254741) (lf 48933972254741)) (lf 7986815033))) (node (node (node (lf 1187973) (lf 3260711) (lf 1187973) (lf 1187973)) (node (lf 1368103) (lf 8412679154799943008286) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 1130491477735243802) (lf 17114341567) (lf 17114341567)) (node (lf 827491) (lf 6789122477532624715798) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3359063) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 7084387493895012302902) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926090784102505085681668) (lf 1022424879364341808) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 614443) (lf 6936768493214165762080) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 3342721) (lf 12416393365) (lf 12416393365)) (node (lf 1482805) (lf 14362001484) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 5682272791614206427148) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674737344151785357360) (lf 974899) (lf 974899))) (node (node (lf 88521357582479) (lf 139646903238740) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288719541) (lf 1022407284762116108) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 8560009904213916385294) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443678942))))) (node (node (node (node (node (lf 155655) (lf 1040497) (lf 155655) (lf 155655)) (node (lf 105014032031895) (lf 14362001413) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115288703145) (lf 846753702403866636) (lf 106115288703145) (lf 106115288703145)) (node (lf 118211661586583) (lf 8560081961807954444302) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1384593) (lf 3457325) (lf 1384593) (lf 1384593)) (node (lf 10847144912192706764806) (lf 1144001175227154462) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819325087) (lf 1022418280818081818) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 7969714098252183502870) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252850316) (lf 3539287) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125357547602052) (lf 999895880944042032) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941707) (lf 8191147090228696973344) (lf 1941707) (lf 1941707))) (node (node (lf 7969822190145161576596) (lf 86870478913566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 1080990361923141708) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232238784527) (lf 5903651734897633214476) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 8560289146082511536176) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808763408) (lf 15301927012) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105016045559987) (lf 1022413881966198798) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384969) (lf 6493929535256949604372) (lf 14564384969) (lf 14564384969))) (node (node (lf 13624270987) (lf 3227961) (lf 13624270987) (lf 13624270987)) (node (lf 3825541157) (lf 864785691555921964) (lf 3825541157) (lf 3825541157)) (node (lf 35738356162593) (lf 828750299010629664) (lf 35738356162593) (lf 35738356162593)) (node (lf 8707908163813707907236) (lf 8191201127926667378710) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10182836929063844724740) (lf 3424613) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855780697633505422) (lf 12482871354) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 118211393151171) (lf 1022421581634715708) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 7674737335355692335136) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797005) (lf 1144008872278605868) (lf 10805797005) (lf 10805797005)) (node (lf 9002857885867424759972) (lf 139651802185806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781587041621250719886) (lf 8560081960708442816524) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958565) (lf 8560262131081817030716) (lf 958565) (lf 958565)))) (node (node (node (lf 1613957) (lf 3277077) (lf 1613957) (lf 1613957)) (node (lf 12953329817) (lf 17046741118) (lf 12953329817) (lf 12953329817)) (node (lf 12685107381) (lf 1022418280415428628) (lf 12685107381) (lf 12685107381)) (node (lf 52232641437727) (lf 7674584206371291693076) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 3020251171) (lf 7600878312461798129716) (lf 3020251171) (lf 3020251171)) (node (lf 106115691389105) (lf 1044959918857977888) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274597) (lf 8191075029336124031002) (lf 7047274597) (lf 7047274597))) (node (node (lf 100615985504407) (lf 3457387) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 1144019866924712000) (lf 16174686381) (lf 16174686381)) (node (lf 7047028805) (lf 936853182742134846) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 7674692301558441803812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220749) (lf 1144016568860000314) (lf 1220749) (lf 1220749)) (node (lf 101717107957927) (lf 125358687682646) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948553) (lf 8559955861018387841038) (lf 16174948553) (lf 16174948553)) (lf 7986798679))) (node (node (node (lf 204817) (lf 3326241) (lf 204817) (lf 204817)) (node (lf 88255274378863047984037892) (lf 9371810767442782191646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 846759199962005526) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827025) (lf 5903651740395191353366) (lf 1827025) (lf 1827025))) (node (node (lf 2214731789) (lf 3490127) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 1026919677798547508) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624729795) (lf 1022421580158320678) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110232232) (lf 8560226083593100328986) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972893719) (lf 3187075) (lf 5972893719) (lf 5972893719)) (node (lf 3691405347) (lf 125357211287616) (lf 3691405347) (lf 3691405347)) (node (lf 5302231115) (lf 999913473130086480) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856689) (lf 6936804530807277813808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696870935) (lf 963883579015348302) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076626847213796245654) (lf 131956831289446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 7674539167076483022862) (lf 52232775721031) (lf 52232775721031)) (lf 729145)))) (node (node (node (node (lf 286731) (lf 3162371) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 1144031962157006934) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495992472) (lf 1022424876948422668) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 7010609502809062080526) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1646761) (lf 3260721) (lf 1646761) (lf 1646761)) (node (lf 127005875314855) (lf 9371972897029367824414) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 1130507970409906202) (lf 17114325175) (lf 17114325175)) (node (lf 59930430971941) (lf 7305658333195195957270) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 11879669927) (lf 12214501430) (lf 11879669927) (lf 11879669927)) (node (lf 56630151028807) (lf 1022420481854636088) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 7231952427191074488352) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 86870479028254) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447603) (lf 17046683724) (lf 103916265447603) (lf 103916265447603)) (node (lf 100949364644899552838074382) (lf 6493974566855176880140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007219) (lf 7674692312553558081592) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 10625612834976808763408) (lf 1080990363466727526) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9224227824150619963546) (lf 1022424877082640398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 8191048004439824875540) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 7046897705) (lf 9371810775139363586092) (lf 7046897705) (lf 7046897705)) (node (lf 35738222010401) (lf 1130506871300915232) (lf 35738222010401) (lf 35738222010401)) (node (lf 65427989127207) (lf 8191237156723686408214) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12147925139) (lf 3359079) (lf 12147925139) (lf 12147925139)) (node (lf 1071961176731336846) (lf 117660227125306) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7896134315035445444742) (lf 1022425979681292348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 8560289137286418513952) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684845205) (lf 12080685108) (lf 12684845205) (lf 12684845205)) (node (lf 9002857885867424645268) (lf 1144031961552699476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 8560117989505461846028) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 8191291221909447508030) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 9371720695450234617886) (lf 11208532131) (lf 11208532131)) (node (lf 12953559213) (lf 1022424877485293588) (lf 12953559213) (lf 12953559213)) (node (lf 14967038159) (lf 7305703368091958116372) (lf 14967038159) (lf 14967038159))) (node (node (lf 10671497359) (lf 3211591) (lf 10671497359) (lf 10671497359)) (node (lf 1417387) (lf 102266661453876) (lf 1417387) (lf 1417387)) (node (lf 7121298999747529801888) (lf 846766896543399972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584161865) (lf 7305703371390492999706) (lf 7584161865) (lf 7584161865))) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174817457) (lf 9371873836529263165504) (lf 16174817457) (lf 16174817457)) (node (lf 13490512069) (lf 1130525565012131902) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 8191237164420267802660) (lf 2089199) (lf 2089199))) (node (node (lf 1302559) (lf 12885991488) (lf 1302559) (lf 1302559)) (node (lf 135802505339063) (lf 139652339056726) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 6789077437138304417806) (lf 5839167571) (lf 5839167571)) (lf 17114783959))) (node (node (node (lf 598041) (lf 3195173) (lf 598041) (lf 598041)) (node (lf 125905692598437) (lf 927828390697353246) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 1022425977131155478) (lf 12953575611) (lf 12953575611)) (node (lf 14966988961) (lf 7010456384819777716246) (lf 14966988961) (lf 14966988961))) (node (node (lf 5436088337) (lf 3244369) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 1144013269855060020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613893) (lf 1022435873809694758) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 6936714450018637217824) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3383707) (lf 3825475609) (lf 3825475609)) (node (lf 12148170915) (lf 131954281152576) (lf 12148170915) (lf 12148170915)) (node (lf 13893198019) (lf 1044959922616074328) (lf 13893198019) (lf 13893198019)) (node (lf 1085498367919587504) (lf 8560118009296671146032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52231030431771) (lf 13825531982) (lf 52231030431771) (lf 52231030431771)) (node (lf 35737953558581) (lf 138001326563388) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427317907527) (lf 6493974567954688507918) (lf 65427317907527) (lf 65427317907527)) (lf 1007707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010483411371519295630) (lf 1106010) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1531963) (lf 1022439170599796748) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 8191210130727875624974) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1812045835) (lf 3473717) (lf 1812045835) (lf 1812045835)) (node (lf 15503646887) (lf 810742496027377708) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 1022435873004388378) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 7231916392896497319958) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 11879637135) (lf 125356540198966) (lf 11879637135) (lf 11879637135)) (node (lf 98531217785703672605851654) (lf 1022425979412856888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 7010609512704666730528) (lf 2056363) (lf 2056363))) (node (node (lf 10671579275) (lf 10604290078) (lf 10671579275) (lf 10671579275)) (node (lf 103916265447589) (lf 117661569302606) (lf 103916265447589) (lf 103916265447589)) (node (lf 131406606508239) (lf 8191075021639542636556) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023603) (lf 8191210153817619808312) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 1144040758250029158) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 1022439170734014478) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 6936696429023057936404) (lf 1826911) (lf 1826911))) (node (node (lf 9887797105876965343236) (lf 3309887) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637749927) (lf 11543412780) (lf 15637749927) (lf 15637749927)) (node (lf 4362575905) (lf 1022424878290599968) (lf 4362575905) (lf 4362575905)) (node (lf 108203214782563297027211302) (lf 8191327228716233981974) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 47832447000599) (lf 3506535) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132547092496) (lf 9371972912422530613306) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8486466157489704943750) (lf 1022435875286089788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 8560081973902582349860) (lf 7584211023) (lf 7584211023))) (node (node (lf 1548443) (lf 1080963973643681799) (lf 1548443) (lf 1548443)) (node (lf 65425170178103) (lf 15301640276) (lf 65425170178103) (lf 65425170178103)) (node (lf 12396576851988690042896) (lf 8560226075896518934540) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 8560181070686570725444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3326231) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 7084369466302363254814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356244535) (lf 1022439171136667668) (lf 35738356244535) (lf 35738356244535)) (node (lf 14966972575) (lf 7010591491709087449108) (lf 14966972575) (lf 14966972575))) (node (node (lf 13892706443) (lf 3342663) (lf 13892706443) (lf 13892706443)) (node (lf 1400995) (lf 864790090139303988) (lf 1400995) (lf 1400995)) (node (lf 869299194036617376) (lf 1022425978070679588) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789404873) (lf 8560081968405024210970) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 1144019866924777536) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027399365) (lf 1022435875822960708) (lf 14027399365) (lf 14027399365)) (node (lf 7584161873) (lf 8191327236412815376420) (lf 7584161873) (lf 7584161873))) (node (node (lf 52229017165851) (lf 117656804573260) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015642841239) (lf 15435874394) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 7674521152677973508110) (lf 14430134419) (lf 14430134419)) (lf 16577650871))) (node (node (node (lf 1253511) (lf 3162407) (lf 1253511) (lf 1253511)) (node (lf 8412526037914533249156) (lf 963857187447930910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691372703) (lf 1130525562327777302) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564335777) (lf 8191048005539336503318) (lf 14564335777) (lf 14564335777))) (node (node (lf 11879456911) (lf 3424597) (lf 11879456911) (lf 11879456911)) (node (lf 130304007577765) (lf 9371981916323250487348) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734412161093) (lf 846773493613166640) (lf 46734412161093) (lf 46734412161093)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 12282388627) (lf 139646433132620) (lf 12282388627) (lf 12282388627)) (node (lf 12249124497688531386436) (lf 6051198665889813790732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1085497268139327664) (lf 8191210149419573297200) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52231030431759) (lf 8926216276) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543157) (lf 1022399588180606988) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 7674566188674247294990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 1035953267681312868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550665754) (lf 1022401787338113038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 8560226076996030562318) (lf 5973401685) (lf 5973401685))) (node (node (lf 10403029131) (lf 3506487) (lf 10403029131) (lf 10403029131)) (node (lf 3288670247) (lf 100067101294636) (lf 3288670247) (lf 3288670247)) (node (lf 4362592317) (lf 1022407286104293408) (lf 4362592317) (lf 4362592317)) (node (lf 134705812644005) (lf 8191147084731138834454) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11476983951) (lf 139650191573046) (lf 11476983951) (lf 11476983951)) (node (lf 127007083520195) (lf 1022439173552586808) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194661) (lf 8191210140623480274976) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776339) (lf 1026915279751708679) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702591025317) (lf 8486529207877977800782) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609439662223) (lf 8191093036038052151308) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859763) (lf 8560289150480558047288) (lf 1859763) (lf 1859763)))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 12953329817) (lf 16107233392) (lf 12953329817) (lf 12953329817)) (node (lf 106115557187765) (lf 1022407285298987028) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451407) (lf 6493992585651732906004) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11610988683) (lf 3490115) (lf 11610988683) (lf 11610988683)) (node (lf 12416589993) (lf 125355869110316) (lf 12416589993) (lf 12416589993)) (node (lf 4362477601) (lf 972865487086747680) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 6936696432321592819738) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517438318590189256710) (lf 3342697) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645356941328) (lf 927847081589702720) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5973286983) (lf 1044938474623098940) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 7969822192339821985828) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684894349) (lf 102263507550266) (lf 12684894349) (lf 12684894349)) (node (lf 93696104730989123407855654) (lf 17046683732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595529) (lf 5903624714399380570126) (lf 132505178595529) (lf 132505178595529)) (node (lf 974903) (lf 8560289168072744091736) (lf 974903) (lf 974903)))) (node (node (node (lf 204807) (lf 3211553) (lf 204807) (lf 204807)) (node (lf 29140078370853) (lf 7084387480700872769566) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956087) (lf 1022408384944848918) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579551) (lf 7674692292762348781588) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1140973581) (lf 3490125) (lf 1140973581) (lf 1140973581)) (node (lf 12550758539) (lf 9371810779537410097204) (lf 12550758539) (lf 12550758539)) (node (lf 97322144410151951708749891) (lf 1022413883576811558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1080992019110461640) (lf 7231979445490303877146) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 12885639232) (lf 1466419) (lf 1466419)) (node (lf 15638077641) (lf 1022439174492110918) (lf 15638077641) (lf 15638077641)) (node (lf 132507192074449) (lf 8560081975002093977638) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636831121423) (lf 139646903238732) (lf 34636831121423) (lf 34636831121423)) (node (lf 135801968320663) (lf 9371981942711529554020) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308436063486623812) (lf 5903651735997144842254) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958553))) (node (node (node (lf 1253509) (lf 3309863) (lf 1253509) (lf 1253509)) (node (lf 56628540153895) (lf 117658348077086) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200686117023) (lf 1022407285701640218) (lf 140200686117023) (lf 140200686117023)) (node (lf 843875) (lf 6936696430122569564182) (lf 843875) (lf 843875))) (node (node (lf 14026940557) (lf 3408215) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 97926681079912863791333380) (lf 1022425978875985968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133264657432618) (lf 7010555469509138186272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 125353251864583) (lf 14563877013) (lf 14563877013)) (node (lf 29140480991253) (lf 737356) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523139599) (lf 5903633720499123699724) (lf 44535523139599) (lf 44535523139599)) (node (lf 1007667) (lf 8191246178216592326704) (lf 1007667) (lf 1007667))) (node (node (lf 105014166282391) (lf 139647037456468) (lf 105014166282391) (lf 105014166282391)) (node (lf 101717107974313) (lf 1022408384273760268) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 7305658328797149446158) (lf 135804250415303) (lf 135804250415303)) (lf 1148555360443678910))))) (node (node (node (node (node (lf 286727) (lf 1040449) (lf 286727) (lf 286727)) (node (lf 122606218076311) (lf 14362386518) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115288703129) (lf 1022420478901846028) (lf 106115288703129) (lf 106115288703129)) (node (lf 122609976533143) (lf 6936804512115580141582) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1646737) (lf 3178801) (lf 1646737) (lf 1646737)) (node (lf 10847144912192639614982) (lf 8486529181489698734110) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325179) (lf 846761398985261082) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 8191075027137100775446) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 9371810780636921724982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125357748953220) (lf 1022439173015715888) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941675) (lf 8560081971703559094304) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 927828393717252126) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 15435874380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232104501263) (lf 6493947545257412608012) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056437) (lf 7010609525898806263864) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 1297054836638023696) (lf 1144039658604183652) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 103916399648939) (lf 1022418280012775438) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 6789077440436839301140) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476885643) (lf 3309881) (lf 11476885643) (lf 11476885643)) (node (lf 7046766629) (lf 7600923344060025405484) (lf 7046766629) (lf 7046766629)) (node (lf 4362592305) (lf 1022418281220735008) (lf 4362592305) (lf 4362592305)) (node (lf 9003056068993060733092) (lf 7231979443291280621590) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10182981044251920580612) (lf 3457381) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1071961176731369638) (lf 1144016568389828666) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 127007486173379) (lf 882808887701962812) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 8191291205416773091360) (lf 7315497005) (lf 7315497005))) (node (node (lf 12684894363) (lf 864790088797028359) (lf 12684894363) (lf 12684894363)) (node (lf 9002857885867424759956) (lf 1026938369496236116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781650092566125297806) (lf 6936804511016068513804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958549) (lf 8560289152679581302844) (lf 958549) (lf 958549)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1105927) (lf 1105927)) (node (lf 12953329809) (lf 17046683655) (lf 12953329809) (lf 12953329809)) (node (lf 12685107373) (lf 846758100450377748) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418591) (lf 8191093040436098662420) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9961376916589078724614) (lf 3293509) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959791659) (lf 819754094268170292) (lf 3959791659) (lf 3959791659)) (node (lf 106115557171377) (lf 1022408385884373028) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161895) (lf 8191093043734633545754) (lf 7584161895) (lf 7584161895))) (node (node (lf 118208171548823) (lf 3506539) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460905) (lf 7896134310629814681664) (lf 12953460905) (lf 12953460905)) (node (lf 5973352521) (lf 1022431477373730878) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 8191201135623248773156) (lf 16040911055) (lf 16040911055))) (node (node (lf 1548437) (lf 1144016568994218042) (lf 1548437) (lf 1548437)) (node (lf 101717107957911) (lf 9371972927815693402198) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948497) (lf 5682272792713718054926) (lf 16174948497) (lf 16174948497)) (lf 7986798647))) (node (node (node (lf 335889) (lf 3359011) (lf 335889) (lf 335889)) (node (lf 88255274414891845003001860) (lf 963857187447865374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 1022420479572934678) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826977) (lf 6493947550754970746902) (lf 1826977) (lf 1826977))) (node (node (lf 3288473613) (lf 3539279) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350157) (lf 12080283700) (lf 33538393350157) (lf 33538393350157)) (node (lf 14161600707) (lf 1022424878693253158) (lf 14161600707) (lf 14161600707)) (node (lf 1080992018976014504) (lf 8560289133987883630618) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214797333) (lf 3219847) (lf 2214797333) (lf 2214797333)) (node (lf 3691405331) (lf 9371972915721065496640) (lf 3691405331) (lf 3691405331)) (node (lf 6107537483) (lf 1022439175163199568) (lf 6107537483) (lf 6107537483)) (node (lf 132507057660081) (lf 7010591507102250238000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52228882915351) (lf 113258758094926) (lf 52228882915351) (lf 52228882915351)) (node (lf 9076653869361651826838) (lf 9372026979807314968678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317923927) (lf 7969687072256372719630) (lf 65427317923927) (lf 65427317923927)) (lf 7047159865)))) (node (node (node (node (lf 548875) (lf 3195139) (lf 548875) (lf 548875)) (node (lf 122606218043535) (lf 131948912263175) (lf 122606218043535) (lf 122606218043535)) (node (lf 833265998702641304) (lf 1022425976460066828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 7969840194643703595022) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7379454317793767374980) (lf 3309873) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282290339) (lf 126454441230366) (lf 12282290339) (lf 12282290339)) (node (lf 140200551833759) (lf 1022424877887946778) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (node (lf 12819243179) (lf 117659958689846) (lf 12819243179) (lf 12819243179)) (node (lf 56630687899719) (lf 1130506872911527992) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958059) (lf 7674674284960909033504) (lf 1958059) (lf 1958059))) (node (node (lf 10404224882845061103626) (lf 1035914784774340638) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740197) (lf 13825114190) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858300559) (lf 6789122472035066576908) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 7969840217733447778360) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 1297071879269580816) (lf 15436128358) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9224218816401005428890) (lf 1022425976594284558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 6051252713483388846100) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 42334217674763) (lf 3473723) (lf 42334217674763) (lf 42334217674763)) (node (lf 11342766245) (lf 11543347244) (lf 11342766245) (lf 11342766245)) (node (lf 4362575929) (lf 855771896774901792) (lf 4362575929) (lf 4362575929)) (node (lf 57731273252903) (lf 8191246163922941165590) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147957909) (lf 3408231) (lf 12147957909) (lf 12147957909)) (node (lf 1071961176328683662) (lf 12482986042) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8486430125394151096454) (lf 936852083230507068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 6789194542823244169252) (lf 1957999) (lf 1957999))) (node (node (lf 1269909) (lf 1144013270325116980) (lf 1269909) (lf 1269909)) (node (lf 1499191) (lf 737364) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 8191201122429109239820) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852433461) (lf 8191327250706466537534) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 98966650126366) (lf 11476967587) (lf 11476967587)) (node (lf 12685058221) (lf 1022425976996937748) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7674638249566820237332) (lf 17114587351) (lf 17114587351))) (node (node (lf 113810124972175) (lf 3227975) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611234467) (lf 9371783757939645825076) (lf 11611234467) (lf 11611234467)) (node (lf 869299194305118384) (lf 1022420480512458788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584161833) (lf 7674638252865355120666) (lf 7584161833) (lf 7584161833))) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686353) (lf 963875879145603136) (lf 16174686353) (lf 16174686353)) (node (lf 14027399367) (lf 1044959920871243838) (lf 14027399367) (lf 14027399367)) (node (lf 1958095) (lf 8560172045895129923620) (lf 1958095) (lf 1958095))) (node (node (lf 18144022454295) (lf 12886007872) (lf 18144022454295) (lf 18144022454295)) (node (lf 101717107859607) (lf 1035953265466703962) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 6936651389728249266190) (lf 6107603027) (lf 6107603027)) (lf 17114783927))) (node (node (node (lf 598057) (lf 3227941) (lf 598057) (lf 598057)) (node (lf 125906229502117) (lf 8486430102297896402974) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405471) (lf 1022431474689376278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1777873) (lf 7231817313704694988822) (lf 1777873) (lf 1777873))) (node (node (lf 5436219409) (lf 3260753) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734412128323) (lf 1022439172344627238) (lf 46734412128323) (lf 46734412128323)) (node (lf 909411) (lf 7231862355198526914592) (lf 909411) (lf 909411))) (node (node (lf 5972959257) (lf 3408255) (lf 5972959257) (lf 5972959257)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 13893197963) (lf 1044959923018727518) (lf 13893197963) (lf 13893197963)) (node (lf 8892402629997261095088) (lf 7010609521500759752752) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696838159) (lf 1144027564110495822) (lf 34636696838159) (lf 34636696838159)) (node (lf 31339772813353) (lf 124807724097604) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 6789122473134578204686) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 139646903238746) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638710399003) (lf 1044959917515800588) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 7969885230639977381902) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 2885787659) (lf 3522869) (lf 2885787659) (lf 2885787659)) (node (lf 8486322021408760414342) (lf 8412526040109193527340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260921) (lf 1022439171539320858) (lf 35738356260921) (lf 35738356260921)) (node (lf 130307766132933) (lf 7305703369191469744150) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403111059) (lf 3539291) (lf 10403111059) (lf 10403111059)) (node (lf 16040468647) (lf 126456051843126) (lf 16040468647) (lf 16040468647)) (node (lf 98531217821732469624815622) (lf 1022431476971077688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 8191201133424225517600) (lf 1663147) (lf 1663147))) (node (node (lf 12550660251) (lf 10604306462) (lf 12550660251) (lf 12550660251)) (node (lf 103916265447573) (lf 9371909873022863589454) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609573945487) (lf 6789140486433576091660) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 8191237175415384080440) (lf 2056419) (lf 2056419)))) (node (node (node (lf 106501) (lf 3211535) (lf 106501) (lf 106501)) (node (lf 10805829785) (lf 16107044869) (lf 10805829785) (lf 10805829785)) (node (lf 35738222026797) (lf 1044959917650018318) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938767) (lf 7010483405318030360596) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 117659287601196) (lf 11879653541) (lf 11879653541)) (node (lf 35737953509409) (lf 1022425977802244128) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608413863) (lf 8560289131788860375062) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832446984211) (lf 3178857) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914660876304) (lf 126456320278586) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1646665) (lf 999902478013808700) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7010591500505180471332) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805747853) (lf 1080963975187660854) (lf 10805747853) (lf 10805747853)) (node (lf 31339772698647) (lf 1080990361923141716) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716465226540187664) (lf 8191327223218675843084) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1040503) (lf 8560226106682844512324) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 8412535039611866890270) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 1044959918052671508) (lf 35738356244511) (lf 35738356244511)) (node (lf 17114587295) (lf 7231952420594004721684) (lf 17114587295) (lf 17114587295))) (node (node (lf 13892837519) (lf 3375437) (lf 13892837519) (lf 13892837519)) (node (lf 1532075) (lf 864790090541957172) (lf 1532075) (lf 1532075)) (node (lf 869298094524989600) (lf 1022431475628900388) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 132506789404841) (lf 6936804518712649908250) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7896026202252887867526) (lf 3539315) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 963875879414054976) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564270277) (lf 1022439174357893188) (lf 14564270277) (lf 14564270277)) (node (lf 7584161841) (lf 6789194543922755797030) (lf 7584161841) (lf 7584161841))) (node (node (lf 18144022421519) (lf 125351037075463) (lf 18144022421519) (lf 18144022421519)) (node (lf 100617327796375) (lf 16107044954) (lf 100617327796375) (lf 100617327796375)) (node (lf 117661905731730) (lf 7969669057857863204878) (lf 117661905731730) (lf 117661905731730)) (lf 974937))) (node (node (node (lf 1384583) (lf 3211559) (lf 1384583) (lf 1384583)) (node (lf 8412526040113556504708) (lf 10603888670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117047) (lf 1044959918186889238) (lf 140200686117047) (lf 140200686117047)) (node (lf 122060287901856) (lf 8559982887014198624278) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 14026940559) (lf 3473749) (lf 14026940559) (lf 14026940559)) (node (lf 103915728511117) (lf 131953475846196) (lf 103915728511117) (lf 103915728511117)) (node (lf 55531042054213) (lf 1022420481317765168) (lf 55531042054213) (lf 55531042054213)) (node (lf 811083) (lf 8560036935707285307424) (lf 811083) (lf 811083))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 12550824099) (lf 1035945568885194828) (lf 12550824099) (lf 12550824099)) (node (lf 12249124497688531386380) (lf 7231790286609372577804) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958563) (lf 8191237171017337569328) (lf 958563) (lf 958563))) (node (node (lf 88521357615255) (lf 1089620) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 1022401787203895308) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 7969714093854136991758) (lf 119311441748167) (lf 119311441748167)) (lf 8523604031)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1080989262411497479) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 1022405085873045518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 8191327224318187470862) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476770955) (lf 3522871) (lf 11476770955) (lf 11476770955)) (node (lf 3825541159) (lf 9371765739143089799212) (lf 3825541159) (lf 3825541159)) (node (lf 35738356228145) (lf 747685505717813280) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474179749) (lf 8560081966206000955414) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 12819161231) (lf 864793388137316410) (lf 12819161231) (lf 12819161231)) (node (lf 118211393167559) (lf 1044936275599843384) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194637) (lf 7305793446681575456800) (lf 7584194637) (lf 7584194637))) (node (node (lf 102815008776331) (lf 11543814188) (lf 102815008776331) (lf 102815008776331)) (node (lf 134702591025301) (lf 125358150811726) (lf 134702591025301) (lf 134702591025301)) (node (lf 131405532684431) (lf 7305703363693911605260) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 8191210156016643063868) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1155205) (lf 3326223) (lf 1155205) (lf 1155205)) (node (lf 1319065) (lf 1144046255204073479) (lf 1319065) (lf 1319065)) (node (lf 106115557187757) (lf 1022408384810631188) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232909873183) (lf 6789140490831622602772) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11611021453) (lf 3178821) (lf 11611021453) (lf 11611021453)) (node (lf 15637815465) (lf 9371981911925203976236) (lf 15637815465) (lf 15637815465)) (node (lf 106115691421881) (lf 1022435873407041568) (lf 106115691421881) (lf 106115691421881)) (node (lf 8781695141208057757862) (lf 7010483408616565243930) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 84023517546404981246148614) (lf 3359083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879686313) (lf 963875879145537600) (lf 11879686313) (lf 11879686313)) (node (lf 7047028807) (lf 1044959920737026108) (lf 7047028807) (lf 7047028807)) (node (lf 17114734831) (lf 8191183121224739258404) (lf 17114734831) (lf 17114734831))) (node (node (lf 1319053) (lf 1080966172666970119) (lf 1319053) (lf 1319053)) (node (lf 93696104730989123407855638) (lf 14362034262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948559) (lf 7010429358823966933006) (lf 16174948559) (lf 16174948559)) (lf 8523800679))) (node (node (node (lf 335879) (lf 3244321) (lf 335879) (lf 335879)) (node (lf 55528894308389) (lf 102265185058846) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956063) (lf 1022413882503069718) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699514015) (lf 8191201126827155750932) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 2214731791) (lf 3408207) (lf 2214731791) (lf 2214731791)) (node (lf 1417261) (lf 98961684267060) (lf 1417261) (lf 1417261)) (node (lf 13356277955) (lf 1022418281623388198) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110461608) (lf 7674701303260138422298) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1677910037) (lf 3424633) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 1144019866924826688) (lf 3691421747) (lf 3691421747)) (node (lf 15638143177) (lf 1044959921408114758) (lf 15638143177) (lf 15638143177)) (node (lf 132507192074417) (lf 8560118003799113007142) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52229017165839) (lf 139646433067015) (lf 52229017165839) (lf 52229017165839)) (node (lf 7010591510958326464662) (lf 131956697071716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308436063486623764) (lf 6789095451536813932558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7852466233))) (node (node (node (lf 1384581) (lf 3326247) (lf 1384581) (lf 1384581)) (node (lf 10846928731713944436742) (lf 9371909846634584522782) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819325111) (lf 1022408385213284378) (lf 12819325111) (lf 12819325111)) (node (lf 811075) (lf 7010483406417541988374) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3424599) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 9371783759039157452854) (lf 130304812884109) (lf 130304812884109)) (node (lf 97926681115941660810297348) (lf 1022431476434206768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958125) (lf 7231916398394055458848) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 131950321729543) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286629) (lf 1035953265466703948) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784583) (lf 6493929530858903093260) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 8560181059691454447664) (lf 811059) (lf 811059))) (node (node (lf 122606352326807) (lf 117656804606038) (lf 122606352326807) (lf 122606352326807)) (node (lf 101717107974297) (lf 1022413881831981068) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 7305703364793423233038) (lf 119311441649815) (lf 119311441649815)) (lf 1148555360443547838))))) (node (node (node (node (node (lf 548871) (lf 925761) (lf 548871) (lf 548871)) (node (lf 105014032031887) (lf 14362001415) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084382990303170461848) (lf 855760901658624012) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804653068439) (lf 7010591488410552565774) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1384601) (lf 3211569) (lf 1384601) (lf 1384601)) (node (lf 12282306727) (lf 8855464062964560855070) (lf 12282306727) (lf 12282306727)) (node (lf 140200551866527) (lf 1022420479841370138) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 8560009908611962896406) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3211609) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 12214435894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 1044959919931719728) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 6936804522011184791584) (lf 1958115) (lf 1958115))) (node (node (lf 50031738740763) (lf 86870344761374) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337364) (lf 16107044940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 7010456379322219577356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 7231970454783723536440) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 1297071879269629976) (lf 1144039658738401380) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9224227824150620029098) (lf 846754801915494414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374549144) (lf 7969669061156398088212) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13624369291) (lf 3359035) (lf 13624369291) (lf 13624369291)) (node (lf 3825606697) (lf 864785692092792876) (lf 3825606697) (lf 3825606697)) (node (lf 4362592289) (lf 846764697520144416) (lf 4362592289) (lf 4362592289)) (node (lf 9003074083391570215076) (lf 7674701301061115166742) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980840614172431630340) (lf 3506533) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071953479747289230) (lf 113262180548666) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 127008023044291) (lf 1022424880169648188) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 8560226086891635212320) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319067) (lf 98961684070407) (lf 1319067) (lf 1319067)) (node (lf 9002839869819446395028) (lf 1035945568885194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8781650092566125265038) (lf 7969822179145682452492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958517) (lf 8191237178713918963774) (lf 958517) (lf 958517)))) (node (node (node (lf 122887) (lf 3326229) (lf 122887) (lf 122887)) (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138605) (lf 1022420479438716948) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364353055) (lf 6789194534027151147028) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3020251147) (lf 100067638165556) (lf 3020251147) (lf 3020251147)) (node (lf 106115557171361) (lf 1022413883442593828) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161893) (lf 6936768489915630878746) (lf 7584161893) (lf 7584161893))) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686377) (lf 927847082395025472) (lf 16174686377) (lf 16174686377)) (node (lf 7047094345) (lf 1022435875420307518) (lf 7047094345) (lf 7047094345)) (node (lf 1958119) (lf 8191210142822503530532) (lf 1958119) (lf 1958119))) (node (node (lf 1548429) (lf 963875882433953856) (lf 1548429) (lf 1548429)) (node (lf 105015777091751) (lf 126458199326806) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080978823360086160) (lf 5903633721598635327502) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7986667575))) (node (node (node (lf 598033) (lf 3424547) (lf 598033) (lf 598033)) (node (lf 125906229436579) (lf 10603823134) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732417495893935570974) (lf 1022421579084578838) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14967054545) (lf 6789095455934860443670) (lf 14967054545) (lf 14967054545))) (node (node (lf 5435957261) (lf 3178833) (lf 5435957261) (lf 5435957261)) (node (lf 33538124849165) (lf 1144013269855010868) (lf 33538124849165) (lf 33538124849165)) (node (lf 14161633475) (lf 1022425978204897318) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 6493992592248802672672) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 3416479) (lf 3825410069) (lf 3825410069)) (node (lf 12282405043) (lf 8855473088855513284672) (lf 12282405043) (lf 12282405043)) (node (lf 6107553867) (lf 1044959922079203408) (lf 6107553867) (lf 6107553867)) (node (lf 132506789224625) (lf 7674674293757002055728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 34636696870927) (lf 1080977167783411719) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653868811560468630) (lf 139653412798566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 8191048001141289992206) (lf 52232775720983) (lf 52232775720983)) (lf 13872483031964266987576)))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 122608365592727) (lf 131950455947354) (lf 122608365592727) (lf 122608365592727)) (node (lf 864792845495894168) (lf 1022431474018287628) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002144061571222) (lf 8191201123528620867598) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1138699) (lf 3375413) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 131951999451166) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 1022425977399590938) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 6789194535126662774806) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 11879669903) (lf 12214550582) (lf 11879669903) (lf 11879669903)) (node (lf 56630687948871) (lf 1022421581366280248) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 8191183119025716002848) (lf 1859787) (lf 1859787))) (node (node (lf 10404368998033136959498) (lf 1080950779503951879) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101716973740181) (lf 963883575995449422) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609573945543) (lf 7010483400919983849484) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023651) (lf 8191201146618365050936) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 12953329823) (lf 15436144742) (lf 12953329823) (lf 12953329823)) (node (lf 9224227823600260169882) (lf 1022431474152505358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 6493974571253223391252) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 42334217707533) (lf 3506491) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653543) (lf 1144008871808434220) (lf 11879653543) (lf 11879653543)) (node (lf 35738221944865) (lf 1022421579755667488) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798918) (lf 8191291199919214952470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 810731505810817156) (lf 3424615) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450033) (lf 8486529196882861523002) (lf 1450033) (lf 1450033)) (node (lf 8486466154191170060422) (lf 1022431477239513148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 6936768495413189017636) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684845197) (lf 1144013270459334708) (lf 12684845197) (lf 12684845197)) (node (lf 34638441930791) (lf 1035953265466703956) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434573) (lf 8191210129628363997196) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 8560289153779092930622) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3277079) (lf 1171591) (lf 1171591)) (node (lf 12013838499) (lf 9371756724247253647390) (lf 12013838499) (lf 12013838499)) (node (lf 864795044787683500) (lf 1022431474555158548) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14967038111) (lf 8191147083631627206676) (lf 14967038111) (lf 14967038111))) (node (node (lf 13892722831) (lf 3260743) (lf 13892722831) (lf 13892722831)) (node (lf 12550774955) (lf 864790089602433076) (lf 12550774955) (lf 12550774955)) (node (lf 869299194305118368) (lf 1022421580024102948) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108807456308923179341512744) (lf 7969786158045244817434) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030833321) (lf 1080969471202066496) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564270279) (lf 1022425980218163268) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 7969930278730879074340) (lf 1974385) (lf 1974385))) (node (node (lf 18144022454287) (lf 1144019867394883648) (lf 18144022454287) (lf 18144022454287)) (node (lf 135802102669479) (lf 15301640282) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107619411) (lf 7010438366023221690382) (lf 6107619411) (lf 6107619411)) (lf 16577781975))) (node (node (node (lf 79791760605869320014184452) (lf 3260709) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 113260301500446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117051) (lf 1022435872735952918) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777825) (lf 7674539171474529533974) (lf 1777825) (lf 1777825))) (node (node (lf 9731956877) (lf 3342673) (lf 9731956877) (lf 9731956877)) (node (lf 103915728511141) (lf 9371972909123995729972) (lf 103915728511141) (lf 103915728511141)) (node (lf 55530505150531) (lf 1044959919260631078) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007727) (lf 8191093047033168429088) (lf 1007727) (lf 1007727))) (node (node (lf 5973155865) (lf 3441023) (lf 5973155865) (lf 5973155865)) (node (lf 12550856883) (lf 13825065036) (lf 12550856883) (lf 12550856883)) (node (lf 113263322349706) (lf 5903597691702104670220) (lf 113263322349706) (lf 113263322349706)) (node (lf 1085498367919390896) (lf 7969840213335401267248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882882575) (lf 117656670355540) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825655861) (lf 1022395190134030348) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 6936696425724523053070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089211)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 139647037456474) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576115739) (lf 1022398488803180558) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8560181040999756775438) (lf 1777753) (lf 1777753))) (node (node (lf 1812062219) (lf 3408183) (lf 1812062219) (lf 1812062219)) (node (lf 1384489) (lf 8486313016404165951532) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 1130525562596212762) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307766132901) (lf 7674638250666331865110) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013723795) (lf 3162463) (lf 12013723795) (lf 12013723795)) (node (lf 12819243151) (lf 9371981917422762115126) (lf 12819243151) (lf 12819243151)) (node (lf 98531217821735768226848774) (lf 1022435875017654328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 7231979448788838760480) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550627475) (lf 1144001175697211422) (lf 12550627475) (lf 12550627475)) (node (lf 134702859493557) (lf 13825163342) (lf 134702859493557) (lf 134702859493557)) (node (lf 131405666967695) (lf 7231862344203410636812) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 8191291218610912624696) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 10805829777) (lf 16107217008) (lf 10805829777) (lf 10805829777)) (node (lf 33539064504365) (lf 1022401787740766228) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 7969714097152671875092) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887797121270329483268) (lf 3547567) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416524453) (lf 11543461932) (lf 12416524453) (lf 12416524453)) (node (lf 4362543153) (lf 936836690067718176) (lf 4362543153) (lf 4362543153)) (node (lf 135805189808295) (lf 6493974574551758274586) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 47832447049751) (lf 3260777) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333661712) (lf 131953878499386) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 4899528773) (lf 1022439173821022268) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 7231952429390097743908) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684894357) (lf 12214902838) (lf 12684894357) (lf 12684894357)) (node (lf 34638307581975) (lf 15435874388) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716465226405969936) (lf 8560262104693537964044) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974951) (lf 7969930297422576746566) (lf 974951) (lf 974951)))) (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 100066161770526) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823350956091) (lf 1022401787874983958) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579599) (lf 7674674278363839266836) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1400971) (lf 8412580087702768582708) (lf 1400971) (lf 1400971)) (node (lf 1597507) (lf 1022439172210409508) (lf 1597507) (lf 1597507)) (node (lf 132506789388489) (lf 8191183115727181119514) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607889) (lf 117660629778496) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638012101) (lf 1044959921273897028) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 6936768496512700645414) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121431) (lf 1089612) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015642742935) (lf 17046683738) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972369477) (lf 8191029986742780477454) (lf 48933972369477) (lf 48933972369477)) (lf 7986815065))) (node (node (node (lf 1646727) (lf 3227943) (lf 1646727) (lf 1646727)) (node (lf 8412526040113757855876) (lf 963857187716382750) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 1022405086678351898) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3490133) (lf 10805715085) (lf 10805715085)) (node (lf 130304812916909) (lf 139650057355316) (lf 130304812916909) (lf 130304812916909)) (node (lf 55531042086981) (lf 1022421580829409328) (lf 55531042086981) (lf 55531042086981)) (node (lf 811051) (lf 6789194540624220913696) (lf 811051) (lf 811051))) (node (node (lf 14563877015) (lf 3178881) (lf 14563877015) (lf 14563877015)) (node (lf 12550824083) (lf 1080981565829988428) (lf 12550824083) (lf 12550824083)) (node (lf 12249124496039062568972) (lf 8191020978444014092300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 8560172052492199690288) (lf 974931) (lf 974931))) (node (node (lf 88521357615247) (lf 1106004) (lf 88521357615247) (lf 88521357615247)) (node (lf 94298575369917379513745432) (lf 1022405085738827788) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441748119) (lf 8191075022739054264334) (lf 119311441748119) (lf 119311441748119)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 1080989263955099748) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 1022407284896333838) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973385241) (lf 8560289127390813863950) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624254603) (lf 3178809) (lf 13624254603) (lf 13624254603)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 35738356228129) (lf 1022408385615937568) (lf 35738356228129) (lf 35738356228129)) (node (lf 9003074085041039229124) (lf 6936804516513626652694) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46732801122323) (lf 3375461) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040386703) (lf 105565599039546) (lf 16040386703) (lf 16040386703)) (node (lf 127007486189767) (lf 1044959920468590648) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194605) (lf 7674728328156437577760) (lf 7584194605) (lf 7584194605))) (node (node (lf 837756402512576650) (lf 11543085063) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103915996881045) (lf 126457662455886) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125297862) (lf 7674638245168773726220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 8191237177614407335996) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 1319057) (lf 1144046255808168048) (lf 1319057) (lf 1319057)) (node (lf 12953559227) (lf 1022413882368851988) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451359) (lf 7010501419716539875348) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 774698310208405636) (lf 3195205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15637881001) (lf 131952938975276) (lf 15637881001) (lf 15637881001)) (node (lf 106115691421873) (lf 1022439171941974048) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 7231844337501482516506) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517546408279848181766) (lf 3391851) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953460909) (lf 1080969471202000960) (lf 12953460909) (lf 12953460909)) (node (lf 5436416069) (lf 1022424880303865918) (lf 5436416069) (lf 5436416069)) (node (lf 16175194319) (lf 8560118002699601379364) (lf 16175194319) (lf 16175194319))) (node (node (lf 1548449) (lf 12483338298) (lf 1548449) (lf 1548449)) (node (lf 93696104703966975552176150) (lf 1144031961552732246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027448465) (lf 7969660050658608447502) (lf 14027448465) (lf 14027448465)) (lf 8523800663))) (node (node (node (lf 598023) (lf 3277089) (lf 598023) (lf 598023)) (node (lf 55528894341157) (lf 9371783745845017919518) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148511) (lf 1130500273559961622) (lf 34638576148511) (lf 34638576148511)) (node (lf 1144036915261587614) (lf 8191210134026410508308) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 3288473615) (lf 3440975) (lf 3288473615) (lf 3288473615)) (node (lf 24741897609229) (lf 12080218164) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713411) (lf 846767996055027750) (lf 13624713411) (lf 13624713411)) (node (lf 8855486620552901755048) (lf 8191210137324945391642) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797335) (lf 3449251) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 8486529200181396406336) (lf 3959857203) (lf 3959857203)) (node (lf 8560262142083443769540) (lf 972891875365814352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507191877809) (lf 8560136018197622521894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030448159) (lf 139647037456460) (lf 52231030448159) (lf 52231030448159)) (node (lf 9076653869361651925158) (lf 9372026978707803340900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 6936669404126758780942) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 860249))) (node (node (node (lf 1646725) (lf 3375405) (lf 1646725) (lf 1646725)) (node (lf 10847144904496058220550) (lf 1026907583170691102) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 1022413882771505178) (lf 105015911309471) (lf 105015911309471)) (node (lf 811043) (lf 7231844335302459260950) (lf 811043) (lf 811043))) (node (node (lf 14027071633) (lf 3473751) (lf 14027071633) (lf 14027071633)) (node (lf 6936768500368374268044) (lf 7600923349557583544374) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 109964384813188) (lf 972874283179769904) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941731) (lf 7674638256163890004000) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 1089543) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286613) (lf 1080989262411497548) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523106831) (lf 7010438364923710062604) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 8191291214212866113584) (lf 679987) (lf 679987))) (node (node (lf 105014166282383) (lf 1026938371845161046) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288719529) (lf 828739303894351884) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 7674638246268285353998) (lf 135804250415255) (lf 135804250415255)) (lf 1148555359906676926))))))
set_option maxRecDepth 524288 in
private def p31943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da139c04104e509d6020827489ff010c27f45038086140a280c0430a0114160218504884f1fc421344298fe210a2215c7f1085510b63f8842c8d471a0435146a78d021a9a87cc04f21f1439e02090e6a19f1ca4867510b8fde442a405c80b0025442e32887f8a21314e4475510781461c5a272c52f0d0a13943cf51058f3e046c7ab42db8e220b6c16c879f220717442e980309eaf1c4438780a9205d3a467ab8f63076a3a42880d1011e0e12dc77c5101897212ec7b150ff89ce15bc01285d4a1fb1cd435850f981ea163487c50fb89c614b287cc0a301ad0c2e186830b07bd43de16a847d065143d6391825f05d143ce3f587e917ad43c602a860ca1df19e433d8bd8a1db12dc25d8f0e978f1ef43df8bc69faf193c7eb50eb859e11140d18304a1d32da42878b569ddf3bbc71c83811e1d439e03a802104e543967098fab0afe3ea2871c05100a60f9a870c73f0b821dba86fc23909a54376360876a9107224c4a48882a1b7159c7e350d9897633d286bc03f0082311c66683811a15435642a818ca1a71cfc2de876e91c3252447045f58bea1e7a868c385124b24944a48892a0c70b1421a9062a19f00f4020834305960c0a866c92312be2202865c35d07d60eea864c70d0edd3f767ee8780a18f192c33a50c5862e34fa861c29919dd4296852806ea1830c3c18b842ea17f01bc85280b6a17b1cf43fd50bb8e761aea85cc73f0b7a1da285bc74106961daa497c92f12be237a85ac36f07bd42ce4a48924a163194c33a4af988ca2be2857c7350d5d20864ab882100dd23ae2da88eb00dd4226037908904c142b60ba808ca1572414424c963109142360be908c929b259c4a68780a153089484ad0951099429e074822c9fdf241c420c965108120ae4158fef06754296848881ea147217411650a1809e014c193509f820e04ea84ec17702a14026804882aa1370d7c1b08ac69133257c44c50998f56253e4af894f0f01425e42c883392c620ca84ac95710b9424e5d18635179541e684990791779424e31b8641172d407e3e185ef203e1aba474c8e921232594415508f82fe423607e808ca11703fc0464b918c6e18ec5c84861911a08b448d8860a11321ac40f48eb9042255c475508786a60232436c95710d9421607a808ca1070d3404650818b8a023283fc181011941f6117907b8696134a489c7bf0c6e173c3158913123a22bc4b9841d0de61fda83cc63b172541de1ab8355011941d63a08328a0e710748368630a0e30f9c1ef811502ea054a7e5c4451f9540de3f7874b206d41be3f58361030e3f3c315906d916222dc48a506b8fde1f243a187faa09b41343fd5069921e17cc47ec95f11f9238e48e88e2a0cf04040465065916e22c2498c94912613f2632a8fc8a0371fb4230901aa0c71fb4229901aa04319ec810506185260c9a82fc0f301ad417628786aea0b70aec20850598c0a0f9a82bc557011921564b18854a0ab217c411c82300dd228e4ab88a28f2310fc3c848a592362292829c5cf0be141463f884850ffd413e35a86e0a09b1e4c213504b8e821dba4a1c9430df5412639e87f8a08f1d0419250358fe20b5481a504585aa1c5a821c0d50b491e460ca8790921725ac48550418a523f0281fc11502b11e463f8836f08fe10a2309c7d3029e0f9a306c6130f22183281ec56d0ad600c2359c67b0d6540ee34187450a521f3c35f50398f961fe281bc4850ff524f615982ad0d41206e40d893d0df540d6235842aa0670d2c2684fc392263f0c7f048199032244a818c9671219205e40b890ca05f1a14343803091b3252446c502d8fe20654217502b81aa0b542418328a0530b5419450278fa6053c1f050258f3a1852811c95f125d102e20586faa043143c359501f9262252447f501d8df624444a48942a0370d8420c50198b9617ba80bc6290aea242c4b588d49f071d643a98f82a02b1d1c14a5013822204ba808c49d07ed208e4a38822a01f0104156824b04e50eae1e4840687430e843c583aaa01b05940848123044e402e420900992ca216a803c369084d40160a887d302a5400e1b383e09f831f447e050018f261e743054fff807e05e40464fed8d6a15447f64ffd849609c413787af07493fee12582709e470ae43704f1f855e0ab41804f1d9e3a14e429b8f1e9e3b3c8c29f8f1c9ff31fc416787169fef06042ae8ff49fdb014c7f64ff580a60ac40464ff38e9612427f8c2a709520fda7f7c965110d3fb614a802f0a5d3fae02a855101193c9e3aa87591e4d3fa626282f506b13f9e0d081a5075124fe0da81bb07511dee3be877b0ef21bec358893f12ce24b2435c96510d5006602980189fcb0ab4029824b0529006614a8019011923264b188c89fc71d2c23c87fa9fc31fa43e084650fed3f7e2ad808c9fbb253c4af88aa887b11b421e4fdb8e9a16a2453c96b114d08ce11981430435205e40b896c9fb3053c10e443d8fe20b3c21e842a9f9b19e43d587231f993f5e0a7860e9fab0da41d44fd39216173427b881b11e2176a34fc6810d3d3f464268957106d3f3e0c384209153259c4544fcd84be1a4a7e5c2cf0855102e4b3893e8813102c04384089f931fbc23d87fe9f8f1fac2e686289f8b1fac0c3841c92d325ac4b44fc3903225ca7e0c6830e8e0a4c35f4fbf89c614ca7dec7cd10011b76040808706b11b6e36d808b0db9) (ReplayFast.packedGroup 6 0x1e028d5c33f09a945f63fe87ff0f2645f28b4c74522d146a63d7869ea34f1c348d2c42f0366109a8d1c0990061468619f84d0a2cf11ac8b3519f8f9e1afa7f0c7391fc1467609b85f18c3617c28cdc43f08de25528ccc61b0bb5465e09b850f0be546560b881509f87245440c906512e625443798fe092c7061c4b1862b0de63f0a8c9c26d0d4146463e0890f1032253c4b986ed1fc11f1633d87c5129d463e1b48428a2cf0b548b35055a0aa088a8c6c449099d453e8a785f0a31704dc82951898cfe202a8c3c7150609461609b87c720a5460e1b0841aa30305dc0ab517f912a1e028bec70d084d25563a582d512a945ee0be840ea2f30da41d25133888a44ca759ceb303aa38728bbc17302a1451e2e59146a2eb210440e517384da1cac353517186d21e7a8b7c2d5085945b61f98386a2d70b3c80351698a52167a8b3c43b200d459627084fea2c71f243a187f8a2c30614217515f88d644928aec7ad129d456e859868ea2b310fc81a51578a0e17ba47cc4f70e421ea42e585db11ea23c485988f90d1e17bc36085070d714556127826ea2a71374295515189ee176c2b988d911e9453e48088baa29b1e8c2e7861b227d452e1208674a29313e445a806ea28f186c2f75145923a25628a1c7e908c60d7c3fb894d12d9450640c88baa27f13dc890513d8c2e1f9a89dc60f022a44e60ba8150a26f16fc33a5135857e1b7a899c2cf085944c615f86e2a25f110c216512d8576101a471c5670b9e24b4499903111c62404318858b03c217ca895c81f10f609f2894c32906560b4c14a51278bde23f4487512585aa109a458c46311621de2891c6c320231c848084f9b8fc61f7c7cd4fbb9f763e62890d06f1f8d447e4b6911da0623f1a88dc2d5223310fc2135117901a20d288ac0a101ad444e1a48345011944463a59038a21f11e4885c74b0ffd442634790fd8bb6438e47b8926a183238448850bf8e9240e27ddc7e11f7542be2b28628a13f1d24885508d856a09da839c2bd0dbd41c62b38628a0df176c82ec8f3121d41360168150a03f207c446833aa02f183430585d302a1404627b868e9ffb0af437148df91be23f42f745a18e1616827f4c6610ff13f5e40588149f8f15947e34fcf809a44224bcc035217d25ae3f6907292cf1fac80b49658cf6407a4b1c45f20dd257e871907092271fb4489495d80823ff24abc7c320b925563f7904c92a70a9c80849518fda3f3a4a5c67b21f925263e98fd6928f1fc486049458092427a4a1c67b215d24de15d908c875705d41d5492b81f23fa2119c473046510763f6841c8d1f19e43474123806e048a357c67b0d5d098e01c826284cb00e413242618072098227dc03b09f513e601d84f889fb00ec27e40b5806a02d2058c035016102ce01a80b2816f00d405b413d809204f209dc049027504fe024813e8273012409c4127806e049a062c0470189031e02380c68193011c064427f809609fa140c04b050109f6025827c850b012c1424129806e04a2141c04b0505049601b81248a2701342894515809a1452288c04d0a21146602685188a2f013428b46b18cf61ac2490c9671241219e4b58866904f25ac413482592d6209248ec96b125523e64b588f89023251c40848c3928e230a43cc94710f121be4a3886e905f251c41748ed928e24da445c947111520e64a38838919f251c47648cd928e233a407c957101d23064ab88c090ef255c43b484d92ae213245bc9571199227645b889c912b22dc44a44db923a136a480c91d120123de48e88f691b7247446d49419292250a124c95f0491248e4af895c9123257c44848f392be23ca463c95f124522d645a88c6927722d449d48ef916a23ba49cc8b512f1234e45a88d29237246c49c48b3923622ca446c91b111921ee48d887a90e3246c438480d92ca203245fc965117d202e4b1880a922f258c48b487392c621ca3c0c9550f0122ee4a98780917325443c0486792961e0237dc9450df521964a086fa89b722ec26d48279172136a124c86704912096432824880df209c037481f904a01ba40ec81f00dd205640e806e8027205400948119022004a409c8130025203e4078012901b2034009510d89ee1c843d4857701560c1c12a8692916322c445b89750fed1de631f8463030e106c3bf87e9083a1be43bc86f30fee24364b68967121a18c220cc7ed083110863f6842088371fb420d441f8fda107a3fbc7e90fed18b63f5862c8c631fac31846298fd618a2315c7eb0c5518be3f5862e8d2319e434846938cf21a4a87dc05521f54276028909ca17b1fbc85e505f809e417a85dc68321753f2e3f88fcaa0931fbc82450518e96414281cc7ef207140160289004a02b014c80a493d8d0224f2809c03f202540ae3a6902aa07f014481f50078fe2401a7fdc2ad1ff53fb61598fec9fc71fbc7f1429580a60a52297c0550a5d14ce02a85328a5b0154296452b80aa14aa298c0550a613efe02a8fbe8ffb1fbc3fe47fb8fde1fea3ffc7ef0ffd1fe63f787f890031fbc4004fbd8fde3ef2138c04104e110be3f8842e84a71a1c12944e98d0a13a235fc6830d7d054e028815282ab01440aa415980a205620abc05102ad035e02780d6817f00f405f412f807e04ba0a8c05102a11a8634086a08d4b1a0435246bd8d061af235dc6830d751ae634186b884df010413742778082)) (q (ReplayFast.packedGroup 6 0x39c05b534382ba4d060838138a67f0ebc1fb533d8d8a2d7a5c1c6830d8e1b0c5c184f717694cee08d902ea65f4cac6ab853f1acd430e99790c319b14ce61c191fa98a305b40b28c50a6631c443cd86810d0e1e1c182830125da4cc299bc0e3266b024c05852298d021a1c914533381da037c6175331874a09ca61dd331188e0df461d533186fe0e04666532f854a0a7c662532d807600e4668532b8a8e150c6a85089848e4222994c0e301d6303a993c821103a20b4921c84124854c961cc92f6a647012c0238c20866b1d5c19a531f8ece44d2855c0e301264c7a624c0890116104256bcc490bb234fa569c13b21561882567cad315ae13dc56753219066031298fc0b1201340241124fcf8afa3f3a98ec53910394c6e3408683057e1b840448410a5ef1a0434392f6a633229c44753179a2a34442b88c00a62b164429653138d1a32ca988c15f0275230e461884ea61f06042084ba7809a01246354ba58d021a0c5d386c317494c363c787990d061a14308860f0b1e14b2985d30b0fbe1f8468b530b9a3e1f8c6b553098aba1b82066c0cd0b494c1e37c862ea60b1a0434382b904e5442639084f722114c0e65985d919794c062ca922ca5ff0d4c3b752fd8d021a1428052fb8aa61402976c03f25d94be66b387591a0d4bde15b8272a5eb329464d838118714bce9798ca5096e3282979c4b9097633c2978cd5b1ad217a463852ef86861daa976c113013640ba975c6810d06022404386dea3271ebc8c9504f8aa2413a974c81f114a254a973c6fd0e0a0ca2484c8cd12114b9680792d525c71cac34f52e182ee17f40aa52df82ee17f496ec54f0c4d413e159904ea5b7137428046098c0618243cf52d990b6210409152d785620a52809c17120254b56125826ea5a71a9c15c869ea52f1e8c94b52d181fe04042684dad9b5a3d141718f70a59f1d943af8716a59b0144027821ca597173c31852c989ee4aaa3b9c02b04e51dc63b986fd0ee1255e33d8956a58f05cc0a952c58ea6161a961c35d0f8e219a960c17502ad4afe29487cf0c15428e41090a2a57b19640a7860ca577039419980b12122221a95cc7cf0d714ade1b78426a56b1b4439d8768846b08d4959c6250ce940e639e9038a5631f7c2ed5137928222e211bc237226d45fe912835d22fd4abe8b284ff09ba182a956d0b312214aae34785732553236c49352a7857209da952c5570a094a8e1ae8866a543226494fc131077925962878964a53b0d9c3cf529b858a106294cc26d0e560c0294bc6c70d1d4a56490895aa5270db409583a4a3271cac8c9529187020982947c155251b046408b879ea517144441ec8d310794a263a38324a50f00ac0fc8173051a0542942c1770bfa054a941c37505b210b2940c12307ee2294422527f8d5a09fa93ec17505620f34206527b8d5a09fc28b88d310f949e6439827ca4ef00d40738814a4eb12cc1165273873204ba938c55d0dc249bc353524d8aae4932937c6e324db1c9c370526b8cda1dba934c7af0d4d499e46988528b4f04741c085d9074e2b8a2d0c5a10b4d499602680491d59498e3a18800866b207c4468334a497492c434526181160224207525f8272003c13e525d8e960c5c3ff5259a4b2049292dc74b091e1ffa92cc8b5108d495e29e8820a4ab1f343fe50258fa6053c8128612a4a71f443a382930d750f96381871506010f761f2879307b949460b481070bd204f24f0c9e10c7627ca927c9311171493634a8500a49721cc13f521981de4862924c69d0a01491e0838124849f093c13952458d3609ca921c123001202c2920c3d1078a1e7a91fc109024948f62c786050a5548ee4a2923990962104092523784ca48d6140923390e621a2918c871108948be1da8247050147c609191f1027548b604c80ef01ad48ae3cd878f07c548a615a8272a44f0adc138522586ba0fac1c250578086415a911c69d0a0948763f8921d24432b645548437163d48763f8921d243f2b2c21a8a98a43b1fc490dc43908662a7a90cc099017d485e06a8490a42b173c2e58baca4271eec3dc8b0ca423043c09c520f82f20e54208520d812e031a720c037007600e4720520b85360a0a904c3ad081d481e1e48156a40b0f240ba840ea407440c30752018f261e7430751ff823600c28fec92312dd47ee1238260a3f30bc413851f798aa0e0c66c45f38a0e17ca8f2c36f23c947d60b98156a3e7048c8f8c841109547be0f08df0a3b711648ed51ed86ba1f124aac48512a947ae24282d5206e1e4c21751e988de10fc8f4519d8b9646728f4c42908561e4c38687faa36b1c848da51e7905e210a20dc35f0866106a8f2c47d05aa10ba8f1c5650aed476e09b87c723b546961b7847d2349478614983e6a3bf039c2db88e90169477608a8152a3b70fac8ecc35d0779469616a91a4a3af1f3424087faa3ab1c3421751d3858a46ea234c36f08d2109a8e8c7450f9e14a435c51cf84be1eac34851cd86ba253a8e5c6f9084147262838fc117c5446e1b784692235471e3db894ea38b0b2c18251c385960ca28e0cb19237f1f3424591bd8e961fea8ddc187083d46e612f8384a34f12041b787cd234e1fea8dbc5cd0c5546d627b8692a36709b41d451b188860da48b751af8f8e46728c7c443231d255616a903712aa1e4c0d9842e9f870d8422f8fc2a35b40f438b4781913a) (ReplayFast.packedGroup 6 0x103c1d354478ca6035410c54458d4e4b4c137447f86de11fc21750438e9a410aa21c2d5090610baa20c351287f1ca43b7500785aa401aa1ec11102a550ee3269110a3af1ca416783008903475c3868480a8731d0416583430e520c948078300a86f0b2c3948716a86b3f0492985510a5542062e19080a82b08e423b84d0a5370d7c21b929a8d231eac45688ab2166224434887e107092ebe3638baea78f0af4a0a432b83b60caa911c55924450e760bc839ca6631bfc998500b82ca402a940c1672501238e31e88e2a3231fa48c842db8fe20b6a272c05509c9259e2b28966a73f043c9cf538181c24f1a461c53b118549c604b9380a33b0afc938513f8f8e46724b1c63f12c522c631f88b0a24317348904fbb8f5244fa7cdcf9b1f75403601b900c92bb0ab44ae542b86c250aa9fdc16727f5422e028908aa6eb059c9ba538381c24e0a9c2c0e127094dee2a1937aa6ef058c9bb40b581c202d299cc29926714d761f4935ca8670594092527f853e49fa948c2a3252149be2ae926e846b193c11a42378ca608da7e1c63f1f85209e33e8826849319fc12448258cfe2092a18c5550c4d136e33e84daa83705dca0d53b585724ed2a04c55128114ffe15c93fea48b0ae4922542f857e4eca9d8c2b327614d962aa84fea3f70a648fd52978e364a5a9a5c6ff269508261049364a4e705e493949578e6e255a95ac727256948f62a6923ca3f30ad48fc520782ea481a7f0c6471fc1252e3de894a928b05744a249438f7a250a495c2bb12554b6e2a592daa5fb155497e52638f92498a8b9c7af22e5454e2a591529ff701047fd542d8e9a0354196542b858a118420c542983aa0764704448189024ada9f6c36d27d9509e45788190c5d3fbe0b48feea38b0d0c8e25425a74e1ae2285c50b1fad508e836841ea84318b440b87f6a83f1f4435f50599f820a4c82c507f857641faa0ec2b504dd506e2ff8154a83315140768814a82f15643135415a0ee1b8a9dac5572769504e10091149213178ca0989090c41504e2f1857d0a215046045808505e247e401380bea35309bc8d48270a81f022c042874106b150361238262a8170b5c18f9106a8131ad4296540781ea16541049114a80b1c0c2d254038e9a168aa00c55724454ffe34e827289f31ca43b6400780762304410800709f14ff638687150b514fee1c08128a7f312ec11653f7839e4d7a9fac22d10be222c19953f38dfa1c3418053f19116217a9f7c0fb017d3f7e15e8fde814f029c0528716a497091c9259366a7db0dac0185321a642089226ec4dd26c1422e0b9908aa2e31fc48b853eb8e96123c3fd4ff9a2663fe45ccc199032e40ba5cac5630ae52a0e34286830f321e3c3058a7d8a9a14b2538cb9514fa29c431a8a82972b2e645ca863d177d2e66321863917310cae06e883701910c8e195870d06454fa63288b08a7cf0dbc89253e5869641d29f1c73b0d714f8612f8f2ea473041c91c53df8a7e13642be83caa48f057492353dd8c0a054a9edc175079205429ecc4ff274e137c2cf53d7a1224e8a9eac7270d4149ee06b857924f54e2e295938b0a5d4f4e04880db01654e862be93a0a7a3091c13e53cf807614fc41153cd803e005c0bd85590119402680480b2a797153c04653c9806a03ac0af81cd00924f0a9e3c1e727054c061069300a78b234c03753c390464f0642f8224a77f072c11253bd81264e92852c09301ce42949d2430990b2089217fc2ff0e0a0c229ddc23d03054ee69338514a76f1f4437048c38bb2136492888c309f94ed634e86e0a767060420653b18d6a0a5296cd2d90449425684a822aa75f154429753ad84de4b8c13953ab83024ea62ae8626a74f13742a584fea74b039c2b880b2a747024c05953a18a7214429cfc15f039a42a409d5341857e023291cc15d24724d02203c2b1080d4e760fa91dca737024406d80c687b3060420743d387a60f643cf53998a9e14aa1e5c5ed0a210f061e583c10f3d4e5e241922ca72b0ae47f55321a64221624ccc999132e02329c9c7490ffd4e4615f8410a4af013492b439b802a0074046438d87360e343cf5387840a4e1a921d09124854e3e26f8500a71b0afc370439d825e0e3c1ce879ea7171d1435d523f82ca48fa9c4c09d013e1c5a9c3c5f90b2d4e162c181dd018d49262ab9248a5ab0ab496a53838afe031a9c0c1e101894dfe041808b017e00a427f537d83c248329bdc4d90d5a144a05ac0910ae202d297fc72925fd165e0bb91dc8b1b16342cb8716a17f1d342cf46578cae42fa2cec727217116662cc859d0e2d0c6618783190e2d4de610291dca6ef17a409d537582120e040915373810e022435a86e2a67f0a7499f53718aa21ad487d536f8d36403a9b6c15f021e073485481389fdf04947f78620a6d7180408c8152a6d3045484e53678532091c13253658b36445291dc15d020e079491d5141a28218ba805c225201604929b1c54b0b36454a7efc1011fbd4d862a984fea6bf025c062535da6ae127c691535b8bd231d29acc921125933c66788cf5096a342a678c4ab095e33c29abc4ab0932343a9aac0a1205d4d4e8fb8d3ca6971c449a5535180a2014c915534f81a202a2621c45f14c530ee61d8cc91a160e0c621534d81ba30ba9a5c30724520c129a4c75719714d1e61c816919794d164648512975f1b145d740b78ae2))) (q (q (ReplayFast.packedGroup 6 0x18940a2812d080a060aaaec64f046a19d4311907692c3284c508955907d2101420190810e820d2c82587710d82510455b87bb0f4a1c9c5e78b7b0cf24044aa390b3172e258432587e70c2e19d2aadc34b282955661a584d4a95719e427b94aaaaaf064c0688218aaab11dca2355538a0e1832aa8c17102a947661f791d8a23b462c31c911d11f54a5e3d28679252d13fe39387af09fd553e44e83bcaa9b1d1c95c554b8e761f3c36886b8aa471e94a91549d84f21f3c36890baa3171eec30d863923154c1e1b087eb030e524ca4e930682b3045c0ac55498e521daaaa3c7391fc252044b855178e76545aaa2c6392a6152563d29494aa870aec7ff55418a4613a2a6cc7270da25362a9fc61b11f154f619f9298a8d31f2c7f15297a8d24a5aa9dc89907755366a6c86bc8453191489f4227844e018c11455398e4e42daa9bc7272a6b1b4485b55178e4e545a94cc2cb25314c1e9838420a9031fb416285632901448e3d29122aa6718fca98c45f06c21fb42e68187292618c44a8c6f90dea3f744a8465d8e9219743ff549388be0d840c39492aa5f1b1435746fb8e461bea866d0cd21e9535e3e894d6aa5b0cbc1f484d2a6330d7c162825f083e4c641c4552b88c64a6a825c34b209554a64b687f6a04f11cc8135527929e243c314505d8bba41743145525a0861c54194552389ee4ac480855218fd219ec39a9136aa3f0304196551d914e247aa8dc36707f20f7a705c1dd1c1554660d984d0890310fc24055178da21daaa8ac4010476134aa89c44b06a21342a88c34b0645543e06a821aaa1b1c9c34f550b8d86252aa84c7290609541e36191cea9cb10fca7246b38e6a1acaa82c44907f2133a974c2a725d1540e80981c8a5130b2c19f9288a9471e1c3408ffb074542f63e6847521790dc61b894a2a9971b04a6585daa8c3227448144ffa8c213faa80c5530b3d50f60b8943ca84b1ceca12426d8e5609b2a7fc6d123a13f662448fd8a9fb18dc8a654258da2509434f441b88aa106aa7dc63b21b553e62838fc0929b1fb4454894ca9ef1f4485d50038912400a40bc81720e141163a09044a86f1d04a1b54f58c1e18342e8852ca94f19ec2b394a6a9e71fbc3a590448cb7196c3fe494d8efa2532a78c19523c944961b48443224953be2a98504a9db061ca3551f3820e05748f95125890a4492951c7bb254553ae1b3812d07fa0e92a74c7430d71539e2aa8504891f1f2c3a5848e8d430b1421a84550d41123e32d848ea9371734a4d54618086010435344ffa8c213faa72c1950851538e3a5848f891e20027ddc5cd1f7552562e594948be3172c2f854e18cf61cdc2b38940a9bf0864809949fa4320722934c4892511471e3689252a28319ec8e3426d84da49a4a4f9140a9bb048c408884285b71f4c16d54db82ea416a8c7c195231d53669d3869ea9af1d1435c477d8dee1df420c4829901620a2897c369225d2e5627b8b94a9ab120c21554d386d2510aa68c483288d52f627b94bca97752ec2ef54cf8c6a436aa66c05300aa1afa43cc27d10f2213aa65c4eb0d4553260c294a4a98f061431545b391d216caa62d46b03a63f1aa61c0c72983425c11250098126038c80451f3a3e604e296cc10902ca4b6248bc649122e239aa5fc18728ed106e0c3946b20da106a871d0e30d2552f62ef91e32977047405581c8a9731fb41b090630f8e3f72a5bc48923c152d67e08be6a96724c44ab54b18196040aa57c7b70d5d4aa695491e2a95b0ff40968147030552ae2ed88f7117552a633d87371281529e39b881aa94b193c0a78216a9470dcc01851998b964662a4bc7a5292d4a5e27b9296a9430a4c1ef549f89d604742ef5423a84651aaa4ec8ab0c5e1bd44a7549ba92651aaa4cc61b1791525e33d87b72899525630d85dca9271fb44878915129e419437b842092d7061c4b554858a1e238c4ab4fc58fda061c2b294849d0f3cac6fc81ef1d0d3ef6020803d05fd122e3a5848b1f791a862e681870aca509c7e244ffa4d213fc350549189c213fa2f8c7b90be113fe2ab84fea91f00b40cf51b394ba10d452451418f5e46ca640c7eb190245028e6c7bb239952369d386a2a91705d49c854898a4e2f9aa43c0f9017d521680e946aa907186c5e54eb79e063adc0f28e76a9031c944a0547f9d0607bc6fa547d9bde39ec0f78f14a7b704549ed44df89be15baa3dc4ab285350a475181dd1b9950a60ec81d51c1d372e6e58f0f1cf207bc6f64dcba8523a840ee8dcaa8f33ae478781e51cf136ee7108e3903de36ea8b5cd931ade07bc6bd4441888245aaa3bc5cd0c7a159c31854758c7a3f1a6e4c1dd1b91512e1f8944aa8e70b542154ec79ee2074c763547197ba1b0c5f1546f912e0ef2a33c7a909ee519ca35c5cd28d551b63528be0a21b42cc46c910ca8d71594317546990ce247aa33d2ad0d25519626f8502a8c70aec207471b8f521c6c36385cd09ee159434792ad0c5d51861338030a7cf11f49f3545f89be13fa803c483200d517603788ef0b65516e0bd812ea8b301542938030a7c310e49f05457a03a18baa2ac17702a54a261499288a3c31f448f04bdb8d8a2f6a564c3f307e22b222eac051009e086a273c4e70ba9514e192905f065924f649e8294a8a3400484e8614a5a74b4c371869ea89f189c0bb818107b951363f585cd1299512e1f98ac6a893) (ReplayFast.packedGroup 6 0x2a445238a43048219d4968c7af0892090423b94152aae133c96891131fbe02fc2a986a507320722a9ec4492a795366abf943b2a66536453d557f845255e2abec75519e555e65b6880717d11bde4878915129e419437b841eaa8f1f247f154d98f4a1eecaa3880729b1551eaa38639151d55a632687cb1fe555865ad880717a955563c083bca35f18cc8d7554b85720e82aa3ca8f2a622f52a99c65524b553a621b8ac09fe71fe47f987fca9b35514530542b811250aa8abc7c922c653a431991568c5f1734a67862f030a456c5d1423b889208ecaa554bb81aa3f6aa15c0810b8d4c1e33c8721129e235c9835421858a508a32dc7cb08f6196a983d4ab09ee185c977c573253316ac33a496188be4c1a1f2c729286e0b2c867834321421dac3b7896107c940e63269038a3e3041c8f848ad8f9e22b227cc34309f1250e1a19298915322a48188942a3971ca48d6c74125dd467e39f91ac95a7058c56951898cfa46224a1d1cb0c611be612593fe8aef52ec2bb46918e52434a114c80504522d6c34882310df11a46402822916b61a4437cca6116a21eec3d295328d2320141148b51100a08a45ad880316d61eec1b087ed0f4a173434885bd0ca619d430b8b4129562d8c2ce92b50d822da4a4b892d1286035428385a08d232d6c2308b490e7218ec88f8b408453200c37c919f151e2ee434887bb08261e94a998228a33f0d843dd846110061be48cf511fa23e1fda8cfcbd5170e2ee43d285cd2936061440b915b1741205eaba863b102d1be61208691075a1be41a8872909aa434cabc8741059655841828301080a1dd69168327201e545c7f2414580a2051484046f9a33e1a4412095792ab21dd423087bb06c250aca6c86330c960d2c86987270df2061c5338a7514f653f454446f988421bcc37c9420a9b309041a585bd24de55a28cfc691048255e4aac83e90eea11843dd942b233e1e94a998a6f14ce55d431d911ea4df16f433a84d521a61dc4381926ea38704dc55a519f88c20d84aaa8a7516e22e34559896f2a8e4a6c44c86790cf62b941dd8bb3176e09e43d7873b29b125d6540813717791dd6abc87750b7a22ac1b087ed285625d40c38a750f4a17348cf87c50cf22a3495a8a8892eb22bc40c897516e229d42b2863f0c5925d63dd87a52a6651ac5334775a0ca25d423087bb238650acaaa87752aea54cc537526fa2d20afc937557ba432521c2b685a4aaf31a44aad555594ea3f845c6554b880a5562a94c63f1f8618b2a46c405210150ae348841304522eb28e1c4610f7622ac8328975233e2eb4aba8b8ca33f1a443dd83610fda104c3d282290b9a253a8c1c0d508ee0cfc3a691c2a2eb19145de515b8472555289ec34b21df11dc86f50dd8a0e250a80dd06512ea22bc40c85cf0c6e1fdc37886309a870d0c8694cad8e820c9a37ac47706491a4634886f5100a11245a84127a2ea049a348c6f50d2220145a8844b15651a4637a843108c20d8420982dd2856113c4018bb920ca25d4455889911221eec57283ef0f4e0e1c34883bd020e05749238bb3107e1c9c4248cad171a16f48254cadaae63f8409d4b9f8d8a255a37ac8050dea10c43d284610f760d84209880316d62d6c2e69533129a29844ad896d2aea2d245cf844d0dea10c43d287bb16b654cc530846106c217344a6896d2aea2d24329880316d616f43f68aa9046250ac33a8b411156185c8a094ab180f2da495a8b62973f194c2de87bb089e2b64118872907de19d489e90b896ab22e43ef915a95630d0c86e48ad8a5218523bec64116a91a4612f87230d211bd622486f50862112c3d284610f760d843f6877d0b9a2534401889712da2bd455f83ef25360eec455957504f2253c8a08ba10dda2f8c3fb87450c6e2f24294919e8efb200c5ea46f58896112421887a508c21eec120877d0dea460ca158185156e54ccaaa8a488deb10c4120877d0e7e16f43d284610f760d843f688ab115e4194479881912ea22b42e69533129e19e437a86ed0fee18cc31b86750c2e071c2ee85db0c5e2ac425f90d30e061c9c2cf90ef0a522f0a558ccad1a86301c0b28571201122b645588910b7a2ba455b83ef070a097cab18bce8efb1e9423087bb06c222b4a15901b0efa2adc55886f3289a18eca9448ad8f4a11843dd83610fda22ac832889112ea22b42e6894f228219e437687f70c7641e45708b9f173a0fbc1c286d12a961c9c12a948c915b41944ba88ab1132224445687a508c21eec1b08ae9172e2adc1f78387070a1ce47f083bd07760a6412b87f70c8225145bd8851290221ecabbc67b04fd55d639c863b0fed55ce39c86410fed55c6076881caadf0b2c193556d90062bd2ab5c7cf0e8e1aeaab4c771275619d2ab3c24109a1559612084d485e70bb41798716a27b1b0489e5295a0224a543f355638e4e412aab0c2cb1f7a1ca43a0904b216e0c048508960845308a4596555f867e50524b0c2b9210108a61148960aa9f09e428386c12a771cec35e496195d2200c5ea87a50f760fbc23083610e820d2caad8a8112c22adc39482cb21a60c145cb922d1fc20c9c4b782792a7525862308361253610dc4559065112225d41c28fe104be2e5c5e7872721a508a64018bd512c22ef4120955f08c20d843dd81370452556448183e92a9d258612089612abf556c540435586aa4204aae41838482)) (q (ReplayFast.packedGroup 6 0x4e5c312812f039132ee4088857031932de16a819529a92e2633192b496ef1ca46a14b55837219d25a1c5cf0c6a41c259ec22902662eea4a0c56512812ac614c924a940f1c8ca834a038f36528a4bbc7f1208925d604b938092cf037c938495b8f7e55ca4a6c4712511250e3d491b48d671ef4359493988da5392457c7a92021202639191ce8e3b157489845a787d2169a366c29f24f51af622591aa8d3f0d0c3a091011a1a342c11e83e48c5f1b0436186b917cd132e11784ca8aeb1c8c8e7825f21a1146e32a90488147028c26f44f389aa1dbc201948c899b112c8d041838e963f220a2c34b099904ce0c1814509e61cf47e48241207204cc28d8bbc828b060c279813320722ef45ad83f12a662a044ba814489e704cc0c184f3287609045de95330a372a044ba814507d20fbc23c918d15d1051622f85cb0f4a1eec1b08145077a19ec44d8bd3120246bc8b144f382665582276cb57100e2f220c1c22902662f5a0a2c3610fda172c09b9554826704cc0a2873d0306124c3a785cd0f4a08a43dd82411f92202449c886312c2089c27683e907de29342248479099d13b63dd87a50b9a40e439e8fc909e6124c3a78229101225dc1b087ed09da443c3198fc7121e253c3308cba89e72de4aa28a6689db1e943dd861f0c3629ec5038b791406117c2764145826608a43dd85cd0f4a25845488183028a0fbc57b83558892556a0a2c145026608a43f683610f7617345c5813517c21c9c0c187a512c22a44117835508a2544c560834b216e0b14392951721a61b045f38ba30fce529c4ac435584521fb41b087bb0b9a2e2c09a8be10e4e0d545e584f32a6a2f9a279c2290f761e942e68b8b12c22a442b283610fda1f14487862e86ab124c3a78229101225dc3f683610f7617345c5813517c21e944b08a91148e29045228a430bc213b40ad83552a2e2f9c33d94971176225c47b83bd02ba17720a2c183092604cc3a78229101225dc3f683610f7617345c5813517c21c9c3d28961152208bc5208a451486185c3f1861f0c362f2c327867509da114485b955b0db206cc0a2821689db21242e6896106c2526c0c5818902760ef444b9189289904d63d28134877711dc81941838266060c2e687a50f760d843f69039077625842768a6114f60fc430d94ab15121c9c27986331f8e243c47e892322821f9c54686c122ad13ce30d8a6107e21cf42e687a50f760d848b18a8d0cf6525ca5c895b14922ac43f344edaa66060a1ddc7a50f762de4aa2953314cd060e3d282290f760d841dd845f03050eee09985cd0f4a08a43dd83610fda2db45488b8b07e2114c27686330c9e3f1c5e5890f0c36226447e892322820eec2f787e72a9e2f9a276c229171615941188b6d026617343d287bb06c21fb49838be10e4e13cc5e584ed1582418ca5c88af0cf620645f394cf0da242e45d144ed845213cc5e5861b02661c9c3d287bb06c22db422983f10b9a13b457b8433129a256c3f386c1235913ce1148b6d08a60fc409985cd0f4a1eec1b087ed09e62b0483188ab113245041dd949d17cd13ce099872704522e2c3d287bb06c22db4229949b030a0fc42e68413075a13b457b8433129a225c496895b077a04c410a8217242e1d041a18ba30ed6545c3608be70fce1cdc30b95530d5d13b62268942826b19e4a5584f70e422d52099c7a504521eec1b08413075a04cc0e5845f2a62061caa28633293604d4887822902661eec3d2845f06c2060e0c3949b171504d609a9569167a201c5bb41359686201c5c44133826653642e687a50f760d843f6953314ce2a3c2b2943b14f6186c88786330ca218a4537890f0b5e253c33086631abd04ce2e687a504521eec1b087ed148a29045f48a911716159438e813307de04d4319864f0ca63f1c5e58ba31222243c30d85af0e6623844798923129e44844b38589292a1f9c33e867f09e6024406d8121023e1b347eb4135826608a4a6c8be917162a44120836103062f2c09a8ac1058a10dca1181850aca11dc317915b043224445d180c111c216bc39986350b1104d6a6c8229026a2a420c1c13307de0de411494d917d22e2c38e8565152229045228241092617343d287bb06c21fb423b813515820b1421b9423030a062c0c4915b0432085c5d180cb0b5e1ccc89b867b0cfa19fc5f3880b10b2089c6518cb724fa171c2ad956a826b112caaf4133a9b208a45f487ed06c217343dd8b8b252e2f8438e85651522290452287a515ee060c5e5861b2a7a2b0428d86330ca63f1c8908ba31222243c27685af11b223cc47e894f0aea5254829867f015a04cc09a94dc8a370eb4a6c82291486291c5f487ed06c217343dd8b8b252e2f84a9e81831796186c3d784490aca2a4412087a50d3e114426784d107d210141a4862f2aae560448780bf11e6248c8a094950bb61f9c5f3811d09d61b043a381c90d4a064413381550062086c28d83130d791a7ea6c822917d2060c1b087bb17162f2c2248565152209043d2949b030a11dc31784cf042e243c1f492a0830708a43f683610b9a1eec5c5929717c21ebc2248a91148e290c12083ad0c9e060ca9e957f08a213441a491130c4619d49688fdf0b7215342a986a50c1a553434f8fe528261bf4382832caaff2a440c1864f08921fb42e68b8b252e2f845238a430f4a526c0c2957f0c4656068899414aaff) (q (ReplayFast.packedGroup 6 0x2a6c11d8721058a1ce47e28b0ea18f46841a591ac847709044dc89b704762c345849081218d05168d091ad069646840a283e91f4d05168bf91a1235a328c0a282290f6a1e843c191af236a1ceca668fa707f2100c20289b7160e42043b886c12529473e7b08b06a36b08a48c68b14a35f1ed436187350fce47f43fb51ad994646840a282290f06200c58c91ad12e224c48d78be32a1609e4238951aa35f468440182291f5a2c628d6c7b50fee1cd47d68be2a35708a452b8f6123410516218822908a2118c4018a57151e0fe40a251a1a342115c2318a60a343328c8bf82290f6a20145308b03234246ac48f88af168146ae48589690fee1bc45ad81870b9a18c28d0c6c10d86494c5b4517fa2fe2ca41148b0b100a3d845a8518d87f23e9a8c4c803177145fe8b39157900a2d428a7d16714b9132e23b84ca9f7b11cc86f47af8f5e1e243c387850f061ca41a88fbd09aa0e34201840521ca4fcc84085c30ed6533437044f386961dc2223c72906a2111c27951318f8e5512875c6e10ee1177e2e684f70bbd439639493f30edd43463c487830c9e1852844c6530b4141f62219006a0c713dc9548942a08b1f0440b503388ea3202813c7ed06c204dc3e3914ea0231f0ca424fcf8202171a7e4d4b312210eee2e694bc872f08e423b839707753ebe1a5844909a1343623d8d0c9f5b0fe4238878b0f0652827d5c22f2a093ea63b187169f4f1124ab24f89847211cca824f738482133a214c43b08513d862388c80872f0e5c83e4f4787f2409a6d7c80317b9357e2438d0d8caa1ff265dc6550919328e3d78ca317c232ec8df8b1299771ebc5d98ca317c21e0c09990371661328e3d78ca31a1a1ebc5d9878b089211c465d4d43962604cc5984d1da062531a686c7af17661e2c4028b630892320465dcb130266457c5984ca3900a2d8a640c2412a092ed65d886c317693106a49863097ff3f1c956894292f71d242cf492b8a9e14ba472c3f10779213608a869f8142067a32cc89d11c918662ad9340891b123492a45238b7a19d2052c14f0fa619643a680d509123f6410d86190a460a34143869f24064af430780a50a3a1e74194893707c11a7e0bf808d0a9e15642d04523891219648128613285a148c16b83708c3303543a680ff01fa54922eac5af0c7a3b822c6c51d0b410e2e14c908885ef213443b925e8433024406241298976129c25984b9043e124c7b98f931f3a0e2c0e5812901b203e40798daf1c26086404881ab1cbe05949904129843e17540e582bb05ee3eac075858d1f5a05b4112885b1082483c72f869f02520de420881750c3104a609481230bb2041c7d38ea9008642b234fcfab039603ac9078e5f011210441bc92d917fd163615d897b03023eac075821f0baa072c15d803702ca089442c885d10be20cc2c6869f19023e9c29f892b0aba153c7d78fa924ae0a9414f8f471ec20e4c17792d49257023402083131e8e3d8414c804b10451a7e2ea81cb1c26086c06490e50a9e17f4046801b0a55163642c88330302072c15d857901aa384c2d080c70a9e0244046803d1b5d0bde10f85d503960aec6a58d490d3e24ac1ac8daf05960b7417b80e318823eb42ac8fff1cbe0594112885b212202c40488e130b1a171a620c0e30396352c6a4816d2156089476f885b0356424472f80b10122384c100858d18823aa234fc21f0baa072c3b38faf0d3e1f7c7d6497ba41e397a34fc7671f5e1d9415d855920fe3ffc0218041006600f472f8fa70d463d1c6d781650d1a150c4bd82a501c64f0a1c5c38b100a1a7a1c5c4a7092612e47c984bb1ee60aec20784a709663e7425c8f93092612ec7b9905b07263d1c1c5839706f20aec9078e5f038e36bc0718bff075a059401b8d4b1a9204249b681231d52210c1e883cd251a054c3cf8f610c1217dc02582991f523eb429d882299031554021804f01e641fa30ccea902b6087c0e5821b01aa0c4c7b086191882038c90c8dae9883041c112900b10b217644248fa702764ddc2f091531f5118660838049006e0bd41778daf1e8e038c14c82252016216442e88491042186409d4bff83663b7a34fc4a709723e4c0c081751d52020425d8f731a9635242598f9d043e124c8858a9103aa07347098edf061e445433a85bd0b1a0bdc36e4387888a32da093c1690212049a09ac8af09ee4aa2056cb6d0d3e0eb42048b3d15ee55e45eb87eb1672111456084310d4e0d745228a410f4a0fc43dd81b3038e07140df8b8b0aca04d43928c8117c21c9c1c3867b0cfa19fc6208ca317fe2f9c08f80ad0da24ad465d8d1d0cc619b40e987df1f310e1e2b287eb06ba1e941f887bb254647348bf888f11aa23c44ac890f04aa0e1c7e386330f8a532c3f347c58c2e176497746a78b9a2f5a34fcb6d15ee0d7459e8b392af2201c1d6840907e21eec5eb90f30b9a2e2c09a8be10e4e1a9c5bb87c522661a7c1a190eb096212cc77b47c597461c9c5eb8b8b0b9a43cc57b835d0f4a1eec3c587930f3a0ddca128be7292e1f1444b890f28d63f1ca3a94cf030a18cc5488bcb1f963434228929e8d4f2cf459c8bd7171615942e690f306ba29045b687a507e21eec56084390e4a34248bf91cd2546095412d88d7121e223ca358fc7070e0614090916f0f161a9c27593a723c615cc7c480af1f9d242629d89089a1b08c40ca82150c1e) (ReplayFast.packedGroup 6 0x403c66c93eb06fa112c69e533188e255e2983c6810d061b6c983957908922bda983d3d92af21e6c3c38af707464c1c134833f0e2255e42348b391a7a4f649a89331193210542388d4ca60f4f643cd95790f1e280c98353d9aaf20fe457b8be92af22f6c34186810db60fe49ec844b25ee336434093eaa7b31a0c34095790db62fa45ed83f925ee336438884691a7a47dc9ec93eb97c2097c56053d99a7a1c4437f8301060e291c59c84c325da353420a8c98a79700e415190a29ff31c1c387879b0dfe3fe29cbcc3f0bb233e23e2c6830d0a1f129cac1a708592f6e36386810d062f6a678c78f0f360c5c18983de895333c46548ca509523282177c6810d0e0bbc9c0c2b504e14d26661934919414de61af87ab058a097c87a888307094d560e38302a6834a4c05d902ea64304549aa530788e20f7a977c5fd0b3d43de34086830db533de6878cf7096a32ba82cc7d320b253c48f282d50e820d2c19290f7050e501c88a904b0ee2021493652d18ede4b162ad90dc95e72f9c3618be095df2bbc3618af2a57b1c14386876aa553038c950c165044543de3a090f6967715942b38b3aa10b1564842529f8dfa501294bc19508fd4a5640289caa513155c9ec527d8f061e248e2527b80e601dc31347438e861f24a6652718a9e15642cf525fa086453ca5d524b8ca2442a8fec0412729473e2a792e10bfa00b429550cb8f82116c86551c580a2015430a51b58f26514288bd117018d46be04894c2a35b0ed41405195822246528d5c055279510a61b48428a34309e4a8f505986de0a4c8f291e120b20f7c0ba9378a0371efc80d517f8c9a1ff28aec567168643042c546f3839e384a210c6370b9e406c454842112da1bcc3fb514f8a9a14ba8a3c47920f540863e19020a24b1ef43fb42918522507a891c5cd22b9197623d865ca1bb1a0c34086e08df719e43f682c50df5420e15f840ca04f0ae413842d986ea0b642175023828a0ea41d282b722f51dde48589690c5a18ac37887770fed408639b90209f5b06548ac4f47813600c2359c6b3125e162a46ec4630c8e1fda205c7370a1e19ec432840b2046237496289569a1b0514020803f074d328e0a2807d008200fc03d94488f430d9c7a3468f88ea4952317cb150a1e2c220a2c68f028a124c8414145828a1e0c81b81450f0634343178fad0b96186c65186790f423fcc31990dd15022cb48138b0ea1bb08ec58381331645343631781450f06343428d86551abe123486e4d0d828a1e0c68650dd9f8a201c8634b678d8e1b0c5b34fad8d1e18bc0a2878328763eb2620cc411619431e58c8133166d420e31781450f0640dc7f18fc5963e04cc5814fad961a40dc620c13316552e561508333111221b4410800504c10e2e025838a8d1f46fc0a244f589ea1b2434748d78b9e061c318462f8f0605147f1862f27d61e845ca8b8d11ae1eec1d68bad0ace2ca453a81870c7a55a45d4921518812e563c1909f0289235e8df8b0a8c5f44940a2c1450c5e2eea3e2c5510a5918be0a28bd7028a1f14548862f19462e2c457891f121651aca7688d7030a061c8978b3892431ca48e248d785aa2ce23e2c62f028a328c3d08bd70b9a2e2c39088af0aca08ec49386332212236c47b85df04621f12456c7b9228d1a9e59c8133163518be3c18ca3028a1b1c5f486c10d862f9c85d873b17761a9c5c587690ee21c0c18988ad1746235c31788f9979618d45eb462f91ae1e0c651814517761b0c5f3862f0d8e2fa439d86c1171642ec353877106261da438188ad17460abc5218a470a422f5c31e8a91046a420a46bcca3028a2eec5c5823b17ad22b68e885a5179618cc30d87b911f11a9e65181450d8e2fa4651814517762e2c39085bd174616ac5ca88d711e6231ca9181450d4e2eea317c6c30d8e2fa45f3873b0c5d107623a906a872f107459a4145828a0e5c31f88ad12590e5e40288ad072e2982456c397115a3d840a2863f14ae08a48a748ad9ec2459c3d7cb2d04522c3a1cbc1451f5a18ec49082290c66200c4028fc5072e2c2458189b9136e2c6411c87ae872f45fc0a2863b0b9a18cc65187a10f161e247a38397029e2d244568b4116d21b0c8844fc5900a05147d68637124208a45ab8f8916193eb64908229161e20147c48b5a924324845969167125b20145ad4921a0fa45fc0a286370c7617343198ca30f421e243c18b2716562c8c4908b350d86448c884891f0c2e247486e860a92431e843c491d1257e1b0430b91088f5f16f4aae844924dd1dfe06785a08aef1cfc2cf42e985d6039417444f3964e08a4584441d84522c5220ccb1904522cda1cbc617129105161cb814522ad0e5e0a28ca3100a10620a2c41d072e051220ec80319462f545dc823b170d05160a2917f19461074596823b164510768b3880522fe328c20ccb4116b608ee7e38fbb12221f7c85988ae828b4684114917f0f6a328c3c1814514ae11c47d6951b151a09e436187350d6224b4490912314cd05161148ca3048211240a286c10d8e10647b0823a88330fe42018405137226dc58c908109e508eeaac8b18828b11248bf824108c605143da8ca30f4208ec39084f7115e247c4938969114e236c47b87f70de61bc420e8419030a1dfc2bb423b8452473a0a2d0c722fe051430d8617235a46ac8d084310452328c33c82411f4e1ebc1fc8403239e))))) (q (q (q (ReplayFast.packedGroup 6 0x525e3c38ae70f360e8c5b284ca8deb1c1c38886f4a8932b9c3cd8787074a0e548ca8a9115ce0e5434187870f360e8c7f2934f95ce315c0c38bd6a6832b9c38886ff067e4d041824c5798fa315c1da8c82a6831e6c6868787268127461ca86831fca1c1c38886810d0e01d402789d104e20cfc1934b99872a1a0c3c38ae70f360e8c7f287070e221a043438493173201d40278271064e319e1a1957897331e6c3888b99085a2ce45cc843515ce1e6c6868787252640bc1ca868307463f941d2870f0e221bfc56080bb1eae0c149a78317232a343c67183b518cd2e66573879b1a1a1e1c1d28113205e124c1ca868307463f9405083950e0e1c445cc9448a80b1a0c5f35353a32a47da983c3eb04be33228fbcc65076a3382573d1f7260e1a04a4b8ae7280a48a49a98cd8a80b5014983949723ee2b9c3cd8787067e2d941d48cd9296634f2353c6a717752b9e98394970dfe2b9c383876b17d219b497c5497a3ee4c1c37f8bdba16e2f6a573d307292e2f6c340868515ce140c6ab4ae7a60e525c5ed8d6b15ce4c9462a85d917752b9e983949717b635ac38886ff280a2b9ca5c81c3060d52e6a5c9405872a526c8fb87070e221314a0254b9a60e525c5ed8cd91ad634f457394b395820b9c0e18c14a92f4c1c8fb86ff216d47de98383950d021a148fb9579292e022428054a38c9e46525efd4a319692f6e5ed8bdea95714f429d8d6aa947327c3568cc2a93b150c2a48d52a9371a0c34392d699a7353c3468cd2a7b3302c60885d917e147de9ec91f6a92f1c1c37f94630ed547de98386ff2af21c1c3b582bb072a0f6498386ff2af21c1c3b582bb072a1da49308d570d061a146b5840f217205e40ba852d18aa31d49868d5d0bb217a45d54ae79a7a1e6c3c383a923ee31542ec8ae6a6074c0c61c4be58bb231525efc68117be1a0c3618be4a6274c4c661548d896212cc650419d833606748175449832612441965397a72e3402a02c4bd06494fae388879b29394d4e19f9352a6a312cc69153238e0e1c4437f834d26460c9a98fc6810d06156c98f53078d061a0436d82bf258a0e543708089081e1bfc82552fd9012547494d52b78aba2dca87bc7070dfe1dac3b792f31ff30afc9624b73857a43725b2c6810d0e4e0256bccd517f215c4668439595ae0e545b64aab8c362d4a1cad2b7072a0afc87b86ff258a412a1cacad7256e4f6487b839516da0fe49a88b731a790e5695b90f725fa4d4498390f7256e4bf49a88ad727b20e5497b8cd90d022d9456d825f1556274401f8ff8a6a31c1c37f84c50ed54c1e95b92fd072a070498352fd95ae4adc9ec90f70d024bf497b8cd926a64d445b65353a7d62bda9a8c7110dfe0d4418052fd95ae4adc1fc8b6c96e74bdc8fb8af695af4bf45238ad709264adc9ec90f70e0e1a0437f86870ed61da415d91f916e60ff40bc8af705ea4d4a97ecad709264adc87b879b0d021a1c3c3931b25fa47e40e181c707514bf615f948c85eb0bd40d7920fa3ca113a56bc6870d024adc24991a5260e0fec56b82710726248487b4ad7a56e124c8d2930707f64f64340868326a22b5c90792fd0dc24b142ab8ac116722e2c21a93f3980a349c2b88d2ea5fb305466c8d3d05ce2b0256bd2b70926469498390f70f361e1c1d48ad70e0e1bfc341878725fa4674336876895af2b5c9aac6810d0a140a56bc493234a4c1c95b83fd07f64f6487b8ad7258a31546b58d570bb227ec5b9ca4321012b5e24991a5260e4adc1fd90f70e0e1a0437f86830ede1da43708b3900ee01fc0d9935507922b5c22a84a716e608c454853558f1e1e643cd87950f0e4414189831707cd4d4624991a5260e1c4437f844d060d2b5e6a38ad717754c1e95b90f70e221bfc97b9307089e528a5b9d2b727b21a043418cc317ee30e415f86e10aae15742ad8cb3260632e42b88b72a64703d43b752d197ee32841718c9aa56f4adc99192f325a1346e6298d1b0702335a968d2d1292e4adc99193f30f361e1ca0293509837315c60d81d518ed4d46a4b92d1256e4c8c9f987110dfe4d54a4b89cf256e4c8c9f993512892113a9f9c4a916d94c8e95b949726462db49f98ca5095a32a29f9c4b327e54c8e87b8343292e4b449a8879b0f0e46942278d0d074e06ac09581c119e23d5a95bd49725a243dca4d8343256e06dc0d291e4836f1e6c3c3844f036e0e9a95bd0f729364c8c1a18311292e4b44388879b0f0e0e8c95b94a38d022db45608af7167210d49f58ccca6474b443cd90f7292e526c3c783df27b24d449158173068e528c07e83ad068633c49f38a43011a420499194a795822ce421a8b6ca64714d49918d3d199a342c6708c291a5e157401c82a3048e09f40708d3310e605bc40a54a38f361e1c0dd81b7074e11f4998844ea93b2e64216549ba1ee1c1c37f86710edd525e12090f7292b11c483d52d1a1ee1a0434392d1056a0d0c13853f38972342a968d0f70e0e1bfc9f982b925a1523638386ff25a10cee15380e90675421e340868700820ad48438270a90b1a0c34285fd0a5d5146662868d19c951365cc842ea8932e648f254138686113ca02c1c5074d4fce38386ff0ed528c63618a30a7b31a043418af2a4571e3c3cd83e1062248aa989d31319354cc638886ff260f0d0c18150f797d22f6c9ec90f71a3e4c1c1bc95790f1e1e6c340933107be) (ReplayFast.packedGroup 6 0x334467c8d57210e44d2905c0d9010a012c3408683103a47fe630938d1aad47de9e88cd0a2330eb4672804b10ea212c01b878f0f361e54341878718d20f9c0ae8107268604f42f08b3319f20a6c8958d5518ce021406c84e5103a353c286920a98cf319c88c8c2b03aa32ca633d119196603a40e6881d191a501c6a8820918cd44ae2f086830d0a179c2f68d531256353a88cc6690cd6354c6a885452ae12cce59981d503c243be65990df834e323286bc2bb0d061a1c14a8311079a0c4c1d68d3f18d230ac0f69342a05b012c14f881c9a47012c0248ce5079a31a268ac11d1a4e216c93a8cb302fa132482d879b0d021a0c3c383a90db60d0c5b24d1382fa33de264840e99931a1c34082b704e21c1c34185351992355c98f913525fe35448fe8c6699935274995853d020246ac6a74cc581ce3542641c04b19a24cb4123912a98cf14e46a74c618a6a527429e8c57a90a353a61bc79b0f0e0bbc1d2922897a32bbc5b9855d0fc6354a599c31718552bce0dd8d2695df1f846ab4ae78d021a0c36d8b730e9e0ce467c4acda64a4bdc6258379151705940914a4f96ca0b740584a4b89ca353a4e7cd55135b20044cbc7f503391bd606e80e91845114e9ab935d1a150ebe37f90b720960e5615992c4840f081c0e681cf183106ae62e8111187d067622981ab033a114457383950dea09e461b89ad075d1bd60ce8451072a265c37a8ab908a62b9c86f499788a606742288395186e26b467746f58d0206740d58997139e114c577845115ce0e545458a4f15e62b3437a8a4a959b0e540ce845115de2bcc22987110dfe2b32545c19d08a62bbc22883950e221bfc5798a8b159b0cfc225830095170e540ce845115de265c0d5845f15e62b3434089cf08a62b9c37a8aa0939f2ccc22f8a8a932f114c0ce84510e221e6c88c4453872a2f440ce845108a6315c0d587110f36265c4e78a6308be51345904997833a1144383871108a60cb462b8aef03562b9c3cd845914be265c527842f07d64c8463083b719b9315e38387111887013c029832c95e71c1c38886831fca48a4192445396da06740d58af308a62ce2579c19d08a21c443cd902c95df06742288ae7072a1c1c388879b0d061e1c6218aef064a3f941d383950e0e06742288711064a132c0d58ae7135a134c68f823907622bca577cc43033a1144573833f08922bba621c19d08a20e5438387110d06310c7f2832518ce2d92621c39518862f462658ab917a1310e573879b0f0e0e9c68681ab033a11443838711064a0cb40278aeb128e04ac81780d114be310c5904a5f88b2114c52f4c378e0e1c44340868309960c945edc34b0db51bd612f89ad0de92bbe38387110f361e1c50183a316ca0c921d7cd1f075e33ba37accc919b20ebc2658cc4833b06740d5c395163506763408683033a06ac5778b6d097e0d2c4d686f495e7465463a4aef95de06ac2499579033a0bbc573879b0f0e504a577caef15ce1a043418af307e2347a577c395033a2bbc2218ac895df06ac5b98551092655e43b38ae70e1e343c68a8d13062e3094a01857f17452ae63418687055e0a520d5cab9033a2bdc22481aa840f31640f08c1c836f1c4438390a10f321e6c34186870d0a06da0d5cab915ee290c3888707214206741ca87990f361a0c3438685088606ac0dbcfe5073e0c9c192849101a2082c10391fe8357067455c8af7088611345b68a430e221c1c8508ae7072a1e6c3c383a7036e07040d5812b19ee3d5c81780d109212ae60ce8ae70d021a1c1bc8ab915de2f845b68b39088a09d49838ac097a31c1c37f876b2af12bbe1bc819d15ce1a04343843f08962ccc13a8aa104be0fbc6644aeb807e1a1c34280a1022600c255cc41306f22ae4573839516da2b249798d0f0462124255cc7110e0e0e544d6819d08962bbc26583270d022b9c8778aeb0dfe1a0c36d904b21a64c8c96280d7222a021c012815118ae061c55c4aef95ce320a575ca4b25fa2a2a55ccab925fa2f424d6c6ff0d822f6a37ac6db1a99132e341868705660a520cec4cb1a462b9c68586f515d6067486b93ea833b0e54573819d1a161bd44d693ea833b1e6c388842d1a161bd434187871a1a0e8c1d2819d1fca4d4a575cae71a161bd41ca879b0f0e2bbc6328c3715d634341d291950222072c0fd820b205e32a4614808f02d603744d780c495d72bac57b4c3795ce342c1ca8493092207ec25c8ca895df2bac5738d0b072a1e6c34086830d0e1e1c1da8ce1052a3f9415983a315de34f2575cae707de342a4e8d35f135f20cc42c82228deb014402991f689972b9c34084cb0dea007c03990e7135e04bc61d46f589960e54388879b0dfe1a0c4e892932696457c19f83011fca4c1437a8c37159a06c43408a4f0d062bac0c38aef193130de0d88c3699070fbc68f4c37872a2ce45488c37232a4d3a61bca9115ce2f5c0c38c3706fe320a949c79b22be2e6659c94e915ed27465b68a4315ee10cc9f58b3889975014573879b0f0e0e8c5cc89d116da1a1c340878715ce1e6c1d1934104e2022c8138b6528920e54341878715ce1e6c1d18fe5074a343438387110d0a4fac949902f064e132c05080d3232a297c2968c57292e07341208bdea92f316c63a86ad18d551263c38ae70f360e8c9a08b65072a1a0c7f283a51a1a1c1c38894972892044c81780a1064d)) (q (ReplayFast.packedGroup 6 0x5f410480fb007a0044435816902ba354c63485591fea422c67282b719a206ec69382e126710cbe104803d0212004442082bb065e048c0b4815d1aa631a42ac908a865f1a1c34091f919a20e0c57942f5991a0424008884119660594091837925ee33441c18d27065e33e426282f508110cbe6598165191a00dc0748821106e0cbc9fb8c2a865f00dc659816501d2323401e8209023a1e643cd86870d0a013c04c803102364c046aa81d309764152104c01110d600dc1048ce50096110419b8cf90536143465981651aa21d641978821111212ec19c450d866e33e4008886b0412339422090910a1a06f4605450d87564cd486f43ab8d021a1c16e82e3244e334219bc01110d60824672844121220cdc61583ab181602445258cb301620b745b2850d19a1292e19b8c2b0756302c048801110d60824672844100960cbc848803702ca293c66882991042217411281db1a7e273e0e58b33039e31a49ed8c8c87570cdc615801110d60824672844100960cbc01b86810d0e47e46688299075606bc6468097037632cc0b281cf104220dc06243ab8d0e1a048fc8cd1066e0aec1048ce5002221ac420811d0e0e1c443cd87871a4e0ea41c1933905ba521c04d8c8d0212048c0b2815d196631a426483ab065914260848a8a866f0044435820919ca1104420804f0f8a334419b8cb302ca142401e8099205e04140e38d27111b0e0c091450984123394008886b08821f14668832f066e32cc0b28c0b0a12349c2628cd105320c5c69f8c83075a0edc634817528c51f1602782bb00224244340868700824bdc13891f906f20b746059243266a0574646932118d10cde008886b041233946688337181614360df8d270a130b9c99c43378376486419b8d2688833544340868701da038407380eb19f230ac6058cb3037647e490c8d2719a20cde16e933884130cbc6a8820901da038467c831318550cbe29a850c84130824a4d83cd18d205741e38d3f1a4600dc41088231112213c86b911919f10826a4d83c71a7e0f3463486810d0e0824428884f111a20e41978cf9062630ac0f682190192302c2bc857f23f2353c66887c5054a355a197c2b129360f1c69f86810d061a1c15082a919a2355c807827107261b6c16e8d270e9e125c19b4209a9360f1c69f83cd18d20eb4383871121ae4d0c67c832903e2075c0f182a1055235546598c8d19a2355c07882090082353c7fb92511aa50046425801129360f341e383ad18d234fc9a181d703c643ba008cce5065e31a40ae8d15006e012c4258887103a110428480111aa1142607680eb19f232cc15d8d1280231424605884b065e221c6348ce510ea232c4e785590a9a156c6a98d4f1aae17a493f86ad002214524e7c03d19ca0cbc634815d1a2a00dc025884b110e2074083811d0f1e1e643cd87950d061e1c4e78d53261a13946a7925126ee0edc69f8b3319f203a406f8cb31856013c04c81a32675273e672832f18d2057468a80370096212c443881d139e44ac3338d54939f041c0ae8945027a0edc69f8b3319f203a43398cb2910f31a434186850a6a14347fc8d570a7a353c296852f0b1e16442f08d55185607bc4a2450999ca0cbc634815d1a2a012c01b878f0f361e543418787110e1424044818102fa354c65980e3103a143429d930d1495221e41a808501b2207428680f501fe30ac65981d504311436340868322691426672832f18d2057468a8107009600dc3838711139e33e41928cc51856039440e853510961e3c3cd87950d061e1c443813b0bc244ac2728d551a9e084429c850d0a1235442ca8a6c910f03944438c671aaa07940ec8c8d1966069469382e509620cca662c0e5106a08640f78c671aa9273e1978c69106a273c61580db043207b45998d3e939f4314672832f18d2057468a804b10ea212c01b83b704fa4d0c12381e303e233446468d5500823324a038cc510390cbe4e78d3f065e33e40ba84410986518a197c9cf1a7e05d42208ce5009600dc38387110d061a14197829b064e082c0ab8151004a47dc8ff8085019e03c407a852d196635446a78165263947fe2208175139e34fc3888707065e0c9c105815702a200948fb8ce50536012c01b86810d06482c6598165103a14d48ff520b82ea11044e78d3f0e221c1c19783270416054401280d702ae47dc672829b009600dc3c7864b2416354c80b81690b2220742a28d50a417192c383870f0ce64bba8fbc78f01b203b407480d71aa232cc2ca85910ce6405a89ad38d265d446607684a50eb20ce24e7c9cf0e0e1c442288324939f11443c78707139e1fec0ce49cf88a2339443a885b0e221e6c34186850fea355488c84c9098a32cc693842702ca345489a931f247a273c6ab51359aa203ac93a5119857605d4220840e939f353c356828308c22cd2220cce50f1e1c1c88c83c91a7e11044e7508781d60892220c44102ca05a465986691aa511061e48d3f075a21d401b86810d0e34548438d5718c240b413e824719a2010497b82b704e20e4c2208d2723ee30ac06f80db226947de02886830d0a4c846468415166a1ab46a7859b0c0a14ca843d08702ea01441d6804b10ea47dc15f86810d0e010404692c50a6a354440e80e701da44d660591f919f13456032829905360a7c6688cf91aae0bbc68a508782ea01443408683010a482c14c829b053e) (ReplayFast.packedGroup 6 0x146348107009204346a880111a22059c08e80370d021a1c073800f02460de41c08cd1186e4c1413a8cf91aae4cbc16e8757096e407a007c107009235440088d1102ce00dc3418685107e210c42488230a6a4cbc29c8d4f0a5e178409e83ad076a132c6724005821a35440088d1102ce00dc02881b7000a210c08581bb1856011c40e886b041233441c0937502463234082800f04c209cc60582e70366349a139c6870d0a00f47a34209821a354408581b7002234440b381bb18560014421811d0f361e1c1048379074a048c08481b319190826008811d186e33e40238d1102ce00dc3408687260a09d46ab82dd066906ee0868d510216001442181b700a200446888167006e1a0434381bb19f20824668804126423234084812306f20dfc807930504ea349c6728d5705ba0be48168c0b21220bd2104c005108606ec67c810d1aa2042c0db8051002234440b3803707024dd40918c8d0006003c990881d007a21ac60582e304c106ee02880111a22059c08e8c3719a20e049ba8123191a0414990820100f633c40a8410b802234440768bd119f100160868d5110de001407680e1088233e4615831319c900160868d51036e00446888167006e208c0268d4f000a153c2a88d530fca355a002c037021a35440db80111a22059c411804d1a9e0014000886f105e233c08e86830d0a14b42bc85b5021606ec94880b119a2302c61b81bd038e12a20ddc0471856012c6728331062633e2085c04b19ca000c0088d1102ce2fb433b86810376403c6688381021626941168241196506ee08e879b0d061e1c1bc83a725020eb47f241b78a6a151429c8c571aa504360088d1102ce047401b879b0f0e08240868c8d021206ec1bc83a7024630dc41f884319f220cc44581b71856011c06f88230a6a12dc4b38c6915ce31846ab41b7802204743cd878703760e9c61b8cf91a2212dc0868c8d02120044688816703760de40918845114a04743cd8787074e30dc1d28d0d04121c443419281075a3f94672933f076a34fc634820b04e632cc26091f5225e50ec0db4273821a323408480111a2206ec1bc811d0f361e1c1d381670246210442d8c37214e33e20ddc10d191a04240088d110412059c01b868504e6048c42188411116216c0dd8cb3065e33e425a80e92502088c1d681cb03a607340e78d5518d230ac2ca923d01ea035c6a78025009a0ce40a8909d10461d3c97594aa865f00445e88d10837700446888bd1065e33440868c8d02120044688816704e6048c421882f19f206ec60582e305e906ee67c832f19a204346468109002234440b3827302462114452884310de0cdc0dd82e115e506ee0088d1102ce1a043418a95152e47ec0dd86c319ca349c6ab8ff1075a132a19bc32f0e221bfc0dd8300865f0044688930515dd0bd604980e5016109ce0868c8d002234441048167023a00dc3c787990f361e5434086830d0e1a143c3838106fe33446938041186e09cc98290e704ea403c17c8cf90116355c16e8ce5181603940259335105a208492b8c611a9e4c54882410d821a069c659410d802234440b3811d021a03a407180dd19f2302c6158c37007a06bc0279407264230ec6aa8c69225607648f8410d8022344425c810c84131a04341829705560a9c6ab8cf90ece156c36f410d802234440b3822d002234440b3811d006e2fb433b86810d06216c42e885f1082222c0858cd1186e33e4153810d06f2048c00187e11042355c29a8f22821b0044688811d186e33e415386810d0e09d416e833282172174451885b10d621040b3803705460e049fd812307ee000c007810d02161eec3d2882104c209944338723123e13d20d2c7212555054e2bc8510813703a49fc4011813633e40a98cb301d2059400884bb10c1004600890910136054c17a8841196633e425d81a50362302a0d2c0e9075602c40048acd19a20a841994153834e0bd204dc2f500222104340868702a6302c01e809b23f206bc6688d270706068c659816502460414083902f00a231a20a9c2f5002242440a984c71856024405882dd16ca33441738d27034a054c0089091098e30ac04880b105ba08245b28cd1263e355c152832f066e210401b87070e220594091810718d231844108823106e213c10c90d7139e0cb2263c153065e082498f8d5705ea0044420804f0f8a028466882a5098e32cc0b28123020a041c8178c6900f60804630815106260eb46418ce4898f1e6c3c3817d09923f9c82d4153865e082408082f5002221043c7879900c6038c06d8123196630ac082810702fa07dca0380a118d2035c0a986730b22182a0d2c1a519650cbe104931f1aae0cbc0c087df1aa50cbe1bc92f719a20e0c69384c520b50bd617a832f1966004464681090412210441c812285eb00448488c8d05ea302c28684c719f120e60b486731aa5143607283ab2669131e1978cb306f24bdc66883831a4e131c0be905a865f323417a8c0b02120044420909102ca4cdc286812305ba0eac693837919f21314907840885eb3234084833704120044420832f19660594091837925ee334441c82f505420a9467c931f1aad20e610486830d0a14d40338ff91aae318429e8c69110e353c427852d107215e42c8937d18550cde0258d2329363392197c32f19f20cdc579850d82120044420812306f20e0c97b8cd0866f))) (q (q (ReplayFast.packedGroup 6 0x33a40318139076e222a139c0eb02821a1c0d5868123f2335427a831319d2091c027803d013240bc08281c700c621a443788430a2231b4139888a8a2334bc01e810d111a313a139c065076e49e20a0c0dd028209cc61881ab066a1f7c61a427381ba05041398c2d000a06ac19a8c350d0e1a048fc8c1f0d1a00f406c86830ab2144460c846718421ab450d907f245630941da8b108a231564288800501ba05041398c2d09b206ac19a8c350d0e1a048fc8c1f0d1a00f403380d90f1e1a0c028817720fe023461282af18421ab45cd85950b8e199c82488d11866067432085148b2b091c032887b10e20a041f793668a23050413987070e1e16a4333803d02821a1c0d5868123f2037460f82730a2201442bc8c2d000a0cd461a868d00ce03643cd8787186216e42ca8c21055e0cc40468c2502e2169c60b4595800a1364346937b119621ac45f936709fa0de42ec9013182d14462bc80dd185a16e406e8c19000a13640d58335186a1a3403380d90d021a0c2ca8c31261a17a42888bc113fe232c35688bf184213f455c82af0bb248ac0468179182d165606e8c19000a1a340d5806501b21a04341846718424dec35688d1143621ec83f922f1849119e0298ab920fe48aa19ec06300ce119a139c00503560cd406e8141186a1a1c34091f9183e1a3406c8055002215340e0858f04e603740d58141000a0cd461a86870d0247e460f868d0a9a0704a428c31186a001419e85d90386305a19ec6810d0616f45d78bb084e730cc01e821f0f1e1e643408c190c1e076483f922b184a2ae461083b514aa08540c88272837716440e04141836205020a5c7c106c210820a0c04f007a026481781ab0d0e1a048fc878f0282417c18b81bb2602052ca718cd7132e333a0e0c6830d0a29f20a5c00503821a3404c81410356417c027803d205e0c4c3c786810d060434980814b29c600440ce833d18a630f42ca8c4c867b026482f878f29c60674002868d0396013c01e902f020a0c4c3408683067a0e0c0e38d3719c234ac2cacb910d5a2f3219ec06300ca1a04091883f10862154437936704ca31f4676800b1722063a0e0c1ab0132050418b905f03820cd43c78c751a9a4c04a7189971ad905060e0804f007a0264817810503560cd4343868123f21e3c38385790b2a164437a8141062e20044cb8d4c82831a1c0d5868123f20cd404c804f007a40bc08281c10af216542c886f5067a074c0a0433d8626001463e8c7b191e4dec12388d110f649fa0a0c68703561a048fc83350132013c01e902f020a07042bc85950b221bd43cd878f0626019400284eb0e0e1c4434181bb062e200421780d5033a0504a28868d19a64dec66786ad11a22cd443d8461050505062c88595009e00f404c902f0f1e1e643408a7f0c6e29e43058141210a0cf490c41bb8f321e6c0dd46f58f3606ac1898059000a00ec38886810d0633b466b8c9518e2356c6b682470dea136434686ad26f62a145e688cb04162034217818b165d0cd62ad83348deb074418b8d48838307040e581cd03b248b42ca8c9488cf1bd409d41c18d0e06ac34091f90132013c01e902f0f321e6c098811b0626019418b846710a2070443d8c7d18f6213c9e84467820a06ac189804f00c6036498881390bc2004423383b7076a35046879377057605e48428d4688cf04146718ce707624ddc66e8ceb05764f320e0c1ab062e070402783130d0e1a048fc806510a2212443d885908ce213c6718ce110f31264113484f8d0e1a048fc803d00ca03641db83b5199e343c12382bb263e05e413f808d1a9a15343568d4088cf22cc43d884f08ce333c9e88ce2909f33849e88ccc88cf126420a84668ecf21e409c46f5909e233428841ab81d203ac3cc879b0dea1d9c67e804f013200f481781ab026206c40ddc1c3023506ae027803d013240bc0d58c5d03764c0463f8d0503a6273c91f884110b6089c10f81c7291a33d24e7c04f007a026481781ab023a0014275866d272d2696071923f23ce4e8a4b3c109039e402a411c5391045222e18b8d4491134f5c40e48878cee0cc45d3486185520a841538cd9264a347a422c2bf20ad20e634086830d8e1b1450d410d80a204323e2c4b521451d9e07480e317f91b7e0b6815f18dd19de026804b19cd14360b58d1689eb03ac9a644cb9ad64d6c6ae44c7995e326c1898c9f048e041461c87990f36316408d83b7035e49e4654883f1119130615f8ffe89531d4c97c4441a0f235a43ef8d6c875711840ce4339981a1614609433790f620ea19ac6810d061d9c8394331879a526a002d35500090cbe3b786da85f31c1c34086ff0d061b6c5b9876e84c34bc413085e30bce31aa130cd590bda31ba104c173273906ee028811504e5003e5bd8b23030e299a002c005189606b40e281b9038632346938cb31816003c99b909110b606ec0b68d530cc2355425981d3044d06ee0028c4b037232cc0e18c0b035a32340e28d27001e4cdc848885b01c649d20dbc78f0f32014402a8610827b013c8d1410d822240ba085c04f15d500463418685229d003e16e82e705ca33445b28cf8800b00140088d11023a0a9c1518cf9186e3342002c10d1aa200446888167000a31a4083810b181604f40918843001e21bc076844119f233949158ab8827b004468886810d0e0de41c0837f19a2349c17c82748217) (ReplayFast.packedGroup 6 0x3aa424b822083ff011c6eb82dd05ca07fa110c0471bae012c74683131d36016402d805d27e9033e0238dd700963a3418e8ea906263a6c02b80030002016402d805f00ba033c7f28e8904420b741238ea305fe125c1998b95110a0e0c42a8e29035206d47398e8503a210540c642478442011417e8d8105ba011c6eb804b1d1a0c7475483131d36000402e844d08964aec251849d1d0a3a840be84068443012c74680cf1fca3a240238dd706263a6c4cf82e303ff48646c040cf80963a340238dd706263a6c022870324ca31cc63886b51d6a033ca1b87271ff648647448d8105c6266c34692db1d55033e932804b1d1a1ad475a80471bae0c749318ea906263a6c3aa8047009601344d98a3d08b6118423287c1139226f44c7902b22ce279c4d48a0d0e720d742b383ef0b1619641df4045808e375c0258e8d24ca31cc6388045010a03cc07a8eaf06360c7418f80cb019e3aa438b937121f63ad43b6925324c607fc58c8a3d08ca263a0ffc1ff0eae3a6a022c0471bae012c746926518e631c418d8313063a0c7ca0585991d363aa438b80d726e23ad43aa876b24ca138c2b0804512fa279c11082471f7e50d41479263136600c451e8461137a066e0cd83772885091e023804b009a14842478a29147a1cdc359422192fa138c9b8804521f614ac35b8289051e494c931808d240651644d98a3d02fe118410b819b137907fe0238dd700960c4c74641f7a4624dd20d7c1e726bd06ae3e6909e834711d48bf41258e424b22085c013021604940de8c58827b201456c41258216070c08581b1024a042c01e801300c6036400284eb0f321e6c3408687023604f40d18c39183a041c07080df197232842ac91f9066a119c64d9313193e071c6548383024648c49b341a3837a042a092c10b035607dc0d181bd0026018c0028cbd1872307463b85d9020e03841038125197220fc0a0801110924ddc65a41a38d0e1a048fc800509d61e1c009879b034606bc65e8c391936307465483a90bb20e0c0708ae319720cd498941f78d0e042c34091f90026018c03287990f3604f408d81a3062e131a0d5c0130356328465e8c3901be03b40838c1d197206ec65a85e903fd06ae08587990f36068c08d813d0356088461885e903ed08862f080e101be33f468080110bd233ea0fbcc23185a07dc99941ab80ce06ac06f8c17020e07fc618413d807a1a1c342813c83ff019c00285d91fdd06ae00284eb1a0230fc9cb81071fdd054e2ec923882831e3c3cc81ab0c21042e0a0810b0cda039406d80e700261e3c3838cb9185e33f43348d650ff206743fa888a8217050407380130f1e1e6408586110c1e192c0e086651971042e0a080130216054c11081ff0ce23162110c671197907fe07280db0026018c03380050d021a0c3388c1d194232d419a831309b217a45ef851516ea2f0446484f7120a18820a9c10b0282036c07380130e0e1c3c65c8c6d185e358411886651aca167c03380d904424454648410b8282036c0738067000a1a0c3428011275e14cc6368c2f1ac2359c2cd8d650bce054c1108c910216313c2ec8ba482a71c3c341868524bd0506009878f0e0e2fdc0a08c0d03fe304c1398c0f01c22fbc0a9824684e719cc0fb4247828230340ff801317ee019c337800509d6304c5f9878f0f321a0c3428c110c1e179c9d78c1504422fd408593d9174908862f380050d02043c0f28ad314f213dc53241ff802619945fb41f7802206ae2a6930c82a707fc4d68c0882832fcc3c787990a0e05040d586330c2a17b43198bf1020e001426c850700262fdc275815303960cf42be8339181e2fbc33981f727b248ec5fa415380262fdc33785ed000a1364031806701b213ac9ec8c1114e618840f281ef120a2fd45f788c902a644520d5c01317ee19946094141802606e45fb401380ce001407180dd035605049948bef066a0c4c60a8bfb0376303426c86ad00262fcc1108bf5021e0734123851524ce4c42123c1bb181a17b42f48c130cce3042110c0050376303426c810b280e2fc460981d90bda063e9dc89448027038c0a081ab26520cd460a80dd17de0c4c5fd81bb181a1ab40c7804f2642004a0c7c0050d021a0c020818f1431004e0a080e3035603745f7831317f64ca419a8c150376303435687110f361a0c5fa8013180a10b459a8415062e30220c7c68d17f1004e009803f021a050407181ab01ba2fbc1898bfb26520cd460a81bb181a1ab400286810d060bbc5fc868d031e082c25f8a8504422d7a0c7cbf50d021a0c60481d101a22a12009c0e302822fd40d580dd17de0c4c5fd9329066a30540dd8c0d0d5a013c002878f0e0e1c443cd86810d0609cc1778bf90d1a004c50c8317205e302421781d1166a2a14106814910020eac58840138282038c0d580dd17de0c4c5fd8bf9048e00149948335182a1a345f881090376303435684d900b2019c01d86810d06023c18b8c0903a2004c4088a8511a6215c106937b0a2a063c31a8c1284e7087c0e44141835603ac06c86810d0e00f48fc814109ea071c66a804f01320c4c6978ce904e6169c6488511021a0c5c6278d45070612640e8900c8b4f1a1c34091f919aa4bb4627933905ba02fa288c0eb028231b40d584f5038e34bc64881cd0a22212442c831710f23512288c0eb028206ac27a804f007a026481781050626)) (q (ReplayFast.packedGroup 6 0x423a303d385212e11d2006c1070245001e2b88007105a02cc000800d00e117762d985c78d6a13922d9c14526dd16c6075882284fb15c413e45a9a36629822d3c0150e2251322ccc6fd0e06168a2c4c74120960d2c38290a08187158c2d880c30b111646756857f1d5d15860ed81d71bad14b67e392ad115d0e9e0a283a68a5717e48c0452182ea4dac920815102ae181c94642f585ca0bd2288c0150c3113d62f6939e89c700d444444c9839a04ea263c0dd12cd125e0b3838107ed0a4615b879f071a491434d86e5271a1cec148448f856e0e643b9927288eb077411244678b22035a20ac17b2861101e04280830dc50ec63dc87330a1e1b141bdc6af125e161a1b6c015048641da16fc6410c8e29da115c16b097208aa13ec0e32745095e29f85471f65091e2b187330b0d08861ae83ef007d07fe0a2836d0751034e0b1813a815f0b5c06980a880ff0b54192407d802a0144856407b81c215fc064407987624d0a038c03b0ae214fc8a440578b0a3de2021c3811dcd01061b783e6807f1eac8dc403d828a3f52019c43f08d1006e120801988d6005e21f84d0802b275c50889f5002a187c30e803d00fa01ec03c807f03fe015c23a87a5003217342b28fc7121e200c51b90cf133a1c9405782df002e26ac1109294802f433c4ce83ad12fe00643f480330082010c12f825b04ae288440a8727238e21cc3518a2d04fa1b0439a877b2281005603e807b00f201fc0ff805708ea27d43d280190fd201c400b8015003628442e68fc71f76243c51088f30bba200c51b84ff238e26ac516837b228100f603e807b00f201fc0ff805713ea00fc01e8043048e186c50284071aee17646d8440783fe00643da89f50c9e192c4c989e91422173440b845108c6117423389bf20b2272a123c07d00f601e403f81ff00ae27d43d2824722422842123c07d00f601e403f81ff00ae27d427b8a21003200f41238db50cc6123a123c0190cda123a0ffc9f5048e10540ff807d00f610344d584750032101c4028467092e272c1a5867108d6134a203c03f008639541c18f87100a101a24bc01909ee2884247c80508ce558c4e5447593ea01ec01f8041008601f42478247082a10340ff84751c7a3cdc2ec85711e7619b479c448f93ea01ec03c807d00fe015c247807d00f601e403f8057003200540208043092e131c7a58f490cc6186c502880508ce193c32589cb0696412c06b847125cd131e24b803f008215c426386631e9e176472144c7807e01047a985d91c89125e02080430cc219b47a585711ea1123e01f803d0082010c6b98d971b3617643308d9888eb01ec01e804100fa10340ff8d94844300648b389bf045226dc1b3822088cf200c51b4415a2ce0da46514407887e272a1f0c2d523ca0dbc82082930fa250b44af43bf8cf242621d5c2e51e610e7e0f481e11d090cf66fb81e51b8d0cce2b893d2863f3ba41c18f0686373af48f78e7c8033290c00c831b002e0054a99819e8637006418d89bb237e26c41b087bb00f6005c03f943b2a66055431389ef130e117c09b89f30b9e061c31c8e7111521f8ca37431ba37e091a144c50f2031091e4db8133137d006652191eb090a469c3a582d500f601e400a807d00fe065483587ff00321944a2941ff936e0fbc4d540578c66122c02b808d051227e41448057011a07fc4f9863713dd07fe12381ff0512015c04689e10512015c0468633091627e2144c24700ae0234144831b0c66006c244814f066653c4245833d204a184c296835b06ce104411c894d042e061418f89db138628544d18b9928410cf631982fd003612240a783330c2e1f4c020804309160a4c296861521a217248ce86a5063e276c5128a3106731ea488443338fa60f841ee879d052614b430a431f93d218ec508431b848e0a240ffc14f091218cc06a81fe85fb1f4c0a7860f29ea1e74a5b42fb901210dc866428980ae023450286330916290c31b8a1084e713dc7e6424780ae023450882470c7e18cc2458a42848f015c4c9808c84430fe4686405f8b7a452a02bc6330916014402780551f82017c02b89ed0b423f6c38180cf142e277c23e8489138a266431c818714161f4c30a927d0b7a45949698a3f13f61c6c51340578c66122c02f804f00a2015c4cc848903ff08c410d40cf80a6013c38a870b0659017e029804f00a218cc02f80cf03fe122419183dd0436132411089e30c6e2792110c641100a271a0ffc1ff131219044c241ff8c8a191c4f140cf80aa014c02886330fa618543ce83e70912033c31f864713c9033e4c2863b1315017e02a8053009e18cc2d0874d27fa0cb4244805f0b7a200c4c8405f8c66015402785a10c7e01662de8803141d015e31e8a16808b4f4c2bf85b28007000c02c8d808007011416e8057019e0eb40238dd700963a3418e8ea906263a6c001805d05c63a2496a837907260e7c7508e29093a4a0202cc04505ba011c90c8dd6808b015c02280471bae01646c080ef01320bf405f405980963a340238dd7063a3aa41898e9b094a011c6eb804b1d1a0c4c74d800100ba4aea02bc04b1d1a011c6eb831d1d520c4c74d800100ba3a8c24b81ff00ae4aec6c0405784423a140258e8d008e375c1898e9b03fe0c747548497008a015c02c805b00be486417d81b51d1238a41c18b948443012c74680471bae0c4c74d81ff063a) (q (ReplayFast.packedGroup 6 0x3ad2619ce7503b23b92618c757181d30962d0854f18492ff698992d1157529b600282ff17fa33d46838a15198d095e29c8256863729b418d492f8056067a08dc11b125d30be075804902be4f3c9e04c0f981e07340e98eae985707746e24c258e9214be2d285a10ad614ba2d8c0eb044a217442f88210b62095a607cee103b239ba532c049181d0c6e18d8a651bb607b47314c239cca074c74d4c21839a075c0ec8ede983f3a840e98e668957391c72484ab1c752f460b28bd0983b0aa415082a7182e3cfa608cc171821029e053803098331a1c3cf4c17852e4b9454b4c1185460aac7994979809625e2255c4ab06fa2b62607c04d00963a2a606c86b04c9302e02982af01190c7e18f837f07023baa604ceff1d9a073474b4bf99d2615c474b4bf581224e1254ac16702ca057473c4a8b952a2a2a5f9cbf31c9928860278a2087370e6c05f4a6d94ca29b40ed81d71b892fce7b38e9711be3d625f8c7531d392fbe6d187531b3d2fb65f680e301d6367a5f6cd8b01ce3bfa06dcbed01b6039c0708d6e81b7364406d8df297db038c07580dd1ae12f7e0ea81d91c012f460b5815f1c4903be02780ef01192f3677f87531e09298e72887531c99296e52d846114c526862a989a0978337ac73b81ef1e052ec611e823f01192e9e4018a4695e71d3c5d349a181f62bca38fc71f13412e9e4019578974b12c48804b9b8e8e5332597c165165d2e5616b9107064d152e02a854b01192e460ea8e6e864b1c141924b83a37e46025bac0471ba12d7e0ee81d51d692cce0ee81d51c512cbe0b4815d1d052c460af816d1c4d2bce1cd93ee95df04540aa4aeb8eb236ca573c7591cc12b4e29f90a4872305141c8879e959b0bc4a434a97952e2b34154829b1eb92b3654b8f55053e3daa54bc29d05560a9c7ad4a95853e0aac7794a8b9dea0a747884a8586fe0e0c79a4a7f82d64f2a16dc36f05b529e67e0943522a600bca22457586be10dc17d952d0ae925ae2b2896a94ef1d5473a4a739bde3aec0f08e7a94db39ac75e81d51bc1299653281e703a2078c6e34a658636073c0e68dce873f0cf41cf81cd03a6375a19eca65073e0cf2532cddb1cc607bc7614a5f897212ec72340078a7e001a4b2c73712c929562e791271685052e0c3814a82fb05f407f85108e571a043958716936f013c4db43cb8a720f2a527c24d04dd25d62bf8975107a144a525c037264d290e07a804f0302144251ec3150aae1a747fd938f05e528de94692c6873f073c1cf45cb8b961f1c8cb4a318c6e3f1a128c251052928b66d485711f2d28a676b8e2b07023b12512cedb1dba15c46c34a2181e6023210ed2cd043a085c078808c9437014c159808c8b7f4b6ca80850487571ea47e9946a85cf16fc2dc808c85c336b41d582e105ce36821d5c3ab1b3528667cf8e5d0bb23e82492c03f124a3f3250ac2e714231a3455d4a0f941e1d643aa8ee2941f3b343a98ed2941b1c1437e8c42940b39cc0ea8de693f33d047c283811cb10dae1b582709117222c48747c5854e1f124face5d07023d124f9c4f721fa250a4f7c7eb28ad0f863a382d508fa0a4c8f283e128a6028419649e985720afc1d349e7a4be122438a893f051a50b21dfc35f077d252e36082791295278e368950c82930a4c0a449e18aae13842804767885a4a0c3cd837713591bc62d783b08ddb1bc4376952685ef0d9c1d1400b806e0594074881480130a6c17b8837018a0024005876693b717e40fe943c93af043c2f384c88193160c06449cf89262014abc49cb81b6530410c4525842e485c10a41498e8a507c29280d509120cb416b82d306e200c40a494b693930ad41d149c5845e27124e3c477045e133a4e2c473099d270e39a9124819b170406649bfa71202fa145c28b0daa53da4a0c7eb128126f622d88169377116c4ad436d8e4e192c2de90b921a61b5c1b692b312bd220e1c4888305d5237e1da91f2821b1f0c28787370c6a159c2e788df0b0d005600a810c936f005484249b3802a4faa4d8c0152355029600a80a4888f005422349ad802a467a1b8c01506e10b6e00a82da93570054a2c49a9802a42024d1c0152115267600a93ec9337005483f4999802a4f1a4cbc0151fbd264e00a9202931f00548814987802a444a4bfc015220925f600a8f5692cf00548474937802a24da4afc01520ed24fe00a903c925f00548174905802a3fd2472c0151fed237600a8fea80630054018408d802a0232459c0150ab2419a135c08b26fe09ac282488d8c9649ba2d8c04d0b61222e3f59122911318d48ae44218f7e1082442c79d23690e2e01c838a90f31eec47242478b5e091a0d1c7cb03450bee16282fa90ab10dc9bc433b896a0cea254c5ab0951214622d8a5e909f1ce446e483f8f4a46622efc7a90bbd208e39b9010826b1c8409a48018e42418a3d8c63923091a6e21b869a8f0b1c84a33400d82ba0032233c0f508cd02be2b680ae87c311f41f0477b85324f423b9c7cb22fd1d362e895408433036c10c46f5828a53aa372c14522f11b360a29170874705141d143a9828a0ea21d2c14507491ade0a287b08007012400146b38f0a1e1c3c4878307391abe2388345050e0c8a356c53d0d991a963de95208d47051449f45758f5615d234dc7ab2631196639394248c3f1e9c951461d8f4e473230ccb830009182e00a855d057a) (ReplayFast.packedGroup 6 0x1bfc17c876896eb1cf4a1f492f8302416a053c92f186a04540534aff81d2038c6d047af8f5e2f5a568c55d0ab21dc24d2c57113492b0e56883f107e62b0a568caff07de2b425afc7d320052d3e3d387a515c92cfe5a78b6109ee2cfa588c5710089168602780550b412be62e6905c884b0ddc21289ac86a70d1c1a6808c869f0d3c1a9808c897343b47b484b91e052bae381870b0edd1ef639a87bd223d2b9e2318b1e937b1f044de40cd819a1c0c8704a8b800a13ac9978cc31ace305464c93c918e929de0f48df094cb3f4410c49758a7225d2531c4d90a6e1452502c833043124fe5fc8d7c873f24fc85f433d873e0cf450281d91855132608784c88eb31d646608c7903d632c223ac0dd08e9001e07380068c0f03ac30340458a7201123c1c1650f05292ea14947c890f19542434a0f88ba2be21cfc185073d052e230814a93af1faca7040cd8e7e0332064c0e1019125ee0b689d68993057c26442df8c760b7a24bc2a3092d24ae14c922e909b080442648df82ca2c423ffc2992819169e3cd85a68e9b15ac3a643bb8e420eea093c037024d0f963a083e486f71cdc1bd407181ce01c2271c0e309c5011607380448f07038c8d747598eb2074c0ef8c8a8eb3352c0e88c968ea721244a247498b9a0ce238ad165274e1852152cc170549094e38a8253127d0c9637e83248e574b548aa83de8adb0ad4246c36b04ed0d666c18d7b03ca364a186c8071681048e330910f0cc2048c0bd866f091a1d3c8b1856d0ea6496c92e86270aaa31ac618835920a246fc7f9878325c60c32246d43d091a31ea2b6c661221e1984091817b0cde458c3a78c69282e06b492d943d15d62fc2091c6610246496c5c1412382461d240d8856d0cc2458c3a7925d0cda1cac61987538aba3ff23a4c56d02461cac336866122c61d3c0d88c6915d51cae46f8661221e2fc22b6c1bd024512ae5d28b5e861b2fc4629825682471984887812284af31b4743412391be2e0c091866122c6095c9c9866d141d095e091866f11be19848b187ef0e9e14c492e8c3118d631a41ac9051237e442c3a5830d06220b747f983d90f06095ca7384ab0ada06cc5f88dcb18fe51ec525456d98662fc2255c5591f9d095e39592e2824719b446f8b830cc2458c3a78c6911be19bc3a987590cc2458c61881231256414461a8aeb0ffe0722091c1ab07b22f34531816515ce00d43a49393009e1b2c2cf856d18de15ac828831d04ae29dc54b8a65278620746118841036624bc091899d12f612aa3acc66122c61d3c634866122c614c446f866f0ea61b2c5e68ae714c600d40b28c3118d6445406b8aeb005246fc885831d26ca0f6454b8c3c8ea719bc36588df0cc2458c3a78c250a621d4c0bb8597230250c492a83c917da0f5c60c8c690c4e2f345738a63152e14d40b28c4d181232d23a9c66122c61d3c63486610cde237c5e68bf114b21d4c3ac4a77820a041c084819f14ee3992507c3171849237e330925a8fff2b9c53186cb179a06cc0b28a0f02124b641bc88de890f121c6af87ff0f2647521e5c57d079529665ef8bc09497372c52c80db16ea3c74a3e916b1b762a2c1bf8a4a97bf2f7c6e48e9a96bf2fbc880475999661d545af47538ea61d647c18e9d03de380a46fc0932156089416e885911be113a61eca65189930ce19e8b910ea630ca608cc111d6d306e60d8c60895709bc255875918790a568df8294989b16c49e18c5d1899237e20990d48087010c73b8ef71de2237c7174c1b98e6391c1be8e3a92ff1e1c3cd879912fd081e1038c1a9723328c66281cf172133166f181cd1ba5323e14e8f5e98131d4c3ac8f771efa33147014bf1900e29825f7c4b3095a3bda575cbcd141e0734575875917e12bae5e68c090eaa323a573cbef0eaa2baa531ca630eaa2b9a664cb7916462c1c8988b7a998f0aec5104cc58ae2011265acbcd141e073c6594c8f991e283a659cdff0eaa386a651ce811be607847604c8f839a3ac2254d2f909521d5467e4c8d894e12e47b24bcd9e4e2f32641cf191d02078c76044ab98e612aa636cb5f18da3762004c1610011015e02b8dfe86d70e941b583a098ff3f145a8411b8f361e6408d499d933a0e9263dc1112aa11cae637872a98e731841c1837f1e592df661d8ace80130ed4004497b8b4225ec18b8b7c96eb01245ba4c5d8b6231749e14c6f8aaa517a636c1d91c3d30c60458c3098d70214040862698d315743718c31810e189a611cc331862304260ec17715dd304661181d9039a3b42152cc11183a3cb41528f6a98cf0af45104bd18dfe1c441834b7d8e06461a54ac6c70d8a2df252ccbd1152914c62a7853094a32144528845714b12be62318af8886710cc5988a9f27c22c7a2d1c93f0b4510ce2198437155131867978f630702392262ec5430a7a3ec262bc4b514fd0c7e18f8e2d1c620df47194c3d98ae30f472d83811e85010e71780431ded315e61e837f06fa390a629c6c50d8e2f62627cb3516562c9c0868b2c987b3ce472b83831f153066026804b008e37ea497c027125d2fb601b803b006a35d2127d3ad049e3062365cbed1879095e3658257189b3ee429b8fb496eb01345ba4c4b839a3b6a54aca951c4205847184c438d8e4cf2608cc1d182130fe3a786830db64d225f6c0e917d930f65f680ed01ca364261ac029291d30ce61981cd03a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34163408cdd1b5d33d661d813c96ff001427586810d064fcc66e8d3d152a2dfa256c4ad096632921c5cca900260e2a678c7fb139d33566788c9b045a217c46785b719a933c6002803b00de428c47785b719712ed63408683176933be34186810db61bfc825931a99af1e3c38383170ff502a64028a60802b1c3c388801519c233c40544ccd8e0e1a0437f86830ede304e36d930a84c309844e94c05800a1a045728adf09ee2bb2549c79b074a4d2c00284eb19ea311c6668c0527e62a4c6854a15800a1a046b68c13142a335a66ec005199a1a3469e4c95992a0aac14f8cdc992b347c14e8cee89c7001469e8c05190e150c2714495800a34bc602827d190d114e2298caf194a1254654439b81f20e6a61cc7070e2248641964aa3800a1a045514c2d8f360e9c0028681159e1df468d41138ae23052043c79b010e0ae41d18112934f30b41898676824f32f461c8c771a92269c093439397a200143408c94849f0014275878f0f321e543408787056e0e4c1274c91802632840728bf697cb2f946b540b7800a4cd405b8c9093ff001427586ff0d0e0adc8d449f1802632e40768ca093a7001434089d313e213dc4ff412f9a0a0012022c00509d64fcc6978c05185201146954113822604ba6acc7110f3610b48098d5302c6353a6abc207042631326aac005007620748519091197231dc9de8bf69a9f32a46438c65039a353a6a9d2211aa3486c90f4d4f800a13ac65493f3180a40246434ce1a94631ea64dcc9b0532327a21acca902da34ca1c5cccd07163382219c79b07521c4434086ff0602488490f8435086612bc6a44c6da1b232a236fcc9f053a32920b1c6df02c51436636850d197930b6026804718593536002853f0a8235824bfc78f0f2a014c189833112fd314662893469a970c5c3c78795040e26544bf4d49800a13ac9814cbf85720e8a64acc9b19522fdc50a8cc298db05bc0b68ca498b332fc6368c9482c732f40b18c5898b7012c0248c5a99ab33a414c8cd49a8b1ed440b4d278e0e1bfc693876a9a8301dc03a90dc87c70acc1f14d3f81520052693cff90edd348e39e8d069a2f4ad4683475d8eba3ea268acbcd15210a561a2829492bf1c9c92692fb0ee10d5e1ab870d0e0a257c64b87690aa6543266cccd91651344e393944481171dc415f90bd0e7a41ac0458d069a23343c3f18f909a1f1f843ef8f8c81170224045840c9a1b39a40ea8dde9a0f1dc4936876e9a0b14dc2a08d58954f2a9c5c54295852a0cb2680c7d307c533f64d8860e99f71d041a9926a93271eec4c94ca3a8962b641f78b02991f200c3534b2f9d2e4e8474a4b178e0a4322564c73f253e1dba561c585241928461558c8e85c33e947a28f9f05c228424c9c7b7162d237e46f8b2e8bf7183402a899287e32b0c1f845f58bf617d2561cac30c762b245b64b67829e11cc10d4b2f965e328c0b18e20880f2d9c35a840699f30b8c1314ce38b0615f46fe4a858b0638521beca851c7e0df47294247a182091a5a6c2b120292d1e8638bb8968b36942b88f8685131f0c144488b9116436a580c7b912ae45143f34ad599c64bf2562c5cf0b9a2d323bec77d0c7618dc5a2477d8efa2d1a1f9cd851d9215c476643f187e62b141f88ad487e70fcc1f78b0099db200c5c34ceb900a2da2673c7370a1e2384498858b23424082444c6350fd61cdc4444ce581ce5172671c4510ae932d63df8637223d31066208ba8845721641154cb399a22e2a629cc5328e116fea3285be8a3f1b4c28f4b9b82ea4a3a0a4c7d1173605222f9cfc10be64782444c50f0cf6173c8388889196a244406082c1126232cc1964af38a1e2bca669c7a909ee334a66cc2291615334e3a087290686472c3b786c10b560692668c80516812bce4ab87df0bdd273e4e78af316d5333e4018ba0998b173c3dc86350a1e41c452a891112621f7c4ab4cc18ace18c637b8630996b159c80e8b428be704c42f9437b8a1e0dea4f3c14913cd10861af84208def1fb437b4cb384f2408228fc51f29ad10a6236842893eb1d041a1943e8e1727d47c7400981be0022381c7030e161da2630cebb03ca39ea60ccc1918c23c6a658cacd1d7a07c47314ca391be2cbc71b4c4386a255225b3c55126e6286a5b0cc4316ce2d82137c2b704dd320e3cd8b65075131a66348c8288230e642084c8b991631d40f18dd690570394153882a992f1b6436b808c849b09349c04319a1f21d9418c4c8b83ce31d2415c2e510560bd263cc905271531366268a4c8133026414680309833318460c4c759c263b7c0f08ea898e7155c50d4c7186ce0e9258ec46308ba2c72636c261099231c2379cc6d03a21bca636cedf03b6379a630cc61184239cc0ef8e6a8f0707743c14acd83ca07ac73e42f1959a0bc4013941c98d331a40e881cd1d4d31a676e81d71cdd31860e881cd1d5131760e781cd1b993136524843714b930f65998dc0986b0d2c00c4c339c263aa40ea8f1a87bb0c4c1ee4c2ba12e4832612c3f92025308e39f944098333b0c0f18e848447057c1114c17a3862a6a604c14525392fe616a846b27c92fbe231846515f52fb620083ff01192a9e5918229160d2a8e5538abb09ee2a8a1dfc7ed077d10d65598435165124362b3890d2ae92f7e6fb81ed1d092f3652e822914ad2a4e1c082e315252f062368216974b2b448754b838e0e) (ReplayFast.packedGroup 6 0x1c1c7f486ff038e004c340868723f21e6c1d492b70ed2273c0ce8d050cde1c4426184270362133490c8d57066230e2009c0070dfe071c3c787071fd21984337879b0d021a0c93586db0952273c26884d5036226cc009921913fe0ea45a386830d021b6c4ff847307920cf422940139366273c26a84d10d061a0436d84a90176046c1e48b46800f1e3c383879b0dfe001c33281bf037206f412087f9033a346c4e7876901b60e9461b8cf4800f353400286810d0602f400381c5035a0114044801309ca005465c8bf7072631dc661857116ca024c54a82dd23bd005613a80138926353438386810d061b6c5b986750e9e51041d7855116ca269c009850d002a096c0858c9b1aa9004e5b98551134e1a0c34087070db651045b283af0e9e19d42498d4d098602dc08581631a9e35540098c9a816f30946704013802600142758d5519aa0e2c56b885b053242445fd8c7d04fa33a2044c045000e06b40e280bd1a9a001404480b70a1a0bd416e934b025625f41898c9505f232e45fb8c9f01ce15c44bc42f9817a001c0e281ad008a022405b8275802609d217ac79b16ca0e8c6ac42758a1a353433a80152456353c55c84ad192a316c6aa40b793660014275878f0f361a1c342932502f20aec82d946317a20e4c095803112fa0c4c18b8a2121860f9c2af80d127ba02dc50a85a903a6077c64440b787260014275868127e610d466e89d509c502266a68b730cea15444d380890a1a0054085922b1a9e2ae42568d550dbe355413a86830d021b6c3a78687045a096c42d902721220b7405b427598020a745fd408996e615444d380890d061a0436d874f136600143438685264a3124a318bd102560eb4018897d237e0c5c0688313033a09d465c8bf7195232bc2b88b1d0b5109d65e88d4d100a131c21a816d0b52324c0e88d46808b001c0e281ad017a1a04022849305f209d417a8bf7195231dc61f8ca11056329217ac50d0e221bfc18289f11a9a08b442d9091092a10cc5018a971aaa012c5fd8cdb05ea31f2219c6ff0e0e1db400284eb0d021a0c3c39013054a314c545427585f21a049928a6d10c21bfc383876d092627c433a84d1095209d41e48ce084eb353434081631516355430c8a1c808b001c0e280bd05f201149928ccc808b1bfc383876d0e220c1400284eb0d021a0c5368bfd16fe12bc5518b6105ca3052003c0bd000e26cc13a80450866139438386ff0ed21b72272c0050f1e1c1c34086ff09861da43fd819d093336bc8c484f719d910ce340868317b5011605e8007136609d400284eb0f3601141d28c372696354c61d8d3327e6311c2ec8adc808b02f400389b304ea036c0224113800a1e3c3cc879b0f2a1a0c3c38c8316ca536c62484091aa6337430784e5075a34cc6238d2b11863192022c78f0e0e1bfc34186850cea1da44e7864d213e335c2998045022612cc65e87df1985044e00286810d062cfc5b0830d0226359a06dc6810d061b6c49080da871708b424c935084eb1bfc13a82f90e0e1db426884a9065f11c45a342f98e0e1a0437f8683065d09d638886ff060a1e6c340868705f20e9413a8d5315250be638886ff060a1c1c06d876d13fe10cc5bf40db8f361a04343902707524c6a003c0bd07160bbc06d84c52616124c6288d4d000a1a0434182f90db615443a783af134e096c65c8bf71a92326c003425b800a13ac0098cd515ae29fc98b40db871606cc05e8c511a9a181498582ef0f360e9c00284eb0d021a0c17c86db0aa21d3c4d3877b089e169c4a391eb0622036c0ce813d100a2a8c66a8d5504b62b5a3bdc6830d024cc436d46058cea31446a6878f0e0e1bfc15d86050ed2273c3fd8655240a352a302c97f05de001401d86810d060be436d92610aa21d3c1d68887237e067440284c719722fdc63b8c9b15a5131e00284eb002608b466a885915ae21cc3bd8bfb0ae233a21c5c1b3017a1a04343838b0892112c13a800509d61e3c38386810dfe1a0c3b78ccd0db612f42548bfd0ff6131c5c3819d09ee36ba1c5c0bd0715049e3cd83a725ea049a263c005098e359c62a8c15134a3262263c6810d062ebc5da438b800a13ac38387110d021bfc341876f199a1b6c12784a906062cfc5fe84bb272e2ee205ec1c7038606c405e433f8f361a0434391f9075226cc19f92191aa6131a19fc79b0d021a1c8fc83a90176046ca6d8a86817b26cc3cd86810d0e0e2c05e91f907520cfc54392190d021a1c8fc86050e0e1c4426183310659131e0028ca91a66311c6438c290bb2131a302c79b07521814543cc3b18091b763408683182518163c787070dfe33bc26187690ff6355c682819c867f0cfc1c54207800a00ec00990a2817b19d44d987070e221a0437f86830ede333426886db017a4864302820706620c9a302c79b0d061a0438386ff0ede1b6c66689ff075212a4a0a84538d061a0436d8c4d19ba2a1a05ec00509d61c4437f80bb017a0c0408d82b700fa083c2af8605240d0e2e62889b31a9a1e6c340868718da47e41d4838b0dba354c82d8d330fc6342a1c5c79b0d021a1c8fc83a9000a0b7405d811b29b630ec56784ad08a60c441c54c6d936600143c787070d021bfc341876f199a1b6c2548b3f18da0adc4ff80bb023648146784c6d886631b236ec08917061b7268dc0050e0e1a0437f86830ede1b6c2548805167d)) (q (ReplayFast.packedGroup 6 0x25843ee83bc8d032ea4237906b249619de5db8cc51719187632890508a9b19343e5865722c619d4a1590170a9a29f482694f4895f110c8d884af035a06644c78267007909ee13d861997aa200c5eb46119ac6222a197c7bb23b109ee13d832f139e33b43089189036e18fc4018b3708c61ed43d2808706be11c4a828af48c2315941ba8803166e2c645478fc329d90dd65948b0b14ea061ca94432f939e0cbc13d90f315222eec5c58b390b9a061ca76890f0f4a11c4a828af706be45045f3894d17325084560432f8d4e09ee4e791a504f6459c676918910062c645a7832f0b9a3f1c57a85dd151d0cbe31f81b684f72e2c5dd832f087e2eec13d8633206a457c23587930f3a44ec267427ba1e63f1c48785cd087e40d48af846b032e06643c9879d06ea133c58d91390062184413d9488865f06dc1978fc7121e23f45e5918b163517d689e85f5209518262de90b08ad7194c2b589e68c0b1eb422d835d010f1734043911e834b1e942b284f70d8e14b40d28633253117ee32886748beb17142e18bec8bbb0d748c845cb94ba29d40998a568b6f04dc581437b8f860dea2d4c4651865131616a84ac86070b7c18144c381ea4452213c4c3098a109a2d3c63f0aeb18ec5374005800a1d722afc0050be915660028b9a87a700141e94319800a0c621c8c005072114ce0028c08884b001421240a7800a029a290c005251d14360028b9489f3001451b44ef800a28f2272c005137d138e002852085e700141794291800a0a421f2c00507c9136600289ac899700144bb44c7800a53ca25ec005286d12be00286cc871b00141c643c1800a0f021cec005073912b600292ce895300143044499800a4a3224ac0050e2d114e002879e8807100c20289a888832d5c5a8913f160510d65a894fb169110ce0a685fa8777136428a43b18e621cd45f143af8a1e41a21cfc9170b690e5e382870d0ed104be5408a8d151e04bc53d8a6f072b159c1d8429588de41ac3a582d5052a40a21c9c74109f104be0978a8e871708b4197433f9f922d0a19acb03167a2c7a198c0a915210cbe5e5863917ad0c1653d863715010c0e5c7864514d50be69ac8a0685eb343c6888fa285df117457342ed872e2f9a152c45910f109f64038b5a840f1edc103427b8cf618748b38af684eb3afc76085711b0506de0db8a9084c309ec358425b9af63a042b88e7e849f39b42b88d78849b30f46dd422d8c7e45d2103c72f2a5d079e0f3947f03ba07646ea41e79d663ca20e0c45d08ca2c0a0ddcc6103a6076473441b790062a3a08dcc19023632c46108e6a833b077c658416382c606740f581df03e6376a0cec1630de63b0c0f38df682c7058c0ce8a771d7906760e981dd1bc1058e3798f1a8283520c5dd412f94de16bc53340118a7e004204cc04f013104ae0c28c8a824f16841cf411b83a62b32089c14f16bd042e25d8c8c81b71ed44c9409f813e137a05ec2ed049902ee3d483ba816f00dc56940898fe21d9a043c6ef0dd901c62a885dc808b18d452a40158c86172a009c7a913e500462b880e7274a23a42db4005800a0154028878f0f3200448e2927b04c100460028d4100aa014403b86610cc62e0c0db801113a620e42654011836e350402a80510d021a0c5008a1f14561b0c2654007820215644cd4005800e19b400a83350202001403880870926001c0098005002a0cd4331866d0ce21c3c38881c3035a011428684cf0622325404480b7002206ec69f8140816f04bc4d3820681131a043418c531985011619a87070f1e1fe40ce817905760b9c0224087800a001c00a8101066a1c1c3c786630ff219b44e780718b86550c9854013838a0016003801500260d2c00386ff000a19b43318015066a004c85c8a830e0e1e3c3fc819d00e2021c61b88051859021e4d98921022501c600380050cda005433881b1067d0016003801500260d2c00a82ef000e0cd400981c70cda198c37f90b9150607042e181010ce206cc98589a7025e3144383878f0ff20674002803b057625fc03e90c3021620544248c59100a1df200ac707000e1e3c33187f9033a19b433887110f361bfc00a80710b861dac87b90d31a4e437454182b90112021c18084d5074610b43be8d531a6d02260e2801480e31c1c3c786630ff206743368671000a00ec27587110d021bfc34186db038632440e28305139e124c26a932514da2ff4682886118a635ac60a854102da0b944cf90a2808b2a0c2204015800e198c3368671000a00ec383879b0d021bfc62880130b861dac87b90d31a4e43741ca81c115060a5c4f482b9025e19dc00a8c911042217402284d516f90116003866d038204bc3388c51036608b409340158e0e1e3c3fc819d038e135461640138cda1c1c3c786630ff2067434186810db600148c48c5317c9001e00380130e0e1bfc95b87690f1e3fa40ce80050d021262009c0130f1e1c1c0038fe90cde1a0437f868324d61b6c2548015139e13444d9832e802b1a0c34086db095200142758787002a273c22482a5033a1a0c34086db000a13ac6d78b8718a628e498b84f709de330c6b38c1502d601c200ac6830d021b6c254819d0e221bfc1278303139e12f4224843f1b5e314c55f8af50aea2cda009c1c3000e1bfc0e3878f0e0e3fa40ce879b0d021a1c00991f9256e0ea43b48015187655b200ac0070f1e) (ReplayFast.packedGroup 6 0xc3e0858f09096e3bea181c18720350c0612089ce85db2c5c1934289862e0a2216fc55d0e0649c2163c17725be189c2bb855d0e050a26189944e84f71dc49d584b884cf0d2c825847105260c92130c73f0b4906963b893ab09a906765688d228333261c00c411b8c7e18e45ac409f9832067408d40898a1e0112043ca71060629c416f86370c7e29a202fc3f9292900f639b9136802b028401e90390e7a00540a280870f92458c32c851b0c662554620805f0b962ca490a8bad16162ecc3e387a312c1017e620805f01121e9430d8cc91f76350a043c0a1007a021c81c81990b56198c82487b3034a027c5d641a5aa6606944aa85cb18821a1430d8261189e04cc5844199814200f404390390cea18cc32a8199175a2c2c5d48b8d14ea2edc09b87c7242a0ebc5a142618c36436c022890f0a1e23f48c58b14834b25540cb41998c6625542e58c41032e1e946648fc7121e23f48c5862f1159065e0d28b0e8187028401e801508f23eba045c727192e1da200ac0a1007a40e400a87c922c6146c33192b52a8e022c5d68b0b16a22ea45728a7517661fac3e3921506ba476c5a786790f01022e95a906b08a2458c31987c90e7a017c04489551882022c583914d1625022e09b918b11f6240c818889d1f8e0cbc56f408994ce29ec8a68a8880bf2c3c5bd8bbd179e1f1ca9f4015810e40e402f80890cc654cc00a808b013f19dc5d4408b8812255463f85cb1882512c342861b1f31022602f8087207219d432a80150fd602245858b5117522b9453a8bb70f8e173c1ae91db0cf62d3c3c04089881225544fa8c7f1882354c227944b0c363e3200aca81161e2d6c5d68bbd15d22e5c5e991db28c20052043c5bd0bf5017e8878663228e11e41a5808a807b0284879805f17ae2eec5c58a41148a2c6c2e680871522027c0a286a70f761e943f88443011246c45608185035a065c0cc872528d61b9401e91391222243c12a88df11c224c447e878523162f845e58727095e13fc13387cf09ae2f9c8a0836506c60b5426584d909be2e8ca86863d0e6e275c36080c3058e52bc130850a813f017c5dd8b1b01421a9c61a80ac810f017c043907d0d4d021e02f8b1b17761a9c13d80ac80bf017c8ab805f04a2027c02f80a1010e0a2417686330a46169a176c3010f82173440b82ed088646c40c281ad0c561ddc01e890f1032247c12a88fd12e6270c0548cd119d6250c4028b4916c653fc2204289851216f433a8633061e33443e0860502790c3e2e68b4115b229847e387ad0bb90a2618085a705110c0622d846514c10a262e687c107ce205c5b7860515c1027e02f809f04a32014581409f80be028404382890c12173404f918f08a20942144c08700be028420485cd0f82182404f819528860d6c128845b16822d2431d823b16c62b641f7888b0cf634645c48b6884a320141f3409f866a26f42794087925a017e050805f175a2dc42b28087186a0dd2043c27b19b1017e0508251010e017c52b8b0f160e18fc7e387b5103225cc61a834b15f63e9c4278405047613cc04f8b1280bf0284128828900be30d4176c5cd0f820c3c5e68bef223e258c40b8735164e0bb411d85bd256a2cc2144c3450141021e1448345186a021a02fc63300be169a043c5cd0f820c041878bcd0f5a0d7431f8465010d0d1661a87ae8513295c5878b070c7e3f1c48a9065051230d457d4289958e54ac1448a9a861f299c4b18b2286032b2c4b18a4c84a30284879827b0c121ebc55384f306aa53ec40c8973121e17341288afb158e426c3d687b522820efc17695371625094631d85cd0f8255d4230823b0f4a0d2c5988acb2a2e47b4176409f8e4e167436890d30dae2662044c445059e1ca43f88343097a24848eb81b1236244cc044878b12420d0c3a08729245a027cab7900f1e3e278c128428f832a5342093c5d3051e049a13dc43f0fe20654236827b127210ac26884cf0c9e1e2c3c9830f0ab2084a144c72906a2434c225955b0e820b2c49084470eea0c0211bd503042d02860979533014105260ca848681431864214812f01422fa45c38bb9166e101c11b8b6b08ae05241a28bc8829317343df8cb5102e0ec40a48ba0846f101c0978345080e02845dc85cd170e2fa40978bc90c6e28c43df890f11fa08dca4c8ba1051247242f74407814210a45a340a18142273a1f3cb03208a2d22050c803085204bc35380a1179608dc0a08ba30f7201146628507296902862398b8b1776193c5b38949029e1f4ca5280a10f121e744c7860d07ce06149d3840704961c6ca364429825e3eb44e743458c9e25243ce87d3029e1224aab898f051a0f9a13dc195178210fc236843d0852537a11bc4770ca608dc8ad950f0cea06cc2dc89c7282a0d1403e412f84f604bc8df8b0f175a25540d2c133165904be13d91bf025e2e1c5dc8a8f163244742a68bc8825f06942a68bf10b9610fc237906b22fa492c319812e834b15343408683061a1a043418955188231fc31c8fc7121e23cc47e918b15f6069441f85f10d42106c58984eb182e45cc56346858c7218f45c946838b9a1a0c5838b790266462c31c8b2311f634748f446838aca466c62086391f8e243c47e910f1fc61f248c593e90de22c52340c681100e2d42340cb7114ea153458587bb1752173c31c8137215e243c44c88fd0f621a04594836108be))) (q (q (ReplayFast.packedGroup 6 0x24c27b85cd0a5a0ce42b287ab024a151407380350e4219e43f5805d0c56215c13b9335105a20c447785b528ea16042be818d1036136c164880e84ef1fac33c85cd0aca13dc39081350a5a2bdc3d58125115e247c49383390a8a23dc485946b0126177c08f805d0c56215c12e82970c66039c01a868905ba09dc30585b511ce0b0c40d872d0a06151430d83f5073e531431645038b7e2e8a161c29705ba09dc02e946b058a0b0c0c6880b298a135c28183f50c5b3bb479b8f4d048208f49c8460b921651ac2b287eb0c1518ae0738035119e20bc2da80b10b0215f440d84db05862042305d4750b020634162881a8beb173427b85df02d2176a2eec5cd058a0d7ca13841e8b0714fc2c145d58f4a1e9c3d18ae28b53183c3ce8d008b47199433080148b431ea487185da8b330f1c17b4593a36e18b42b28b708b1f01cc2bd45899886156ca20426987f609a417b457b8fa614ca2b7c425292911ee0a794b68323122411885bd0ca60294a239043032211ea2b5c44327cd013e32687cb009d131e32584c68a23057c854813e898f14a42ee44c595fe3c0c0728d92898305dc19143ef8696412c3b8894b0649007600e83ee818700740614243803a090a16dc01d05b5091600e8244895b00742fa447b803a15aa045c01d011511be00e8cfa833300740cc4403803a100a097c01d025d028600e80a0802b007400a4007803a001a1abc01d06ad05f600e817c88db00742d14457803a325a212c01d17d9102e00e8424814f00740534353803a0d4a1a7c01d069d094e00e8252874f00744ce4395803a2ec2173c01d05cd0db600e836c86e300744224323803a22ca186c01d0c150a5600e8510848f007426040a5803a02920f6c01d06e1067e00e89a8819f00744cd408d803a265a03ac01d20ad01ce00e898e80b300744b34055803a24da029c01d1ffd00c600e803080a30074046404f88de1ff2010c1ed1ce5007e0ec8df0803b007400f8055009e28ec31784710041013e02a801f009e11b45fc89910396016400f8241003a013c028843f27ce11ac02985a91369015600e87f3174d014e02a801f003a1fcc0398053009e11ac16a865f0b260cb202cc055003a016431b8a0880b3007403980750c8201644f2407593fa015602a8051019e18343368072804715bc2564021937208a44e0401f803a1fcc323401d80ea007401089cd100e28ea00ed533048e01cc2de87ef003e0074011856f033e1314029804f090a0c8a123c073009e014406789950ce20cf2067c66300e50086120801f003a013c02880210ca2492c32e846f098d008631582410e8601cc2d5801f003a0084027805108f21dcc14a9533221e18cc0cf831b130a26344c58991072a262203ac0730cc601cc02a805100ea282c336860c80eb27ec06780730b7a27b44ef8a170c6a08ec6628a27146601540298074819f2e9c51f40778e42163a03ac6d12a7501ce03a8073147501d65d38073081611eca998a3b074e193403a80cf048e0904403898080eb01d4a99801d00ee007c2058a3b033e013c0288457172216bc23c830c88af102c23d9533147619941d3c055009e01441d386750482069c5048bf114260c3432185af0baa115c0f08e1888f701dc03a8a3b02461934403866f0af611ec4e6457b803e00740278051098f067c19e8994881716844f542478e86263428786750c66262c5a182471305033ea99898880eb01d403bc485019e283426340758e861fbc02a804f00ea01dc0678a0d0e9646f48859403092a1f2c31982c105961b8c51d8a2f138227ac504871f0d8a1fb42878fb91c2e15ec20540738b3216240398647939a201452340738e861cf451780730d821b0c3b48727144501ce3a18a2f2072282428789571266240403945ef8c6a173c2f74073941201cc02a804f00ee27dc313861b115a2a147db45a18ca216822ccc9eb0b3216843288a468b33013c02a8599100a412c4e642ed8e820bb2236c04f00a208bc2368195042518be029804f2a2116e62dc8f7a8c5742f439e8743009e01d41a5847922511866323863d17ad17fe6678ba28bf751e460f81d9039a3b5a2eed1d10aba40ec15987cf0e8a533431282e70efe02322dcce010afe3dfa2d2cb3715ea10dc55f436586ca0e8a2c8c5b308a5163e2e6856522a1160e2b88ce48ab34efca1e454d9daa079474f45238f4e10e48b6450d8a1a035a28dc2c508c610dc4b5450b9d46073478a43e787ce17fc8c044ff88a2458226fc11522ed136634e89e107210e76088815528360e72267c39925a912fe0bd943d232a044480990050bee14ca25ed28b24190ed61da84b782be48421cec5f7073912be3be8b5d0c6a2d6223ac0dd185611d224cc55b1435121e2c7915288ef4654088943d07a20f1435985f708a511a615f88dc88c33c2c6c685711e19115e2c88dd688971fcc4e742458e8226a41a9876e818719840614243848a090c04644478b8a4bfa20dcbd716da2bdc5488bbb08362ce2220c4bf089d10f652d846508be2c82214c10f076e04e2203c04701c600d49e143ef8aba023415f954a865f04dc19743e7893242721d7c5830f050b6e0a282db06e90e9e02890f086eb10ec2344365838a0e9a1b1c6d121764b549ea435197f2412c1a2d0f909950cde231863f0f790cd63628822861f0cdc10c410b82160c3c25084a51ded) (ReplayFast.packedGroup 6 0x5b62fe8d29009a016c035853d2789059e1eb8d2100c60f346388d09188a05dc1d6849f02de05b4692855503ea17e469a81df2542216442e88c91146125c665806b02cd07d60bb862682db05dc1e68d0907ae348424f8063188a00dc0b6825903ea0ba602682c9a5be34a212cc1cb03a2477464241f582de016c9d490550a8634ea0b7c0eb01d234b467982af064505b60318c45006e016c2fc85fd1a6a34a40ef804d0a6e4154075816082d3505c69641678df234ea0b0c66d1a5905765f5829d05560a8c66f8d3b19960f541ed85908243421c696406b8cfa19ec2f085fd1a5214f428a406985360a7c679830d1a75018e03180690372329a031c0631a1205dc5f58297054e0a7415582a319e6337c69d8ccb06460f541ed901309b215741c88d2d1a4a014451085f701f2309c0388c03162234a2034d01300c634241d6805b17d619fc33d837900d221cc1408cdf07ae348424f83f7097e228c0e5885d044d01a603182f7028a0de46848177075a016c5f5889f10b20fdc25a849f19e6348415a832307a634b42fb80eb0ab1018e0bb805b17d611dc1e681cb029e404c66f841507f60e640258c6b1a4a26c466593ab282e00ec14c82311a5a16c4653405b8cfe19ec034805b194e05940b5815f188a34246318063075a0f348098cdf246a0972031c05b194e057c6318165188a05ac684816d1a62056c5f5839c80b7096402d806118c605740d08c4480c307d426f405b84b2018c035867d190a016c684816f02ce05846988c4518c6276c8ca8c7b1a6a072c0fc85e10bfa309c69485850979016e0dc8c4502ba318c0b48d3104b22fac02d814504620f9a02dcc85037231140ae8c6302d234c4084806100b601a40ad867f0cfa0b2449a88731016025c61381210492337a164c259285e34ec03580690cf619e436782c927650b3e3398d2c85930aecabe425d8cfe19e412e425984b234c40b482c884bb0de41cc825c84b30964631815d059306e462242c381260a0e0da8c0284e7025c12fc1a1190909761328cca84b308c41d6806100b601a433f867d0cf60964613825d020a04540888c85188a025c0b3880d1a1221d41e6828119bd09761d6806b00d2056c5f5867f0cfa19ec9639285200a17842fb8d290a661454468887b0502097212cc06b00d2056c5f5867d0cf603c412c92c7250a40142f085f71a5214cc28a88d110f6092412eccdf079a3424809816718890966035806902b619fc33e867b005a00940a6811101ae31142bc81671a120f341e88cdf04fe21f446985131a52153c2348c78849319fcabb412183f203c415883cd250e23944d891f525ae2d3495c411f90a210f206dcc75017702ec0f481e51b9d02ee6f081ef1cd502ce19d93f1214d02c63a382931f8211ec196852701a207b203bcbbb00bb2bdc3d58b8b0b9a13dc02e80b300ee4ac422282cf09ee1c842b285cd0d821eac33c87eb11ea23c485988d9221a242c4a191e30dfa51ac12a80ab030a0bfc8998fcb06b61e4c1b7886706221aec06d407796722e2c03b88f111aa017405d868d15ee0974345803906be02cc16e87ab0aca2eec2e691e30bbe17d42ed857301ce0e0c2a48a45103a424499a80b1012a508a03bcbbb15ee017405980bb17161594485868d04b21a2c01c835f05ba1eac33c87eb0b9a3f1ca3588670312062c08f85eb0bca209c03b85db11ea23648f180e7266a2914414411f95ee017405980bb1716242ca35818b03120d7c3d586790fd617344338fc70aca1a3412c868b00720b7408f80770bb6151c47a88d923c6039c99a8a45105a22dc40788270afa1aa428b411f95ee01741af87ab0cf21fac2e687d710cd02ee5c5811f01761bac57b835f00ba1eac5dd86790fd6173427b88670fae168205dc0bb0b9a2eea05dcaf706be1eac33c87eb023e02ec433411f923e2e2c4a18bba81772e2c485805d0cf21fac2b2872110362eec27b894310022ffca768013124e15242f288db0ae6039c3a88581073d02ce02e8af70f5619e43f580bb1776173413989dd13b22abc592872304be0d7c21b82c50d92092487a82e905d60aa408f82c30166048441683890d3621dc449888f031242cc45388670d264a6c278880f104a0ee41414249886e0d7c12f85cd0f56220444883bf0fb20e1208fc2c5086e0d7c12f87230b9a1eac4108815105a21cc164811f07ea0bac440887f118e22441df88a7070a107c94d818b07660a0c349824909e2202a141c6ab05050fd616180b285930b1421b835f04be1c8c3d5869b1106062c05942c3886e024c2b485dc84e702ec5dd85cd00ba2bdc27b827304be004c5cc8b3906be1f94492427381762a8402e8bbb0d821b0c0998abd24a62a7205dcac117160b0c120843f15ee2eec12f82730f0a249c0c288db11ee02ea161cbbb16da2b0457b87ab04be09cc21c87851252061444a922523ca2c6a02ec05d171509de31c88d680bb2eec02e874f0b9a0ce430b80a1100e09045b6418d84820282092c64b098e4afa02ecbbb17162bdc457892711ee177c08f8135123e242ca35809309ee17343d585f50a5a0ce42b281250a8a039c01a87210cf21fac02e818d148a18ac47588570c150636457892711ee04d448f890b28d617343d585f506721594092854501ce00d499a882d148a208202ecaf7115e249c47b85df023e04d448f890b28d6)) (q (ReplayFast.packedGroup 6 0x1f4665412f80b205c46848553025e04040bb84c1011a302c14b82b51a76337c0a38cca82e30aec12541578c2e0052031c617025d0166005805900c6005203ac67f0cfa05540ab81050396202c184406380b2329c0318d091a5a05dc2aa81711a760af46338075184e03e460186270cfa17842fc85fd1a6a34a45fa883d274105c60bb80eb0016016c33f867d0556151c0b88ccb056a014451080f9184e300c023803524ee02440b6880b020a05520b8c2ab001600e40b68c1d18f63214622807d83ee053202cc0631a12002c33d867900fa34c42aa830d00b207d469d8a11056a337c665814718f631140aec3811561051e01c867b0cf201ac0b6859511a101f607e817300c6342403e8051057a026203ec5570131018e00581750576018c03e8555025e33dc653412f843e03ce005801480c734b4005805b0cfe19f406c80fd01e603e46538c271806011c0488035025e34c42a28063102a202c0828407039644e2097c0910016016c33e867b0c0e34d42959387041e321469089750591018e03680f9180603cc613809101fa329c06c81751a5a002c0318c45075e34d40978349225904be5f58379028a138c0e5820525b23212031c00b17d619f433d919518f6072c2f09013028a0e3c2548d290a2a20f49c1400b80b6002c66f814702ea0f24690812f1a4a018c14b829f053634ec679807501fa03cc07c8ca7184e300c0ed89ca80c705746228037025e34940a381750016337c02580631a620eb402d867f0cfa19ec140887d10e621ec4698171056e0824679824b1a5a151493b881f1806036407580e10a96329c6138d2903f248b42bc85128497154c080807c8413051c0b882b7075a19fc33d800b19be0a04439885902ba311401b812f1a4a0f24690804b00c634c402d94191a5a154c4d1807d194e03ec07a84a31806309c0ed92a882e30eb433f867b0016337c140887510d604bc692814702ea018c698867919961ffc16e81710a8a15246968d3b011a0afc67989a105c6300a0b8c3ad0cfe19ec0058cdf0502051c0ae887b188a00dc0978d2502ea012c0318d3100b6207c06c83710fbe34ea0aec1470016337c1d6867f0cf619e4088901324e60de46658299246d04be0a3800b19be05746228111025e0a649398cca82bb018c69885410016337c1d6867f0cf601c4462887b0509051e0058cdf00c634c41d6867f0cf6342414e828110ea22fc0a38c4502ba34940b3c54100e10576684800b19be0a741d6867f0cf60a0443a886b028e31140a68ccb18e2018c69887e51a76155c34e93ff005e14020a6c67f0cf20e04132414780c634c4684800b19be0a743f28d3b17d604bc69290130aae0bdc26c82b90d3a4eda097c3ad0cfe19ec0058cdf050221cc02580631a62016c01d8541102a06e40e18ca70233038c601400b879a34240318d31001602663f28d3a80e319f433c85d909f9002e1eb8d21079a34241ed83d5075a2fac33f867900e20264679849d0016114c29985b32026332c622849707023034450400b87b60f545f587890016059c04c8cf300e20acc1eb8d21079a34240318d31075a016c026853b025e34b407681191a4a138492482f71996404c01c8c4507024ba2097c55b1346329c074811929223492005c09919e601c415983d71a420f3468480631a620eb402d867d0cf617843018d29009a14ec28a88d1119222944a983792026311401b800b2832329c696855b134502660ae814d028e023469681710c061744694812f01c2039c6138099180505c60318d3102ba051c0468d2d0a8a178403882b307ae34841e68d0907b60f541d68beb0cfe19f433d86790af6114c80985b3188a332c1c0826510d221ac46488a10a2a125c694849f11ba03f4653415d80e20f5c69083cd1a120f6c1ea83ad17d619fc33c815d08a614cc2d99013199631141c0826510d62284250849682bb0f6c1ea8beb0f12057409781679a5215442e3415d87b62fac0ae8d2d01d603846538c2703f213e20aec2b30ab6268c65380dd0626309a097c0631a6214ec0268071079a342402d8beb0cfe19e408c8d2509de0bdc66590130072311440e8381181904660318d310a76013402d867d0cf619e401d806f11a622d428a861b09f901c615983cd1a120f6c1ea8beb00ca01b40ae82a3054e04646658cf3049613bc18a8d25025e01c40b3895d04e205c434b808d06260c2c23690ff092904be3c480631a62016c5f5867d0cf61784300814f0952051c69a8d29011a145469688c9121215f447385d90b6a31140dc874f025d059e27382f280c705dc03181670412337c1e68d0918e20aac15182a71a76332c679855d14360d0496a420982ce2fac14e8299053e08246848ccb1a761f4c2fb85fd078a15741484209853a0a7c0b4cd09275634ea0b3c2af0412329c1d6867f0cf6059c66f828110e62164025806302ee016c16781cb210e05a2167cca7188a00dc02d9455005a4d94692866d1a5a03ac29f8814855f08241d6867f0cf6059c66f828110fa234c031867d0bc217e40a785fd1a6a34a49d085191a5a15e42c28c27245a130c0e44209875a19fc33d816719be0a0443e88d30cfa08242f085f90bfa34d469493a1059d08261d6867f0cf6059c66f828110ea012c0318c45006e19f41048c85021209664068093037a300a0b3c1670cde329a0fac2af00b1) (q (ReplayFast.packedGroup 6 0x34c445e884911920004631804900b619fc33e867b020e202c4a285e100ca01bc04d807d184e33cc0488c0301f201e46848007019e34b42a78d29016b15fc28940798002318c14e807919be0c4469040658016329c45a8847118a21c40008c6300ca03a407180eb19e6300c6968007001a34241bc814d05e2332a04dc00118c601ec4a285e10092016c037807d19e6026c18b8d20813700046319343076e025e1898cde80fb0a9c154816880f70004631804900b607540eb8c271a420c5c67980e900de0a6c18e8cde80d3002c65388b5108e00046318069188a041c2ec943280eb038c0d48c0280d300ec45e88b50016329c0348071835a3212034c8490002318c024805b0cfe19f426481cd021e25ec2f085e90272202c69a8d29075a025c0498c271806166c91682111a4210a466f83131fda33cc69d80e9055201ba023c1c31805002e45e803b008e01a469885d900163112034c8c510f60164460882d116a22f401d800118c6012402d867f0cfa19cc696807101b203f407880f700de33cc6138c0300d20a9c15080b50122337c6848ccb05ba202c2678107188901c63398d2d02fe231443d8059117a232401d800118c601ac69493df0cd234d2035c8b5118a0004631804900b619ec33c854f13620a5c03780ed19e6302c06782b519be34242ca8cca80b30004631867b0a8214fc2a185371a6234b469d8d2902fe03fc24c817d23fa012e66f8d091256332a023c8b5108e00046318047248e3112023c8bd0076002e0008c63009219fc33e81b50342300c6428093021e202a000c001188a06e402540018016012c0308c850002349401d867f0cfa042402c81f9184e011c04b880b117a059c3378d3080b3002c0258061190a04240008d2500b619ec8fa85e100b2232c5318d290bfa34c42ec925902cd0166005804b00c2321408480011a4a00ec33f867d117e059c69885fd1a52013412c404b81e6012c65380011a4a00ec005805b02ee01645778c8500d634d41068c27008e037404b807480d705dc005805915de3214653804b03960004692805b00d634a48e7857908ea0354613406b80b619f433d85370cda34b4843857d268a216202cc04b0396329c0008d250cf617842fc85fd1a6a34a429b83bb116e20dc48c8059190a01ac613820b1a4201c43fa864880e334a42be816080d7037456140598002349429b867b077622dc0258ca70402080c6138d210b0a0caa025cca700023494005805b0cf6012c6989369230214ac2fe8c850bc234d469481d30a6e0eec46488590cda0482025c00b232a31140008d2500b615042ec8071117e22d448388470c4248fc2f0903f190900060058001232a012c696805919e619ec33c807b02e647d48bb806b11da21bc03e8d3b0552151c3ab86ce80fb0094015802d188a2fac04d8d09074e0a9c0a693ff199501ae000800b00f645dc012802b005a47d40b9806b190a46546228beb108601f469d809b1a120e9c9ff93751995026e2e9908303fe0e343e793b480fb0004005807b23ea4654622803700b233cc0258d2d01da0aa40b687df1a6101ee02c8cf300b6329c03d885f013501ee000804b1a5a002c33e88cd00f6460429585e10bfa34d49d08d2880f723340058001232a31146538037009634b402c8cf300b619f433d8d310a8a4e9c694807d0a2a34242f092c080d7002c000806126d2055c698400180b233cc0258d2d01da002c02d81cb000201841008203040a329c6138d211a6a128c4d780c88003072c02c8cf3009634b4076805b190a000469a81fd041a083c6538c271a42128c4e84001990a02640258d2d000234c42a281cb00b233cc076800b0cfa15f42f184bd184e07e400a400180b233cc0258d2d01da002c5f5817700d6329c03d8c85000231140888c7b20264b84a0d85f7073a0e446948d091996013429c8c5680f7072c0258d2d001619f49c38115183a080469a92e10bc2309c69493a1107a01ea000c03700d6329c2aa817703960164679804b1a5a03b402d80c50002025c0498c271806082c0778d21052e128c82a853905910316084806b194e00dc0e5804b1a5a016c33f867d210e2164174880a80d7072c0258d2d001619fc33e867b00c207ec0fe81f9190a348469a8c2712ea011c04b8d2901924b8441a81050222203401b8c4480970164679800b0aa6012c698812f194e268c0308297190a051c0e581f9184e037c04b80c5106e22dc43688770492337c15882ad056634246658d3b029a01ac63d8c44825f012c698800b025e051e0a3909c825f072c26e8d2900b233cc074804b1a6205dc005805b044a216446488730cce34d40978155028f00b49b0412f82ee19f433d85e100d6145428c8d3b00da16141248c2719be0acc4db4099a74e34a203ec0e9009a14ec3e2404b8c2e03cc2a9805919e6002c02d867f0cfa05cc4d1806101fe0a5c642807d23ea45dc8ca85e1004a04146228037013234241b889051a76337c2a4804b025e309c06f80971fad04be33f84670d5a34a204ccc450cf619e43f28d3b05721264665815d19bd01f60058061190a0a5c0b9805919e619fc33d81fb03f2348461380df035e20dc43b827f19be0ac463980638132342202cc05902e234240318ca702e6023469d86730fca34c2031c05902e23424005812f18f631140318d310982307414b82b5190a) (ReplayFast.packedGroup 6 0x11c3388ca6805b16f4261400d801231140348039194e003460180e3006a00b4694800118c6016c33382251a6a21642f68752807319cc0344035806a01a2016c00b1a4a1374034400d80d20024622800118c600344698853005a251401ac04700b100b6034800b1a4a4e9c6948001005a318a006c00b1a4a01a49d38d2926c200a40068d3b0a7a0004631867d0cf61454016c5ed00e10036034800b1a4a4fbc16e80fb001231140008c632446332c016886f108600341c08d0903020a52016c009188a19fc33c87ff2522337c4728d088013002c69280690aa619fc33c806502f600e40048c0301f601b49b0850500a2332c016937f28b60b748c98263246601aa004c00b1a4a01940bd806900960024679808d1a7614f426e8d288013012c0058d25001234ec29e8098801300e4032817b0016349403485530cfe19e401a883b0012014403582b910ea332c4358cf8806b012c033803900163494032803500d2154c0008c63009219fc33e887b10e201ac07f80f5194e309c023809100c621640048837101e0414a2d825d1a1212d4111400980ca012c0338039001201a2031c069001634942a9803900ca21ec03580f5184e03fc65380471409012e01c8065006a002c69280690aa60004631804900b6018c4198873009633cc072881f123601bc69d806b001303fc07a8ca7184e011c004939b1a521614038c6671a6901be01c867b0cf201d2025c06502f6002c69280690aa60004631867b000e04041918c0b056a012a031c03900ca00d4034800118c6012402d881501c6016201cc00b1a4a01940bd8069052e0c8c67982a705520a846848d3b19961a7424740378bc201a40058d250002318c2f385e91a6a121c6944035801634940348037188a00e46658035180601b469880fb0aa609aca00805300c501b607d855302f609ac02840699a5a01b465380eb001634940008c6300b619f403780691a6a089442c88c907960262034c0690cc234c2037c06d194e01a4698800118c607643308d3480db002c69280691a621554696800118c6012402d867f0cfa05fc0d38c85021e06f4601803501ce024c406806d184e03c40288297103a14e404c406d8002318c08781e100f101a60348ca700da01bc0008c6303ca01c2037c1a7190901b60348ca71a5a01bc622800118c601b4087825e80db34b40348ca700de311403d8c2700da01f40d082c3190901b60008c630bce01b469a407d8002318c024867f0cfa034c425807d101901ee6968069194e01bc622807b00f201f601a828280f303840058d250002318c024805b0cfe19f44068079109615e42bf813b1a5217848a9407b80de09cc62240798cfe19f488b406f80de01c63328d3480df000463185450016349433e867b0bce063c04c40699a5a15140758069188a00dc01d805b10c601ec112403b801634940008c6311a600ea034c00118c601a40e6807080db002c692800118c617842f493631a5101a669680eb0a8a002c692800118c6016c1128859119200ee04c867d0cf617a428a400b807634c40058167188a01960008c63035a32140dc8ca7002a0eb40e1811926d900ee01d8160808f00040328c628077011c622800b0cfa19e429f84fb0ae2300c01d8d09037a329c034800118c607340d88c8480d303ac33e8679001614fc27d85711806000463181b1190a4b649b683ed185d00ee33e8679001614fc27d8571180600ec0de8ca6807719f433c800b0a7e13ec2b88c03008e311401d80eb03020004631804900b606c464281cd00d221042848379044a216442e8849104212dc14b83ad081901a60e6804910b6212c40e92a1096e0a5c2499208808f002c01d867d0cf2011c69d854309f606e4653806d1a1201a40008c630092016c33d8679000e33cc15480e900de24ec03ac7550d9d01b602387e11a7501663398ca6808f058433c867d0016016402384fa80d334b4023c571008d01660bd867f0cf201b4033853f0a6e34b4694808d19e60024653805901fe21d48fe886b1996098c171828280130004631800900cb07340ea81d9190a309ca038d34801315740048c27148603d4684806b10e608aa004c17b011a33cc2ae800118c601941238a1b1a12002466f40658cfe19ec07d8c0300ca337c187827e80cb03ec60180910002318c02d86b500ca15e42e080c70e3a20cc1158d0880cb1ad4a048531005e17849d883ad14ca04fa005c03b0002318c46288bd117e22d443d883310b6211c0058ca700ca14d403680670a8214fc2a185371a6234b469d8d2900d2311403580f501f6309c60181d5043101a6424800118c6012433f867d020e01a440581cb03aa023c2338c2680d70004631867f0cf605ec1238a1b1a1246b466f40698002318c9a1800d25420eb41bc83eb285e3422032c00b194e22f442488b50076000463180691a6201ec0328c4502f601ac07480eb02de01d46798d2d19be321400383b51a1101ae0328c45007622d40058ca700f601a469888bf10b60004631804900b601bc14b806b19e60a9c1508d0919960e649878493044501ae0008c630092016c45a803b00de0a5c0348d3100ca31140bd88bf064634b40358c271442157469d902d012d01ae0348d3100ca31140bd88c1105a22f4464803b00f234a403580f90666300a03cc67d0cf602d2032c03b116a002c653807b00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x6dca5292dc803300644e7411580762f52088c30101c7038c088807b8cca01ea088c48b01c600ec888811502222c6208cc03b168d045601d8149168d04465c38bc917aa2a3c88e8bb881c7038c079c079217a168a071d03922c6412407187930f9a00543388241037e06e40d38b1716ea408c21684091aa63d8c3f18f6e81c719b4618819c81131f0c044405ba21e46fc02d40db88c6061c210407d88e21332027c3f901e500ee06d8803009e038c548803b0c9e08e43a7807d1f5a188c3128c8f08e62d9c083d4a50366024e23989c5198e134201dc74f01b6200c02780e3152208e401d807b8cc2028201dc0db1006013c3a780e315223eb459c8c8f1f122bdc1af803b17961ee408385ff00f6024c5eb85af0c6a1842083c0db1006013c0718a910ca63eb4647810701aa08ca083c74f01b6200c02780e3152208e4083811105ce028496e80d52111044661880a0820f200c02780db01c62a447d68803009e038c54880a5191d038e401804f17ae036c12080e3075a0054401804f020e2ce43a78093007644745e5810f8c4618940cc410781c60eb40278413191d038e02780db10062c6c0718be7020a200c02780db17ae1d3c01d80e317ce2c6c08790410bfe041c59c94bf122a419457b835f129a2b045cc91d2821f013c4018b1b01c62f9c0e5810f07c22ce2087c803009e1d3c01d8bd7021e53b45c5410f9006013c5e587b902821d3c1c5803b1636038c5f3890f11fa53e480c41079006013c58d80e317ce072c1f0410587f20d9c3e884712941038e02788031636038c0828b38802f090400b4105a236036a071c04f10062c6c401804f01b62f5c3a780e30b9a00ea071c4710fda104c3db867b048232042668af715822e643d3835f058a3f748dd404fa876036c071804f020e04141d6805a820f048c06d868f0211038e32d8123020d013e02784130b96013c3f680db083a068c81981ab151a29ec5268a6f150219ec3db8b9f0f4e0d7c2e7924e809f036c071804f0246043c083811114b9041e65d81068223120452b410f81b6038c0278123075a04261208014820f08e400a404f8cb6013c52e40e381b611e406d924b0ee641ac8cd8b35164e038c5954105a21e51a423c91bf27d22c348358b15066a2c3a071c3351659036e3a789cf28761d3c4e780db0ca206ac403905118fd036e3a784ed139e041c8b186330caa09f45f887eb100e1ee45a48567020a2c7c13b890f11fa46fc0718b0320a61f6c06d4105820a09f2083c80716d2201c5a4874f09da331413e41058e9e273ca9991bf20a240dc5f892130ca21f2440384ed169243a45b4873311c6081a071c80701c5040620c8be880c301849b4801481ff047429140db86c2117c2e7895104ee173ca4940218256036c0108de681f7110c0d080fa81fb03f46ee8ed703ba3ae207ec0fd1bda074c70440fd839e07a478740fb86d2408a07bced71c12078475040f582ca42549a140f388e23dca01fc2c506be19e43f4803f10c903a60ec8d78817b00b405e80e9162e03cc1ba80e681e703a400a40ed80a2091c65f40e9817a0da40168b17085a1dc40d683a513d2459c07640bd817a0da40d6916e817b0da40a283a5075203a4213840506ae02f2074c369074a036407480eda7ce0f62075c3c107b103a601680e780f219d2016c671005a03969f3801481c716dc5ab40e180f24122016c369005a0e941d48181056e067a016c17b005a067a06ec2bf197d00b61b480df02f60374803874105aa0c9c016916e81bf0ac415683a281bb0c8c06cc2bb1391034e1fd83fd00a10196032847b1f820b4c16b83731355033e1a7943e819303243f187df1b5503266d387e11b6d031e4968b5c818b24b45eb40bb817607c40f981eb1b89030e3a39060816b36ec5998db903b20932058c54d1f1d02a61d083a906ce0f6204dccd90d4d026604c845908ba115458d91a5167102665b681c1234a0bba04bc38b060a2a42049cced1715024608f8a5114a5023e3948306811b3c5c6258ea48057009401587d3086501f611880a080f719b433880a080f3168c8df80790cca1984050863317162f5c5dd85651f8e243c47e89230f4a01ec5d1864b02822f2c7dd8af90f7217c45f0811d02621c9c2ce90d30d821b5c3f383e927760d4a03dc63317762f5c5c58fc71222199433080a10cc6168c11d8be1256a2f9c33d8737234a2ce4a4089f5158101e6496880500f201ec32780a880f701e403d8b3b0cca198405086630b4618cc562862916762d045a48739103224448d289f5163e2aa416286fb0e4a275c603407b8cca1984050860914c101e633286610142198c2d1863300f2192c5628b5716822d448d289f5163e0bbc5548337030e146c5b4891315b23f04149851f08621bd42cd835305d901e62d191a516a22d2417785cd1a8901d602a8241189101c619c8a6680df115c3b8403f918e224440487e1007d01b695294ef0ee101ae3e985a880d31e5c2054067814a0bf2032c4890161018e118828e80b71994061405985fe0b82025cbe100ee2f5a024c37d13f1011e3ce879319fa221201dd189177500e65d98b2915ca0bec55940378aba286a01ac77d1695003600a80a102860a2c0cf400b8af212ba004c697204d00060068d31006e00046318009188a041c0058d25006a034c42993a7007614ec694403580d2) (ReplayFast.packedGroup 6 0x2b1a037d1bf0b95019e21d80bc80af049481d85290c96049a026c4890c260a34039819301a23f62021c11f0122283c57e8455160900f60bb8520807319ec39a8940806f4e341f186e0806719ec3db803c8033061c31f877920da164a007c2c506be4a6c20f845129910036071800d0c6601e42d186650cc2198c03d918d0ee22c5c3608033001e192c61190d30e4e00645968ae9003b2adc56a8bce801f01e42d1807b0cc62c5c019918d0cca003c5968ae913ea412ca4a8ab70e4e0fa442a8bce801f01e403d86632ac601e42d1807b0cc62c5c01987710d82463433286610c66003c32784732a2600662ea90f3009600e400c852d16462b7c17d8aac803317345c08bc315da2cc47e387bf0c360d7c4878cff129d003e025800f00322ecc5c08b9d16621ce423187b5223d00662ea801913ea00e200cc6790b9a14b45918b6f15be1ed439c9142801f2a24533852d14e900360718019001e072c118806f003a19b42de85c3002a003406280370022053c3e994f52a2e0a2c0cf94ad0086201403b4043973a18ec0254037875a3c0c25c812909660f247b88e9b0366071c262809480232014849400d801e08c400e866d002a0eb400c85c30b7a171403781cb01c632cc0628b49002200342f08123029e1f4ca7a828b033e014c0ad8043044e2164424813f1d363a647498e230c7617645a9400d818a1594562800b1f0242bc48888e1001a2aac5ac400d8b561ce42c38b571f0217a474d800d21d10046071806f003a00642de8b49001e19b42e18037001600447c040378462019c00a401d80de003c118801901c6007404c8ad102ee4b7c3b88aeb1966189c0628577029e031c01b820b00e2042c3658b6d169218ec7818f7f1ef63da405085ad009a29fc7ba94011e6100de3b880c715d615dc02b8b490956071c081803705d9031e15f83d8813301bc007823101cd00760078231003a01bc0734095a6da144476885e71d9d010e7808e771c5e054c77e401d80de003c118801901c62b443b88b17018a00746188627275605ec02181b3036254242558099091a0dac60d8ad88087085403886cb008501c64fa9218808730c410a8095042e2b44313817b0ee24eac65981c907e6010c49f81cb13ea0354241831d089e4e641bc8bf300e24b6472784f51c95010e6598215012a0fcc49f8ad1042e1dc40e5802f0e8227d4241831d1a2e113c813837900864b640638e4f14be18dc5b6409595a20264036401d80de038c00c8cb315a2003c11881cb046a007410a80ef0d96025407540ef8ee2071c90c80ef05724392075c00f0462038c00c806f046a007410b85e119661dc456881cb01d6031c77f8d8b0ae23bf4036869508dd03ae575877115a23a6c62f893f00da4e9c38a91650d321a7436c85770f2603ac1b283f11d1d031e0af939f044a3b441f98859274e4d9446484d7022900766598b170ee22b440e581ad036606c40ca86cb2a1252c401b805108ae007415f82b900da354c2558043127e3a4407a8e48812b1b2c2f083ad0fa61c5449f85111dfe01c66c585711df901be0078231003201c43368ad100de08d404a8083018e053c23995190439031e00c800f012a020c1188071018e0d549d94115965e4e7c76693a11d95031e00c913d001d025600c800f046201c4336806f046a1dc45688051057e44f2038d14b002a17142e184251f7901be00c800f0cda1dc49d5913c801f0064071806f022a025404b8071152229ec5338a7529fa186c5448f810e4e19b4869800e80e30064071806f022a025412080710482452c00a85c50b8615ba04ac0950c2e19bc3368ad1186232cc04b81211f7609ec5b180998e82345a04accb30aca0cc404b8121012a3e047e380e70132050448885ab0b7a23640638f750ae601b43739517178e447a08ac0e3018a01bc071801904822ef45408097175a186c7c080718cda069400781b3058e3042037c01901c601bc2de873f1592434c3b88aeb287e48643808727251215dc8b4851d1a0e4e3415c8071018a09048a584d525be06cc6088a8080e304540388cb3066218fc7bf8da10ae23dd2038c6b70ee21b04120914b1f4e134c26a861725be157c21181b3007230442e680711511045608a8fa700950456659833116da0484560804b0d420d941b48b38812b19c411e823f037a1dc47bf8da108ae15c40368f7480df00640718111012a3dd40368115024619c411e823f00dd048e00a86750fa6170c95741158032038c08880951eea01b43938ad10c4a11ba04ac0e3003202540908111066232cc27b80c71f0219bc3368ad10c4a3dfc23785710e4e36845ce922d0229031e06385d91e0606e4727412196a220145dd40c78bae176472781c5035a3b1c76884b303a2031c5a48b6d0faa205a04ac01901c60904088800f0cda17142e180151f021094008c7e31ed1003e071801904820444681874f0ee22c5c7bf8741186a412c38c872700da3dd4090922d1b4215c40088b7116de2e2c5bd800f0ad202542e6873913dd0486194832708e2413c353805709e5045652c92df00ad04460888619172e169c5d14111950215d454840a18ae236842be8d9c80af16e467180568033038c088803b17d204540508b87177215942e689cf0f4a00645a38b37231a2bd41af807d08e2169455f84d12a2a1c9416281b30d4a508c5f181871f82)) (q (ReplayFast.packedGroup 6 0x8062bb803283ff09840194101820200ca0fec609006507ee4fa803283f3257c0194005800a00ca0fbcd07006507d668b803283df2b2401941eb962e00ca0f4d509006507969f1803283b31c0c01941d588ae00ca0e2c319006506f65758032837741d401940cd819a00ca0dbc353006506be5d2803283572b4401941a5a87e00ca0d1c36d0065068695e8032833f5434019419ba39600ca0ccc9210065065e89e8032832b0f940194193a07200ca079c0f30065063e8258032831b132c019418baa2e00ca0c4d1c70065060e0cf803282ff5104019417da87200ca0bcc59d006505d6935803282e74ad40194171a1a600ca0b7d049006505b6368803282d71b6401941698dae00ca0b3c6d500650596369803282c30d34019415f8eca00ca0aec7630065055e3b0803282ab1d7c01941538eb600ca0a8c7410065053639f803282931cf401941478e7600ca0a1c729006504fe393803282770d0c01941398b7a00ca09bc5c5006504ce1a380328263170c019412f8ede00ca095c76b006504a63b4803282471dc401940178696005a087c34b021d04662de8195072e11fc018410f807600ca068c44901a1041631d890c80c712d403141018e7e0b7a079c34b1119007e0f8801e81670d2c7de40a5845e2d9a04cd4f1006102560bc812281270afc04c407b81e601ea023c151008d018e0b580b2809f3dcc06584d4806700cc0528063009e469c16d89ce809f02940318bd500662cdc09481a30f422fa454787b5009e041421883b111610136327823109120132031c0a5237e273c5ea8033031a2ee42e682410c4a188c05281a317d21ed457a87a700c60404547864f1f5a053c5b38473012a085c59b8093174206141af8431198104065ea8033031a2ee42e680a503462fa43da806302022cdc2318187025624345d0410180660634120810e814b2c643dd80a517d2040408c8a8f08ca04a40c6812b8066018c5ea84c717720ec488f8b86823304040528095139d0406052810102323eb4094c0a5139d04665d080a517d22c645478fe112da40c45ea8101177251dc0c29159139d0296a1d803280c72f540198063174218eca1d8be880c7018c4e786570065018e0318a8f17aa060c5f4863b174202560c18be900663eb4052841880c72f54019863d0c7e2fa432b8ba08067018c58c8033237e2fa2019c44b179200cc547809517d2046457a806316322f5406d911b166d04660318b1907f211c47b98379025100ce0318b1908e23eac5ea8bc900c62c643c88af5012a2fa43df87a70256046411781cb08e2124c2668ba10ace2f242e7873915ea1e9c3df8b3706be1fb40318b19157e169416286310316062401987190dd21c8c45c88bb17ba24c4480812f15e62f8a097ca790f1617ca019cb19146a28e489b80330cfa19fc5f18813101e0a4c43d885d050a089c64e4119966e2bd41af915b23062f545c381850b4a173c2b28630812b4704031c119012a2a3c031814917d1018e5e48bd50c6e046404a8a8f0f8e08c40ca80630906534ca218fad17422bd41ad879316d61ce44dd856707d6116c4b8896f11c2226486583bd04f204c410980c10b16141c2878be30e8e1afa095c63717a904661d68101012a54cc5474095875a072c08c809517d104662328bc90c8a04dc08c8af5065e226c48085f1177104661d684190fe6459c4e74095812a18745a3409597422f2458c8a8f17aa190c074845108f22dac4aa85cf026e2cdc04a81871152225c15241138232044c70781db1f3904667898def03e63c52089c1df1c15032e1a5846b08e2046205ac7bf1619028e0518a4a80bb2eac5df805d1789028e6e5837f016901361b38113029e1f4c309804d05620ff410d86150c1e032c4d8406985c63d2a01ecb49100a2e8a018c1950fe2066c7d68483196e0e1c83e944305b21e2c3c9879d00d2018c0df8079002a085caab94e70cda00f40bb91cf0062188c1a98aeb09d101a63c9878b09061d0416a8d1306c61c9c49e84cb00d2028c196412988922bd2093ca2d1f29049658f88051671048e15b841080ff1f4435c406f80de129c03f806f094a3be203fc49b00df01bc03f84b31ed901fe25d806f9df612c4789405f9892434c2de805500b724bc073401b803601bc198401b80fe54e41a5805b0036297202dc07f2396104c02d807f151234545248123149a090402f412382521b0c9298a8c80ff048c093806f1a2a0d2c03f86910e8225342238589024a1b82093c07f0e520d4203fc06f15220d2c3608a490e82048c5448127149a202448f8929123a22540948a5d08d60d44ab3807f0ec210c482783ef04422a347e08a568253090456a412780de0d2c8b3918d1a2904961a5874108e20a1c3578325208e1c4c286412380de06dc393904b06a242dc2e185c51a2a1b64121856e80df03a4037848514b901be209806e823f193c10b411594e63174686410ba74e1f4c30685550e2903ee05e80fb2361040e32585bf0e9903d62dd858c80131dc4004876e81df1de4231830280af16f402b40eb832e2eb2074d1bf0b46442a071c2bf22f502f622180bc81a30d2c120904b08061352063c2d5252e0f8200fc1ef003d02860e58110813315740c08050812b2cdc1b08b18812306ec2858ed880ef0d6403b81d301d101de6c081cd1b1101ce15382a11e7901c65728acb0266) (ReplayFast.packedGroup 6 0xec09f8045016e04e40b8817901ce0af40b48394808b00ec044804501aa141c0a3816d00fd081e01d808d044a4634025813f031605c406a8089016d00e601c8af0816b1f0405a414b8c7e2cb20a4c149166102c6058814a83eb02c4114407b816201ea005c0b1001502ee05880ba80bb02c402e412581620492050c0b10141010e0588042818b02c4062409b8162026a088c0b1022104860588120807b02c401e40978162025a025c0b100950796058841a828302c40a041e38162529a056c0b10159075e0588b3c810f02c404341d1816243ca0e6c0b117c105ee058849082e702c45dd415b81622c6a097c0b1179503a60588b3881ab02c45f340cb81622db205bc0b1174502560588ac0811b02c45eb407781622bda039c0b115b501a61e3821e80c706fc0d9833c803f006c00f859702c500d601a8275012a078c12d403598d200d403181d1049d018e04685711afd00d60eb81cd1449000e01d801101c603540658fa701d2013c35e8c310af2006c0a68139006a06ac097862703ea056c0bd817729ce39043308097001a06cc0e3800300e617ec03b80631d863c9471c80b71e41018e0018c0f00c6160c03441198076088a071c03b006a038a074cc310ce619a41ca803b0201035606a80e901c7001409040d58022090407140959e2e363c2b88f18800b00ec30b8139006a03142e6811f03ca00140a58fbb07560ce43198097030a1b04103823102321492002c1e5023e00ec01a80c5027231ac0a68011027e05e40b981710aba035400d8097012a1fc407280fb05aa1394651800528be198409340d5807604e40a6865301aa14ba0f2c03b0322047c01d8035018a04e40a68617012e3eec0a5813f02f205cc0b8855d0cc20a24297414b96c620145f04095824a01ec620814b0d4d004601d81810cde4eac30b866d0432048c11282bb25ba189c497840f286200d43308145017a047c09080c50202067c092803d0486079404a80111f8e3eec4888abb1f820912008c0c50022002a04ac44d0392025404741e58246089401e8121018a04940c283ab28d6244412481e5048d092e3808709025109263e88247848a066c55d42458e4a0b144eb8bd88487070c0e39411015104560e5844f1aa604540e4423b837e4e520f7c14d243255ec0f7423988d2167a119c3670be508a683c88f91745089e31b8b5a833b02c43534195975a2edc4448ba8831b158c2b28b96823f047c0588b8a828711c41208151044a0874a8a83ff030619d410281ab03ed047e0c68b07023e2b7c7b08cd0823f065459181430036047c5bc80db16f5050e01d818d160e06740a1820f19a106760c68b07033a2dbc0ffc03b032106760c68b07100a2d045bd8567007602cc0ce840107fe060a0cec18d160e20145a0819516462ab4162811f16f22dec2e780b3041e08141fc8719027e2e1456f85d506be1a920cac18d160e446c668411f807633445bd811f00361ed40ca818d160e089488d8b23116210c42389566823f0634583814f046220145a0822508e6559c0d9811e832b1cc439a8739170a015c5b7418d875a06342498cd0831b2d043f98017154d03c60788d53196e006c9f38ca3081206540ce81b1002a168c336803b018a32cc0ff94e718de04fc0c641ff88c2049c259863f16d904be0978123027e4a9a0ceccb727ce45bc1bb811b803600542d1909d0bf503c66a98cb700364f9c6518409032a03c411e81a722de51cc1bb8317064245dc90c85a30cde19c400692010076031465984b1011601b408d8126832b25546a94193827207fa08ad43d022905be38982d1059a163a00bc46b0076005a0b3c2f92a1505261148b1281c7043c26940e1a81e022a058c03b006901ee1288b1a806b54cc4aa807b0372038c03d823d0482006c0c9866501c219c40d381bf006a1e4c811946323ea328c0fd8d530161038e03d82410036064c0a4866501c219c40d381bf006a1e4c0d28123204647d40718d53194602c20b2c16702ca014203dc07b02de06b401a801502de064c8c0801b01d20cf40bd83170356189a0b7c193006a00548c09163003603a40b7833d062e30c4336819c82df443c0c98035002a46040b7879322c6006c07481b3186231ac1ec83a51946372c18b91150272067200fc01f032907c67c78f8503e23a7a05dc0bb014104b609683a483c337040f08e28806b1f340b7400b801600d205dc03b0271007e113801f1b9e077473e40218176008210bc37f1f25065610b8c3281cb11143f8803b01ca08f40ca422f80760262072c22f088a0392117c03b028604ec0a88174842f15845ef41a9803648b40d4831a813f027c10b801a845738241bf8dc0844f007c0ef81f31b8d00ce54d8229153d006e01d801a802f005c0194119823200ca02fc05f0065015e02b8032813302640194225869600ca018c0310065006e00d80328047008c01940f581ea00ca004c009006502f605e803281c30384019422396ee00ca07dc0fb00650346068803280cf019c0194221872600ca059c0b3006500b60168032843f32b4019421da0f600ca047c08f0065086e1a28032819f033c019406d80da00ca10cc397006506460c88032842709140194211a92a00ca107c4ad0065083666980328417411c019408b811600ca104c46f0065081e1638032840b099c019419d833a00ca101c4030065))) (q (q (ReplayFast.packedGroup 6 0x7403c8ca3081206cc0d6803f01ca00c400d8061014603c418b81f0807f06c40d98185023e00741bc800519461024000803f1aa604840628da51f161eb42e6946b0ae241ba01fc03b044100163388004806b028407b401d80760004112812304820016336801480030004120801d000a10040c08014800b003c01d803f06f20014000801d023e089415f818303d610341f482410d822d3c0208471031e08140a184d104161c0409f81b3038e0f3c1e183cd254a1adc01a84530036172432780af009e00ec0a881951719013e08f861b06722e745808bd880830904319811120f219d405284730aba041a01fc03b0002007415f81830e32063a00ec03b0002065c01d803f0002007409f818e803b0004007801b023e0904027843f08621af436080ab0032007201fc03b000208940a9815702ea00ec00082410cc6050c00a403780760502000c00f100a00ec01b800f000a1b041bc8b491552000401f8b57018a1ed402b80b11012247c4b4957508a2026400d81c10fa6031c020808d16d1015e01d816d16d2031409085cd00ae114401f8b57024219ec0028b49001e031431d87b500021ce43608379023e3f1c445891106ba24c403d86b10fa609e40204057800a2d240078d45018900fe5ad803b001e00145a48001006e2aa436087a7007e2d8c0b6833f16d100fe2e785670c821efc39c87e90cf22024391891f121625a440d88672596256c160835b09fd000601d8005001e0de401b8d5300ae2d5c5a48aa9163e2d6c2e785670f7e113c000835f0e721fa436087a7007e22e45b1893102da255c5b44057963e0d7c5a4873918fe03143d387b5005622c400d4037801e00140728b1f16920d7c5ad803716ae31fc3d387b50056006c2318187020a17345a8402b8fd200ac48781210b9a45040328b68806f00145a4800f16b618ec2b380e5163e1b0406d801b007603940fd813b059616ac1bd8b6924d231fa015c43516b5001608f800f100a00ec002800f005603142f08037163e036c00d823101c607f201bc03b000a00ac062803700ae247c2f086c101ca2aa44048b6302d205ac1ca81ff007604e400180e680af003c31b85cf121642ba01bc03b000a003c01580c50b9e1efc0e8813906f2328c0198c7f1606039455480370c3e19e433d80b102da2da201bc03b0f4e1b0448f895910121f9c5b1861702d205ac1ca80e680672014007402b807604e40a686c1044a05fc1208171027e00ac88d8033179e2adc56a8b2c806700ec00286c1027205341128171027e00ac007911b037a090431b8471043a545401980db0036194c066823880672cc42968b28805700ec1128171027e090409c814d02fe00143608379021250bc10e804f08a210fc0e880eb0066023c2e786790f56202497e891f25862bea002c03b0272053436083790056003c08f8037016a2c340028225021205fc1208171285e2ad409f821d009e2f0c228843f25fa2caa002cbbd001e2d5c5d480050112181201bc03b06f200ac08f8139029a1b0432580570812328c01b9289046208d400a80310aba31fc0678d5103de113c5a28f8a80af00ec084824101e6068c30b843f013603ac3a4808e806f00ec00d864b06f200ac08f8139029a10246519289006e049c08c81ee806f003c31f892c805700ec09c8379006e08940ae80570056039c2ae8625041100ae01d822502ba017c32582bd0272053411e823f072a0c3404588dd01ea00ac5aa81bf04024004189831702fa15b41294057807600dc112800f100a2d5a020c36f0082522c1ef403780ba00ec1b78139029a1b040b881eb037a047c09f9297012a192c02b86b7006e167a04ac097015d017601d8095027205c40de8191007604fc08f86c106f2006c056805d045a02be5d48bc30a5a2ef2056c03b027e04e40a6864b00ae040c35b81ef253e167c01b837303da1a7c05740ab801e2ca45968b31029614b201bc03b0aa21f4c09f8701095200da04ac03b027205340d2408f8292003a019c033001d00fe391803e808b01145b4408d84f2059a03bc1c703860ea2007c173001e01dc0ce815b015a01fe01d80fa80ef003c00b819c809700ec2e785670c6a043402589650b561c6436081288097143ca5488ff0bdd003e0078172808b00ec0c4400f808a04bc047801b009a4694074804b012a0b1403f81e3008a04bc047801b029e08c4327808d0196047c03b844f06be003ca1188ab030a224410a80ff293d012e0468045025e012c8d280e9011e006c327814f021608c408f87a50b9a07448b98077015651ac0c28489294902ae01d835f121e45040c480d4811f023403f80cb00964694074811f0f4a17340e594ed0d420794487809506ce23cc226826c809701fc0658045025e02340e6804b023e02ac05b82310036023c2b580e8811f00ec3508187012a1e14226816f04aa023a05bc03b009602f4074803b011a0114097807f0196012c08f8565039a083404a86a1009a006a055c1cd011a047c05581350d821b0c92980d480ff00ec3d2911b01d20894022812f011a17340e8918d00ee012c1af81a3027e062c05b80d52282243ca5f820f0035011601d85e100fe0044022814184820842022c5e100fe00140fa87b9016e185c046811f1f7601140e6407f8bc2050410380890f72023408f8fbb00fe0732044c03b03ea025c11881fc80ff) (ReplayFast.packedGroup 6 0x10c4001801f005a04c409b8139001219c403c800d0cda00541b386f50032034c02880ed04d2078c5ad80c91f360b9431d8aa4803f000c00f802186d20d9c63f401f8076048c001800708620374360801f03560084011c03b0102185c08f8b5116b6173419c8b63027e084a010c0dd00a2024c096401f8076048c00180070862037400481eb03d206f40738231047a08fc46e81d50cca06e410083a904e2009c06b90230076001c21881eb000600dc63840098076001c2188003003a1bd40048269003d002601d8003000e10c400e86f506ce0024a4380f901b2009c1cd8183281e022c1388076801300ec00180070862007437a8367004202e400482310046048c07381d502ca03740d740238076000c00384310042027490c801d0dea0d9c0c180df043d002601d80030042027405c8025004e48640038431003a1bd41b38009004604e409881830032034c06f81b5035240141ef40238076008405c80270006001c218801d0dea0d9c09181d502ca037413893090d46039a004c03b0006001c21886f502a20c9c143859903060022010c03b243200749f780bf03d602140418151018607da00ec00300fe31fa00cc0d318e1001e0018b51000e01fc7e240078006001c0078b5b003a006c00c856b024900760268002800f2d5c01d8b5b023e000c0e88007003608bc63f801d089a09a437a801f830607ea00ec03b045e31fc0078aa9003e007439c81911691007e33c867b008a2d8a00ec03b000608bc09282c50e4a31fc2e7800f044e15943da894110ca23fc488897102a2064424492cb0fee00f4119841716d2253c3ed804a800f003c5ad800301de0494002c56b00fd000e000813d00e5000601d800300360de400e8079000a12241188099000204ec2278d5302c2555c05f8237030a047c09080c5024a1eb42e6946b06be003c3da86f6800300ec00380010006006c00e80050912026411883790336113c0374007801e007c01d80030036007404c800503222d6c5a48b43000d007e01d800f0002000c00d801d02a2047c04c80050912494c0c8891116b606345a48b690342001c31d8ce6803b00ec0028225004202ca003c003003600141bc8b57163e0d7c5a7802a800700ec0008003024600ec00383792026000c0028001027219b43318151028646940cd812b089e354c090813f014201b450c4003800e000c00e803b027600ec0028225037e19c400091a503b201e400f819303720de401f8d5301421c2a00fc03b000219bc33881bf044a0de411080f105e9000e003801d06f2000c809801f00460c5c01d8001006a089403c802901fa00bc6fc87e51be900be01d8029044a01e407e8001005e387c3f28e1c805f074c6f487e51bc900a60d98029007606cc112800506f238148d28d52805300040148dc30fca36fa014c00106fe38343f28e10804700ec1bc9013044a01e400e80230052058c0d981130456077c6de837f1c0d00a601d822500f2072c01487f1109a1d62014c03b044a00a2011c03b0396089403c800500461e343e980891bee00a60e280e6804700ec1bc9013044a01e40e5801d000a000401181b302c61d640e28221062642d42274023807600740028379063e0ad409d872a803f00ec003801d00060de4809822500f2030400f81630366044c011802903e638d41bf8f08805300047958f0f0fca3ca2011c1dd03b6085c72f401f8076089403c8379006a007c3f8921d088232ac0ee8d38803f00ec0028007039600d41bc9013044a01e4001801d004607740e780e702be055400f8a29234a029a011c03b044a039c01a8379003e02ec777401f807604e415a941d149e00bc0138022800700ec00381770006188c0db40038076001c0bb81cb044a00141bc91dd28aa009403c800320be007c01a847d290e045200ec03b044a0de4a6d400780760de400e8029044a001c03a805a800f00ec00e8029057608940e58379026e04c40af80070086086c09d844f0061001e01d8029003a04c402a8007044a000403c82570fbe079a014c03b003a00140008029034200de01d8069037500a601d8001024600ec0e58139026e010c91680d70052009c01d800523ca054400e802100020de40cd812b089e354c137813f03f200dc33580bb00b100de03c80908063014c1ca949e804300ec002800108020ffc0c18122803b00ec00e81cb0002008401b80410062048c021c03b0272130a020c03b04220012018c001003a008401b800506f201e404f8031008211f4227404181e20242018c03b03350086002831707b9007601d801d044a008403c8030804319c40104035807604ea010c03b003a072c002800103b201040218063032619bc0d381b9004200d4188806b010e1c2c514837f03c1010e01d801d044a01e2020c03b00020de40cd803f807608f411f82b500a20894070908c803b000400e8037807619c4091401d803a00c6031833d035a028a00ec079006e001601d800506f200746518409000201e4091821903b2092c0188231037e069c0dc801b007e10ac0218f931f0a01240508d53029a0bca01fc03b0462006c0d3823f047a01e40bd8317047604cc0c9803506ee011c0ac403180760de400e8409194601e400080050246086401f803100f6075c0924031807600c400d811b01fa17ec08b8317085d00fe01d8379000a005430b80010246)) (q (ReplayFast.packedGroup 3 0x2442003c2410005001608780038066000c00384310012001437a801c8013000c0038431001a008406c4005803a00ec00180070862003400f8079023e001430b8b5116b615943d28009023a2be400881010c46002a008c03b036e0032004c03b000e000c002866f16a21e945ad85cd0c2e002408f8431028a02a40e48c7104aa0614008801328d6188c487805111e6008c2ed86c109d6067c5b140058076000c1b380070862003400f80790032047c0738b55046208fc1ca83a90036503c00282550116078c5a88b5b0c7e2ffc5b1401f807619c4336801506ce1bd406c8182803300ec004800708620662006c03b000e) (q (ReplayFast.packedGroup 1 0x47c00780eb19b2173419c808f027e0342000c0070076000c000811f001e005c5658ae915ca01c42e6814300fa18cc3318a99215e081439282c50072) (ReplayFast.packedGroup 0 0xa001c001803b00023e9c1018123231a005430b86c100ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31943 : (runProg 6 (evenMask 217) (s31943,get4 s31943 0) p31943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h60 h62 h64 h78 h87 h110 h112 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31943 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z742,Z4608,Z742,Z742⟩,⟨Z1426,Z5986,Z1426,Z1426⟩,⟨Z2228,Z6979,Z2228,Z2228⟩⟩,⟨⟨(R u68 Z168 68),Z3530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z941,(R (R (R Z5034 u62 62) u109 109) u126 126),Z941,Z941⟩,⟨Z1592,Z6249,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7196,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3722,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1124,(R Z5435 u109 109),Z1124,Z1124⟩,⟨(R Z1762 u106 106),Z6474,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2739 117),Z7429,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4072,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1302,(R (R (R Z5696 u62 62) u102 102) u126 126),Z1302,Z1302⟩,⟨Z1985,Z6761,Z1985,Z1985⟩,⟨(R u57 Z2929 57),Z7679,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z766,(R (R Z4686 u62 62) u126 126),Z766,Z766⟩,⟨Z1473,Z6050,Z1473,Z1473⟩,⟨(R Z2264 u48 48),Z7038,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3582,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z982 4),Z5114,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1613 64),Z6302,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2608,Z7245,Z2608,Z2608⟩⟩,⟨⟨Z456,Z3776,Z456,Z456⟩,⟨(R u87 Z1175 87),Z5520,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1799,Z6533,Z1799,Z1799⟩,⟨(R u53 Z2759 53),Z7465,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4184 u62 62) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1335,(R (R Z5748 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2025,Z6826,Z2025,Z2025⟩,⟨Z2946,Z7760,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 (R u78 Z800 78) 112),(R (R Z4729 u62 62) u126 126),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1531,Z6125,Z1531,Z1531⟩,⟨Z2418,Z7087,Z2418,Z2418⟩⟩,⟨⟨Z281,Z3635,Z281,Z281⟩,⟨Z1023,(R (R Z5192 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1635,Z6340,Z1635,Z1635⟩,⟨Z2666,Z7301,Z2666,Z2666⟩⟩,⟨⟨Z523,Z3805,Z523,Z523⟩,⟨(R u87 Z1211 87),(R (R (R Z5596 u62 62) u102 102) u126 126),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u4 Z1833 4),Z6574,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7522,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4416 u62 62) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1368,Z5802,Z1368,Z1368⟩,⟨Z2066,Z6898,Z2066,Z2066⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3473,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z885,(R (R Z4989 u62 62) u126 126),Z885,Z885⟩,⟨Z1566,Z6190,Z1566,Z1566⟩,⟨(R u112 (R u110 Z2481 110) 112),Z7161,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3684,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1087,(R (R Z5371 u62 62) u126 126),Z1087,Z1087⟩,⟨(R u65 Z1694 65),Z6410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2716 u124 124),Z7385,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3862,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z5639,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨Z2897,Z7602,Z2897,Z2897⟩⟩,⟨⟨Z716,(R Z4514 u106 106),Z716,Z716⟩,⟨Z1390,(R (R Z5862 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2189,Z6923,Z2189,Z2189⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R (R Z3288 u48 48) u62 62) 64),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z746,(R (R Z4616 u62 62) u126 126),Z746,Z746⟩,⟨(R Z1442 u124 124),Z5994,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2235,Z6989,Z2235,Z2235⟩⟩,⟨⟨(R u68 Z172 68),Z3547,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z950 87),(R (R Z5045 u62 62) u126 126),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u87 Z1596 87),Z6258,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2560,Z7212,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3729,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,(R (R Z5462 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1770,Z6493,Z1770,Z1770⟩,⟨(R u117 Z2743 117),Z7435,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨Z1313,(R Z5704 u102 102),Z1313,Z1313⟩,⟨Z2001,Z6776,Z2001,Z2001⟩,⟨(R u121 Z2933 121),Z7690,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z782 u14 14) u48 48),Z4695,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R Z2316 u46 46),Z7050,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z225,Z3591,Z225,Z225⟩,⟨(R u4 Z989 4),(R (R Z5125 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1617,Z6310,Z1617,Z1617⟩,⟨Z2621,Z7262,Z2621,Z2621⟩⟩,⟨⟨(R Z466 u14 14),Z3783,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1179 87),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1808,Z6541,Z1808,Z1808⟩,⟨(R u117 Z2783 117),Z7480,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4299,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1339,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1339,Z1339⟩,⟨Z2029,Z6836,Z2029,Z2029⟩,⟨(R u57 Z2954 57),Z7779,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z833,(R (R Z4919 u62 62) u126 126),Z833,Z833⟩,⟨(R u78 Z1538 78),Z6134,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2426 u48 48),Z7108,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R Z306 u23 23),Z3642,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u53 Z1041 53),Z5326,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1649,Z6358,Z1649,Z1649⟩,⟨(R u60 Z2680 60),Z7335,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,⟨(R u87 Z1216 87),(R (R Z5606 u62 62) u126 126),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R u4 Z1838 4),Z6590,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),Z7541,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z699 78),Z4455,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1373,(R (R Z5812 u62 62) u126 126),Z1373,Z1373⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3488,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z901,Z5003,Z901,Z901⟩,⟨Z1580,Z6202,Z1580,Z1580⟩,⟨(R u112 Z2487 112),Z7178,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3690,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1098,(R (R (R Z5395 u62 62) u109 109) u126 126),Z1098,Z1098⟩,⟨Z1706,Z6426,Z1706,Z1706⟩,⟨(R u53 Z2722 53),Z7400,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3880,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1268 121),(R (R Z5645 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u53 Z1891 53),Z6678,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2906 u128 128),Z7640,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z720,(R (R Z4546 u62 62) u126 126),Z720,Z720⟩,⟨Z1394,(R (R Z5871 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2198,Z6930,Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z751,(R (R (R Z4642 u62 62) u109 109) u126 126),Z751,Z751⟩,⟨(R Z1446 u124 124),Z6010,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2239,Z6999,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z176 1),Z3566,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z958,(R (R Z5056 u62 62) u126 126),Z958,Z958⟩,⟨Z1602,Z6270,Z1602,Z1602⟩,⟨Z2582,Z7228,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z415 65),Z3738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1160 87),Z5494,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z7442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4108,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1322,Z5719,Z1322,Z1322⟩,⟨Z2010,Z6787,Z2010,Z2010⟩,⟨(R u121 Z2937 121),Z7695,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4706,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨Z2321,Z7071,Z2321,Z2321⟩⟩,⟨⟨(R Z249 u14 14),Z3596,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u68 Z1004 68),(R (R Z5146 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 Z1621 64),Z6316,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2635,Z7281,Z2635,Z2635⟩⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,⟨Z1197,(R (R Z5575 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1816,Z6549,Z1816,Z1816⟩,⟨(R u53 Z2808 53),Z7509,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4330 u106 106),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1347,(R Z5775 u106 106),Z1347,Z1347⟩,⟨Z2034,Z6860,Z2034,Z2034⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7797,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z851 65),Z4952,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,⟨(R u112 Z2435 112),Z7116,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3649,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1059 117),Z5341,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1656 u128 128),Z6370,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2693,Z7340,Z2693,Z2693⟩⟩,⟨⟨Z540,Z3839,Z540,Z540⟩,⟨Z1223,(R (R (R Z5615 u62 62) u106 106) u126 126),Z1223,Z1223⟩,⟨(R u68 Z1854 68),Z6606,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2865,Z7554,Z2865,Z2865⟩⟩,⟨⟨Z708,Z4468,Z708,Z708⟩,⟨Z1377,(R Z5827 u109 109),Z1377,Z1377⟩,⟨(R u121 Z2123 121),Z6910,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3495,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z913,Z5011,Z913,Z913⟩,⟨(R u87 Z1584 87),Z6222,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z7183,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3707,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1114,(R (R Z5410 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1720,Z6450,Z1720,Z1720⟩,⟨(R u53 Z2728 53),Z7411,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5670 u62 62) u102 102) u106 106) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R Z2910 u128 128),Z7649,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z724,(R Z4556 u106 106),Z724,Z724⟩,⟨(R u60 Z1401 60),Z5958,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2212,Z6937,Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z755,Z4674,Z755,Z755⟩,⟨Z1469,Z6034,Z1469,Z1469⟩,⟨Z2244,Z7024,Z2244,Z2244⟩⟩,⟨⟨(R u65 Z202 65),Z3575,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z973 4),(R (R Z5086 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1609,Z6286,Z1609,Z1609⟩,⟨Z2600,Z7233,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z428 65),Z3753,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1165 87),(R (R Z5504 u62 62) u126 126),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1791,Z6521,Z1791,Z1791⟩,⟨Z2753,Z7455,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z633 78),Z4120,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1328,(R Z5731 u109 109),Z1328,Z1328⟩,⟨Z2016,Z6801,Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7724,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 Z794 112),(R (R Z4715 u62 62) u126 126),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1511,Z6110,Z1511,Z1511⟩,⟨Z2414,Z7079,Z2414,Z2414⟩⟩,⟨⟨(R u78 Z256 78),Z3621,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u68 Z1012 68),(R Z5171 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 Z1625 64),Z6326,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2660,Z7296,Z2660,Z2660⟩⟩,⟨⟨Z514,Z3799,Z514,Z514⟩,⟨(R Z1207 u23 23),(R (R Z5586 u62 62) u126 126),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u4 Z1825 4),Z6560,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),Z7516,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4364 u62 62) u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1359,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1359,Z1359⟩,⟨(R u112 Z2061 112),Z6884,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7821,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3469,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z873,Z4965,Z873,Z873⟩,⟨Z1559,Z6174,Z1559,Z1559⟩,⟨Z2445,Z7128,Z2445,Z2445⟩⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨(R u117 Z1067 117),(R (R Z5350 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u1 Z1663 1),Z6394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2705,Z7359,Z2705,Z2705⟩⟩,⟨⟨Z545,Z3858,Z545,Z545⟩,⟨Z1234,Z5624,Z1234,Z1234⟩,⟨(R u68 Z1862 68),Z6634,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 Z2879 64),Z7572,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z712,(R Z4509 u102 102),Z712,Z712⟩,⟨Z1386,(R (R Z5855 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2151,Z6915,Z2151,Z2151⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3503,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z917,Z5023,Z917,Z917⟩,⟨(R u87 Z1588 87),Z6236,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7191,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3716,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1119,Z5418,Z1119,Z1119⟩,⟨Z1734,Z6462,Z1734,Z1734⟩,⟨(R u53 Z2735 53),Z7424,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3892,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1288,(R (R (R Z5678 u62 62) u102 102) u126 126),Z1288,Z1288⟩,⟨Z1977,Z6748,Z1977,Z1977⟩,⟨(R u57 Z2922 57),Z7667,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z736,(R Z4586 u106 106),Z736,Z736⟩,⟨Z1421,Z5974,Z1421,Z1421⟩,⟨Z2222,Z6944,Z2222,Z2222⟩,(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u60 Z3269 60) 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z743,(R (R Z4613 u62 62) u126 126),Z743,Z743⟩,⟨Z1431,Z5989,Z1431,Z1431⟩,⟨Z2230,Z6980,Z2230,Z2230⟩⟩,⟨⟨(R u68 Z169 68),Z3531,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z942 u23 23),(R Z5035 u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u87 Z1593 87),Z6250,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7197,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z384,Z3724,Z384,Z384⟩,⟨Z1125,(R (R Z5441 u62 62) u126 126),Z1125,Z1125⟩,⟨(R (R Z1763 u102 102) u106 106),Z6481,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2740 117),Z7431,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z595,(R Z4076 u102 102),Z595,Z595⟩,⟨Z1305,(R Z5698 u102 102),Z1305,Z1305⟩,⟨Z1986,Z6764,Z1986,Z1986⟩,⟨(R u121 Z2930 121),Z7685,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z779 u14 14),(R (R Z4688 u62 62) u126 126),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1474,Z6054,Z1474,Z1474⟩,⟨(R u112 Z2273 112),Z7041,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3583,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z984 4),(R Z5115 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1614,Z6305,Z1614,Z1614⟩,⟨Z2609,Z7254,Z2609,Z2609⟩⟩,⟨⟨(R Z461 u14 14),Z3778,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1176 87),(R (R (R Z5530 u62 62) u102 102) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1802,Z6534,Z1802,Z1802⟩,⟨(R u53 Z2760 53),Z7468,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4186,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1336,(R (R Z5752 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2026,Z6827,Z2026,Z2026⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7761,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3417,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u112 Z803 112),(R (R Z4730 u62 62) u126 126),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u78 Z1532 78),Z6126,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2419,Z7089,Z2419,Z2419⟩⟩,⟨⟨Z290,Z3637,Z290,Z290⟩,⟨(R u53 Z1030 53),Z5316,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1637,Z6342,Z1637,Z1637⟩,⟨(R u60 Z2668 60),Z7304,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z525,Z3806,Z525,Z525⟩,⟨(R u87 Z1212 87),(R Z5597 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u4 Z1834 4),Z6577,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2843 117),Z7525,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4418,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1369,(R (R Z5805 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u112 Z2073 112),Z6899,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3475,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z887,Z4990,Z887,Z887⟩,⟨Z1569,Z6193,Z1569,Z1569⟩,⟨(R u112 (R u110 Z2482 110) 112),Z7173,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3686,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1088,(R Z5376 u106 106),Z1088,Z1088⟩,⟨(R u65 Z1698 65),Z6414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u124 124),Z7386,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1250 57),(R (R Z5641 u62 62) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u53 Z1874 53),Z6661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2898,Z7633,Z2898,Z2898⟩⟩,⟨⟨Z717,Z4520,Z717,Z717⟩,⟨Z1391,(R (R Z5864 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2194,Z6926,Z2194,Z2194⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,Z4620,Z748,Z748⟩,⟨(R Z1443 u124 124),Z5998,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2236,Z6992,Z2236,Z2236⟩⟩,⟨⟨(R u68 Z173 68),Z3548,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z952,Z5046,Z952,Z952⟩,⟨(R u87 Z1597 87),Z6260,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2573,Z7220,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z395 1),Z3733,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u87 Z1156 87),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1771,Z6494,Z1771,Z1771⟩,⟨(R u117 Z2744 117),Z7436,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,(R Z4092 u109 109),Z619,Z619⟩,⟨Z1315,(R (R (R Z5707 u62 62) u102 102) u126 126),Z1315,Z1315⟩,⟨Z2003,Z6781,Z2003,Z2003⟩,⟨(R u121 Z2934 121),Z7691,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u48 48),Z4696,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z7065,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z228,Z3593,Z228,Z228⟩,⟨(R u4 Z990 4),Z5126,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1618,Z6312,Z1618,Z1618⟩,⟨Z2622,Z7269,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z472 78),Z3784,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1180 87),(R (R Z5557 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1813,Z6542,Z1813,Z1813⟩,⟨(R u117 Z2786 117),Z7486,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4306 u62 62) u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1340,(R Z5760 u106 106),Z1340,Z1340⟩,⟨Z2030,Z6837,Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z7784,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z840 65),Z4920,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1540 78),Z6138,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 Z2432 112),Z7111,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u87 Z315 87),Z3644,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5338 u62 62) u126 126),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1653,Z6361,Z1653,Z1653⟩,⟨(R u60 Z2683 60),Z7336,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨Z532,Z3833,Z532,Z532⟩,⟨(R u87 Z1217 87),Z5607,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u68 Z1848 68),Z6592,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7543,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z705,(R (R Z4462 u62 62) u126 126),Z705,Z705⟩,⟨Z1374,(R (R Z5816 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u57 Z2086 57),Z6906,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3489,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z903,(R Z5004 u109 109),Z903,Z903⟩,⟨(R u87 Z1581 87),Z6206,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u112 Z2489 112),Z7179,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3691,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1101,(R Z5396 u109 109),Z1101,Z1101⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z7401,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3881,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1270 121),(R (R Z5648 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u117 Z1909 117),Z6682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2907 u128 128),Z7641,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z721,(R (R Z4548 u62 62) u126 126),Z721,Z721⟩,⟨Z1395,Z5914,Z1395,Z1395⟩,⟨Z2206,Z6934,Z2206,Z2206⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R (R (R Z4644 u62 62) u109 109) u126 126),Z752,Z752⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨Z2240,Z7006,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z180 1),Z3568,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z961 87),(R Z5076 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1606,Z6274,Z1606,Z1606⟩,⟨Z2585,Z7230,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z418 65),Z3739,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1161 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨(R u117 Z2750 117),Z7444,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4114 u62 62) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1325,(R (R Z5723 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2011,Z6790,Z2011,Z2011⟩,⟨(R u121 Z2938 121),Z7702,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z790,Z4708,Z790,Z790⟩,⟨Z1501,Z6090,Z1501,Z1501⟩,⟨Z2401,Z7072,Z2401,Z2401⟩⟩,⟨⟨(R Z250 u14 14),Z3611,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z1006 68),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 Z1622 64),Z6318,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2639,Z7284,Z2639,Z2639⟩⟩,⟨⟨Z503,Z3791,Z503,Z503⟩,⟨(R Z1203 u23 23),Z5576,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1817,Z6550,Z1817,Z1817⟩,⟨(R u53 Z2809 53),Z7510,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4355,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1348,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1348,Z1348⟩,⟨(R Z2052 u48 48),Z6872,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2999,Z7801,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z859,Z4953,Z859,Z859⟩,⟨Z1554,Z6158,Z1554,Z1554⟩,⟨(R u112 Z2436 112),Z7119,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u87 Z323 87),Z3651,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5342 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1657 u128 128),Z6374,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2698,Z7341,Z2698,Z2698⟩⟩,⟨⟨Z541,Z3840,Z541,Z541⟩,⟨Z1224,(R Z5616 u106 106),Z1224,Z1224⟩,⟨(R u68 Z1857 68),Z6610,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2876 64),Z7558,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z709,(R Z4480 u102 102),Z709,Z709⟩,⟨Z1379,(R (R (R Z5830 u62 62) u109 109) u126 126),Z1379,Z1379⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3498,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z914,(R Z5012 u106 106),Z914,Z914⟩,⟨Z1585,Z6224,Z1585,Z1585⟩,⟨(R u112 Z2498 112),Z7185,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3710,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1115,Z5411,Z1115,Z1115⟩,⟨Z1723,Z6453,Z1723,Z1723⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1277 121),(R (R Z5671 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1945 u46 46),Z6734,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2911 u128 128),Z7657,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z725,(R (R Z4558 u106 106) u109 109),Z725,Z725⟩,⟨(R u60 Z1407 60),Z5962,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2215,Z6940,Z2215,Z2215⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z756,Z4676,Z756,Z756⟩,⟨Z1470,Z6038,Z1470,Z1470⟩,⟨(R u60 Z2245 60),Z7025,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3578,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z976 4),(R (R Z5100 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1610 64),Z6294,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2601,Z7235,Z2601,Z2601⟩⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,⟨(R u87 Z1167 87),(R (R Z5508 u62 62) u126 126),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1794,Z6522,Z1794,Z1794⟩,⟨(R u53 Z2754 53),Z7458,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z637,Z4167,Z637,Z637⟩,⟨Z1329,Z5738,Z1329,Z1329⟩,⟨Z2021,Z6803,Z2021,Z2021⟩,⟨(R u121 Z2943 121),Z7730,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3388,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u78 Z796 78),(R (R Z4716 u62 62) u126 126),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1527,Z6114,Z1527,Z1527⟩,⟨Z2415,Z7083,Z2415,Z2415⟩⟩,⟨⟨(R u78 Z262 78),Z3629,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1013 68),(R (R Z5181 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 Z1626 64),Z6329,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2661,Z7297,Z2661,Z2661⟩⟩,⟨⟨Z515,Z3800,Z515,Z515⟩,⟨Z1208,(R Z5587 u102 102),Z1208,Z1208⟩,⟨(R u4 Z1827 4),Z6561,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2833 117),Z7517,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4382 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1363,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1363,Z1363⟩,⟨Z2062,Z6886,Z2062,Z2062⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7846,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3470,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z875,Z4966,Z875,Z875⟩,⟨Z1560,Z6182,Z1560,Z1560⟩,⟨Z2446,Z7131,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z335 4),Z3677,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),Z5351,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1680,Z6402,Z1680,Z1680⟩,⟨(R Z2713 u124 124),Z7362,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z546,Z3859,Z546,Z546⟩,⟨Z1235,(R (R (R Z5630 u62 62) u109 109) u126 126),Z1235,Z1235⟩,⟨(R u68 Z1863 68),Z6642,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2891,Z7576,Z2891,Z2891⟩⟩,⟨⟨Z713,(R Z4510 u102 102),Z713,Z713⟩,⟨Z1387,Z5856,Z1387,Z1387⟩,⟨(R Z2157 u46 46),Z6917,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z926,(R (R Z5027 u62 62) u126 126),Z926,Z926⟩,⟨Z1589,Z6238,Z1589,Z1589⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7192,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3718,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1121,(R (R Z5429 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1735,Z6466,Z1735,Z1735⟩,⟨(R u53 Z2736 53),Z7425,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3951,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1296,(R (R (R (R Z5685 u62 62) u102 102) u109 109) u126 126),Z1296,Z1296⟩,⟨Z1981,Z6749,Z1981,Z1981⟩,⟨(R u57 Z2925 57),Z7670,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z737,(R Z4588 u106 106),Z737,Z737⟩,⟨Z1422,Z5978,Z1422,Z1422⟩,⟨Z2223,Z6964,Z2223,Z2223⟩,(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R u60 Z3271 60) 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z744,(R (R Z4614 u62 62) u126 126),Z744,Z744⟩,⟨Z1432,Z5990,Z1432,Z1432⟩,⟨Z2233,Z6982,Z2233,Z2233⟩⟩,⟨⟨(R u68 Z170 68),Z3545,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z943 u23 23),Z5042,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u87 Z1594 87),Z6253,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7199,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z387,Z3725,Z387,Z387⟩,⟨Z1126,Z5442,Z1126,Z1126⟩,⟨(R (R Z1764 u102 102) u106 106),Z6482,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2741 117),Z7432,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨Z1310,(R (R (R Z5700 u62 62) u102 102) u126 126),Z1310,Z1310⟩,⟨Z1995,Z6767,Z1995,Z1995⟩,⟨(R u121 Z2931 121),Z7688,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4690,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1478,Z6058,Z1478,Z1478⟩,⟨(R u112 Z2275 112),Z7042,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3586,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z986 4),Z5116,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 Z1615 64),Z6306,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2610,Z7257,Z2610,Z2610⟩⟩,⟨⟨(R Z462 u14 14),Z3780,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1177 87),(R Z5531 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1803,Z6537,Z1803,Z1803⟩,⟨(R u53 Z2763 53),Z7476,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4263,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1337,(R Z5755 u106 106),Z1337,Z1337⟩,⟨Z2027,Z6829,Z2027,Z2027⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7766,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z88,Z88⟩,⟨(R u112 Z804 112),(R (R Z4731 u62 62) u126 126),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u78 Z1534 78),Z6129,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2420,Z7092,Z2420,Z2420⟩⟩,⟨⟨(R Z302 u23 23),Z3639,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u53 Z1032 53),(R Z5319 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1643,Z6350,Z1643,Z1643⟩,⟨(R u60 Z2671 60),Z7317,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z526,Z3808,Z526,Z526⟩,⟨(R u87 Z1213 87),Z5599,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u4 Z1836 4),Z6578,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2844 117),Z7528,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4420,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1370,Z5806,Z1370,Z1370⟩,⟨(R u112 Z2076 112),Z6901,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3477,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z888,(R Z4993 u102 102),Z888,Z888⟩,⟨Z1572,Z6194,Z1572,Z1572⟩,⟨(R u112 (R u110 Z2484 110) 112),Z7176,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3688,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1090,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1090,Z1090⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u124 124),Z7395,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1251 57),Z5642,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u53 Z1879 53),Z6662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2901,Z7634,Z2901,Z2901⟩⟩,⟨⟨Z718,(R Z4524 u109 109),Z718,Z718⟩,⟨Z1392,Z5865,Z1392,Z1392⟩,⟨Z2195,Z6927,Z2195,Z2195⟩,(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z749,(R Z4635 u109 109),Z749,Z749⟩,⟨(R Z1444 u124 124),Z6002,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2237,Z6996,Z2237,Z2237⟩⟩,⟨⟨(R u68 Z174 68),Z3550,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z954 87),(R (R Z5049 u62 62) u126 126),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1598,Z6262,Z1598,Z1598⟩,⟨Z2576,Z7224,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z396 1),Z3735,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1157 87),(R (R Z5479 u62 62) u126 126),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1773,Z6496,Z1773,Z1773⟩,⟨(R u117 Z2745 117),Z7438,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4104,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1316,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1316,Z1316⟩,⟨Z2007,Z6782,Z2007,Z2007⟩,⟨(R u121 Z2935 121),Z7692,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R Z4702 u62 62) u126 126),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1498,Z6074,Z1498,Z1498⟩,⟨(R Z2319 u46 46),Z7068,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z238,Z3594,Z238,Z238⟩,⟨(R u68 Z999 68),(R (R (R Z5136 u62 62) u102 102) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 Z1619 64),Z6313,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2623,Z7275,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z478 78),Z3786,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u87 Z1181 87),(R (R (R Z5564 u62 62) u109 109) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1814,Z6545,Z1814,Z1814⟩,⟨Z2806,Z7501,Z2806,Z2806⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4310,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1341,(R (R (R (R Z5766 u62 62) u106 106) u109 109) u126 126),Z1341,Z1341⟩,⟨Z2031,Z6845,Z2031,Z2031⟩,⟨(R u57 Z2956 57),Z7788,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4950 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1543 78),Z6142,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2433 112),Z7112,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z316,Z3645,Z316,Z316⟩,⟨(R u117 Z1056 117),Z5339,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1654 u128 128),Z6362,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u60 Z2684 60),Z7337,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨Z535,Z3835,Z535,Z535⟩,⟨(R u87 Z1218 87),(R Z5608 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u68 Z1851 68),Z6594,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7544,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z706,(R (R Z4464 u62 62) u126 126),Z706,Z706⟩,⟨Z1375,(R Z5823 u109 109),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z6907,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3491,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z908,Z5007,Z908,Z908⟩,⟨Z1582,Z6210,Z1582,Z1582⟩,⟨(R u112 (R u110 Z2491 110) 112),Z7180,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1103,(R (R Z5406 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1717,Z6438,Z1717,Z1717⟩,⟨(R u53 Z2726 53),Z7403,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3882,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1271 121),(R (R Z5652 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u117 Z1913 117),Z6702,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2908,Z7643,Z2908,Z2908⟩⟩,⟨⟨Z722,Z4552,Z722,Z722⟩,⟨Z1396,Z5923,Z1396,Z1396⟩,⟨Z2207,Z6935,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z753,(R Z4646 u109 109),Z753,Z753⟩,⟨Z1450,Z6022,Z1450,Z1450⟩,⟨Z2241,Z7017,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z181 1),Z3570,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z967,Z5082,Z967,Z967⟩,⟨Z1607,Z6282,Z1607,Z1607⟩,⟨Z2598,Z7231,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z424 65),Z3741,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1162 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,⟨(R u117 Z2751 117),Z7450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4116 u62 62) u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1326,Z5724,Z1326,Z1326⟩,⟨Z2012,Z6795,Z2012,Z2012⟩,⟨(R u121 Z2939 121),Z7709,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u112 Z791 112),(R (R Z4713 u62 62) u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1502,Z6094,Z1502,Z1502⟩,⟨Z2412,Z7073,Z2412,Z2412⟩⟩,⟨⟨Z251,Z3613,Z251,Z251⟩,⟨(R u68 Z1008 68),(R (R Z5163 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1623,Z6322,Z1623,Z1623⟩,⟨Z2649,Z7290,Z2649,Z2649⟩⟩,⟨⟨Z509,Z3793,Z509,Z509⟩,⟨(R Z1205 u23 23),(R (R Z5579 u62 62) u126 126),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1818,Z6557,Z1818,Z1818⟩,⟨(R u53 Z2817 53),Z7513,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4356,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1349,(R Z5779 u106 106),Z1349,Z1349⟩,⟨(R Z2055 u48 48),Z6875,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7806,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z864,Z4960,Z864,Z864⟩,⟨Z1556,Z6162,Z1556,Z1556⟩,⟨(R u112 Z2437 112),Z7120,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3671,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5344 u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1658 u128 128),Z6378,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2699,Z7343,Z2699,Z2699⟩⟩,⟨⟨Z543,Z3841,Z543,Z543⟩,⟨Z1226,(R Z5617 u109 109),Z1226,Z1226⟩,⟨(R u68 Z1859 68),Z6618,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2877 64),Z7567,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z710,(R Z4491 u102 102),Z710,Z710⟩,⟨Z1381,(R (R (R Z5833 u62 62) u109 109) u126 126),Z1381,Z1381⟩,⟨(R (R Z2131 u106 106) u109 109),Z6912,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3500,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z915,(R (R (R Z5019 u62 62) u106 106) u126 126),Z915,Z915⟩,⟨Z1586,Z6226,Z1586,Z1586⟩,⟨(R (R u112 Z2505 112) u128 128),Z7186,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3712,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1116,(R (R Z5413 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1726,Z6454,Z1726,Z1726⟩,⟨(R u53 Z2731 53),Z7421,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1279 121),(R Z5675 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1948 u46 46),Z6740,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2916 57),Z7664,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z732,(R (R (R Z4582 u62 62) u106 106) u126 126),Z732,Z732⟩,⟨(R u60 Z1409 60),Z5966,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2217,Z6941,Z2217,Z2217⟩,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z757,Z4679,Z757,Z757⟩,⟨Z1471,Z6042,Z1471,Z1471⟩,⟨(R u60 Z2256 60),Z7028,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3579,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z978 4),Z5101,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1611,Z6297,Z1611,Z1611⟩,⟨Z2602,Z7236,Z2602,Z2602⟩⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,⟨(R u87 Z1172 87),(R Z5509 u102 102),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1796,Z6525,Z1796,Z1796⟩,⟨(R u53 Z2756 53),Z7461,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z639,(R (R Z4182 u62 62) u126 126),Z639,Z639⟩,⟨Z1330,(R (R Z5741 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2022,Z6822,Z2022,Z2022⟩,⟨(R u121 Z2944 121),Z7738,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3390,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4719,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1528,Z6118,Z1528,Z1528⟩,⟨Z2416,Z7084,Z2416,Z2416⟩⟩,⟨⟨(R u78 Z268 78),Z3632,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1015 68),Z5186,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1633,Z6330,Z1633,Z1633⟩,⟨Z2662,Z7298,Z2662,Z2662⟩⟩,⟨⟨Z517,Z3801,Z517,Z517⟩,⟨(R u87 Z1209 87),(R Z5589 u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u4 Z1828 4),Z6562,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2834 117),Z7519,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4407,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1364,(R (R (R Z5794 u62 62) u109 109) u126 126),Z1364,Z1364⟩,⟨(R u112 Z2064 112),Z6892,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3471,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z879,(R (R Z4977 u62 62) u126 126),Z879,Z879⟩,⟨Z1563,Z6186,Z1563,Z1563⟩,⟨Z2447,Z7134,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z339 4),Z3682,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1076,(R (R Z5353 u102 102) u106 106),Z1076,Z1076⟩,⟨(R u65 Z1689 65),Z6406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2714 u124 124),Z7364,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),(R Z5631 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u68 Z1864 68),Z6646,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2892,Z7586,Z2892,Z2892⟩⟩,⟨⟨Z714,(R Z4511 u102 102),Z714,Z714⟩,⟨Z1388,(R (R Z5858 u62 62) u126 126),Z1388,Z1388⟩,⟨(R Z2159 u46 46),Z6921,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3506,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z938 u23 23),Z5028,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u87 Z1590 87),Z6242,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7193,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3719,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,Z5430,Z1122,Z1122⟩,⟨Z1736,Z6470,Z1736,Z1736⟩,⟨(R u117 Z2737 117),Z7426,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3959,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1299,(R Z5693 u102 102),Z1299,Z1299⟩,⟨Z1982,Z6752,Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7671,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z738,(R Z4592 u109 109),Z738,Z738⟩,⟨Z1423,Z5982,Z1423,Z1423⟩,⟨Z2224,Z6975,Z2224,Z2224⟩,(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u64 (R u60 Z3282 60) 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z745,(R (R Z4615 u62 62) u126 126),Z745,Z745⟩,⟨Z1441,Z5993,Z1441,Z1441⟩,⟨Z2234,Z6983,Z2234,Z2234⟩⟩,⟨⟨(R u68 Z171 68),Z3546,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z948 87),Z5043,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1595,Z6254,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7200,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3726,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R (R (R Z5452 u62 62) u102 102) u126 126),Z1127,Z1127⟩,⟨Z1765,Z6486,Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z7434,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z615,(R Z4082 u106 106),Z615,Z615⟩,⟨Z1311,(R (R (R Z5703 u62 62) u102 102) u126 126),Z1311,Z1311⟩,⟨Z1998,Z6770,Z1998,Z1998⟩,⟨(R u121 Z2932 121),Z7689,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z781 u14 14) u48 48),Z4692,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1495,Z6061,Z1495,Z1495⟩,⟨(R (R Z2292 u106 106) u124 124),Z7048,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3589,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z987 4),(R Z5117 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 Z1616 64),Z6309,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2611,Z7259,Z2611,Z2611⟩⟩,⟨⟨Z464,Z3782,Z464,Z464⟩,⟨(R u87 Z1178 87),(R (R Z5540 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1805,Z6538,Z1805,Z1805⟩,⟨(R u117 Z2780 117),Z7477,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4275 u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1338,(R Z5756 u106 106),Z1338,Z1338⟩,⟨Z2028,Z6834,Z2028,Z2028⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7773,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4732 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1537,Z6130,Z1537,Z1537⟩,⟨Z2421,Z7107,Z2421,Z2421⟩⟩,⟨⟨Z303,Z3641,Z303,Z303⟩,⟨(R u53 Z1033 53),(R (R Z5325 u62 62) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1644,Z6354,Z1644,Z1644⟩,⟨(R u60 Z2677 60),Z7333,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,⟨(R u87 Z1215 87),(R Z5600 u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u4 Z1837 4),Z6582,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7536,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4436,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1372,(R (R Z5809 u62 62) u126 126),Z1372,Z1372⟩,⟨(R Z2079 u102 102),Z6902,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3481,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z899,(R (R (R Z5000 u62 62) u102 102) u126 126),Z899,Z899⟩,⟨(R Z1574 u23 23),Z6198,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u112 Z2485 112),Z7177,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3689,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1093,(R Z5381 u106 106),Z1093,Z1093⟩,⟨(R u65 Z1703 65),Z6422,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),Z7399,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3875,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1265 121),Z5643,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u53 Z1885 53),Z6666,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2904,Z7637,Z2904,Z2904⟩⟩,⟨⟨Z719,Z4539,Z719,Z719⟩,⟨Z1393,(R (R Z5868 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2196,Z6929,Z2196,Z2196⟩,(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z750,(R Z4636 u109 109),Z750,Z750⟩,⟨(R Z1445 u124 124),Z6006,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2238,Z6998,Z2238,Z2238⟩⟩,⟨⟨Z175,Z3563,Z175,Z175⟩,⟨(R u87 Z956 87),(R (R Z5052 u62 62) u126 126),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u87 Z1599 87),Z6266,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2581,Z7227,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1158 87),(R (R (R Z5486 u62 62) u109 109) u126 126),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z7441,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4107,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1317,(R Z5717 u109 109),Z1317,Z1317⟩,⟨Z2008,Z6784,Z2008,Z2008⟩,⟨(R u121 Z2936 121),Z7694,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u78 Z787 78),(R (R Z4704 u62 62) u126 126),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1499,Z6078,Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z7070,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨(R u68 Z1002 68),(R Z5137 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1620,Z6314,Z1620,Z1620⟩,⟨Z2634,Z7280,Z2634,Z2634⟩⟩,⟨⟨(R Z490 u106 106),Z3787,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1182,Z5572,Z1182,Z1182⟩,⟨Z1815,Z6546,Z1815,Z1815⟩,⟨(R u53 Z2807 53),Z7502,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4312,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1346,(R Z5774 u106 106),Z1346,Z1346⟩,⟨Z2033,Z6853,Z2033,Z2033⟩,⟨(R u121 Z2981 121),Z7794,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z845 65),Z4951,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u126 126),Z6146,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u112 Z2434 112),Z7115,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u87 Z317 87),Z3647,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1058 117),(R Z5340 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1655 u128 128),Z6366,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2689,Z7338,Z2689,Z2689⟩⟩,⟨⟨Z538,Z3837,Z538,Z538⟩,⟨Z1221,(R Z5613 u106 106),Z1221,Z1221⟩,⟨(R u68 Z1853 68),Z6602,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2859,Z7552,Z2859,Z2859⟩⟩,⟨⟨Z707,Z4466,Z707,Z707⟩,⟨Z1376,(R (R (R Z5826 u62 62) u109 109) u126 126),Z1376,Z1376⟩,⟨(R u57 Z2095 57),Z6908,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3493,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z911,(R (R Z5010 u62 62) u126 126),Z911,Z911⟩,⟨Z1583,Z6214,Z1583,Z1583⟩,⟨(R u112 (R u110 Z2493 110) 112),Z7182,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3696,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1113,Z5407,Z1113,Z1113⟩,⟨Z1718,Z6442,Z1718,Z1718⟩,⟨(R u53 Z2727 53),Z7408,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3883,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z5661 u62 62) u102 102) u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6716,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z2909 u128 128),Z7647,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z723,(R Z4554 u106 106),Z723,Z723⟩,⟨(R u60 Z1398 60),Z5954,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2210,Z6936,Z2210,Z2210⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z754,(R Z4648 u109 109),Z754,Z754⟩,⟨Z1459,Z6030,Z1459,Z1459⟩,⟨Z2242,Z7020,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z186 1),Z3574,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z970,Z5083,Z970,Z970⟩,⟨Z1608,Z6284,Z1608,Z1608⟩,⟨Z2599,Z7232,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z427 65),Z3750,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1163 87),Z5502,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1790,Z6514,Z1790,Z1790⟩,⟨(R u117 Z2752 117),Z7453,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4118,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1327,(R (R (R Z5730 u62 62) u109 109) u126 126),Z1327,Z1327⟩,⟨Z2013,Z6798,Z2013,Z2013⟩,⟨(R u121 Z2941 121),Z7720,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u112 Z793 112),(R (R Z4714 u62 62) u126 126),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1505,Z6106,Z1505,Z1505⟩,⟨Z2413,Z7077,Z2413,Z2413⟩⟩,⟨⟨(R Z254 u14 14),Z3620,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1010 68),(R (R (R Z5170 u62 62) u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 Z1624 64),Z6325,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2659,Z7295,Z2659,Z2659⟩⟩,⟨⟨Z512,Z3797,Z512,Z512⟩,⟨(R Z1206 u23 23),(R (R Z5582 u62 62) u126 126),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u4 Z1822 4),Z6558,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),Z7514,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4362 u62 62) u126 126),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1358,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1358,Z1358⟩,⟨(R Z2056 u48 48),Z6876,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7818,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3446,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z869,(R (R Z4964 u62 62) u126 126),Z869,Z869⟩,⟨Z1557,Z6170,Z1557,Z1557⟩,⟨Z2444,Z7122,Z2444,Z2444⟩⟩,⟨⟨Z329,Z3674,Z329,Z329⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5346,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1659,Z6390,Z1659,Z1659⟩,⟨Z2704,Z7350,Z2704,Z2704⟩⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,⟨Z1228,(R (R Z5623 u62 62) u126 126),Z1228,Z1228⟩,⟨(R u68 Z1860 68),Z6622,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,Z7568,Z2878,Z2878⟩⟩,⟨⟨Z711,(R (R (R Z4506 u62 62) u102 102) u126 126),Z711,Z711⟩,⟨Z1384,(R (R (R Z5837 u62 62) u109 109) u126 126),Z1384,Z1384⟩,⟨Z2138,Z6914,Z2138,Z2138⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3501,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z916,(R Z5021 u109 109),Z916,Z916⟩,⟨(R u87 Z1587 87),Z6234,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨Z2507,Z7190,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z371 68),Z3713,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1117,(R (R Z5417 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1729,Z6458,Z1729,Z1729⟩,⟨(R u53 Z2732 53),Z7423,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3887,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),(R Z5676 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1949 u46 46),Z6745,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),Z7665,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z733,(R (R (R Z4584 u62 62) u106 106) u126 126),Z733,Z733⟩,⟨Z1415,Z5970,Z1415,Z1415⟩,⟨Z2219,Z6943,Z2219,Z2219⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z4680,Z758,Z758⟩,⟨Z1472,Z6046,Z1472,Z1472⟩,⟨(R u60 Z2258 60),Z7034,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3581,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z980 4),(R (R Z5113 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1612,Z6298,Z1612,Z1612⟩,⟨Z2607,Z7238,Z2607,Z2607⟩⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,⟨(R u87 Z1174 87),(R (R Z5519 u62 62) u126 126),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1797,Z6526,Z1797,Z1797⟩,⟨(R u53 Z2757 53),Z7462,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4183 u62 62) u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1331,(R (R Z5745 u62 62) u126 126),Z1331,Z1331⟩,⟨Z2024,Z6823,Z2024,Z2024⟩,⟨(R u121 Z2945 121),Z7745,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4720,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1529 78),Z6122,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2417,Z7086,Z2417,Z2417⟩⟩,⟨⟨(R Z277 u102 102),Z3633,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u68 Z1016 68),(R (R Z5188 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1634,Z6338,Z1634,Z1634⟩,⟨Z2665,Z7299,Z2665,Z2665⟩⟩,⟨⟨Z518,Z3803,Z518,Z518⟩,⟨(R u87 Z1210 87),(R Z5594 u102 102),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u4 Z1831 4),Z6570,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2835 117),Z7520,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4414 u62 62) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1365,(R Z5795 u109 109),Z1365,Z1365⟩,⟨(R u112 Z2065 112),Z6896,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3472,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z882,Z4978,Z882,Z882⟩,⟨Z1565,Z6188,Z1565,Z1565⟩,⟨(R Z2453 u109 109),Z7142,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨(R u4 Z340 4),Z3683,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1082,(R (R (R Z5361 u62 62) u102 102) u126 126),Z1082,Z1082⟩,⟨(R u65 Z1692 65),Z6409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2715,Z7367,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z551 4),Z3861,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),Z5638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1865,Z6653,Z1865,Z1865⟩,⟨Z2895,Z7595,Z2895,Z2895⟩⟩,⟨⟨Z715,(R Z4512 u102 102),Z715,Z715⟩,⟨Z1389,Z5859,Z1389,Z1389⟩,⟨(R Z2161 u46 46),Z6922,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3527,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z940 u23 23),(R Z5030 u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1591,Z6246,Z1591,Z1591⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7194,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3721,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1123,Z5432,Z1123,Z1123⟩,⟨(R (R Z1760 u102 102) u106 106),Z6473,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2738 117),Z7428,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3967 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1300,(R Z5694 u102 102),Z1300,Z1300⟩,⟨Z1984,Z6755,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7675,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,Z4600,Z739,Z739⟩,⟨Z1425,Z5985,Z1425,Z1425⟩,⟨Z2225,Z6976,Z2225,Z2225⟩,(R Z3261 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31943 ok31943)
