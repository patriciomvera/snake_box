import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s27385 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 123156980039726) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 990873288526495764) (lf 5973286981) (lf 5973286981)) (lf 57731139018789)) (node (node (lf 2885787659) (lf 3457387) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511141) (lf 9371981916323250487348) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 7010501416418004992014) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389533805)) (node (node (lf 46732801187861) (lf 12080701492) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622757) (lf 125358016593996) (lf 12416622757) (lf 12416622757)) (node (lf 14295802005) (lf 6936768487716607623190) (lf 14295802005) (lf 14295802005)) (lf 2072789)) (node (node (lf 33537051025429) (lf 13690830876) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 8265096220299510841420) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767885) (lf 7010591501604692099110) (lf 53332555767885) (lf 53332555767885)) (lf 3260681))) (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 9298167915131978907694) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8117206980551277395980) (lf 1663051) (lf 1663051)) (lf 108203214782563297027211302)) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743847) (lf 7822347328837284118582) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 6936669407425293664276) (lf 44535523155985) (lf 44535523155985)) (lf 16980484301)) (node (node (lf 100615582834835) (lf 14228185172) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7969840201240773361690) (lf 53332287348821) (lf 53332287348821)) (lf 8121147481)) (node (node (lf 85837127663781805736280076) (lf 1135019264605519900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9150566958536455831630) (lf 12819325111) (lf 12819325111)) (node (lf 139103322218701) (lf 8117450194722365145136) (lf 139103322218701) (lf 139103322218701)) (lf 3293461))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 116560312827956) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 6493974566855176880140) (lf 1679437) (lf 1679437)) (lf 132506789404901)) (node (node (lf 2214731791) (lf 98964972404764) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 7231862348601457147924) (lf 132505178579089) (lf 132505178579089)) (lf 16175194319)) (node (node (lf 5972959257) (lf 17046683653) (lf 5972959257) (lf 5972959257)) (node (lf 136901614297241) (lf 125358956118106) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 7231970441589584003104) (lf 136903762043033) (lf 136903762043033)) (lf 1007675)) (node (node (lf 855771900466610318) (lf 100067101294636) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926090784102505085681668) (lf 9371927890719907987540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14698602703) (lf 8117450202418946539582) (lf 14698602703) (lf 14698602703)) (lf 3326241))) (node (node (node (lf 1253511) (lf 3318163) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 8043708256622689763380) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 8117396131735627300876) (lf 121510062301381) (lf 121510062301381)) (lf 909411)) (node (node (lf 11879587985) (lf 139647037456412) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 9150548933142830039098) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076821) (lf 7674692292762348781588) (lf 51133264076821) (lf 51133264076821)) (lf 1085498367919587504)) (node (node (lf 32437539397643) (lf 981902375437156438) (lf 32437539397643) (lf 32437539397643)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191309338) (lf 6936768495413189017636) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8523817057)) (node (node (lf 29140078338083) (lf 9298167914032467279916) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 9372062999808240975958) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 53332287299617) (lf 3375413)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 138550143057966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 846777891659677752) (lf 7047159881) (lf 7047159881)) (lf 15906709733)) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 9150422830154240180278) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 7674638246268285353998) (lf 114912858300559) (lf 114912858300559)) (lf 7315693645)) (node (node (lf 117108257235091) (lf 981883683739484212) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 139651667968076) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 6789122479731647971354) (lf 47834326425623) (lf 47834326425623)) (lf 1745077)) (node (node (lf 51131384569883) (lf 14630469660) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 8265123241897275113548) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555702301) (lf 6936804530807277813808) (lf 53332555702301) (lf 53332555702301)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 9372062977818008420398) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 6493920523659648335884) (lf 6107521091) (lf 6107521091)) (lf 130857454854342)) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 8486466144289054965814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 8559982885914686996500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7584211047)) (node (node (lf 118209782145171) (lf 15033171973) (lf 118209782145171) (lf 118209782145171)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769431) (lf 8560280126788628873242) (lf 66526963769431) (lf 66526963769431)) (lf 8121032761)) (node (node (lf 1319067) (lf 1117009263874179100) (lf 1319067) (lf 1319067)) (node (lf 12819292335) (lf 9298185947122674466894) (lf 12819292335) (lf 12819292335)) (node (lf 1135030266232520908) (lf 7674692312553558081592) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3178841) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 8117288045344570212364) (lf 51132727140421) (lf 51132727140421)) (lf 132506789404841)) (node (node (lf 3288473613) (lf 1105948) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 138550948364346) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855378520966094717072) (lf 7010510426915794632724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16040911023)) (node (node (lf 12416393367) (lf 954875280114745420) (lf 12416393367) (lf 12416393367)) (node (lf 9150418326558640242840) (lf 138553095848026) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136904298930377) (lf 8117414157129253093408) (lf 136904298930377) (lf 136904298930377)) (lf 14020088513050138345532)) (node (node (lf 1297089471455658008) (lf 117659287601196) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125908377247941) (lf 9371972926716181774420) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089179) (lf 8560280160873489334360) (lf 2089179) (lf 2089179)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3457381) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 9371900851529957670964) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 7969840193544191967244) (lf 121509793800333) (lf 121509793800333)) (lf 811051)) (node (node (lf 1543675923) (lf 954857687928700972) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 9371927876426256826426) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200349672429731860) (lf 8117423157731438084116) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 974947)) (node (node (lf 10404368996933625331722) (lf 1117012563281772634) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103366643761306) (lf 139653412798566) (lf 103366643761306) (lf 103366643761306)) (node (lf 120960977551514) (lf 6936804524210208047140) (lf 120960977551514) (lf 120960977551514)) (lf 8389533793)) (node (node (lf 88253503491431971867082756) (lf 9371756733043346669614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 8855464099248444571744) (lf 127008023109831) (lf 127008023109831)) (lf 15101305041) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9298086850338686091310) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 990893079735795768) (lf 15638012103) (lf 15638012103)) (lf 15906676901)) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 117659958689846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 8117423154432903200782) (lf 131405666967695) (lf 131405666967695)) (lf 7315497005)) (node (node (lf 954862087250813060) (lf 12214902838) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424767508503) (lf 123159127523406) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511405016791359471638) (lf 6125057707475405668378) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147447)) (node (node (lf 33537319477261) (lf 16107044892) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150149804) (lf 7896161339924160348238) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718556701) (lf 7231970450385677025328) (lf 68725718556701) (lf 68725718556701)) (lf 3211535))) (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 102266661453876) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 7231790286609372577804) (lf 14698520779) (lf 14698520779)) (lf 1908841)) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 8855446061760190873654) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 7010483405318030360596) (lf 123709085573325) (lf 123709085573325)) (lf 8523735143)) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048106303450790821912) (lf 8117315077937450762272) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16712016089)) (node (node (lf 1319055) (lf 1144034160575987740) (lf 1319055) (lf 1319055)) (node (lf 1144019321196298414) (lf 8043744303011894837332) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114603739) (lf 8117450199120411656248) (lf 17114603739) (lf 17114603739)) (lf 3162395))) (node (node (node (lf 335889) (lf 3293529) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 138550545711156) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 8117315066942334484492) (lf 51132458639373) (lf 51132458639373)) (lf 9150634525732254580904)) (node (node (lf 5436219409) (lf 117656670355484) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328744) (lf 9371864826031473524794) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107603027) (lf 8560081965106489327636) (lf 6107603027) (lf 6107603027)) (lf 1974385)) (node (node (lf 14563877013) (lf 1080977169192976462) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399027) (lf 131956428636256) (lf 34638710399027) (lf 34638710399027)) (node (lf 9150593986187843240088) (lf 8117504229121800667168) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 8523800687)) (node (node (lf 15100813457) (lf 131952938975276) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172896167501956) (lf 9371927891819419615318) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2089167) (lf 3440941))) (node (node (node (lf 1384593) (lf 3408231) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 8412697181293080428596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 8117450174931155845132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941707)) (node (node (lf 5570224147) (lf 11678031918) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 9298239979323086733370) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836821) (lf 7969930269934786052116) (lf 14832836821) (lf 14832836821)) (lf 811059)) (node (node (lf 120409073868947) (lf 1117018060839911524) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504349) (lf 138555109113976) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 7305757420083579682852) (lf 68725987057755) (lf 68725987057755)) (lf 3416479)) (node (node (lf 99517413531813) (lf 7600896323561772761134) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093574) (lf 9371981940512506298464) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15101206689) (lf 3309881)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 9298122879135705120814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1044942873944719428) (lf 14564335817) (lf 14564335817)) (lf 65427989127207)) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 8117243013746342936596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175177901)) (node (node (lf 84023517546404981246148614) (lf 927843783054671879) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 136353267253326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 7010591495007622332442) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 51129237020685) (lf 954875276826345500) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 9371900865823608832078) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218715) (lf 8117414165925346115632) (lf 139103322218715) (lf 139103322218715)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 9150422829054728552500) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 5903651734897633214476) (lf 13893197963) (lf 13893197963)) (lf 62129454243881)) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 8781442908838841073806) (lf 116560715481146) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573265) (lf 8117288049742616723476) (lf 123709085573265) (lf 123709085573265)) (lf 8523735087)) (node (node (lf 2214797333) (lf 16644087928) (lf 2214797333) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 136353804124246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043093) (lf 7010591498306157215776) (lf 136903762043093) (lf 136903762043093)) (lf 136904768684216)) (node (node (lf 1564827) (lf 1144050653250650140) (lf 1564827) (lf 1564827)) (node (lf 13624729795) (lf 8265123246295321624660) (lf 13624729795) (lf 13624729795)) (node (lf 1843415) (lf 8117450201319434911804) (lf 1843415) (lf 1843415)) (lf 3178785))) (node (node (node (lf 598057) (lf 3440987) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 8265060178308352278580) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114897932) (lf 8560081960708442816524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 893027)) (node (node (lf 14026940559) (lf 125353251864604) (lf 14026940559) (lf 14026940559)) (node (lf 1080961228892078224) (lf 9298086856935755857978) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1744981) (lf 8117396136133673811988) (lf 1744981) (lf 1744981)) (lf 132507191877809)) (node (node (lf 7969822190145161576596) (lf 1026937272199315540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 126459138850916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 6789149506826970382372) (lf 1794139) (lf 1794139)) (lf 8523849849)) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 9371954913417183887446) (lf 56630687948871) (lf 56630687948871)) (lf 53332555800609) (lf 3408175))) (node (node (node (lf 1646761) (lf 3309929) (lf 1646761) (lf 1646761)) (node (lf 103915728511147) (lf 8855446060660679245876) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 6124994650483552600078) (lf 1695823) (lf 1695823)) (lf 1663147)) (node (node (lf 84672462880915) (lf 1080959577006932014) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363446580124630417428) (lf 116561923440716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564368533) (lf 8560280123490093989908) (lf 14564368533) (lf 14564368533)) (lf 2040037)) (node (node (lf 18143888236557) (lf 11677319196) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 8855365009061525962828) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 6936768496512700645414) (lf 51133398294557) (lf 51133398294557)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 113261375242286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9372063007504822370404) (lf 5436416071) (lf 5436416071)) (lf 1013430876934635680) (lf 3473723))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 125356003328046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 990882084619517988) (lf 7047028805) (lf 7047028805)) (lf 13134568226422340206660)) (node (node (lf 1812062219) (lf 3506539) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 9372062981116543303732) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 6936723447322287325198) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7584194637)) (node (node (lf 83417800140907063963435012) (lf 918833288956182580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622741) (lf 131955086458956) (lf 12416622741) (lf 12416622741)) (node (lf 990910679573102740) (lf 7010609507207108591638) (lf 990910679573102740) (lf 990910679573102740)) (lf 2072757)) (node (node (lf 51129237069845) (lf 13825064988) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665325) (lf 9150539935839179931724) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 7231952430489609371686) (lf 68725987057749) (lf 68725987057749)) (lf 3293449))) (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 9371972905825460846638) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 5682263784414951669772) (lf 5302231115) (lf 5302231115)) (lf 131407277777063)) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 9298086854736732602422) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 7231817312605183361044) (lf 62127843434569) (lf 62127843434569)) (lf 16980484269)) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954168998) (lf 123159530176596) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106603593) (lf 8117414153830718210074) (lf 48934106603593) (lf 48934106603593)) (lf 8121147449)) (node (node (lf 85837127663780156267462668) (lf 1144026463994478620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551866551) (lf 9371927887421373104206) (lf 140200551866551) (lf 140200551866551)) (node (lf 9298167940976811344076) (lf 8560280138883256778800) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326229))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 117659824472116) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 6789122472035066576908) (lf 51132458688581) (lf 51132458688581)) (lf 136904835916005)) (node (node (lf 3288473615) (lf 98965106622492) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 126456320278586) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 7969732111551181389844) (lf 132506252353737) (lf 132506252353737)) (lf 16175194287)) (node (node (lf 5973155865) (lf 17046741118) (lf 5973155865) (lf 5973155865)) (node (lf 833265998702641304) (lf 126458467762266) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 7305757417884556427296) (lf 123709622493385) (lf 123709622493385)) (lf 2072701)) (node (node (lf 53328528777233) (lf 102266124582956) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 8855446078252865290324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114554583) (lf 8560280146579838173246) (lf 17114554583) (lf 17114554583)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3514795) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 9371873829932193398836) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 7010609501709550452748) (lf 114912724033677) (lf 114912724033677)) (lf 909387)) (node (node (lf 14027071633) (lf 783720902088310828) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9298122885732774887482) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 7969840197942238478356) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919390896)) (node (node (lf 50029725442059) (lf 1080981567239487574) (lf 50029725442059) (lf 50029725442059)) (node (lf 104466222637226) (lf 131956831289446) (lf 104466222637226) (lf 104466222637226)) (node (lf 104576584816600607743361050) (lf 7010555471708161441828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8523751521)) (node (node (lf 55528357437477) (lf 9372062976718496792620) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 8855446081551400173658) (lf 127007486189767) (lf 127007486189767)) (lf 6510288929) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 139649654702126) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 855785090914435128) (lf 13490512069) (lf 13490512069)) (lf 15638241477)) (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 9297996782744185028662) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448519) (lf 8117360104038119899150) (lf 14027448519) (lf 14027448519)) (lf 7315693613)) (node (node (lf 117110136283283) (lf 1026919680013271092) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 116562057658446) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 6936696432321592819738) (lf 65426780905495) (lf 65426780905495)) (lf 8523817079)) (node (node (lf 18143888187405) (lf 15033171996) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332548268) (lf 9150566957436944203852) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057693) (lf 7969822198936891752496) (lf 68725987057693) (lf 68725987057693)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 100067638165556) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 6789068428839538032652) (lf 6107521035) (lf 6107521035)) (lf 130857454854310)) (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 9150548930943806783542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 6493974571253223391252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523751535)) (node (node (lf 14429905047) (lf 15033475168) (lf 14429905047) (lf 14429905047)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526963769429) (lf 6125057710773940551712) (lf 66526963769429) (lf 66526963769429)) (lf 8120901689)) (node (node (lf 10805764239) (lf 1135023662652096540) (lf 10805764239) (lf 10805764239)) (node (lf 140200551833775) (lf 9298194954321929224270) (lf 140200551833775) (lf 140200551833775)) (node (lf 1135028616763703500) (lf 8117414170323392626744) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3211609) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 6125057699778824273932) (lf 44535388872717) (lf 44535388872717)) (lf 136905372803301)) (node (node (lf 5435957261) (lf 112159112134684) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 8117315071340380995604) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17114718415)) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424628641944) (lf 139652607492186) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930329) (lf 8117423164328507850784) (lf 136904298930329) (lf 136904298930329)) (lf 16980353213)) (node (node (lf 1297089471455625232) (lf 119858310889516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7822338331541218279556) (lf 9372062998708729348180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114521807) (lf 3260711))) (node (node (node (lf 1384581) (lf 3506533) (lf 1384581) (lf 1384581)) (node (lf 59926672416781) (lf 8412679166894570913844) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629901) (lf 8117414146134136815628) (lf 130306960629901) (lf 130306960629901)) (lf 614443)) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 8855446063959214129210) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 7969876226739257507860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 974931)) (node (node (lf 12550627475) (lf 1080987064797626464) (lf 12550627475) (lf 12550627475)) (node (lf 104466155389082) (lf 136355548954736) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810525) (lf 7231952429390097743908) (lf 1810525) (lf 1810525)) (lf 8121098337)) (node (node (lf 88255274414891845003001860) (lf 100067235512366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 9298185957018279116896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15101304993) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9371873826633658515502) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 990893081346408504) (lf 14027399365) (lf 14027399365)) (lf 15369543845)) (node (node (lf 42333143932939) (lf 3506547) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488486540) (lf 119858981978166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 8117540248023215046670) (lf 13893198023) (lf 13893198023)) (lf 16175177957)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 125358150811726) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419007622332438) (lf 6936768489915630878746) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523800679)) (node (node (lf 51129505521677) (lf 16643981340) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 8043735292514105196622) (lf 1564735) (lf 1564735)) (node (lf 68725718491165) (lf 7305757426680649449520) (lf 68725718491165) (lf 68725718491165)) (lf 3244303))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 7527109350565335220276) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8117234002149041668108) (lf 13758980235) (lf 13758980235)) (lf 62129454243941)) (node (node (lf 9961593105863934074886) (lf 3441023) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403384938639) (lf 8486529194683838267446) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595533) (lf 7231844334202947633172) (lf 132505178595533) (lf 132505178595533)) (lf 7449927759)) (node (node (lf 2214797335) (lf 15436128358) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 6936768493214165762080) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16712016057)) (node (node (lf 1564833) (lf 1135030259721961500) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 8412679184486756958292) (lf 1597507) (lf 1597507)) (node (lf 1843419) (lf 8117504242315940200504) (lf 1843419) (lf 1843419)) (lf 3244315))) (node (node (node (lf 598033) (lf 3342681) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 139650057355316) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947140) (lf 6936768482219049484300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9150666052579047833768)) (node (node (lf 9731956877) (lf 117656804573212) (lf 9731956877) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 8412643141396086767674) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 7010591491709087449108) (lf 6107619411) (lf 6107619411)) (lf 62129722695761)) (node (node (lf 12416458905) (lf 1080977169327194190) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 136354475212896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150562459341049888920) (lf 8117540257918819696672) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 8523800639)) (node (node (lf 123156108083344) (lf 136350985551916) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 8486511197877514797142) (lf 1630279) (lf 1630279)) (lf 1843297) (lf 3457325))) (node (node (node (lf 1646737) (lf 3424615) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 8855419039062914973748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 8117540246923703418892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941675)) (node (node (lf 10134659219) (lf 918829990421299246) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 9298276008120105762874) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237781) (lf 8117504222524730900500) (lf 121510599237781) (lf 121510599237781)) (lf 679987)) (node (node (lf 120409073868939) (lf 1135039056419192944) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 8117423166527531106340) (lf 53332555816989) (lf 53332555816989)) (lf 3449251)) (node (node (lf 125906229502117) (lf 9150422825756193669166) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 123709890961617) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447494) (lf 9371909855430677545006) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638077641) (lf 990910671921840216) (lf 15638077641) (lf 15638077641)) (lf 57731273252903)) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 136351656640566) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 5903651739295679725588) (lf 1712209) (lf 1712209)) (lf 16980484325)) (node (node (lf 10256777044238889312262) (lf 13691297868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104703966975552176150) (lf 138552290541646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430036119) (lf 8117396139432208695322) (lf 14430036119) (lf 14430036119)) (lf 7986798647)) (node (node (lf 51131384569877) (lf 981896874993221660) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 8043744299713359953998) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733455565) (lf 8560136023695180660784) (lf 121510733455565) (lf 121510733455565)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 6493947545257412608012) (lf 14698504387) (lf 14698504387)) (lf 66528037642341)) (node (node (lf 7600842263877932630150) (lf 94566925828124) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 117660227125306) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595473) (lf 8560009907512451268628) (lf 132505178595473) (lf 132505178595473)) (lf 7449731119)) (node (node (lf 3825410069) (lf 16644104312) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 138552827412566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930391) (lf 7231952427191074488352) (lf 136904298930391) (lf 136904298930391)) (lf 1024123)) (node (node (lf 1237135) (lf 95669054717996) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 17114603727) (lf 8117459208518689669180) (lf 17114603727) (lf 17114603727)) (lf 3211553))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 8412634130898297126964) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 6936804511016068513804) (lf 121510062301387) (lf 121510062301387)) (lf 1007725)) (node (node (lf 10805715085) (lf 126452897726492) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 9371873833230728282170) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 8560117993903508357140) (lf 48933972369429) (lf 48933972369429)) (lf 132507057660081)) (node (node (lf 1269787) (lf 1080980467727859796) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 131956697071716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398278219) (lf 6936723459416915230756) (lf 51133398278219) (lf 51133398278219)) (lf 8523849841)) (node (node (lf 11476967587) (lf 9371909854331165917228) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9298185951520720978006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 53332555735073) (lf 3457327))) (node (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 9298167918430513791028) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 6493974567954688507918) (lf 44535523106831) (lf 44535523106831)) (lf 130857723052202)) (node (node (lf 29139004465171) (lf 1116988374025961518) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363464594523139899412) (lf 117661435084876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14832804037) (lf 7969714098252183502870) (lf 14832804037) (lf 14832804037)) (lf 2040021)) (node (node (lf 33537319477275) (lf 12080021532) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 9298086866831360507980) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605901) (lf 8117360117232259432486) (lf 68725718605901) (lf 68725718605901)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 116559910174766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 720657310883774484) (lf 5973286983) (lf 5973286983)) (lf 827491) (lf 3506491))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 131953073193006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 846773493613166640) (lf 5973352521) (lf 5973352521)) (lf 13134568226422340206628)) (node (node (lf 2885804043) (lf 3539307) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 8117315068041846112270) (lf 114912858300615) (lf 114912858300615)) (lf 7584194605)) (node (node (lf 83418980732527781374738436) (lf 954862085975212084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148056213) (lf 136353133035596) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 8117414151631694954518) (lf 1761367) (lf 1761367)) (lf 1876181)) (node (node (lf 33537051025421) (lf 14227767324) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 9298113888429124780108) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555767837) (lf 8560118003799113007142) (lf 53332555767837) (lf 53332555767837)) (lf 3326217))) (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 9371981913024715604014) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 5903624713299868942348) (lf 6107537483) (lf 6107537483)) (lf 128108608413863)) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770743823) (lf 8486457137089800208438) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 7674539170375017906196) (lf 62128917192783) (lf 62128917192783)) (lf 15906480301)) (node (node (lf 12282175639) (lf 14630821978) (lf 12282175639) (lf 12282175639)) (node (lf 104465954168982) (lf 125358553464916) (lf 104465954168982) (lf 104465954168982)) (node (lf 66526426882133) (lf 8117504225823265783834) (lf 66526426882133) (lf 66526426882133)) (lf 66528440164409)) (node (node (lf 85837127663781805736230924) (lf 981901273039798300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 8855446074954330406990) (lf 12819325103) (lf 12819325103)) (node (lf 1008927827197329612) (lf 7010609525898806263864) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3162391))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 119858847760436) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 6936696424625011425292) (lf 42336231399437) (lf 42336231399437)) (lf 136905372803303)) (node (node (lf 5435957263) (lf 100064618266652) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 131953878499386) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 8117306064141126238228) (lf 132506252353681) (lf 132506252353681)) (lf 17114718439)) (node (node (lf 10268893333) (lf 17046683655) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628740264) (lf 131956025983066) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930389) (lf 7674692299359418548256) (lf 136904298930389) (lf 136904298930389)) (lf 8389500989)) (node (node (lf 1297054836503805968) (lf 113261241024556) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1794263) (lf 8560262135479863541828) (lf 1794263) (lf 1794263)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3375461) (lf 1646727) (lf 1646727)) (node (lf 26941055131661) (lf 7896161325630509187124) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 7231970430594467725324) (lf 121510062301325) (lf 121510062301325)) (lf 909355)) (node (node (lf 14027202705) (lf 810742499852582956) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 9371909862027747311674) (lf 3959840803) (lf 3959840803)) (node (lf 51132995510293) (lf 8117414150532183326740) (lf 51132995510293) (lf 51132995510293)) (lf 1085498367650955440)) (node (node (lf 50031738724379) (lf 1117010364258517078) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 136354877866086) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696388194831515674) (lf 8117360116132747804708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8389599345)) (node (node (lf 55528894308389) (lf 98967723868206) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 9298167939321234718810) (lf 127007486173379) (lf 127007486173379)) (lf 6510223393) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 9371864819434403758126) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 972878681226281016) (lf 14027399367) (lf 14027399367)) (lf 15638241445)) (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 113261912113206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 8560081961807954444302) (lf 114912858267791) (lf 114912858267791)) (lf 8389501005)) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 117661569302606) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 7674566195271317061658) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121147495)) (node (node (lf 33537319477269) (lf 15301640220) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135011022429913260) (lf 9298140910026889052236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718556749) (lf 8117396151526836600880) (lf 68725718556749) (lf 68725718556749)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 8043600170231632674868) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 6936642381429482881036) (lf 13893214411) (lf 13893214411)) (lf 127558852591782)) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 9298122883533751631926) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 6789122476433113088020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584211023)) (node (node (lf 7896026202252887867526) (lf 15033171975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 6936714450018637217824) (lf 66526963769417) (lf 66526963769417)) (lf 66527500640313)) (node (node (lf 1319063) (lf 1008926169741606940) (lf 1319063) (lf 1319063)) (node (lf 17114325175) (lf 9371981930616901648462) (lf 17114325175) (lf 17114325175)) (node (lf 15101288663) (lf 8560136028093227171896) (lf 15101288663) (lf 15101288663)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3227993) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 131953475846196) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 6789140486433576091660) (lf 51132727140365) (lf 51132727140365)) (lf 136905372803273)) (node (node (lf 3288604689) (lf 113258757996572) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 7600977394952135344186) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 6936768486617095995412) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114718383)) (node (node (lf 10805780629) (lf 1080976069681348684) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 125359358771296) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843240136) (lf 8117450185926272122912) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 139104060407996)) (node (node (lf 10625756950164750401552) (lf 123156845821996) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412634141899923931268) (lf 9150566962934502342742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1761487) (lf 3309863))) (node (node (node (lf 1646725) (lf 3539301) (lf 1646725) (lf 1646725)) (node (lf 59926403915789) (lf 9150548929844295155764) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 7231979437793722482700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 109412288176133264657432618)) (node (node (lf 1812127763) (lf 1116987274514333740) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 9150611983537613340730) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200349672429617172) (lf 8117450179329202356244) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 974899)) (node (node (lf 12550627467) (lf 1117015861816655968) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 7969822192339821985828) (lf 53332555817045) (lf 53332555817045)) (lf 3195139)) (node (node (lf 88255274414894044227608580) (lf 9297978763947629002798) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 8855473106447699329120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15101272273) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 9371900848231422787630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 972880880249536572) (lf 14564270277) (lf 14564270277)) (lf 1062977070777794724)) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 5903633724897170210836) (lf 16040714439) (lf 16040714439)) (lf 16980517101)) (node (node (lf 10256632912558071889926) (lf 12483354682) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680279) (lf 126457662455886) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384967) (lf 8117360110635189665818) (lf 14564384967) (lf 14564384967)) (lf 8523800663)) (node (node (lf 51131384602653) (lf 16912449564) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576148527) (lf 9150539936938691559502) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890978005) (lf 7674692308155511570480) (lf 123709890978005) (lf 123709890978005)) (lf 3260687))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 7600896326860307644468) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 8559955859918876213260) (lf 13893198019) (lf 13893198019)) (lf 66527500755045)) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 9298194941127789690934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595529) (lf 7674566191972782178324) (lf 132505178595529) (lf 132505178595529)) (lf 7449927727)) (node (node (lf 3825410071) (lf 16107217008) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 125358687682646) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297449857048) (lf 7674638256163890004000) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16711884985)) (node (node (lf 1269911) (lf 1135033558256893980) (lf 1269911) (lf 1269911)) (node (lf 4765294659) (lf 9150548947436481200212) (lf 4765294659) (lf 4765294659)) (node (lf 15101255887) (lf 8117540271112959230008) (lf 15101255887) (lf 15101255887)) (lf 3490077))) (node (node (node (lf 335897) (lf 3359067) (lf 335897) (lf 335897)) (node (lf 11745468587) (lf 7822338320538517733428) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 7231916387398939181068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9150666052578913616040)) (node (node (lf 10805715087) (lf 119855693643804) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328720) (lf 8855364999165921312826) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586627) (lf 7231952420594004721684) (lf 6107586627) (lf 6107586627)) (lf 7584161873)) (node (node (lf 14563942553) (lf 981901275925528660) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 138553498501216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 8560280130087163756576) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14093884496544902529086)) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8855446079352376918102) (lf 47834058006599) (lf 47834058006599)) (lf 53332555800657) (lf 3522861))) (node (node (node (lf 1384601) (lf 3457383) (lf 1384601) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 9150566944242804670516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 8117234003248553295886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958091)) (node (node (lf 10403094675) (lf 954858787440328750) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782372) (lf 9372062984415078187066) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368581) (lf 8117540251321749930004) (lf 14564368581) (lf 14564368581)) (lf 13651140118577370775602)) (node (node (lf 981886983751221386) (lf 1144050653720461432) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064438813) (lf 139654889193596) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294605) (lf 8117450188125295378468) (lf 51133398294605) (lf 51133398294605)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 9297996778346138517550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (lf 123709890961569) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 9298140893534214635566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 5903597691702104670220) (lf 15638143177) (lf 15638143177)) (lf 108203214782563847118798918)) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 6493947549655459119124) (lf 53331750412365) (lf 53331750412365)) (lf 15906676941)) (node (node (lf 10256777044238822162438) (lf 13825515598) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 139651802185806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118761685827734) (lf 7010609509406131847194) (lf 118761685827734) (lf 118761685827734)) (lf 7986667575)) (node (node (lf 51131384569869) (lf 1008918473160097820) (lf 51131384569869) (lf 51131384569869)) (node (lf 1432179320012849198) (lf 9150548944137946316878) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 139103053766861) (lf 8117423173124600873008) (lf 139103053766861) (lf 139103053766861)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 112162266251316) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 6936669403027247153164) (lf 14698504331) (lf 14698504331)) (lf 108807751456828358694338600)) (node (node (lf 1187857) (lf 95666437472284) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 119859250413626) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 6125057704176870785044) (lf 132505178579145) (lf 132505178579145)) (lf 16175194343)) (node (node (lf 5972893717) (lf 16912523388) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 139652339056726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 7969822190140798730272) (lf 123709622509721) (lf 123709622509721)) (lf 1040507)) (node (node (lf 1564823) (lf 98967589650476) (lf 1564823) (lf 1564823)) (node (lf 55530505183301) (lf 9150566961834990714964) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843407) (lf 7969930291925018607676) (lf 1843407) (lf 1843407)) (lf 3244321))) (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 9150503893848021368884) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 7010591487311040937996) (lf 114912724082829) (lf 114912724082829)) (lf 893003)) (node (node (lf 11879456909) (lf 131950321729564) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 9371900854828492554298) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 7010609506107596963860) (lf 46734814781461) (lf 46734814781461)) (lf 132506789224625)) (node (node (lf 32437539397651) (lf 1117009264746889300) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559979) (lf 136354743648356) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388745191374922) (lf 7010510435711887654948) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 8523849825)) (node (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9298194958719975735382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6510321697) (lf 3506479))) (node (node (node (lf 1006739467) (lf 3391851) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 9371954894725486215220) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 7674566188674247294990) (lf 43435743043599) (lf 43435743043599)) (lf 1941613)) (node (node (lf 29139004497941) (lf 1144009971790233646) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 119860458373196) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 121510330671253) (lf 8117288050842128351254) (lf 121510330671253) (lf 121510330671253)) (lf 2039989)) (node (node (lf 51129505521691) (lf 12214255644) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 7896161338824648720460) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398229021) (lf 8560081975002093977638) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 117659421818926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 828743701940862996) (lf 7047028807) (lf 7047028807)) (lf 843875) (lf 3522875))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 136351119769646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 846773495223779376) (lf 7047094345) (lf 7047094345)) (lf 13134568224772871192612)) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 8855274924974350483510) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 6936768483318561112078) (lf 14027448523) (lf 14027448523)) (lf 8389501029)) (node (node (lf 83418980840614172431630340) (lf 963869285229969460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846777897163456660) (lf 138552156323916) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106488855) (lf 6493974574551758274586) (lf 48934106488855) (lf 48934106488855)) (lf 1876149)) (node (node (lf 51129237069837) (lf 14362001436) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 8043744298613848326220) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057741) (lf 8117423167627042734118) (lf 68725987057741) (lf 68725987057741)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 9298239972726016966702) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 6051198665889813790732) (lf 6107553867) (lf 6107553867)) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 8265105215404137693238) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 8117261028144852451348) (lf 62127843434513) (lf 62127843434513)) (lf 1957999)) (node (node (lf 12282159251) (lf 14630838362) (lf 12282159251) (lf 12282159251)) (node (lf 101167352037526) (lf 126458065109076) (lf 101167352037526) (lf 101167352037526)) (node (lf 48934106603545) (lf 8117540254620284813338) (lf 48934106603545) (lf 48934106603545)) (lf 8121032793)) (node (node (lf 10805797015) (lf 1008922871206674460) (lf 10805797015) (lf 10805797015)) (node (lf 17114325179) (lf 9298167932724164952142) (lf 17114325179) (lf 17114325179)) (node (lf 1135030266232520916) (lf 7231970454783723536440) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3211543))) (node (node (node (lf 1171591) (lf 3490135) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 123157382692916) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 7010483400919983849484) (lf 51132458688525) (lf 51132458688525)) (lf 132506789404873)) (node (node (lf 2214731789) (lf 1089564) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 6789149498030877360148) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16040911055)) (node (node (lf 10805780631) (lf 17046757502) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424628740248) (lf 136354072559706) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709622493337) (lf 7969840204539308245024) (lf 123709622493337) (lf 123709622493337)) (lf 8389369917)) (node (node (lf 10625756950164750401552) (lf 116559775957036) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681115943860034904068) (lf 9371954912317672259668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1794255) (lf 8117540284307098763344) (lf 1794255) (lf 1794255)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3424613) (lf 1187973) (lf 1187973)) (node (lf 24741897609229) (lf 8043735278220454035508) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 7674692288364302270476) (lf 130306155323533) (lf 130306155323533)) (lf 811083)) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 8560136008302017871892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1085497268139327664)) (node (node (lf 10404224881745549475850) (lf 1080983766262743130) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853147) (lf 8560081973902582349860) (lf 14832853147) (lf 14832853147)) (lf 8389599329)) (node (node (lf 55528894341157) (lf 9150395804158429397038) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 9372081016405773746266) (lf 127008023044291) (lf 127008023044291)) (lf 15101305049) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 8265069182209072152622) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 972878682836893752) (lf 14564270279) (lf 14564270279)) (lf 128108474179749)) (node (node (lf 13624369291) (lf 3424627) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448463) (lf 6936804512115580141582) (lf 14027448463) (lf 14027448463)) (lf 8389500973)) (node (node (lf 954862087049461892) (lf 1116991672560844852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 119860592590926) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 8117288053041151606810) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121147479)) (node (node (lf 51129505521685) (lf 15435874332) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198964) (lf 9298167931624653324364) (lf 138551150198964) (lf 138551150198964)) (node (lf 51132995575837) (lf 7010609521500759752752) (lf 51132995575837) (lf 51132995575837)) (lf 3162383))) (node (node (node (lf 106501) (lf 3293521) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 8486322028001467220020) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 7010429357724455305228) (lf 13758980291) (lf 13758980291)) (lf 130857387475110)) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 9371909859828724056118) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 6936696429023057936404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584210991)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 8117306070738196004896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 13872496543862660726840)) (node (node (lf 12819112079) (lf 1135026961187029020) (lf 12819112079) (lf 12819112079)) (node (lf 17114325167) (lf 9372062995410194464846) (lf 17114325167) (lf 17114325167)) (node (lf 15101288655) (lf 7674701319752812838968) (lf 15101288655) (lf 15101288655)) (lf 3326231))) (node (node (node (lf 204817) (lf 3277145) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (node (lf 59928820162573) (lf 6936714439023520940044) (lf 59928820162573) (lf 59928820162573)) (lf 136905372803241)) (node (node (lf 5436088337) (lf 116557158711324) (lf 5436088337) (lf 5436088337)) (node (lf 797232803100295312) (lf 9150503897146556252218) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 8117360107336654782484) (lf 5839167571) (lf 5839167571)) (lf 16040714415)) (node (node (lf 12416393365) (lf 1117004866700378188) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 8265118743802991411352) (lf 7969930276531855818784) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2089087)) (node (node (lf 15100813465) (lf 125355869110316) (lf 15100813465) (lf 15100813465)) (node (lf 8412670170696942895236) (lf 9298140915524447191126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2089175) (lf 3375405))) (node (node (node (lf 1253521) (lf 3359079) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 9371909858729212428340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 8117423153333391573004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958125)) (node (node (lf 3422740499) (lf 810743599364210734) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286613) (lf 9371972912422530613306) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510599237829) (lf 8560172037099036901396) (lf 121510599237829) (lf 121510599237829)) (lf 811091)) (node (node (lf 14698373275) (lf 1135030259721961477) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 139654083887216) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817037) (lf 7010609514903689986084) (lf 53332555817037) (lf 53332555817037)) (lf 3260675)) (node (node (lf 99517413499043) (lf 102266258800686) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 9298194964217533874272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15101272225) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9150548926545760272430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 972881979761164350) (lf 15638012101) (lf 15638012101)) (lf 1892455)) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 125356540198966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 7969669061156398088212) (lf 13893165199) (lf 13893165199)) (lf 16175177933)) (node (node (lf 10256777027746147745798) (lf 927843783054671877) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 131955220676686) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384919) (lf 6936804518712649908250) (lf 14564384919) (lf 14564384919)) (lf 8523800631)) (node (node (lf 33537050976269) (lf 17046683676) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 9298113889528636407886) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890977997) (lf 7969840213335401267248) (lf 123709890977997) (lf 123709890977997)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3424597) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 8412553066105004310580) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 8117243009348296425484) (lf 14698537163) (lf 14698537163)) (lf 66528037642343)) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 113262180548666) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353743) (lf 7969714097152671875092) (lf 132506252353743) (lf 132506252353743)) (lf 8523735119)) (node (node (lf 5972893719) (lf 16643981317) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509781) (lf 8117360113933724549152) (lf 123709622509781) (lf 123709622509781)) (lf 136904835801273)) (node (node (lf 1269903) (lf 1135039055815114780) (lf 1269903) (lf 1269903)) (node (lf 13356277955) (lf 9371909876321398472788) (lf 13356277955) (lf 13356277955)) (node (lf 17114603735) (lf 8117423179721670639676) (lf 17114603735) (lf 17114603735)) (lf 3522845))) (node (node (node (lf 598041) (lf 3391835) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 8043699249423435006004) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 8117360102938608271372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 909421)) (node (node (lf 11879456911) (lf 123151744991237) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026295952) (lf 9150512904345811009594) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586579) (lf 7969822183543728963604) (lf 6107586579) (lf 6107586579)) (lf 7583965233)) (node (node (lf 14564139161) (lf 1008922873689800788) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 139653010145376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187708924056) (lf 6494001601647080685604) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17114710206)) (node (node (lf 2885984291) (lf 139649520484396) (lf 2885984291) (lf 2885984291)) (node (lf 47834057990211) (lf 9298167937122211463254) (lf 47834057990211) (lf 47834057990211)) (lf 6510321753) (lf 3359023))) (node (node (node (lf 1646745) (lf 3506535) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 9371927873127721943092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 5903633721598635327502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958059)) (node (node (lf 10403111059) (lf 981880385204600878) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782356) (lf 113263388508236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311307415701) (lf 8560262109091584475156) (lf 119311307415701) (lf 119311307415701)) (lf 2072825)) (node (node (lf 18143888236565) (lf 11543085084) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860077) (lf 8043708269816829296716) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 8560172045895129923620) (lf 68725718605909) (lf 68725718605909)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 112161863598126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 9372026978707803340900) (lf 4899528773) (lf 4899528773)) (lf 123709890896033) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 6493893502061884063756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 108203214782563847118798886)) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 139650191573046) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 6789095454835348815892) (lf 62127843434573) (lf 62127843434573)) (lf 15906676909)) (node (node (lf 10268893331) (lf 14228168788) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 7674692296060883664922) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 1117004865827602460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911309487) (lf 9371909873022863589454) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890928845) (lf 8560145030894435418160) (lf 123709890928845) (lf 123709890928845)) (lf 3277077))) (node (node (node (lf 122887) (lf 3359063) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 113261777895476) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 8117261023746805940236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 108807751488355205353373736)) (node (node (lf 1140973581) (lf 95666571690012) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 123157785346106) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 6936714443421567451156) (lf 132506252353741) (lf 132506252353741)) (lf 17114734831)) (node (node (lf 3825475609) (lf 16912539772) (lf 3825475609) (lf 3825475609)) (node (lf 136901614297269) (lf 123159932829786) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 8117396142730743578656) (lf 136903762043081) (lf 136903762043081)) (lf 1007707)) (node (node (lf 1564815) (lf 8043591158634331406380) (lf 1564815) (lf 1564815)) (node (lf 55531042086981) (lf 9298140914424935563348) (lf 55531042086981) (lf 55531042086981)) (node (lf 2089185) (lf 8117540273311982485564) (lf 2089185) (lf 2089185)) (lf 3277089))) (node (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 7896134304032744914996) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 7969822179145682452492) (lf 121509793849485) (lf 121509793849485)) (lf 892971)) (node (node (lf 14026940557) (lf 136348368306204) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 8855401027962940342330) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076869) (lf 7231970434992514236436) (lf 51133264076869) (lf 51133264076869)) (lf 1085498367919587536)) (node (node (lf 50029725442067) (lf 1144030862511161428) (lf 50029725442067) (lf 50029725442067)) (node (lf 105016045559963) (lf 138553766936676) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374874) (lf 8560036937906308562980) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8523817073)) (node (node (lf 1351717) (lf 8855446056262632734764) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371981935014948159574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6510288977) (lf 3309873))) (node (node (node (lf 1812045835) (lf 3441003) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059277) (lf 9371972909123995729972) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551622) (lf 8117288046444081840142) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7584194661)) (node (node (lf 46731190542357) (lf 12080685108) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685090997) (lf 123158993305676) (lf 12685090997) (lf 12685090997)) (node (lf 14832803989) (lf 6936714444521079078934) (lf 14832803989) (lf 14832803989)) (lf 2072805)) (node (node (lf 15944730714125) (lf 12482723868) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 8043735291414593568844) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 6936804525309719674918) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 1368103) (lf 119858445107246) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 828743703551475732) (lf 5436416069) (lf 5436416069)) (lf 1876069) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p27385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c39d8037007609641d18291052a250c36e836d0e26231c3ba8c31806e00f42b5859308ee246a30cc55b188a05fc685455b82ee062c61e431f927a01a4036855b0c3224cc35e86291d5e1b7c18f87390df6247c1df891b097e24ac2a78d850eba250a30cc3930d0e1cec49988f10d7a3abc36f831f1a761bec48f861912260dcc12882dd06a61fcc457889f0e9216342ee891b097e24aa30cc0370076096414a835f118e0404651455b872624f434385fb0e7600dc01e855b0c32244c478837304a20b741a986b5111f1fcc3fc88af1112219444f88810c061f6e3a4866d0ad6110c21084751235186601b803b04b20a541af88c7196600e46188cbb02f232a22adceb105820e4c49e86870bf61cec01b803d1d9e244c478837304a20b741a986b50fe61fe43fb88af1112226444f87db1102223c3a482a90cda15ac30c842108ea1bd448d855b0b0e108c492892b0b5e2472767c601006e00ec12c829506be231c6518cb382021bec48f4ca3807200f46188cb302f2328a766c5f703a53b2e3a08251072a0d4a764c2590656069c1b54ec785ea3b1643488890fc93b0e1cf8ec187220d8a75fc03700760b1c12a82909d7b09c475dc86711321f4275cce310ff1207640e86f49a7700e401e8cb305e234ea3ebc8af0fad3ade36084b70dbd3ad6033806b059d3ace35f87569d6300dc01d86e1186b19dc1484c31807200dc01e8c350c0230c26c2ce7d0a2a0c7c39c4d59807600f46ac8d850c02360a757c6bd0c5521ce439889910493ab63ae892a9d5722244344e878d6218723bfc8950efe016a3e0c831038e20043e044ad895a3a1c02d4ea990ce22644524ea78282178c200884c9d4b21243d2c89b0f493a8e2a5807a909b14cc42688950f7a072a446c8a3111a1bd2750cea113860dcc4de4ea186ee0df45184e93838e3a4c3d44e9f90961e6e44e879a9d3b1ef40e64b818ae22e0274dcbb90b1a2e225c0c57b0aee2e02713c0e9022d16062c08e27171e15d45e24e278ada15bc5c2458197ca2e342c08bbe8f0f389c3c34e998a961316262807a9d2f2dd41cc8a088fdb22643f64e959132223c37a478f91361e3a749c8950f793a4656483971539391e38c850d1c8e1872415c82b1d1f22743c34e8d81c601ea745cb610eba2d32744c83309d11dd63a487750ea91fae6ee87ea8f03016c3c0884e9d0f1dfc44a882c9d0b055c03d485d8e2a134c2af885d10c61fec45b83570cca1d52741c2c70d860aea740c3570aca39fe3fe880310bd39f63628756908722644214df78e8205942be8df69cf7200c3fe4875911221d2721c66d1c861fe271fc741072e38fa73cc3e90c5139de6f5889e9c9317f47244e7587b218726f3c5890d2202646f34e7384860d32738c099077e115a737cce9031a352a736c42d08d939ae20b807a9cd310c42cd85689ccf134c2ae47b191361ec2732c7bf1cc71e0402d47f190c21fc2730c4d30a1d397e31286509cbb1a5c36f4e5b8d861b8a450c8810cd91dc63b888a09cb3096c33d487b915e21520b9c26102e60da22a8c3e91b9d15361d0836485ab153403b855085a30b5403882d0887304ac1954435887210d401646218bfa188242bc42d1ca10eae1d587568ef31de443d866c8eef1ddc42e41719146215a047c08f02e210ec0164433886610bc0164de99bd2215a72bc3870d460a3a72ace4d1165207e444881e9ca716846f04e518d4a384a727c4d10aea1572719c0b904b60e9415d47f582560c923bace33115911f62fe87f50ff21dc43ba87d910e22204155862108fa19b2726c89910e5392e12882a8868f0d1c3364e4987b21882723c87511122112722c66d10b6390e44488809c830e841b14de59bca1d5271fc2e306a538f612882e306b538ee267850c9c73157422a881990aa22bc40c4e3782ae0d3271ac8551c6722bc44f4e3191121f6a717c2150d920862716c33b00b61fbc3c0c8870f0138ae01d823503b207e2157c04b046e0abc10a409f806e0a0c04f4e298f36389e44e87ba84bb1b0c053809f0d2e023412e867a9c4b00e437d86fd0221388e01c814f00f53886313867a9c3f07640fb870703e9387618386fd0e0e09043284e1b809a0ee421683ea9c33012c12a8257042d385e11b8235051d37366e68e1507e20fbc24583b708d93856205840d08d937362498dcc9c27096433d4e1182ae10747064e0f8d8e10b433d4289806e0a2423380a29c1b012c11c807a9c1703d40a7810c9c1309543528e07886219ea702c04d082201ea701c301068a1be40fc4e0186961bf41a14dff9bfa0284352828e9bfb00dc04f4dfb846a012c0ec8218901f226c4074df98e761fcc3fd87790eee227c42e85610cba1d226fbc3591beb1bcc2b1477383ce0dec3b94df39be21d2444f87790fe6222c1a986690de937c632c865f0dea0d4c40ec88f11321fda3b9c58f077e02642fd860710ce1dcc3e8881d1bb619ac22b4def80de153a6f6c4cf0a4214326f5c8af0fe537a63b888b09bcf127421184549bb71a446ed4de59bbe0d5a43ec5fb0d1621f26f1c4310ad13786350874c9bbf22c46eec8a30fe9376e04c82749bb30b741a9487d83ce181a1a3c8a310f90d161a380750689375e17183589bab1cfc26885770ab9374e1db840b0df21bec1e74dd1915e22b26e7c6c9042618ba6e6c3b907e5372e21183d908fd) (q (ReplayFast.packedGroup 6 0x1f7e43087de8f9b21843e647c590c21f123b6c89d0ed9201e44e88068f8f226c3e346f591261bd2441c8910de921fe44586f48cdb22143364785910619b23c1c87f0cd9016e3c2805a8efb1e0c02d477b8efa016a3b7c77b00b500463b780108edb1db40084d8187321ae439e816504a237923fec7fd100622e43aa43538e820d4a1adc74106b50d563a0835486b31d041ac47498e761d223aac73d0ea9158639f85608acb1cfc2b2455d8e7e15722afc73f0abd158e39f85628c0b17ec30246078bf6181a3b9c6910ee532ee0268cba99031a6464047d38d2e1f4a1afc69706bd35be12a8e829ac7012c717409f81ba027a6aec2591cad356e3678e329aaf00e4705428981be0a2210ac04b0429085e02582168433012c10c421d809608721f7c04d07dd0fce02683f287db01341f643eb809a0faa1f8c04d07e1086e025821a83ef00ec0fb4d4b8b3a378a052c0370149028601b80a0821f00e4087410d8072043205dc047017504b6024812c814700dc05140a7806e029a69dc039022107d601d81f483fb00ec0fe41f9807607e20fdc03b03f50f3601e83cc879700f41e543cf807a0f3a1e8c03d07a12f9e39d8be69a5f1a6475f4d2b807a374a688c3f9095933fe02d81030f361df2674cb6d14120b0c4ea4cc9999235142ef8d46999317942f18dbc997b0c8c0de83268bd335e46c4830f1a01121e24385e9098d32ee1dc83ec9967084c18f4cb18d16079c1384ca9874210e25f3c73f0e7a2f9a651c6c10c8a39e2640c2cd09752f76389871517b931be6a686011a5d31b66378ce90316352a625c15503a52e162a48ea28fe71fcc4d08b850af22e3261fc177031630fa623cb6707b22cea61ecc47196206646a54c31835217e2456c04900960caa3f9c7f30b1e15f45df47f3935615d44d747d38d8212cc37144bb8d8212ec37147b18682049419244b58d82193425a86de8c3f17f435a871b0402187a3bac6870bf61cec43287e1113e181c17d84e50e91017602e8166890b1214710405d80ba3afc361893d0e761be401c803700760b9c49888e70d0e0df40f38775071a244c65f8c4f05ba093c3d888af0fe60d640bf88c68f6317ec43287cf0c0a09c431882c10dc11dd6173805d1d7e24f4473837d0df224c40f3825b0eea2444034806b06861ec41c8803b1ad20d9c6b7830d036a33fa3d8c3a500b91dd612d8ebf1d8511f644487d286bf00dc01e84bf08ed069e2138dd480bb01740b3c6fd11fd017649e86f900d200e402e8017007601ac17381a7042a0d0c18f847d0eea059c478891112660e6c10081b306bd1dd63a7806905ce01ac1a1805d002e085401c803b076223c4489891112660e64100835e82cf01a4173806b0686017400b8215007200ec49888f1122224cc1cd820102ce0d7e6c08cc905e235720b3c91111e224cc1008687069e01740358017042a019c01c803700761dd416788e706fa079c6ab8cbd1a56312c6ad875d019a04e40c5835f039a34443dc807f01d61ec40b3477587361c5c35c873b006e00ec12c829506da231c3ba8c310b1624aa23ec05d00d6005c0d38215063e24f437c88ad12861cec75983930ba224c44788913122224cc48e868706e6094449186b50e36080423e492384a23762456c94311030e9c759431f8c8a3aba0d3c6f91246069c498893d0d0e1cec478891307320dcc12882dd06a61fcc457889f0e921d744958c31118d069e491831f127a1be4033806b115a0b3c42a893100d6017400b821700ce0b3c17388e703ce22041c9832b034e0e442a64923863e250c0d98eb2915b01a4033801300ba005c00c806b04b20e84764836b042e074c32286bd02de1b7c70984bf096e10fa18fc6f9063e24c23e8c85503fe0b04154431f927a0b9c033806b063e0b3c42a87d1071a00e401b803b11ce0df40f38d2d189e32fc0c588c68fa3019c03582cf0d0e17ec173853b1286239c1be81e711e224cc35c824d0e2622041c98ec10cee1b84318860510ca219c457889910de1f4430f829b04e12206478806b00ba005c10b8067002600ec1d08d631aba0a743ae8c81125602ec434c6c1096e1b8a42ac6450fb71af4370453b87463aca18fc93d063e14ec42a87db11e20e6448947db8d0e17ec39d8037007a23c448986b906e6094416e83530fe61fe4457888910ca227c44087db0c0d215645683ad128514ee34385fb0e7600dc02e8017007601ac12c829506da14ec1b5815b118e05bc492857f0e92229c452889f1112226445788690fc62154302888f0c62248c21c87f5042e0cb435e86291c420bd42108df4915b3acc4a1453b86da1a1c2fd873b07260e8c4a1875d11e2231c49586b918621d2445388a5113e222444c88af10d21f8c45686050eaa1bb438a82f512460cb429d86310e7130c66188593097e246a18fc93d0d0e17ec39d8037007a0c7c759894311e21ae461e891306e6094416e839906a61fcc3fc88af1112227c44087490cda15ac21084751236111c2218c6c987b017400b806b04b2231c61e8645042e1ccc1914c3d86c60db41b5815b0d0e1cec02e801700d605bc492857f0e92227c4578855111e248c21c82170d7a18a471084210ac1223e269855e904f2224413431f863e1914499831f0c620e4c49e86870bf61cec01b803d11e21ad461e891306e6094416e888f06a530f647886b50726) (ReplayFast.packedGroup 6 0x1b7a44dc5fd11353f2e36a847e9d3b1dfc74e4fc9884611fa7e3c08906cd3f1610b83229f8703941674fc188a6126c36f4fbf8c821af436f4fbd8e4e139a7ddc87911053ee6755885a9f6f115c7dac82110d507f612081fc9f67105c1e84fb185b6218a7d7c82708fd3eb612783529cdb076410a44b1896239b234fc1f30d3e0a3a7d5c33f06493ea60b78e68825b0eb40964f799ef20f2a7d3c1870f213e9621686cf1f153e8e062809b0f12200c23d83da88ef138c074810688df11dc338846e9f4311ac22f867a8f83033c3e084a89f3f040c19b87f10f413e261fb83b5020a3e241e04f9d805e032c3b74f99818e00bc02080e90ef61e6c7cc4f9b8ce619e42394f99831604127cbc1e507893e562f986e29f27205c3d74f9189c60ed41e0400d822a00341014f8f82a6074a7c6c66f0cea11ca7c5c6a51e013e2640087a2899701e403884ca9f0f0ff43bf4f858d92084c3154f838ce219e4147446788ba119c33d4f81827a03a428381189eff15547bec6fb0a9d3dee43a88829ef3153c25883ea9eef183c1e74f758482009c1828f738c1a07e27b8c48b1edf146c1f54f6d87da19042654f6b811202827b4c60b079d1e4603e80af01363a3c3c84f6796ae2c242c38b749ecb1d643b08b549ec71d9c5ba47b396322c443b08b1c816301f4058416981da05a408b87a90f653d8628a83ea9ebf182c27a83ce9ebb022c7adc0df014126762bd857f13393d660998f4d01da1e4c3d481169eaf07540f582070bfe185c3284e6b807a39aa7aaca5113aa0dbc5644f5389a6133c5df4f51903a22427a7c2e3187d34d606180c11a693d3604180ae9e97033c0628c7a905f21844174f4990c218fa6e5c40b1b9507a60ea81e89e8f0dd44bd4f459e8a0dbc1b889769e8b270c1bd897e9e870dfc4bb4f418eba2db279fc3d30a253cf612c83689e77054469d4f3984b20d9a0f0c2df03c20bea78ccf1916d93cde2908101099e13a279ac1030f361e9a799c6b90ea93cc608082f69e5f0e047174f2187463c847914f2d8d123bea795c42508ad3ca608084ea9e4f17ec6e64f2584260caa415c82b01393c8e1d187569e4319dc1b54f1f8ec23c7637b8b6a9e37177c2294f198eba2d4278bc101034539e63638e789e2b079c3024f1385b63a52788c66b06b53c3e2fd8e949e1b1bb43aa4f0b86e62242784c99106e21c0c52643ab8d9a0eaa783c70d1d293c1612a82929e07095415d4f0184aa19ea77fc5590b4d3bf6268855e9df70efc3034ef9884e1aec2414ef78ece2daa21ac4350cf53bd61bc81651dbd3bce333855c9ddb1a3c7764835906a2102778c16510b9143e292850e9ddf1a347194eed86fa1d22775c5fd0e363a526e6c6bb1b992de6213842516f13ba6431889e9ccb39940e24ee78efe1e4a772c07900ea155a771c6691ce93b8617183549dbf37e41aa4edd8472086a76dc7570cee0d8a76cc6cd0ead3a062678e809daf1b3c33d4ed584b20d8a769c08b1bf93b461df868910b63b3e75586029d930f4c2864ec3899e139c41c88331d562054301850d0c620f4c3144ec1876e0faa75fc81f10713ac642386f49d47134c2928de49d3308ec10a4e8786fe1d22741c3c11002016a740c5250a1939d63bb86f49bcb0efc6f24e6782ae155a72bc2470ca5393e12183429c8f143442188589c7b096c1b14dd98d1237626f2c5751bca21fa71cc59f0bf138ce71a87489c5f1a3c3a44e278232387e3d2876e9c171c6445a88b310ea210c445850d0c62147c39c48878ade10944434e038c06139c41d886a912b127444a4dff84a20de43a48e7706ad37de413885a9beb134c2bd84250ab908f611e81fc9be713446f8c4270ab9379627387df906e2162162c77d0fbe0b126ecc3bf0c05375e34387489ba709441ad4825904a210c2864dcd849a21e26e5c3b707dd21fe212887e9a2301146884dbd8e823a026c2c73f1c7130fe39d8df2924717f472348af89863a62451c4251bed21763a0885c84bb00dc12e48a18076387a44ec0371bfd196e32d8df091371c6473a4899809a373244bc23f1c0522563598dca890f116c2434893831e30fa2adc18d0ab522463a08922911f0104713488b8bfa3a1a444c73d111d221e39f8e66910b0e5471e487f8e7e393a088c03702210d5e3a083568c0717ec30141038062040a30ec5fd0c3907ae01981ea83d300cc0f443c3806a0f0a1e0c03507810f1601a83c4813b00bc04e409b805e026a08cc0410231045e0208116823b010408e411b8082046a08ac0410229041e0188106815b00fc05640b1807e02c2057c03f015d02ce01f80b2840b010c10242078086081a101c04304050f1e01a83c683db00cc0f6420980860822082c031020921be3a08dd687bb01141ee43df808a0f7a1edc04507b50f8602283e09037228c40d4835914620d2431c8af10fd20fe457886e902b22bc41f4011910e0042405c88710151f2e44387ca8f87221c3e1478b910e1e2a3cac8870f29204e44388149013225440447c9912a1f223d4c8950f511e7644a879c9007225440947e990061fa23eac8030fa91ede40187b6908f218c423483b90c620ea410c86310411ed643187b490f3222445048679132225a3f1c8990fc520de44c8836901b2264433480190022032429c80110a520c64008830902f200440b486190c221e23ffc8610ffd))) (q (q (ReplayFast.packedGroup 6 0x5246b0822d1b360144680805500520b9c3838303199a11dc6c8905f882e0f3a807cfe51999184e20883ee8643055c20e8321090b0ecc2aa4149861201446808055043e039c01381491b360c040fc86f9201e1c142ff86131b22121428281191c6e1ebc429850500b201546cb90611b32137c308c7270a6112160a48027043e0c040fc86131b2217fc37c8d9b044e35e418480511a02016402a80e71c6e365c82f8d93022a009c10f81f90c2636442ff8705201e18440fa805900521e9c40390611b32137c1e3844908a23654629840d04fa0fbc24283eaa0c31e9c403805100b213fc66680f909c60f1c22085670b55417e1da850702321e9c40383c509be138c6cc84ff199941760bf8c5301b6124623480a082930c040a4432182ae1cdc20e85528293087c0138f7280a3087c0a480511b120c846bc82270442366c8288d6080a305240288225045608cc6bc8d61204a366a0a4c21f092236240a4905d06853a3600e801508263a3282cc3c118a6415e2208e2981b60282248c2331b36087c01382251af208641158d61042a228431181bd03763c0a0e2c1771a65048639a834880a3087c079905d060e009c38381f704c600a482c8d9b0e123ddc6c88d890dfa0b9c66680f71a26015402880e7024212446998177020638a40e24491844a35e472f8d93043e415c00e801500f6195441580d501c61b446298c871b2a11ec248505da0b2366c10f905d064235e482882211ac141760a4821f1c01385e70b8c86a0b7036c6fe5059845a08cc6b083011b11415e02c805501ce008403984110836107420b8d931b2a365c6c884e3020e1e7c4058f9120ab110422590538142314a828c02706023dca827c2191af1412626c84e3079636421dbc3b708160f2a822c0cb0896026a811c07f01353a4e0998e93022d406e3f887ac9d83105403d4e178562363a3cbc64b0d261b822a1c5e5038d13e620783ea876717bc69985ed0bce41242e984d9076613d46ca8d9918a6064c0678d9107fe41143dd81cc876717bc69985ed1b2a033c2f38d990a86151c2e980370f2e13e4689817d0766321c02380d3010e2e0403d81bb037e16f43528d011b1e3ffc8118255062e385c6bc44f98bde34cc2f68d95019e179c6cc90490ba613640da8d011d8213e23cbc5ef1a6617b46ca80cf0bce366482485450a8e174c26c904d190e0ecc68981b51a021e5c6c884f7199a3b06074901a8f2f34cc04480a5019e174c1ff904f199a03d40dc85b31daa05d21d9c5ef1a6617b46ca80cf0bce366482485430a6e174c26c817d038e1e5c3dd847908f6201c6c98ec107d636441d983ff08920f02827cd3301d240640bb8d131ed640260748041006234cc038904f020e0b9c0e587b90f7a1e943bf900906120cbc1a48d88a09f1e6c3dd81caa09b021c06980a0a097118c05050459d1e201c8224797a09217bc69985d309b2071c3dc87970f1e11240578d91000e13dc80d8ccc8f2f41242f78d330ba613643cb80af000e406c3e08ccd07fe13dc6c850498bde34cc09c84f989f233323cbc7970f1e20c43dc84a900ae071a823c2470699411622881930782002c04d4f87808a3e1a821c015003a01ea820c013003601ea81fc451013540f60208e64a077223443886209ec310642458f60a07311a427783ca9d0701141da8e82a06f091c32850358d8e18aa046c08b011a19ea819c4190296145c2a74f77882e3dda818c2a7015940be23d80aea00b00c4802502d806204f420290049d370ed430d83dc91831a644604b8181a637f2415c03701b601ea248c3ff018a112c03e882b0955122624484910cf526661d683af042916064cc85811d36160c2c38b7e93332e042c047f38fe6266481685910b1a266a816c999134a164c5bf49998afe15dc2bd8998a05703ac0c184e51f1140a61fa8073100a3e4422080a0a04f141c08b427781d60bc4081426f84de197c13b50258c1a38aa811c13301da3a4c08a502184560c3419b501f892e0faa6f7c0731bdd407611081d503d503be07680ef1cea158a80dc18f2033071c7148104a02f102c24b8ec0a02b00d42008e62a027104c23084fd0795404604180ac89ff0c0c27f8fe48ab7156c611817b1859403e38186ff03f14036147829501ba0282805cabf072e2a52804c0e90229401e1908218a00b398c3cf8104a00700ec01b829483e301d40f88d3aa00311940504fff810e02ea7fec07100de0d327fdc07700f20d327fcc14d1a753a9608b8ea50a5d3fde07a810e828b290452483bf147904360a2810c8f0f1e1c0e3410d81e604327fac02101413fce09981169fe3202c3d54fef819a0b127f6c57316413fae010810c9fd319ac2b14fe78fbe13a2701c689077e380a461c4d30abd230616686e2917f2304461807a917b22f445f807a9fcb053c69d4fe381be131a7f0c64d0dbd3f7e16386e081f703ec17082f69fbb217c73d83549fb7109c2b04e5f8822397a3c0c7810a5d0aee337867305753f660a58519081e154a72fc23b1cbd3f5e1db83ce9fab03746fe4c8399060a7c1538d789907320c14d8fd3836e321a641c1b719053f460fc8e2b048218aa7e7c25f06c53a663178e990c511b6e06e80e508e11b6636d86d90cf5312e0708c4a9f870c7c42a8eef046e3f0a777c6bd0c8a1b7a373cdf50af63bba372c6e70cde1b927e6c697097e) (ReplayFast.packedGroup 6 0xcdc6ca841b023f047c03d453d808a010c6c986091af10cde02c8d0101ee344c66680cf0972365c0a5841d066d12e606781770272039c27185e120310d2666680591a0203dc68981770272087c02880e7005201cc03780bd066e365c2719005008a00fc6c98c870a36407a19bcccd00b2340407b8d1302ee04e410f805101ce1cc419b84d9076640142aa80450a32364a19bc0591a020c0639885170aa5087e02c8d0100520fd410f8d930892364420083ff1b2e36540a5851920860fac25c8f7e80b300a402c8d9308923644180840107fe365c7b08d94865f05540719042860301646c98ccd0262010401880510c1a0cdc03780bd0ede1e944008737065e0c241808348866f104409880410062014400a8027005238140ab8d8910221eb43d587f11cc608ac29e81f905ce0cda408c1571003104408980e70052145440083ee8a7b05546998411019e03046ca8c87091a0fac29e8f6c8c1b18346cb462380de20ac0718c5308963652306c60d00b2364c2248d9108223334098811301ce009c0fc82e708ee1e643d286231c3a200631285e90229188e0138567860207e2224c0270052112202ccccd004e00a410f80591b2e0864280cd9108933ddc307870903f10f6e0658d94843304c40738027076a138c0fb847705ce07e42ff83c5029220120fbc0e70f3205263d2902680b3087c02c8309199a04c40208113006201440738027083a05246c883b504561dbc10c880f03f207dc38483010bd238746b186170dfa0f7c32a85050d321122115c3090226007400a8027017a01ec0ab81551b1217a4699830d042a030470b42198bfe0ed418481310082044c0188051004e1dbc02d880f10020f0c1e2844109b208ac1ed82191cae17a21edc41d0c2e190c1ef85050aa508ae20e8309022601bc0ab8d890bd20c3410c82151b1e185c32082b107ba321c23c847b0992365210fc3fb07ee365c0a48d9080b3333409880410062014402c8d97083a05246c883b5065e362410f83db00b6200411585ff078a13642728d990bce0b5438f8e2c8457009c11581f887b7007400a80bd00f6055469980c7019e03046298d95190e17b42478fe3036e11042328d132056366210fc3b5083a010402880e7003a00542828119043e1e9c3d58617100e204c73183db017a11e403d81550a7a15046998651018e033c2ff8c531b2a0f0c2208fe2865f1074020805101ce055c39b9043064202f42828e268457333402c8d97029236441da841d0262039c01381f70e120c0470e86fd0c2e195434c86bd043e141416a85ed0dc5087e08c8f9307bd052601484f51eed016609880e7004e00a47c087a70f3601646c88f770c1e13640fc82e7020d01667c087a70f3604c428084770bfe0b9c0fc40558262010402880210836105c6ca8d911f3a40a46294051804e087c02c80511a0205246c4822b046635846cd80550822107420b8d931b2e36442b38ccd1c020b9c19781f90bfe14022b3c1491b1208cc6cd822b1eea358202ac1491b1208cc6cd822b1ac23dd40a48d890466366c1158d61043e009c02a8f728a03138c1da8f811fe20f12112c1551055015601481491b1208ac6b082331b3614047bb8d91199a08946bc80511a02016402a821f01ce0b9c70e88a10dfa1c1c38186170c4a188c07c86551b261a641da8e011b2e112428283df10221e6c08384e51b323e542b385a68893154c16a81551f2a34cc6cc84e5031e3e2422485ed1b2914063848027029236241198d9b0456358410f8f72892709f47d080a08293140401384930292087c7088ccd17b6364c3048d79044235843848f729c23053c0858e2506912f6e70882e717b5384624984d900a2340402a80e7020e1e643d28e111b223e5c8138d969f2f105c0148f5e9c23124c0a480511a02087c7008d970e12384272bc737069538061da805900aa395c23b84e30bfe1e7c40583c489273e5c2808bdb0926364c0a480511a0200a466682e7043e1c1c82f8d911cae365c0ab8e009f2f0c0c5ed4e578a0e016402a847709c61e643cf87a3101e202c429852f0a621c7c8074e1182ae1cdc1a44bdb892605240138bdb0e660d125edc21f1b36089c44bcd790c2708646b186288927124c39985008c13189410c4501829200540138d9b045a225c6b044fb8bc23654206848b07d5124e0a48493068912ee10a8d7889270c043838d61044208b46bc8e5f1b35052600a802902923584110822d1af2366c27d862508220fb43998e5f1cae182424984bb1c21124e0a48d61044235e4014822d1b3613ec31286130e66397c3058d910e0a182437f85ff01ce0144680830900aa141408c841107da365c83085c10b6a122c2498d9908da160227dc1491ac208b46cd87331b2605246b0822d1b360c240288d0100b2015410f80e7005213ec0ab841d0642141408c87ab1ebe204c6c883b507be185c3288707208d13ee6c981491ac208b46cd830900a2340402c805501ce365c28381190f4e1eac3d7879b100e204c4298f9709b214bc28e87050e02403c6c8850109f633346cc8107020a07942c58bdaa01f016410f83b507b60f7c1e08617093a194420d8d949f2f039c0288d010612015428381190f4e201c3cd81491ac208b46cd906320d636441da900f00b2015423b84e31f2d41ae0149069882e3da2833c46918a641960bf9022a0c7)) (q (ReplayFast.packedGroup 6 0x6ec643400f999a007404a800f027204f469982251b2d003e04a830100aa01646b08ccd00620144073801d002a07b40078d97083a0894699820500f60d2405e80d301be14146438d95040e223c68080f70a32344c6c9808307f23b9c81742078f4e1e943cd87b9020a071c26c85d30aad081620e83010062014407380270296055c6808d8905e2040c3cc879f0f421e3c3d287c70f861fc440090211b26363c1028207061208ac10a8e6305320ac464380b307aa223a103c0e71b1201447cf42059af217a47ab400f83da02541808055199a0144073801500520c8408287990f3e1f1c40584c109e211042248d91080240547c883c70782364c2ff800f0822381472f86511af2185c10282070532140469980c1019e321c6ca848d1ffd14060a381530bd113c666680550602025401483211fea130602880e7017a037c8168d948893039c0148321020a1e8c429830100a2007423484631b3236548168405018a175405e80cf190e14bc7358d330a0a051c68083b38a0e405c6c9432189b20eca0f6c09500aa01646b08ccd00520c8426c81ed1b2e0ece27184e11b22366420b8469079507b638f805101ce07b2190cccd00b2358402a80e7020a1e843f8871f00a2112204ac05500b23584666805101ce314c04a83211b2e04f408287a10fe20ecc38f84498e663624178833c8767333402a830118a602541908d97027a112407381050f3e014401483b309824014816901507f636546c88d930c160fac32a84b30799130606380bf1a6612160d88c868893014407383f508360f6c80243b38a0a314c04a805501ce33341908d97027a04143cc87a50766410c09181171a010ece073813d020a1e7c1808051005202f481690151b2a3644305865509820f32190c30100a2039c00e8015005210743988f5f1b220c846808131020a1e643d283b300f60d2405e900507ee14546c943b3826201440aa88111a66364c1fb8f98869312142a94321883a0c0402880e7003a00540a5807b017a0c8480283f71b260ce628c84851fb10c8607b8d1300fe005420e801d029601ec02b8139027634cc6c4832f0c4603541908d95190e141428c8d93076a3e8a19bc44107ea17fc1de83cd1b210256666802909b202546cb84e320d23642180c0410692340204ac4d900aa01646b08ccd0052107404a8d9909ca3d7c6c84095883a0254680814b0601025602880e70262025438f81ed8e6e362417881030f421fc419e40958262107401880e7012a34cc06381ed02060b9c1788d8902ae411a0f6c041083a014401487990f3e1e9473181ed1022364c1fb83f91b22365423083ca83db179c2ab40958bea05542ab405580b2333404a84d903da0cdc629817f0332344c6cc80f71a02015419c8d970bea055439885568673015426c802909c63da46c843378042007406d80a1044a365c27184e11b2211a46cc4225883a08920f6c0ff09b200c402880e7004200a469981770316063c6898c531b3203dc0fb8d01008201540e18d970e6240e46c881c51b2a0ffc73187bf0f563fcc28282d50ba6072a0e2c0df08ca3d7444e41c389c641242348d90812b01646b08ccd006201440738021038a087c6808131012a34cc0bb818b031e344c6298d9903da365c0e18d9303ee0cdc20284011b2a36442308f5a866f04c4020803100a2039c0148e630f3e213c3d581071fe6045417382f10a0a0c246c484fb0a6a0a5e38f834483ef02f40678f6b08ca36520e1c04107f6141c81387ab0f5e398c42981c30a5d07b66998131008200c402880e7004200a439890391b2207dc6c983f7052e028403780bd03da398c1d987ab0aaa14147f9429787ee11042328e83019e36520fbc7310262039c27881ed1022055c3d38d890f360bc408341ed805240e46c881312086155c05e80df0ba636541ff9008812b33340e2821f1a0201646b0833718a606646cc8095208607b46cb87310bea13c42ab41ed81c6365405e8131008200c402880e7080a398c3cf884f020e0b9c1788d890bbe14d438f8ffc812b333402c81c5043e340419b8c530332366409880411ac200c402880e7004e01bc0aa81531b2e362418382f1020e1e7c3d087c30fe202540f681e90bfe35e40fb8d930c12397c184871f067102560288029012a02647319015080a36446ca84610bee0f3452c84cd0a5a192c52e428d851a19cc14b43378262358402880e700420074013882b01b637f40aa8153113a098c6cb8d8904aa0bc408387990f3e1e943e181e91af2085470c83090c4a3e046c9421f803a03dc689817702fe34cc62981471055071603983f50822106c20e84171b2636546cb8d91027a015468080f7043e07146894055883a365c09e84111b260fd4073814900a9087e0188051004203dc689817f18a606ac0508c870882183202ccccd00620144010801d00b2340407b8d13043e0cdc69981470a0214f4224817f0306314c6cc882b01b606ac050846520ba104464384411b2a36446c9860d818a3a0a29ec147005213647bb8d9109c613946cb8d990e6210742fa85568893333402c8d010a020d2419b8d33028e087c02880e70042007400a8449200a364405e807b1c0a106c6c98d951f12032c22090528a0304ec8288d888693009c0148045008614f46c98d790252104431283ee866f009c014850100b2340400e80150692) (ReplayFast.packedGroup 6 0xc402880e70052364c20583b7038611846298d95018e08642f08f9d1cc636243d2879f109e0464081853306120b9c14b41f7808200c402880e7005214142838d9308160fac0a5847909161dfc8028d95105a148482484410951016e058800f1b3602bc6cb8409009e33340738021003a016c6c9840b03ee314c06d8491105636640a984e11b121cb40d741f780b6364c20580b11a0201040078d9b015e365c204804f199a00c402880e7005208646c48153208602f406a877b200a321c74781f68433364c2058409006201440738029180e301439681af09b2136c82483cf0bfe08642708d95056311846cc42198082032c7ce877d0f4a218408c863d0c7e0c2c18783110d5240ea0d7c1051d3e14c202dc0b11a0201040078d9b015e365c204804f199a014407380210052086402d8f810f4e1e943cd810509c236642488c531f3a365420984612091016e666800f1b36013c0578d971a0201040588219081200c40288027061208ac1588c53035e321c20f8d9508f603141f0881700b5107e010904a835f340420f8d79062e06bc6c7441f8612003c1e980270c250ac6013800f1b360c2468080af1b2e013c666841f042a11dc06580bf1b2a321c74682b102a6363c1868d8888ef0104204803100a20c0220fc30901623404020800f1b3602bc6cb8409009e3334018805101ce17a42808e8d0686365417380cb19fd08ae30b861b209d0866204803100a2039c0148073017a036c06a8f87200a314c643878903ef412403e80b38882026a058cd010082003c6cd80af1b2e10240278ccd0062014407380270166364c28381f71a6608646c8822b017a036c06a80e31f0e1dbc6298c871b2a1e4c40787a508f602c41f081190532186c18484ba843302bc6cb8507001e366c204804f199a138c1da82191ac218041e2880710961842115c00f1b3602bc6cb8409009e33340288021005208ac6ca8e8d0826054c6c4872d2096314c0cc8d990bee118482484cd079a14c436885ff1e922142115c00f1b3602bc6cb804f199a01042048051004208ac2708d990922314c13e8f9c87f31c9c29941f79b36365c20480210316063c1ea81f718a6366420f8073092102ce6808021016601cc206840b1b2a364482a83f90893033c0aa8d3287f302bc6cb8ccd09c601040078d9b0812013c0188051004e398c3bd879f100e11dc197c3c705ce17fc30081f91ac108ae020803104560cbc699422b819e08aa197c04100620554180c76f04fb1e944474155818a1212059cd010082003c6cd80af1b2e10240278ccd016614140fb81551a6507de0188051004200a40bb818b031e0f546898c531b3236540fb81c3045717843c04155816614146808041001e366c0578d970812013c666803100a2039c010801d002a045c3d587af1cc6214c05e807b02a63624396853109c613846c88d9920ba0552059cd01016600a4020800f1b3602bc6cb8409009e333401880510f56398c0a5c3eb0916407c6ca80c5190d02ce01483ef07d61b1c23c8d010082003c6cd80af1b2e10240278ccd006201440738027022a0c24245901f1b2a321c062876f0f1e02cc14c82150c5502be027800f1b363334018805101ce009c01480af1a66052c6c9840f04563654067840704fa087c68080410ede1e3c3d28117022a141418483eb07de11e4363862b042a0a6405980b9190d09f60078d9b0456365420380af1a66033c0a58d93081e147c0278ccd00620144014851507d611e413e8d0101ee344c24b82b3990e00fc144cee71e9909f6067803100a2039c6038c0500821dbc73190050f4a1e7c0818117022a133c38e850d05b63ac2115c14b039a364a104c3cb0882118c3c88c52839b00a47b0414b815e34cc027800f1b363334018805101ce008402283fd065e365420c83d5041234040a59043017a3e1c80287bd09b207348194209804233340578d33065e36541ea8419009e003c6cd805101ce007400a8027060202f4063822b018201ec6298115190e055c3d687a71b121f343cd810305ce0bc46b0828903ea09f42448fff05320fe4159820887f3106423386e109910c060578d33065e36540108ccd06020f560c5818f18a6366406f9000841335e430d8208865f01440078d9b009e333401880af1a66033c7c387bd065e340407b8d1302ee150a197c045001e366c1fe8ccd0062013c02880af1a66033c3b787a51f0e1e4c0738027022a0c2418081771a2606dc0dc8c871b1e11ec0598299042a320a180c04500a2003c6cd83fd009e333401880af1cca34ca0e6c5d3015e34cc0278ccd043e0732057c04f001e366c666803100a208946ca8121015e364a0aac1a91a2502be0d481b11a26321c062808308f63e1c3c980ae8243103c0aa85150bde3dfa04ac0f71a2600c402880590356321c0628f870f263d32027c00f1b363334013812f00ae04e4098813d027634cc6808d971b1203dc689804f18a605fc03f81211b2208146c983b5012a3654112c419065d0816207851903db1cd41a441218052105427a8735079e154c38381290241025622590450f1220241e185ff0c02159c6b0404f999a04c4680813b1b1204f46cb81391a66013c02b812f001e366c010801d004e20ac20784150832364c6c88d9500b2415c04a880f10521b542554095876a3a6c1ee8d790c2e401a02cc47b00ab)))) (q (q (ReplayFast.packedGroup 6 0x3e00e801502a23b02000c11f000203546cd8029000601640028d33019e03cc680813301ea344c0738027190e02bc6c9810b08f61e4c40187a907ba003c08a40af823e00d46c880051a66033c00180f31a0203d468980e70052102c05783cb09fa36640be85db1d26235c28281218b7a0faa057c11f006a364420580e700a2000c07a8d1301e634040028d33005201640278c53019e04cc22084691b3205f42ed87c1015e3a4a08fc029000601640028d33019e03cc680813301ea344c020805101ce009c3b7878f0f4a045408b83090a0a047c6c98121190e3d34808847905320fac10a80770bd238941a54121800603cc68080051a6604cc020802900b2033c028876f023e364c07a8d13009e314c00e801501a604846cb8151081e01ea090c0e700a2000c07a8d1301e634040028d33005201640278c5301a604cc02080cf0ede047c6c987a5022e141473187bf004217840e3817d092e02846fe8d9907e63ffc235825508be1b2433d411f800603cc68080e7000a34cc09980f51a261e9408a83090f1e0354067802707a6042c64381bf1b1e0c5c44b410b810640ba06ac029000601640028d33019e03cc680813300820144073810b0ede1e9406a81171b2614148138d9702a2107439883488217000c0138029006a00cc6c88d611eee183c08581f881ab10440738051000603d468980f31a020014699802900b2013c62980cf02660074013878f0f4a045408b83090a0a18241f585e908f2388c7a680d3190d01661fa80d4809f05e401780cf026640f2002c003003a00a40a680051b2a013c821882b18a6016406ac40707fe101405ecd9b1b223d7c6cb405981ea344c0798d0101aa321c03f802f017a0104028811f1b2611ec81780590f2636643bf813509fe362208fc0f51a2603cc680802f0082014407380290242365c09b876f0f1e1e9408ccf4d022e02be23c850507d501662268fa6809f01cc001814d03a6013c2f78d96809f0fd40028d95000603cc680804101ea344c02880e7004e00a409b804f1b26102c6c8803500b214140a5876f0f1e1e9408a8309036206cc6438d8f20220a6410a8083206235e202dc4df1b31016601a80f31a0204dc020805101ce045c3d581551cc5013e00180f31a0204dc0028d9501ce013c000814901e6340409b83f500b1013e00180051b2a016c6c884171b3603cc6808507026e0fd4039804100a2008402788491f3a314c2488d990baa0fe202dc0f31a0204dc1fa80e7029200d40798d01026e0166020805102aa1dba002c003029a03cc680801d002a08940718e8d1b2e01ec6c8813707ea106c2068d9b1b26141c1da804f100a001426f8ecd1b31013e00180f31a02039c013880f0f4a0f7c08c800f861208aa002c003004e0f142ff86011ac20c140fc400380a2039c010801d002a3334018800f1b36013c0578d970812016c07b8d13062201640a380031b2a038c746807b1b2210342718d93008a3a0c802844102fe414a001c05b00b2051c0578d97199a000c2718d91000a011401f8d93190e102c06a9042800b0084666805b01ee344c02c80af1b2e000c2718d9109c2366482e8311001e366c204804f00620144014877b1d1e001403980db2092314c059c44120450016666802100b603dc6898059015e365c00184e31b2213846cc804f001e366c2048051062200c43b7878f028e007400a807b0922102c6298d9300fe40bc10c400380b20c4402d80f71a26003c6cd80af1b2e10240278ccd006201440738021004e000c10f817f030601cc6298d991c5206ac2488441190e364401f8e630ef61e7c403832f020d000e02d8059028e0c440078d9b015e365c204804f199a01440738021003a00548028105008a00fc00180050f3e364c643878b1016035403d840b1b22411482c40598622016c07b8d13001e366c0578d97009e333469980b31b2a016425c8d9080b303dc6898177081201440738059200a011401f8d93190e146c80b40598bc200c4028811f0816364c02c86d51a21047e2708d990bc203dc6898177081200c402880292092070c2208c5300fe026c3c4878d1f0e20c46c984a908f23dba059cccd00b603dc6898d3302ee0c440078d9b015e365c204804f006201440738029023e314c03f83b70826048c3bd90051d1e02cc8244123803a00540148045007e364c643848d01b20fac091807a876f0c4402d800f1b3602bc6cb8409009e333402880e7005236442719005008a364c2068f70823f333402d80f71a2634cc0bb8311001e366c0578d970812013c02880e7003a005406f83b71b22138c80280451b26103408f43b781be107a02ac0c100a90c4602d830b8376321c14bc0c104fb06b469942198356321a0fbc4d909c613846c88d9908160edc0e1846107b6314a081c40d091a0faa058c51b0295016e0078d9b015e365c204804f199a014407380291a020104058805b1b22138c80281030a0a141c6c9814b829610342248d948207102439381ae80b702c4680800f1b3602bc6cb8409009e333407381f700b634cc081810504fa1e62081c409052e07dc020821902050a5e020803100a2104c6ca80cf0bc23a7210cc4e11b3210240188051005241240e1844108c2314c6ca80c70bc23e747c38e63101e1e24416884f013612bc299800b0c6e0f7a081c4e11b32136420481f70082) (q (ReplayFast.packedGroup 6 0x40c40de8d8e801f000c68080f3199a000403a8079027a04ec6cb8d890e6a145c1a44003800201d403c80030a0a003c09a813700ae3622007c0030a0a000403c8075001e365c1a48731000200a403c80030a0a01f402782351ac200cc1f584791b36016c0078d97008201447b0814b203e026c6ca8c871a26101c144407d9b36016c00185050002003c6cb807f046a01f404dcd611b12000403c8075069200a407a8ccd060e1bec37c82f1079e36443008a4880ff000c6c9850b0a12366c02d8d890a0a000403c8075001e365c1a48113180e30146bc85e9049218b430d81df00fa03d41938ccd0dfa1bec37c86f7145e2a945598ab505d2218c3ba407d8002044c001850500f201d40078d9706921bf437d8d3b01f1016e0018505000201e403a800f00af07b46cb404f87d640d41f7400f8006141400080790052141c6c983eb092a0fbc0078239048e18aa007cd890006141c6c98029000201e428283eb0916365420280510082052c0078d1301ea33340188e630f56039c08a830d0372363a007c0030a0e364c014800100f214141f5848b1b2a101480f8c8708f2052c020811300a2039c7a687930f521dfc08a80331ac208fc11a85e88007003c0018d33000201d403885f103a5007600080790052138c270904905623642007cd95001e04c409a8137199a36246cb801d0e6a0c0c1a2401d801e04dc6cb8131199a04d46c480031a66015c00e80e70612047200ec001048e366c11f8d61047235e403880210f5a1e9c3e28807003a36443009055078e407426c82e71ff1007627b83031ff1003e020800100e201440738021005200746668059009e045c3d587af0f4a003c73188531f3a36440198c531bfa12446b08d9903e2136427b8d970baa14ba00ec0310082000402880e7005200743e1804f111e003c73187a71b22101c3cd8d9b047609041238d791ac236240ea82f103d6041c2ff84d920bd013e0628c87000606c46994005800201c401081831bfa124c6cc40038082014401481330006344c07a8ccd006200146ca80cf00b20c0200ec7ab111d00160018d1301ea33340998041000201e4073802100520f547f987a70f563a3c3cd810509b2001400e8d91079611042318c53018e026c03e8fd2803b1364018800100ea01c403c805109c613946cb8d990be6132c263855708ca193c6298d9b018e100c7314005826600841ea80e70f4e1e6c08284d90f5600c4020800100ea01e4028802908f2123c64380c10412398c6c884010806365c6cd8731040d000e099804101ce3fcc3d587a50f72000c6438005003a3654027848f018e314c09981c90ba600040388079098e11942ee8d98809f00746ca80410266039c7f987ab000a000c64387a71d1e000403c805100523a4c2e9804f1b2200d473183f70806364c6cd848d07da1924265404f8ba600040388079091e131c22084632046314a00ec0410266039c7f987ab000a1e9c747800100f2014401480cf1d2617842ed8d971b32003c6c8903909de314c05983ca801f00d41ff8e62800b00040388051004200a40bc817d18a6366405780a11b22119401a8d95019e0012001c0e71fe61eac0998041000201c4028802100520304001817902fa314c6cc80af0142364423280351b2a001602c8e62800703047ac84790106039c7f987ab0f2a1e9c4038e8f02660104000807100f2014401481691d26174c0018d9307d614546cb85e1202a17646ca8d911b32118426340038ba6020c03880790216365426384410136314c23184651b2236641da83f70ada0f02000c05101ce00a400180f501e6344c6808041000a34cc09980011b2a013c64380c10106016c0078d97003a037c629802f02f201fc6c981031fe605a474987a70f563a3c731809b07ee15bc6c890131b31040e06f8c53005e054428283490e6217b46cd8def1f0e13dc27987891b2240fc6cc407f8002365400781cd1b2d003e02d80051a66013c64380c10002365400180f31a0204cc07a8d13008201440738029001e364c03f8d992026364401a8401202a1dbc3d5878f0231035623c83ea80ff030409980e7005205f42ec81c71d261ee4282878f07d611e47a6400f800a34cc0278c87018200046ca800301e63404099804100a2039c81383fb0f56398c80a802f1b22314c06f800e80b70014699804f190e03040008d95000603cc680813300820144073840d0832104c6c98d971b22409c80a87aa809f00046ca800301b2003c6c8801d1b2e013c629807f0f4e201c06a8d93076a4134200844108ca016c1e040d581b20084014840d091a41341f68fff08ba1b247c58dfc80ff000c0008d9501b200746cb80f31a020014699813301ce00a408b90270a0a040c6c9404f800600046ca801d1b2e003c6c880f31a020014699813301ea344c020805101ce00a40638179009e071c80a87ab022e409c28284fb1b25007600e801502a2106403d404f801e364401a800301e634040028d330266010402887bd0f7e1dfc80a83f51b2e0544821400f8002365400180f31a020014699813301ea344c01080292026104c0078d992086365c0be81090bb20f2c825844118a6031c03f8787013500060028d33000603cc68080f51a26014407380210052033c02c804f18a6047c01a8d910002034c0078d970bc202bc7498505076502be0be84911b31) (ReplayFast.packedGroup 6 0xf121f0cce518d6062c6a443df8d2221e21eec243059d0f6e0cb81991a910f5612c838306d10f2e1c18ed4878f109c2b243b5877e0ed41e2c4d1084a158a1e0c08d01410ede806808905290c462ba8310876b3ee430343b381ba029a1a5c66f0cea11b21a4c415079d0cbe35084b0862319fc31d84d1077e10943018fb90ac50c2e1858311031e0cba19cc63b1e290cde1cf8e3c865f0c440c18d06864331b461e818f032630ba188cc9d02fa32aa185cd37199e05dc68a4307809a0f9c01643058af214946e4430381be014a180cc131822218a174c73f09a2223216cc8750c410af61d0836a856b0b1c6ad42b38e161c545da42b184b60e941b54297884a19b443c8e7b10b6228a144c7770ac109f634c86e284ef0b0437242498d0e1812123c69904b20a3a120c6890bf6079c126837b0ef21f3c6ed42358c6a187a115c6c304aa0b1c34c82b71c560a3a112c7d1063d087e12a86990cf5086620883ea84131cf435c8251073221e43fc885b06b61bcc2b140a58046095c806408b814a022c7e3420789861312102c2dd06de3eb20fbc7f90fee3aac3f186050e520bd20f8c5fd207503be26b80ee83db10946c241eb8afe3bd20f4c23511410466171811883ab15e44bc41cd8ec63d020e4c36f1e8d071e2b8899c838b0df47a140d5882203520e1c2411ee506ee19f8322835f1acc44d41ab8d263efa0b4c3871e7905562c88f2e829b031469a414b81a23d2a0a4c131111d051e389888a82471d044424111829a0442090c0871701047e11a8e6c823b102c7eb40d381a63ffa08cc24f072e0d4a085c2c71e09042673f8358820f37a43aa410584863a12081c41b0dba091432a40f7880a03443b740f581be029a079c041026e1dfa073c07900e60b3c36182d881ab18941f640bd81ba014a059c0df08ca3daa058c005135a26942c189ae815f1b0421686970cf5028e34684250af6114a04dc2e3063a1fac1a940958cd61994413887508fe1b5430e40838d9a0ebc3ab407f8846114a03ece8705b63ba202dc2bd0cee0ad202cc6431f09015e37b8703149d013e027846c80ab0dc41aa4053811237f2002c0050ada15cc2b889aa80a326b45dc859117c9013e3528dfd08dd00760d48568801f0f6431a8922800b00144d98577134d00162bf85791789000e731884f0a6500060078003003a365c0028505000201e403a8f7d0691003e00e8d97000a1414000807900ea0d243988d9b07fa014a001c04f1b2601142e9801d1b2e003c0018d0101e6333401880510bde015c69980551d39013e0028505000201e40148120803b0014282800f000634040798ccd006203dc689800100f201440148059009e007482484e10a4236542208d990386314c06590650f121e343bf8831008a12a406a8d9280b30fec029c0531b25013e00780031a0203cc666805101ce013c6c9804500ae0c2c8024057800634040798ccd01ee344c0bb827c809f0014282800f000634040798ccd006203dc689800100f2014401483eb08f2013c1598029000201e40028505203d013e014800301623402002c00f000634040798ccd0002039c02b8d9300a600146cd8241048e016c6b08d891b2e0bc402781070f46214c3958530809f00040028d9b047635e402180571b26016c6cb8053001e000c68080f3199a00c407b8d1300f2014401481f7064241243bd8c5308823a3c832400580ae364c029800f000634040798ccd006203dc689800100f20144073802900b2365c0028d91009e01f411f82351b1235e43968043035e07dc82484e10ef611046cc8e8f20cd01f60028d91009e01646cb80571b26014c00780031a0203cc666803101ee344c000807900a200a46b0807d03ee412427084411b3211a462990650f121e743bf82770086362411c8d7880fb00146c8804f00b2365c02b8d9300a6003c0018d0101e63334018800100a2039c0148105035e1e7c3968d89047235e402180b11cc5013e0018d0101e6333407b8d13000201c4010818302fe36642488c52800b015c6c980031a02146c02c8d97000634040798ccd09c618c402b8d93000201e40148005009e01646cb80031a0203cc6668001047208d46c48d61060e1cb41788a6c800b00a4000807900ae364c1f583ef0d8e01646cb863100a6003c0018d0101e63334073871f035e18ac00286fb0dfa08e46b08a6505e2362202cc63100ae364c0018d0101e63334000807500f200a410285191b120d241f583ef0d8e18ac69586f90dfa08d46c88d610c020bc4535405380063404000807500f200a402c8d9500a6366c20484031b2e364428c84f51ef1014e01480031a0201646ca8053001e03cc66680f71a260004038805101ce008411d8241048e35e46b08d8905e2016c6cb801d020e1e7c3c587c303d24074131833720ca10046298d9108c6028a02dc0031a02000403a80790e620ce202bc00100f200a402b83fb07ee0ff405e4057801e000c68080f3199a03dc68980010042015c6bc82350476366c02d8177030605fc6998d9918a6071404a8d9480b7000c68080f3199a00c40288045001e000402b8d79046a358411c8d8901ee344c13b879f0616398a02bc05700b6321a002c0031a0203cc66680f71a2605fc0028c5280b7000c0dd8d0080af000c68082970006340407b8d130106011400780f3199a00c4028877f0f26))) (q (q (ReplayFast.packedGroup 6 0x1d04388850f10c61f840fd42fd85fa171459f41fb8e0607ea17ec12f157e057c26880d9152a2d5c1cb82e30e221c7c26c875f16a20bf416a8b330a4a1e6c0b2898a85fb1a5413685cd162109b626886b70eaa22c40b884e51be60db42b5874c83f7291c1998f3083c30dc43818a4682bf2afc0af81638b922cfa0afc0d9152a0b8c2688e7d169e112442080d9152a1c442e785d1166614cc588412f96aa04bc3ac8b56825f2d543b2878c823b099c136887881b31b3c55f83a10d9e2afc496892901b2262c2bc84d10e460c2438f84d90baa273408e82d51666149438785f3148e04041bd84e9106620f443d88150fd237cc0f08b110ba22d5c444855d10fe39840b1815f08522bfc3b687a70ebe04545a8812f026a1f4c69d8e7319ad04763678abf0e4617544e680d9131615e426884d90e06291c080837b06721e845a6868b03ce1dcc57f81fb05fa37cc58887ab085a1a842ea874b02390bf642d88591d5620dc3f1860509d21cb417e41fb86ca3f3c7fb81fa8673262c39186cf157e1c0c52385d5139a03642bc8b570f1e172c3428b111be6216c75586ff06722d323cac68b0f091b3e2f980d909a21cfc4c58a4702ca04042bc83710d9e157a1fcc375049e1a141fc40d981b21d7c3ca8b3e8f8319fc1618f1507573aec65841218ebe2d5a06cc7c107562cfc06c8723157e0484308c3a10ba90486391898b139a17cc52387730c362bfa08ec6c10966048408e846c8be71c0c391449781320efc34587cc81b31c2c3918b511316125c3818a4702020dc42f98aff0b1e0efc06c8a01073222443fc87f71d5620dc6ec872709d917ce4c58703148e0dc41a7859d0c2217cc500860d07321ff444847cd9d56207c23e8dd908b20fcc318849b04ed125e4e6824f13160dd43918703148e040416e877303ce0bec57f87e11a9637ac24b41fb83f61f2e0f3837b197d0eae3e08b3f07561e3e5a88b570a762afa1d5c7410bf61c8c4c58b5707561e3c2e18a0107262ccc267870f0e06291c1b882dd1ea11f1e45887548f8b1c3c3df47c38dfe2d323e0c7a116991efe267852510c63a22298c689084a17ec39e86b904a214c43bc872710ca37623dcc8590ab91ebe27487df0ab91eb616e836f040a079c0fb47ab8ebe2d423d1c3bf1f7a37623d0c6ff0e451e7e34a874c8f3b37ac432479b8e82305c20c8e950aca1fdc78847238e462d523ccc49b0dc91e562e48b568f23190437047238e461d641d68b5689ef109c27b47238eca1d643c744cd89a20b743c581010e421c8c27484cd05ed1e3e5ab878d9d662d423c5c4d102020b740b283710d9e158c3358667103a0d623c4c4a105891e1e33b82928efb126c240477586ca3fdc672476f866e3f3c10b473784a20d62367c2dd10b2217c3bb88370fc639ec27482f706b21c9433486f48d8f19fc43c40d98d46095436182c709261b84371841b1fc6131c14880d9204a0ae21d9c0f507661b8a31ec17719c50fa61f48e988c6f1a241df86950d860b1c2aa825508423e0c14981df01223edc77d462d875208aa209c689077e109435f869510fe216c755881f0c5a37621e8cfb307a2104c36f462d8c623f02312c77710fd188e2ce8de08c4305bc158461d8402188230dc43102de16742b444e58e823774272461382ca15e442e4121896604841fd460d8d721832308c6c31c11183e6f48df08c1b1adc507460b8d86396210fc6c3043d12ae2fe8427095518261c98eb28c0f159c3f045f7981e159a2fac1651b7917ce3e986970e9a0fec141838a8bdf0eb43ab45ed875a3aca28cc51906d51396287888c87f71a5c25983fa81d303a409884e48bd3387c08b45338a4a14ca2edc197187117661d687f48bab0e1c76a45678e223ec22b0c56d1be515563518f008a6310942ba84d10bf61a241df85310f05150e2688de48a7b3fec733453585b60c0220ec4cf083914ce1ec850c8817133c20541d983b20a42298c83709cd14be2c685911345114e40f8452825317f4359842710f103e609480f88a5b19047c2451b8bfa3c1a090c121093113d617184f48a3309641c843f987f20d6228bc73b099e1132287c6690de20d4a27ac4cf09e9142e08981ff0655141e2bb8efc8a0315dc2c889b089ff05fc624407f877e01fa27ec16f05790d9e12d83a506cd13ee211887889ef1aec43c44f58e3a30fa279c165082913c633c82908407080c3e587aa89df1c447a7441589a21052272cf350229137e018803509d5135e34e8614889b17f422644cd90761f9a265c68b0c05004600887aa898b3ed425444c389ce130641d86f4897717f43598878897305941e284b19cfe0d5a255c6b30ef112a62ba8f2a892f056c1ac449580fe20843f344938d9e10dc33d4491811205d2247c21306450f160b283c4891b35040c58cde8913112c67944858ffe1eb2084c1090789016e11c805a88f705dc68d44778fee11ae2b186671d29118668d8ff719b1117e268816508320f12226c7191d2911262fe870d05d10f9e26886af04a21d0434183c507ce1ba43788418883f1b14315441d8a4a13a220cc74110b2217c74a8e7b0cd20d6a1e2c57507891056213856287cf15d421283e6881f19c433c8294881b00ec01b828c88171c3c28743fb885a11ca1fcc6f110f10fde34b8e0687eb1c4478943f381321a4413943ef80ea01bc16743e79c8a) (ReplayFast.packedGroup 6 0x4643af87611e1207dc0f0898a83ef394c38086950e9a166438181f714820dc44c241f78d2a1c0c3a6856b0dfe0d3c0fb83711e8a26244c689810c6e14c44bc41f792f628f422f8a4482331c0c13686ff0ebe1d8438882e30e8204645a88a4d13222d6c3808e530bf62ca458181010b1e1efc3c585b30b722cc208cc7610e0204640978b2282331a5408c826d0e021d3438f8309068a1bfc1cb874f05c60d3c729859908ee29044e3844f15f22c9419983551a2e1a240fb8da503be0ec412a83b688ef09b434a874d0b32394c08c856b0e3e0c241a286ff072e1d3c1718741069e11dc1998da5076212e42668977131a18dc4c044b993962d0431b8afc88ef26f45248a3d0c6e13ba08cc26d0e021d3437f876105c6046425c8a4712f62904729859908ed12e63fb87e306661e8417b898d02022c9223bc1190fee098c23b84b8856f095436182c7056d09b61368f650eb209b41b683970f8616bc3e887c30eb209b438885af16920e5c4ca81650f8e198e73d88b90ff61ddc26987550cc615923e1c75904da0db41cb87110b661f0c3e8cee10f9b2d240b289948f871d6473d88b90c27130c58d444f930a0594590426d8ec209b4309844f0f471c04591444f8ebe09b41b683970e9e1c4438f82e30e820d3c18487c305ce0ccc1a287a30d461c044c28b21165205941aa8e7b1172130c58584b710d20b1c13c8283076227ec0578c5d181636bc35c825115f2113c14b47a385ce1e8a3e1c7010e062902309c76104da1c042d98b2284db09b41b68759072e1c441718f650f862d2426884e51162130c58d89950c261f1e2da8b3a8f8709b43c7c5b31ec911ae44187271d9d09b6381846b04da1d7c5a287110e822934310899088d711ac3b085af01b111ae235826d06da0e5c38882e30ebe2c5c5a284d10f1d1e6e27288b088d716cc3cd426d8e0609b221bc16508d509b63cd871f06120d1434a836d072e1d3c171834f0f4609b43608869058e09e41d880af0cf610dc27783331816143c3fb8ee1112225e40b289fe8a1f1c4417187410fc63a5424a84d1131113be522897b13ca28f40b28251021109b62778695072e1c44287826d092a1f846e88deb1c7e1eae332875484db262413689828a1f29141368a3e89df16b41cb871105c61d042778e3f0a1e19943aa88b30fc63a5426787aa89df0e5c38882e30e821fdc73d87e3117213bc3d5c987092a290a3d1c34f07151e860f3868b03ed1e6e3b0812e8b971b042e5478f89ca1adc3e345698af213ca25cc71105c61d0425c87f70ff61f8c3bb84950ebe29cc26881650af211aa25cc3971dc204640b2875f13b911de38887e3092a0e5c171874109723a5426889bf14e211dc52b44b98bf619a453884b914b513be2678e950cc21d52261c6b70ea91256171878e87671ae41d943e98ce219d437042b9a09a0ae21d9c6b714210ce625f86e485d317f47bd861e82bf17ec1df84c281b3036454a812f825e057c1d382e88603150c43f87271da10ba61f4871101b21c7c19c8b3f09a21c0c523834506660b6c174836d131615e408082f70fc21d2c18042e987d22d5c3af8b510d2a1c0c52382db06722cfc268873d0e221bfc3a68b4d0ad617ec2b383f505d221944198859108221c43d18df315fe0ecc588433987d2057c3818a47131604bc37f8b4d02de15a40b4833915fd0fa60af812f1eca0e9c5ab43b3896610b4360812f02be0e94500871101b208d45a78e0f04be0fa40df8b330932149476443398ee627320afc3b3157e0b8c3a08711025e0e4c37f8b4d0bf6262c19c8b3f09a215e40af43398b920ce21d9c339157e04bc1c98b55131616441bc84ef09ea134459985c3167d0ce655f812f01b22d5c1d8841907660db44c58495167e134419c44958f860b8c097875f16a21a54361856915fe1a241df858f08ee27343818255058e291c24986e306660404588849b092a0bda23bc58f0d9e093c24b87f8876710645ab87410e2204bc4c5875f16a21a541d9874d0ad21c0c2b58b3f0f16291a1d9c98b15fe163c37f8b4d077e136434a86c307a218dc0f089cd0766026463244199eca2d5a0fdc579083211dc0fd479184a21cb22b4c4310b3a06e42b4478f86661e36080837105ed1cb61a98e770e9114ce35e85328e4700f401b84748d9f0dd408c431984021fdc3f683188c4315e43c545f791661d52136c39705c609b22f9c8a5113e3a5443d8ef28b9712cc72e42d985b22112299c6930f210bf620d84c682bf059474a84190fee057a0fdc16502bf3fa41ad412f81b22a540af81fb05fa04bc5ab839b0c422802097c71f025e057c0fd898b0e06291c08080d9152a0b6c199834509b23b6c73e85c306da2d3c16a8b3305ee17f426785250bee1f8217ec71f025e057c4c58703148e040406c8a9506660d1426c82fd19a60e1c7fc8ff7021e34ec69c8d19004201bc0bc8dfd18b90bf638f812f02be262c06c8a9509b21c0c5238345066604046698ff706c907ee0af812f01b22a5459f84d10e06291c19982db131615e408081fb0fc20bdc1b6837b1daa27320fdc73f10f63bcc2b3415f957e036454a815f16ae0e5c1718741025e1c4438f84d905fa0b5459984cf0a4a305c74a87f703f6262a224c741049e0f7e21183de8673036454a82e30e821c440fd87f71d2a17ec3e141fb83c2036454a839705c6)) (q (ReplayFast.packedGroup 6 0x1c4431b83b115960c2438f834514a600843a18391010e2c241bf868d0e92229c40f88a510ce0b6c3f182f705ea3cc459780fd014a2d2c05180fb0d32098c368873b128a25043978c0d0c6208b403e8eb70ef60b1426a8b1d1b160b1c1418a0b18be13dc04981d70ed9028e065872f080e100c05140cb8802101405140a584b21a643688945128216542d78b1d014a0a0c630817f02de346a052c42303be098c6c682910452024422b845507fe1e22043c4bf0d9e174c1bf82db0e7625144a08087165e167c6088db3014a0bdc17a80fd0e0a2d8434381e500fa134c59e85371b6a10143c080cb01a231841418d8c814b1f8c4528e870d0e2042043c37f0e763cc426887e10fc6218c45286591d0d0086529837f05b618dc184871f068a1cec1d88acb1812203c29787eb1b56275c0108b090b3e165c5978b4b1e621344303402184b21a641bf8dab18121cec4a3894308821a343a488a7114a1f8c79882f5165e077c2ca8247201a0a540528b4b058e0b2c0108087011a358c5058435191e35fc15184f71639203e3b38b568fd70dfc16d852f1dda22943f18f3105ea2cbc0f388108a5f15fc36743b18e3e0c241a7812305c6046459789970fd62dd41bc880f16ae1d945b78813068a18dc529838f0762275c2978631092a20463828b608763265c1bc83b10d861a64408881687630d3c18483b114160e546d24817932e0de41718dab0b3e16545848b4b0d1a05943a48d17114a227c3f18deb05ea21bc0ef824b076d14be4cb89d70a5e15ac2bf859316962c247348431097e1a5c23980bd0dc914be127868f06f214ba409c123023220163848b2e8a5f1d2444f852f1009204634c856b0afe164c5a58b09097e0fdc371827b1f35203e08c87eb1ec520166f5886e900705942b98fda8fd704640918701165d14be0b286ce85731b0c12a82c705720a4a28dc6970fd512ae39f84aa87b7062c1ed44f38e2a130a276c68b1e2912563458f1503ce3b1a097c6970dc1048e276812f09e6046429781230a361a344cb83790e9222943f184950fe31c1c5294123824604bc08c84f30a5e1c44171874116122cf43f88b608247171409148018eca2dba3f8c4cf08d504be276812e8f7f1c0c52144ed8b92048a18cc2e3063213ba097c4f302321fc43df812f0a5616145ba8b090e06294c08084950fce20ec27687f3877e1fa637f8b608f7f16cc091465d86e21f7c529451b89e6046458443d1899e16b459e412387a2048c3b380d909e613643a187f302320b8c3a08b4b13122bf41bc85b70d1a1d2459888a5099e13d428d83931cfa2d0a1e8c12305c61c4408c84f30fd2265c58483791001048e1e8812316910f4640786950f7e1afc401812309e6136438f8309100a04bc2d285850dfe2bf43818b4107a229141a283bf0cb9203e0918809100a0362405c2511c8613ba404c76b168920162df87be90072624091c4d10f7e1c441718741100615d423588050c42048c1e2839310b239f428d8a4b0e062d9a402c98d0dfe2652401c7110e82200c31084f3160e1c0c51e480389e62602400c4d10e8205941e28ee302111ffe3818a528f7f13cc08c871105c61d045a58b75161213442ba86ff08d62d8232ec3331b6118de1998a5288d717ec0af83bf0d1211aa2f9c76b16dd143e26885770be61d2432c865d1d2a21646ea44f389e618dc19982e709b21c4438f82e30e820c241a2850f0ffe04bc29585cf05aa30342e48989166204042c287be8a1f1c7c31b82e706120d14279833309b21c443a085590c421ffc097852b0ada173c16a8c0d0a1e174442c8df313051ffe2df84f389e61ffa217c4bf08e611bc7c6842f20be3f323ffc7ff0c6e0ccc17384d902321c7c1848345100204bc2958b4b16ea265c2ce85c50b0a0b546da48018ffe046436747ff8e8218dc38886210fe304644cb46378c6e1ffc3f885c914891ffe31b871105c61fc44bd8123072a020c4f247f18c6e046452947eb897e1b8a31bc6370ece03642df84f28fd31d9c3e8c5bf01b11f1e42c885f1d2a39ec334835889e71d9c06c8119132e13cc367c5b3169513ce08c876516de1a5c3b380d9097e164438882e302460e5450585bd0d862c7437184f3058e1ddc4eb88a902a918de3e387d1025e1c4417187410e0626542e7858516761b3c2678e9510b218dc2e48b488fbf1c0c5ba47d18b7e1f1e381811916e91f0e2bc858f15f91e862b6858513111e2e5a4857913291b3e2fd869f8e0e2d7a31bc1651df9144602280410a21184e26884cf17a1183e30785910b1a2602307cb070b1e2652298c6410c2913ee73d835889df0b8c76544cd96c218ec5b744b98e0629da253c7011615095e12b8214851f37740b8828e893b1a643618fde87bf1adc1ef4477893a3f2221ac6c10869117e09b8ea4889f129c23f431d8086010418e405582ca0152147cf110ac909b634684fa83f717ec34481e18e821ae41288878824705940fd411982321d642278b490ec22d541cb87110f9a048c73d866311722cec2da8612824704643ac844f0f9a26543af8b6d0ec22d5413683970e220b8c367835b02463b844ea824b14120dc434c86c3058e2944434828f0dc21b8c34f861303be18c425f8b5f116a2c1c75581e083f71d0426881fa889f1d6408c87610b662d520fbc60f098507863448604823309b41cb871105c6) (ReplayFast.packedGroup 6 0x281c1c181e1158d0f7e37e8eab046e37643188f2d077e207c17c868705723adc34c89d308de11844c941ef903e108c0f783de88b3126c25b845888df19ac0f744618702125a22fc6fd16090b2617c86fd0e120b221dbc8b5076e22c222ccb0500fe2c621dbc771046e0be434386fd0e120edc21a874885930b244d48593170510d6595859113250ede3b88eab05f20ae411b86fd0e120db43a3843516562c144c98f2d02aa0de40ef89d3158e1a641ea8259076d10d637e870916560ae43b8817105f21bf44c9815506f2274c56383d504b202bc58c8df302de2d1a20dc6fd16a50ffe04c8c7087a3142c28943bb8b920eec1e4c6fd168d0eee1dd87090dfa0be42df82370d0e1cec15c85fb16562d4c2b0885b1d66020c1d38a07158e0ef612884f68777174437e8b18876b0de44c943b18aee15fc4d4439f834e15dc719435189a20efc2ba84ea866b1cf435b842310f21fe445a8f0d06a50b6608981ff05b2144a18dc73d10b21ddc74a88a9116e1d241a8875485730be415c86fd05ff1d6c5b542f98dfa1c0c5b842f782b61592164c58d0b22267a162c6fd16e50ae637e8b730b7e1bf43818b7116d60ab63b48b52846f1bf43838b5d046e1c243838b2484bb1b0c1fb4237846e1d6412e42778c5e18a474c820d0ca9099e1cf833705fe123a12ec2370e0e1d9c06c85bf16c1082e15b8699058e082c37086e308361942123c6970d322762083c107111108de381869e846b1ab43578a12845b2ca4592863b1655088659689850afe2c820f9c78b0b2215dc4c441ef84ce115a0f6c87f10b6207c21283bf0d123c6c2a141e588fa09d20f1c57d0d2202640f641d78afe025a0d0c561020213447f340238046009c0ba4173846e07741568214801b1ea43e4800c81fb0a0c05e40a39886066465640939bb20efc262402187622b2c0108b7501462cbc04980fd034218dc52982db02e6188c5844173932e075c08084410dfe05cc5b0877313ae096480681df05f23b1479641d78d2a1a8c34d84cd13ae02945b040fd80422dd438180fd132e028c5978b4b0af2024c1d88acb0e3e0c241a2863714a636ac080837b08c2275c0ad8f3c834300843ef40fd81462cbc4cb802116ea03f408087fe81fb2d2c0108b7501fa1c0c0518b2f09a2265c2bc873f012600845ba83b1159618dc52982db06f6275c35182590342159c3f0883305f213a40ef852b1aba0a545ab80dd0b423dac0b441a18bf61fa207ec0a3165e2d2c268873f012600845ba871f061203f441981a10e060d145298c090acd06860108b750e0618da07ec0a3165e13444cb857900422dd427484eb0a562d5c2d087f31611024e0518b2f132e00845ba83b115960db41c2863714a60b6c79887e101fa2d2c2bc84d10e96024a07ec36d01462cbc1d88acb00422dd41c28a53132e18dc16d8f310fce20ec3f2881f02020e1c4eb80fd1612163c20e8b3d0b822c746f385ad16ad03f60108b750b3a378c0108b750b3a0db40518b2f07622b2c1c28a53132e18dc16d8f310fc20404184871f068a056c7fb846117fa2ffc2c2856707a22d5a07dc73f110e134c73a40a586f61252051c0210e022dd2010c021132d024e388871f06120d1431b853514a500860108800811f096c76b402187622b2c010809316121a342c980a516d2023c4eb83810e92229c755881f08fa028c3838b611bb22012051c0a30c62026407d860108ae1164335849b04ee0fca07dc09904de376c160866b0f321152047c6bd1612164c346894712860e0c1ea869904b2384c0ad83b703be07cc0f78b61011e2d2c1da8804819f0ee421f40a5812600841d88acb0612185c05289d707060f5434c8259076e077c0f98dfb16c20ae431a82491416219441f8234814b024c58485930d1a203c2e983b115960084368894512820e0404c8749114e22944548eab103e21d443387b501f62c740528a0b0e0e2d8431a824903c6132c1de85af1696109422a81d7095a033c07e81a083af1c4419a872f028204f40d240fb81262c242c983810132008407d880481fb056c15840fb8d1a1d24453881f0846115c1df80a2812f134c6f8409381260ec45658021012e203a052c23501471c1c5b0409793ae0e043478697097e025c33b86a70d821b0c35e8b1d14162da412682010146029437286310c3e21c43b8815510090296048824d058202f4139836b0f9e0e4c3eb82a881473e3405185970e922d2c255889e812f275c1c0868f0d2e12fc7e686e30c62025c16480cb086210b412e8b4b163a028c3a488a7113e3aac43d8df3165e167c23783bb07920292065c6970c15025e122863113ae0e0434786970e76282c16780dd01461d244538eab10ea025c30f867916d21b6c32083bb014b132c5b040a38ad615fc23984311695025e318869710ea187c5b48e0f0c8219ec58e8b6108423c9a049c02107622b2c043c3cb03720f5203ec07703a50086407852f07622b2c3a180210722294c1bf82db0c6e0c2438f83450e22021c584868d0e92229c452881f0fc63cc417b82f5165e03f40528b4b084a1b9c59e807d012e115425085b5163901f6388863707622b2c184871f068a294c01087430722021c584837f0d1a1d24453881f114a219c16d87e305ee0bd47988b2f01fa02945a580a301f61fb42e9894512822cf429b807d0f02088422f831a80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x364591416d84c205b415e43078c0e0e843fa8ca90256055c07c816d02d60c1a0d0c72d0b9e0f745a5899714a62d5c58e82c503411466212842715ed0f762e78b7284cf03841ee40f987421fd40a781570c0e32a411c812b06d6146407c8261060d02c61338005016216145df44eb81b22d4a183c211060e147212fc5b9074217143fa86fb0e1217540f98259057a056c0958fab0f62389431b871f0a0a169c110825f13162cfc52384d102023bf442c8735035206dc41b8cf5197231d427580c11d4d097e1d086370e12175412f875d1329097e1d085c50c6e1c242ea825f0d3f1d745a4425f874217140958fab0df618dc38485d504b20af40ad822103e6097c1b684d10abe217c3db81cd0eba1a7c528872316350886596875d164507ce0f982208e8f3fb4591472d8f42262c2bc8b3e8e131bdc384472382020684388c5e3033d1c2612f83a102563eac1c846eb96a21d6c5aa425f87421fd4095854d1c82097c39a851c8c6f18dc2e786f716e91b1e1c88e408c6f173c31b45198562123410b43658a320d9212fc16b02da181c65483a10fea08e41b0825f060e1dba31bc6fb0c6e2cba34fc3a10fea04ac7d587b10c0e32a411c88ad19461dbc1c88699190212d403d46378742173c0958fab14a618dc2e28b4b0d3e1abe2e68b1c8d3f0e7c34386638df22d8231bc36d06fa3b544eb4607874204ac30385cf066e18dc3a186631f560e4469789430d371d6c49a46638c6e173c4a186598eb224e231bc607066e32a41d087f5047218dc034834d070a24f231bc6f7127918be3b0862381b2255a2b0c0150026005c00c895b16d625ac2b0896711ba2434162860f8b0a0682303c3a119521fd411c80690c0e077c1a646078df6247c1d086070baa24f42e289251daa0db400b8ca90fea08e410b86f90e6624c473c8687073e2472303c6f70df6247c46383a102563eac47f810111ce0dec2e289250af20e443ba86fb0b8a16e42d345c1912a21cc0d745b58c9a193c03d45af835e2b0a2aac6c9042608642aa45ad8c8a18a22cac699058e35bc37180a90ef915ee269887110ee05c442380970bae14322b0c95312a200b21ffc3bf07fd14de48f892100f5029e05080a70d32023229ac76316e514be33c86730e45015616e80548a173ff47c742a98d6a0aa227ac39709e9140621380971bee120a147c4d30cc60a3c1ad88b10f550f1e26983c689ef0b7439644618e3211820fdc42303f622d226ac7130ea90c6638d8318899b134474a44cb8bf61b1a262c6ef0dd21bc461f44ad9d5613b2255c3770d1e22a42bf874889431a242bd8748892f17ec3a0824f0f2912562fd868908461e121dcc4270f090866317862b07720862154c39509de080475c82a8891f056c39b448d84be0daa237c08d013d11863598e4888b7164c3468e86868f1bcc37583990ffa374a11bc6b307b217f43c183471c9a208c0f5cfcb035d00860108a9e801f1acc00741df846e07ac0ef87030fa21d9c3b58b6d0bda3acc1d3845a88bf2aec0918a9088b72b240918a9c88b316dc4fe44578d7e39721efc3790b161cb2133c58b016108de0f585bf0e12099c0ef8767164507ae384823703d62cba15cc5fb0571042e34c810a877700fc649423783be08dc06c876707750b2622d86de846f0eec11b868707be07ac2de845908ae117c54f8b1d1be61ddc454874902aa0de44eb82c91595117e0f586ce88b316cc280445783d6265a21ac4d11c05106e1bc899687bf07ac01081de81cb1b7c37080e5098d0f263878e8087771c0c0f58b74876f0eb473e43b1874e39f2196c48d18c90c6e1cc839b15090c562d58c6a83d7077c3ac81ea85f309d4064827085930e841e541eb8e061c2459682c903e607ac381823703be1c2459682f9167614943af8b6d099e0b245a48f65097e1a5c2de8b1b0d6e003c5b386bd0dbe18c4385873d0bf607dc6f9839310b2210c4338e9508161cbc0898315065a0c9454e42f98e06077c2dc8f6483d7077c11b87030e1207ac5838b2d05f22d242a18ea3058a16e459d42f98e0607ac3848b2d046e2c1c1df868903be1c2c2e38b1b0d6e171459d8525099e003c3af8b6716da1af43078ec285931c0c3c781de858b14ac06c42b98d16373214ac6b70d7227c2136c42303f5099e3818709165907ae3ac81df85f2077c3ae83bb0589077e37e83bb16e61bf41db81df16a607ac37e85bd163107ae11b82f90d0e1cec2fd86fd0e1207ac2798b2b13a62ce42d68b47084e130c1cf81a70e2e1c4c1bb885b15362d945638dcd04ce281a0f5c2f90dfa1c242d983c907620e4c3a984270d6e08dc17c86870e7617ec37e8709165613446f9839f10b60c6c1b68879158e092c1b141df83be0edc15c86fd083607ac1c983cb158e0e6450381ef8d860b1c28d41eb8dfa07bc58c86b70e122cac11b82f90d0e1cec2fd84f3167216b45a38577084e130c6f9839f0dda1c5c42d836d153621e44c9824b03d6390456341ef8dfa1c2411b82f90d0e0ae43608fa510ae10d44c98a07158e0e646ff816503dd077e37e8b530dfa1c2459581df10b61bf4582826d0b5e21fc5a3426d8dfa2c1417c858d163237cc0f7c5b3168d077e164845f1d5608dc6ec86311e5a077c1df881f05f21a1c39d82b90bf61bf422c86e507be2c6435b842303de09b422b89d30496024434c82c7052a) (q (ReplayFast.packedGroup 6 0x16c44b482c90d361c044a7841312b90b2613b843512ea16c44b488df0dfe00e401e806b00da2dac32a867f0e0225742bc82c90e06243c0808305129e0efc212835119de20e436a8452860b1a8c0b38067006e00ec03585a10a5e1142164c27711be10d44ba85b112d22dac380895d0af201ac03686ff0caa059c033803b007a0b4c47682c30592253c2d084431b4218046b242c9806e00f43e7427784ee01a4033806b00da1c0429b4277886a250c38186ff04ee0efc16484130b62166446a42c98b6e01ac0368655077e13640348039007a154c16483050c760ffc30a8962860b0efc01c803b007a37146778d771832136c270872105d611aa164c03d0fca241c2928dc484ef16c426c86ff00d2019c035806d0cda19542db855304ee22fc3f289031212241c2d0830484ef01ac03686ff0cda19542d8803904ee258c468894b12c218ec08085a10af233e213bc06d09b201a42a9806b0dfe19b432a8167006e005c00c803d099e149416486a10b420cbc23a83eb0cea09dc48e800f12650b2601c894d059218ec67b466d8d36246a2ccc7010b3201a401c803d00da16c42db89090aa6258408086158a4a33aa2ccc43512be16c44aa42978e7e0a5a221c039006e316466881991b45104e2ba8412886b110c49e806900ce01ac036870311fe19b448d861512561c0429b86f712720d3446386ff12620efc01c803d0b1e04046768cd50b321ca43958435124918563b086148cdb19b449a87010d361bdc3f54779873217d612885f48ea715e46f9469b8b420d7a336c443127a1d7c30ac6f712710b2630a894883a700ec01b8c4f007232fc0348067118e074c0c58d2c81cb0b24072405185da014226bc03b007a135a32cc16700ce00dc01d806b0d4a0964228c2d70521111e080841c888b0ae445a44438d36077c3ac87df02ce1114382844708861bec47d44478e861a6402e865888871d6422186fb121d110e47386b90eb21cf412684430df625c2221c37d0d1a17ec22144458eb21f7c34687a90e861cf40b388f5120a257435c86f900ba256434c85fb11d209341be844383ce111c43e84431dda229c23e844510f1110e22184510ea619b2223c37d0d1a2194436880d0ef21f544528275088e3bb2222c44504e916b635e85ac8fbf1ea4034806700d601b434d853712363ab42cf835e8a631a4c29847a98d36196437e88ff0df21d0c02e89310d2e1a6448d858d8b1a239a33cc16711e114c601d803d0a6118be16d8f0e8c2b232c08089028b1b0efc2c6861487ff2374080890c86031a5c02e416786021bdc1ff83010fbe24f434d8d2f0df2017447389310d2e246c2c683bf02ce18567768ea910f916763488e7087ff0ffc3d444c986fe1b9a1ffc6fb06031f7c32c830087131a4c30a430192721f7c385893d07120c043f0873d00d2019c035806d03be132429b891b11ce0ffc33c8925118e188448944c98fbe239469787e8871324f4180891b07fe249424489390926079c3f087df00d2019c01c803b00d601b429b88c7020215e41c48cc487ff1a8401b803d07fd124e0ef88fe89131bfc49843ff8862167423a43898b4218ba180c93d0fc21ea41c489390dfe24c4180892487130ffc1c4858f118d0ffe3f087df0b321faa1c4c6ff007200dc01e83ff12e2237c1df8ced18e2065c08080991b72243c1c488ec87ff077c37f84410fbe019c03683ff04aa34bc3518493099212243f48101118d0ffe0348067006e00f4035806d0fe6239448583ff117d1fce01c803b007a1fcc1df8d7519da079c08088ba8fe700e401b88eb11b202640808c328fd718bc49c47e98ebe2432244c039006e00f4619848919d91f863ef89390eb21f823f2c90b0c7624323f0c70112791f7e04189428faf3f742af44ff997213fc68747d1807200dc01d8c3304d233123e7c3bf013231523e4cc6f1aa91f066168caf02f232823dac13f19ad1ea6034806700d601b429b469d87b238ea33cc3870cf1194e01d803d0d3a194a1d5c4ed06de0eaa329c6150df2194a33cc2550d46400a023c04b008e19e433a82be8f4305ac158479d80e201d47f58dfc816309ec769405185e2339a002c0b1000a01423ccca510eb2293a3cac28307210a3e38b82e3051d080e10181148f1f0ff473140eb81d640123c5cbc30eca2f121bbc3770e91071e0e3878b0ae615f45c7478b838e26cc2b789a08dd7073437540f588ca03d22c3c9af0b0e266a2c4c5890b162e323c4cb4103ce272a3c1cb5d0ec22d323c0c6810d0e2fda1efc68707bd1df603b807906851c265b7870916ad00860108b7288372b2c20d8b748ef706e41b4477581c23e3a3b7cacb072a2a7a3a9c7d504e91c8e276879d04091c4606e90411bf91aa635486ad17590bd616e837305e91c263b48b748a6b1dac29a43dd87ba2d4a2cac6c30b290d8612687c0860f26e4541810117950bfe33986770dc1097e5ba8b6f0eca2dca11cc75905fd06863b080d90eb22f1207cc3a10b9e097c65487f5047217140ef834d01f20c1c3b7836d06c216e420c870103410f7606c8bc683430d340a781570e120f745a5899714a62cbc5ab85f30ae604040d082c5015e169467a470982b618dc5278993168e2cac5a9810109a215cc77e885910be20dc3db871109d118de3b08606883318dc20c8b528c6f18dc5b8875d16e518de7b28f628c0f) (ReplayFast.packedGroup 6 0xd7638a81f68437086c10e807900560fb21a3c71907b21acc21384d3104a11fa19fc1c705362f9219dc137027a3262009c0130b69081e0098206820b004c082432f80262e12191c013115d0c660098432860f004c706430580263812016c013005901ee009807a86031ae408342ff8402118472a84f285f3086c76e823b0e710bd639d850e85e71cfc266412b8256047a02ec2dd00b90bbe06c878a80ff1a2403f41078e2a041a176c73f077907b62b681ec85d30de432e42d78b0a3cda035c49f00d50b4e12783aa853f1a3c1bb429b8ae6162210cc67504310a4e35c834681271a240494279872a0c6213bc7610be509d606d8f8e846b1aac11a42478d26091a0e1c1df038505460a781510e7109c63a083f884931a5c21740ef8e7e03ba10bc6ad089d07e616e878c83d31cfc31041db95060c1c4f189b90f962fe205dc0bb07020dfc4de41d3867e29320e2c66b0cd21cfc26884cd0f71059e4a3892f0ec224ec497875d0dee24fa026c04d009214e428e412d8b961f4c12286970d8210b41fd80dd10ae182c167412b9bf6191424e81e88237077c1c841038d2e16b418f88551dde00540b98e1b0db103ae32487da817707144bd40a5822a12141ce406d82561472035c4230d5a11fa034c33b2036046a033c29f053a361a028cc8b190a0a6c648403d8d0a0934161827080770dbc12782dd03ce1a2c45388a5113e3aac23e87e31bd621f413882f904ea0bd417d8359080608bc0bf813b01d500e6012802902e900de09b8116802f1a8c146829303b607e200ac6970d7a12f432386de8027077c052893d0072246c01b88e702ce23c447f837d006e004c31884d702ce019c035801505ae0c1405280170076014416189310c66079c4998d610d8a107c3ab838d07460852009c015126a19e4009803911fe0054052806b00da24f448d803711ce0df41ff86530c861d9449c403782ce019c035801505ae029432c838f0819004e009839302ce019c035801505ae00e447f80a5006e00ec028893d12361a0426b893105a6239c32c86a50522244c29782dd0ad60172009c16711e2005c0358167060a39f410b8067002a0b5c01c8013007a02ec01b803b00a2040c161891b00d2239a081cc8d1b3e0a9c6be40698eae1a9461a405d86e61e4201cc05d060a02942df80391279017600a830511fe02944b985cf0b92258c4b386e706fe2372028c015126900f621a8943002a24d413b85bb00731da449540198ed23bda00ac8ff086a250c035806900ba0d340b38067002a005c03682770e7623c449c80510c62006449887050a6214dc10b8933007224441938323025a16dc3b3892a80731c3401c803d05b60ccc17482011b061374663401992720144035806d0bfe194408189130d7e059c00b801900da1d9c29d892b0b76092474c41038d0e059c478837304a2182478584f71cf61d9c2b588ab12560d7c2d8891b09422492028c2ef12621a1c081891300a2182434c87ad11cd040e17789310206074c499410382ce23c400b806b0c2e085c17689110666040a028c6bf003201b430480510ece24cc49586290b7609262db83ea80a3059c4788f0b04a20bbc49880390d6a18d439188e70d0e17ec39d87f91d5621e4124842100a219ec13c82fe85df00ec01e838885db0e8c1914277814a24f20e9c6bf003201b4197862880bb029449e86fb0df224c40e980a500ba1a64034806700d601b42c6853683a70294180891a820708046ac40a589261bdc08180a504ee01a401b803b007a01b4380855705da074c1798d6d1ad631342718197119d0bb6173806900d60d320e9c27700d201b42ab810300ce00e40358cd712720b1429b4103814a0c1413b8069007200ec03682ed05de1bdc380855706ba330c395895d0a42173c4b240a58dee040c0528277076e0bc40e943b78206029413b8069007201b4380855719c61cac49c41038dee0b9c05282770dfe01a401c8037007600f4035893112560d3449c8c5b1b4e35a43b5860103ce24d402888e70d2a1034207810308e236a4225891a86bb188c4b640a583be005c035816706ba085c05286f7076e0c140358069069a17621dbc30500d601a41a68015064e04b4191435d860a0edc052c30502ce005c00c806d014a1b1474c832f8ba2173c1f540a5814a01ac37b836d060a1bfc0368651065e1a5435f86e10582059c478893312262444154c25105510cbe38086f7060a09dc2e885c90ac224e43b5892a814b01ac03486f7069a0c140b38017014a3c8c1d186c51f8902961c386f70dfe0cbc49c89311266231c47f891111ce18d416d833301490cbe0358167002e08541c38eb500d21bdc18282770dfe019c01c8019007a01b43628e7d1d3218ac1ae86550d2a1b8c33d8f61090e140c49c892b118e23fc197853687ff059c478893111fe239c1b08934865f04042c2852b19e901460288dad05e6336a169c16700ce00ec03582630586079c1698d66860b10d44a142778dee09da164c20108c109de24486ff086a059c0348067007201ac036827711fa23ec45e85b111ee0b2432a832f11e61c042d08703060a23d447782d311c6075408087d1199d0cbe0b382c911f210d447e85b111ee0cbc38088f4865f18ec33f8039007a0c4404983bf02fe33ba164c167086a23f42d888f70d361c04479841311e909de21a827712ea))) (q (q (ReplayFast.packedGroup 6 0x103661b818b1931019e033805087c30dc41bf8ac8850b34dc2068caa84f70d941c740a184f60a1433d404f809e02821edcce102ee347a0cec66f0f0d06460c8841507b630940ce8cb883230f840c8818d032a30ca1f0c3e1031e064c61643db83360f6c6244415988a0f6c65744139a5205dc67c440f8316063c610440d83323102049c0931405100e35586a887ff19c427843fb988e2c6a021c0410085052e066814a877b052c06883bc8087010c01f8c78829b01040a643f9836a14720a6c03f18ed03060a187b4817f030463d80bf1881052e0a6814b1911030606380c1183d0f361e682ad8eca0ab21f5c6d104be08e43af8b7087cb1b441f1c6eb0e110f365aa876b16e104c609c8130877b030c63e413d8812100c67540c98186032460e4131827a04c467d41418266050464b4045808a1e3a1dcc9cd058628021d5c10514150e8e14e81910ab50e760c0818518490a7630c87c0800f0a74003438d93161da44ca435b89a6391c04b4357863239421aac6f916b50d4658286f916010cde2bb85071c6a38ba0a1c13d0282050c6564329893e078a0e2c71505ba0714194401180220452194c16506b239fc444431b8202079c662431182ca1f5a17dc7170e261c5455442af872e0832144c04900960ca2106c16506e20a241064197877e216c42c881f106e12a40cb835084e30dd4138429782ca3f6a146c07900ea153a138c24f0d220a5a12bcdd10ea90956459838c848712fc71c422585e62162102c25107320d5a101c06f068507b635a861c83ab0a5c3788108825f0b74787412d84aa095a095c243047e0a32049c12b025a16c44ff812d025617fc04989f70e062794729870113f618ec2fd873f03aa25e4080812f070e27bc16e87c508b104be0ea85bb13f227944dd84ed10ca21ec6f9409381261d94504412d8ed62802049ca0301261c044fd40938c760c446ec809310d620ec1a8817f12f104ae3af8a0a820b0c6c4f5839713dd003631280568013216c42f8e7b04e1001e111800d0f2602b400380090405016e082805a81cb0e6479940578eba015c0e687610ec61d7478e805781ca0d6c18f86450b5a07b409782fb116e2824659820f153a1c5c2618b1b02562b2415780568257122c372405781ca0d6c18f86450b5a0bec02b88b7153a1c5c2618b1b025a04ac1f283e3160e1be41e6856f16be37046b986011b8507b609782fb116e1ae43aa87170e2a2a7456480f9167504be1ad82fb116e0e343ee873d025e07b435c82510eaa1ba438b8715156a2ab41128ca30cfa0ee455141ed825e0bec45b81ed0eaa1c5c54e41ed8d6e19841ad81ed025e0bec3b1873d0ea2081419b89ed09a60b8c37a420586b6191417d87fb093a275410281df14a107b609782fb116e0e343fd8ab50e2e1d543328355136904be1ad82fb116e0e34097839d16cd04be45b812f09861ba435b842706b61f7439e82510746089433e8784825f0eac1ad82fb116e0e343ee8bab0d7a191418f8cb303fe28441d98e4b05821e5c09786fb17522dec0f68b9687570bec45b83ab077a1ae43aa871516750ef61ad82fb073a039617d80e487570d6c17d88b7071a328c5b343a385f622dc1c687fb0d721d543768dd302ca26d21adc2fb07550d56171816506b50bee02b88b70ec21f9c3fd82fa841b059410642fb8dee264c34a81df0dee293c3808b2b0dfe2d743a6836d02020154563838713a6079c3b982fb160a1bb409683bc80af0e8c37b8056841b22dc3fd83550de608321dec4c31631015e1d1876100ae0ede3808b2a87470e8c1d5c5d30e9e10621d1c0570eba0e2637d8b2c866f289c5088ca31431039645b838d16cd015e26c85d30ab2169c02b815b116e1d843f385d30dee1bfc0ef899302ca2b1c0b482b10745015e26c85d30ab2169c3a5805709b21d843ee85d30ab20e243ae8763066e0eac1db8af30b462bc44fa80150d7a1a5c2d68645063e1ae411285cb01ca092c71043b78756015c3b083ea875722dc3b084d9066e0edc37b870307560ef437f87e70ba60e8e5038783149e274c1d18992877b096472043ab8ec2134437b8703153622dc39e87170eaa198435c86f505b6279a1d1c6b90202079c1bd87550dda0bea19bc0570ec20e243ae84d10ad60e8c0fb8717077a0cdc1d58a9c877b1d8c3ae83eb15e62bc46598a8a874722dc02b8761071215ac77e8859108615641d187170eaa19841de43eb8dee2b1a1dec71709a21cf41de86f70e061bd416d8a4e877b13641dbc5d31dfd0e8e3b1875d09b2174c1d185a707570cdc37b8a9a87470e8c38a8ded07a6373c54243a385320eac1d18af315c6328c56c43ab87561bdc4f943ab8dee2b8456b855115110e8e56a8a870aa22b7a1c4c8b7071a1d741c4438d8d62135202bc7fb071a199435c86b106b60b74171875d0ec2015c1c4c38916cd015e3b085d300ae1bac5b88a9d073b32cc50440578ec2015a1c6c56b09a222dc3fd820d06da13642e985590eaa1bb4385871706b6374c12785a70dfe0e3437b81df13a6281c3168a9a871b1d8c78f43898dee2d92106c7d706ae1bb43d540d78962105201ac20d0c923aba019c42d0db6035c6e58498805f00bc019803500623314613846919810dde1bb82d68703192c36f4377899e13021b7c6311f9907460e781d100f50d7e39d84d11cea069a17fc39b05fd) (ReplayFast.packedGroup 6 0xe441b3854d0c1a122c37c8257083d00b612c802d09fa18342458b5504af28045238aff152a116c1cd8257113d0c661cd8754819713ac3d140478f420e940658fcf008e0c62016c16f0f420e9410f848d005909760898f3e84b7096c12e427d96a20f8c3af827c805b10f421d804700590f9616e84f485fb18dc13ec6f716a5059e22883e50dee059a05cc55d02fa159205ac6c307520b1c6b780b5017209f417e849c89eb134c24c888889b70b7424cc7410f8d0f1e0b283c688a31c040b3cb55157e135c235816716a611445ab8b2316662a542c884f488a31cec1f184d708d61bf437c838f1d1617ec34385030c5a32cc24c8bd9178e29f45f884cf08a20b7438c8ee889331cec26d8b23148e2ccc267849908a1140e2668b23148e28042c8805c873b07fc23042f58ba22e920cdc0a70d320a0c0cd839d05e913e65758be302ca13e227fca01072a2a5227ccbd517e62bac5f183790afe134c2af87771152375c3828be8883f27845c78ba714f6288420f8bea89ef1b0c069412196a604845a844f188ea0f5423344af96222cfc5998abf1402109c26985f4851b3acc18f85ad09f21bec015828d1331101e203863f105e12ba273cb3f16662d543738afe89c30e3c0ca44dd8d860b1c13e44db8e2a1c4c5e9444f8732113c44844d982b6119c1c243b987722d421c2cb3f16662d541d188890eee22a41c244d796aa0de455f44d589e6377c102430f81860c3a266cabf16ae0e6450044c18ce219d436f44bd8e163602258cd1d19ba05fc63142bb8576396a08dc3cd023512b60a08131196d12865838b49110e2cea11fc23f03e9088629a822089330b74774416781b2059a249c75f1779122e38a8717154d12263808b230dee13aa097c741025d121e23c8b1f0a562ce20e4cf45039226f2242c371147d11e62948521165511d65aa898b06fe291a05dc0bb132a27541bd8a50877b077c1de446b8df6106221ac4350b1616145964435886a2652233cb55139a0df40ef8a4688bb09641b481b91da911663bb8056851f3a441478a9c87470e8c4c5440f96aa2afc1b98a46881b103467e43a3967e15fc5aa439d84fe3f8c22e867a8707103c63f427780422af45498119168d08c623386e284533144665818b1a61088e11882290446357a110c27716d507361928157068a3ff47fd83070655059e0d08bc6823700645b6400d8dee059c00685410a7e073408d892f00f507361ce81678dee073400685410a7e08840ef83830b86059a1c1c07b07210bce26887ae8443173429c83a3039a03e42e780050a3e145437e85ad07060bcc1104383965e121458e42f385e60e0a0e6c6f70b9e073203dc2cb059a01ea219c397153107360e68708873b0e745a8400d8b9e003220fc42304810e166eb86f916990bd633886750dc500362e28385001a1bdc29c8220801b1bdc1c284590a720db428f82f5083e16040068b1115fe2d5459f86c10d1a13443a488a5106e1e5c27383bf1699003622c83a3070a0bd420f80f90706356c3ae8a9d16922c1c504839b0019107e3e98b1107071d7458d42f5870a0e8c07c836d0a3e0e0c20f846b0e0e0bd220fc385074603e422c841f0a2a16b21c1c385074603e422c853906da11d42198383000a0bcc17aca9516aa2cfc523871705b60bd2179c2f30d3d10ce22c83a308f20e1429c836d08660a444e6868f16a910ce23a80f9083f10cc34f86fd05e737cc42c875d153a2d9c52887170bfa0b6c17943858a722cbc35783a30a3e107c1c2848516ad107e5ab83a30a3e107c1c18485932e2d2c3078a52883f0db420f44758d2e215220fcb751696107c4eb40b58d8602d478144719bae1a1c17688a687471bdc1d1446b967e2bfc2a18b4c88b31bdc1ce845888d32b141cc8a0488b33c64384445385c60b7451644518b2205546eb89ce889f377c07244438cbe3a1a01dc8a7007612b220fc68f073d105616e82f48757402c5ab4149820a1dbc1d541178292045c0768c9a882717142d342ef85de2d4a1f2c60716a504e62c7859c818304e406041298e7e04a20a0c1390281082e361820a833702340cd439d87ca1c041ce43e5873a14e41e6439d8b9e0e7429a83dd96a618dc1ee439d8dee0f9214dc9890ae226520cdc29b1bf906561ce819b032a32e40bd8ca6832b06540c48c9a83370e740cd818d083d0e761ce8caf032a33921cec19b1a9205dc6914199817a0642066c39d019a104c61c81991935104e0c3818318490ef67508f5486eb104c6aa40c9804a0f3a05fc0c9017d0d261ba837913a90d0e37c8348867f01c41a1419b833606540c18d0a85371a9413f867a85232d545888b3f073e2c8a066c893073a05f40c98c2281930334064414b82960ef2096cac90ed22afa08fc12d023e0a42033c067067d071e14d81c680cf019c20a8cb480cf019c19f439d873a13fa19fcd2519e605dc6a84067831e05f4652405180ce014419f8d9c832b063c0ca817d194110d62c189848867160c2b68b48885f28c45208a2b0246293a187c135061d0a1614284218842064c0c78c28881f103c63a442198ae062c66741c7838e161c4d6433f854e35ea14dc29b067e164c2bf8b88883f0604687441583063432187c30f000d01e603c841480df01cc0378552882b01d42a943a383be0e3a1cec893194e05e4619429d87460a741ce85db1935)) (q (ReplayFast.packedGroup 6 0x75c3bb88a90836375c1538aef0df22bd20fecabd157615fc38a84d3156e1adc21381d703ee216c3bb8393104e22a42ca8f2f13850416082822b052e2cf4010857f06f22c740eb8777115212ac6eb89d703fa2d8214bc22b020a2cf41d4857f06f22c7421381d710b61ddc41388a90956275c2ca86570e91095617a8dd684571b3c082c379020a15fc0b2822b04aa0d9c548425586f215fc0b28ef111120e4c1cb885b0eee209c2558a8d13821adc2138594845715fc1d4822b161a1adc213829710b61ddc41384ab0b2a2722115c1650afe0de43ac888910b61ddc41388a90956375c11586b7084e16544e986f9139d08ae58c89c5162607f6325849c820b16cc58781051662077c0fe84f311621dc46ee83790d860e3c22983530496093c52289cb08b61a64163810b04622bf20fec397152504162d98b310b66077c1d48b0f071e0a541bc86c319662d0c2fe83d9020a2bf434b84bf0a363f347f082c70c9607f41f88d710f122912082c6b7148a1be422d822b114e11244e540e5820a039456442058bf60682072c10501b216cc5ba820516761c5458d83c70eee22dc0728a08840b2f3c1028a1c8487151c12142058e2a039445881710709041606c80590b660414102825515d22b9456d8af508360a9e2bf80970eee22a46eb86e715de2b4425f81ab05462b0a150c46104a70a9c77c4205840a0a841298b3c86471bbc37486f10932158a129c57f06f22c7404b87771152375c5b9870f05de094a150c6cf040b0de4150857f02ca1d646fc8205140d0a862d982958eb22d1a082c0d900b216cc191810515d22b9456d857f03ae1ddc454841b1bae1be4577410586462aec19182950b662f9c38a8ab7157a134c2bf842703ae07dc42d877710ea22a44f78915020a1be456085fb0d0e375c43c83bd05421a64230812515850c8e2d98323167a2c741bc8b4b0afe05941e38df90eee22a46eb83bf0df2288a1dfc1650e6e2d8416e87f086cf0b8c1cb8ede86470de42d986fb06462c341a0cb3113fa2c7c21384d10ef10c8e38a81df06f20bb44ff89e5082a27ea176c2d91b022912156c715161e36044fc41cf953a0bfc5b34151877e3ca2092c0350c8a3bbc1038323068204940e7815102b109563ac8ac684a71fc45b04217972a046455041d387321352094c759163103ce16e82ac80b303642df8058815b38541f8405980b22cf402c8b3b00b20ec204ac3d90d661c642fe84d3084e0f1c42d8859104e21d4421848308fe085c0d7850d0a261b4c251863901e60bb4094879304a602b202cc1d316ea036402c81d316de1a04201873b0b662c745b485fd0e320f645a5857f03ae068404a885a83a7074c5b680d900b2074c56484030b660e145b383fb16362d2442d8427104e21d40f541d384720d9c02c80d906f216cc0e9875b168a15fc2198ef083a71d6c58b86b70df6074c1d48b4509a6075c42c8b2916c6145c1ec82dd04aa29320e9c379168a2d8c26983d90e2a11a450284f3089e074c705405980b22cf459d83b18eb62cda02cc0d900b22dd412f841b16de2c7434085b316960e7c17ec6fb165d016606c82fd00b206ee1f58b6c80b32b2437d85b31ea61c5458d87cd03e62d241c2828f03ee21641c98399141201641098b5f037604bc528438596360f1c5a442fd85fa0d9e3ad8ac485fb08e406c86fd06f21c5437d85b30eb62d14526841516510bd644f887b114a1cec269857f086d0bbe269816509b60f1a16cc371089d0ab608087c484fb17ec23842558e3206ec16c8faa81b3262c016c25516a6036401642558dee00b206cc0d90f45021643a884305dd00b601680851102095212dc1df06c9095601685d104b600b426b8255010609f455f425b810a17b401641559d6619142e481b903660e9c1d681030e72077c37d85a91fca1382042c02d04b617240428b5302aa2f545f98be307622fb417a82a38afe134c38783d91be20d6c42d88750e4e06ba0aac3cd010b00b412d85c9074e174437d808517aa2fcc5f18bc3174a133c0d3885b10b21ddc43a88431152055473e89df17da0f2c38c83d90a2e118453c851305b607fc089832b15610216016825b0b921bec00285d1055a0bf45eb896f17ca2f147a98ba717de1ab46f984270e320f6442d885906b6140441388751086148c23f821708c206bc28986d3044e03cc0948793010a0a8c05642fd84b61bec01685c90ba20e9c34082fd0796119c14842fd8d0200b42e485d108ea0a42177c3d108c10ab61d8802c84b70ab412d82ee855b2d5412d8255055a13e212dc6fd04b509f627f84ae84b70954016808316aa103c55f8b3f0746291c50082dd02ca37e439b42558b9200b64c5802d16ad059e5a987010c6d00b6244802d04fa059c20c825b05fa077c23383910a9a095217ec25b005a136420c425b805a106413e816704b2096c27883d5057a095627381030e7a2ccc59f8a47152a2d3c15884d305b62804226839b04a9096e20c808702b611d41c242578d16079c2e587d30c620b0475e84ec8343109c7228096805b00b438082fc805b059c0b7827d005a39a40d08b5306ce095c37e839084af05bc73481a116a61a5c12d83671f86171c2a6825686cf096c0b78e6903422d4c12c85c709fa040c12b402d83be00b212bca0116662c4454a82ff169d00b60b3816f0b8e09f439e8419005a) (ReplayFast.packedGroup 6 0x1a5c25f8eef1686021454982ff13fe07bc1c88046810b1a5c25f8eef16861bec0f98b21099e02146eb86f9168102161ec88a7010a22920a8c6b7148a041439d8afd0b261a34211845b114e227c4138dd109e60544549839b13fe05862ca815f872238f20a8cafd084605441c8808b1396026437d831482a3209c49386990b2a04944ff8b4307b212ec152848282671be458941198e7e1acc05441158742096a082c37f0b662912067c6bd0cf6033c31440ff8e2e041206bc52505e5002606c85bd0011024e3af8b2880b3024c50340118ee62d02004c0d90b7e002402c80d90232004456d8ae515ba16cc57485791be6216441b86f715ea107408081df147500460048abb01b20164004811901ae1bdc0088ab901fe1d4c42d8875158a04542d084bf0e06394c37f824907160a0c28d86e50d7a18c42d741158ea6216441b86ff0e0615e42688115083a04045198ea3146d04565678a3902a22bb207fc5790e7a2b5448c891715ae149407f85a10e06394c37f8a3506da0924080809105e610740e2842b085220cc41e82df05c20b6c3b688150f6e1e9c20581a50266045207fcacd1d461bfc56940d78232002402c80d90dee035c56d8af515ca2b7429285b315d2109c2bc82f302021c0c51d40d78012016437b875f158d01e634282c3049a09ca008c5b31579002606c85bf00b2036408c87030b661bdc0048079173e2edc5f08bd114de184c0f485790ad2040442c88370fc613a439281f8801316cc37b800901fe2c7c598816509a215a452180110e162ce2008c37109b5002600885b30dee00245208a4502ca15e4444816110b2210c2178a4f07920f4c1ec8dcf1495002638a8011001216cc37b874106e20b740c284cf032e2c3c5a28b470a4a057c37f879f16820e2c00780d682bf15ac2d084cf168e2bf4292815f0dfe2d020e2c5250f8a300479d8c1a832f1c540b2857909e906161b8871516160bbc5904095849e13ea004c011012a16cc37b8079173e2edc5f08bd114de1ab409181e902ca15a42138aaf0e1a00245ef855513b501e60c2807914a61d041b88b4b02ca109c2bc832301e62dca0c2ca6917962f045cc810986e20a5a04ac0110b661bdc0c281090dee1aac0cb81e102ca15a421385790012041c1cb875f126e274c54d80950aaa2d920cbc75f1655061637b82f481ff2e4452f8b9d01fe2e6a0b0c485161628fc58781c5161905765858a3f138a2bdc3b98b1282331c0402c41098ebe2ce206bc2770aaa2d0a008c7010b66004450589fb13fe035c0ef89e481af27e43a986f709a215e40b282e706e20b7424c870b032d00462d9870100222cbc06b86f70e06394c1b68079054e2dca03ccb9f00f22e8a06bcb2f04a20ba45848b4b02ca042416e87fe80f32ebc531870f03d100462d980d70e02004403c87031ca60db41a0871505d901e637b85a1162e12fc3cf87030dfe0db41c5824901a60a0c28d86e50d7a0d2c20b90370ca201e411d85f9036632f4028821705f615e42278a6081ff1c2c0f440118b661c0400886ff01fe04642bc858f170e1c5416c81df14ad046608c857d15f104661cc8b7f17622eec0fd84f281ff129c2bc858f16ed004638085b300220dc437f811901fe1efc1cc8715099e13cc0fb88b515fa09b45a040ff8dee03fa08cc703147d004608c82ad068200441cc87151de20b6437b870314e904661cc8251030a04645be8bb1084605941498dbc82330e647788b2081ff0e64159818506a6059414981f680231c2c08c8399099e074c29284f302c2057445988b1106e210c272841d09be0f24205851105ca03fc1eb8010830b0e645c9822b1721035e38085b3030a1bdc06b81d5143628a450f8a150e1e07a438189e883ab1bdc1474197942e279c38a83e481af035c0cb86f7057e2dca06bc6f703aa08140b28579032e035a102c6f703c31d7c5a341d58dee0acc2498d81032f0db472941858b661c0437b8185051e286c5068a29143e285438781e91d4627a43838a22830b08d4128818503aa2c2434183710e821bfc25c857d03c20f140cb870314fd07865cc8bb7040a2f220c2c33506e20d24341837107321bfc104818502ca0f9a0c2c58f0d060e641b38423093e06143af84f3179906161cc88b51162207c0f08ddd08aa1bc40c28dd284130e641a98165084a15f410483010bf62eca1a9c70314cd0d261cc834915fa2bdc57d87c309a20d721a4c70314a9035e3af80d6866b0e6412883490d060d4c24983670ebe2f3419a871509e6133c378879a86cf1d7c5d0435382ca10942be832304110d261a4835302ca1d7c2bc80d78732094418080d717390d4e3af8b8a86931d7c5c141d584a22c243418b4b165e05940ea42ad855a2c3217ac75f16310afe58e8703054f2cf45a58a53052f1c3c177428f8ebe281a138c5bd01b109765ba8e970f9a2cec5048301169108ae0b2830080b303642de8058828f117c58f41058e162aaa072c7150e322da202cc0d90b7e016406c85b301ca04140a38b7483fb373c12e8f24828f051c56440a987b217f42698df10a02068442d80a9049621d41ce82be828f2d240a38b3b02ca0a3a0a3cb4907522cec0b286c316361adc21383c710b6217c3bb882710ea39ec2ca89d50692093c24b835916be1bc42968271188e2d9c583836f028d04162d9810503fa2ba45728adb0afe)))) (q (q (q (ReplayFast.packedGroup 6 0x4943a9885b08fa01645ad82b91409016603c8058824b08b45948a4113f60d84592411d85ea2c5a08ac0cd036617c47cd836a81af035c3e18af8818f1104008815d0a3215f405c80c70652044e26984d1163d041e3a5804681af2be451e8afb15fa2c14080851901ad03fe5ae8145088e2cd205cc9d31392271c05c80d68023272c52280111641033e5928a41048227ea063ca4d166e2d145948b79018e2daa05cc9bd0202271a05bcb1d14a62cf45a584270e021bdc5978b730af2031a055c0ab016e064c0be8c3a816f34540bc8c568157341c69b81871881028e05180ab031e05f464f40ab88f63362051cd091a7e060c65640938126336469f818b18c1024e051818f032630aa043c5d5037205a2042c093165501ae19583251ff60c1a023c0d90b7a002a01ec1e1168900d638a80fe802b2a7c38e801480570dfc529401594a618bc5b0400b81b216fc0558b7503be02ac04280090016036400a8b3b074a156401a857d00560e440238b06805707bc24e82c71ade087c05b904d087e0ffc01581c2806b0e9458d84270d6e025c42d882702c100560558b3b0156021401e80850156002400583a502be1c5426987a10e7e2c6c21386b7012e216c42c8a510376209c43a8b6d127e005458380350d923e2c1ab820f043100d65b38c4703d500565b6806b07a6311c6e786f9153a18bc5af400b8156021400480d900162dd405c8015167628242be8087006a2c6a04ec4bf0cee098404e40c5897e05b415e8677013b3e6c7ea851a806b109c26989d5160e12fc04e84f3010200d408a885b05ed027621384d30e7e22d445882b902e22d7c2b281ab02b604540e7401581722cec1d984d30e2a005404e40b98dfa06ea00ac3cb07aa0e4c0ad8106801702ac5ba80ab167602ac042800901b2002c0628a0909a62c6c21380cf0722005401a808110b60bdc2a64015872215f42698b1b160e109c27988b102e2159405c815b030e06242a68a9d05fe2d9c49f86bd002a146c7e683ef048a07443888c44819f15f458d8b07097e1a5c2b58259019e020412c857d09a62c6c58384bf084e15ac27988b102e215940ad8a9d05fe2d9c35e81ab0a3624fc089836905060922089c6bd002a146c165807b03a2090a067c4270e2a134c1d082bd02b630c42b2851f10b2210c730850d0226311c49f8125039903160058715010a134c055800901b2031404ecb1b012e07dc42d8a09006b21d441384270e7e24fc4ea8081013a0ae401a8b5f035614cc1f78206818f040406b40c59636282404b885f0f6e216c43a88271d561c5426981f707261ddc42c84270d3209641d985590e7e24fc528808102da3b5415e836d02b605ac04e86bd1c2608641088357160e033c318864116be1a2424a8f0f0c0a180c15282eb0902112c0d1409d96ce311c150400b810a02ac005803d837615e41c4400b810a02ac1d9873f00160274213809710b633a41688b6d072211f450480bb13aa01e401e8c05023902760558b1a80171c5404284d301560ecc0048259163607dc52881bb00160af4040ca0907362a72005c09710be1edc42c883710b6109c38a84d303ee1cfc0ad839304c628245b68ed506da031437d8b2d02023ca427481a3033e149c29180c703961eec7478807013a002c04084cb07850316413849f09020a9426586f916bd02ae0ef800901560e940af80d90012021405580c5167a0e942bf8559163a109c0eb885b0eee209c454812904be1b0c0f78595093a0b1c6b7821f0cae1acc05b904d087e3a1c54083ff005619047e8412983ae1ddc454885b104e109c2bf81290b2a127432b86b30c8a3a1c540412983ae1ddc454857f14a63a1c3408b6e818b002405583a5010a057c00483a501b2031421386b70252290c1d881ef0b2a2bec099c8230ee2116a094c6b7084e0e942bf81d710b61ddc3ad8827115216540c28238818b0364586815103de28fc2648af68157077c042812902662cf406c8a53163a02ac1bf86e7161212fc1bf857f03ae1ddc4548dd716c22dcc0d582a316d102ae2bf81d70eee22a4743865706fe1b9c6eb8eed048e216c43a8827084e1b4438f8b09097e3bbc0558a2507b206bc230850108fe089c062840681571c7c2bf81d70eee22a4743865706fe375c42d8875104e1b9c36880ab0df22fd2055c42707b206bc2308ef908fe089c0558406826702140948b3d14a615fc58e81d70eee22a4743825f0df21e02094c085001203640cb8129161a290c1bf875916721bec58f839f0d0e1be459a41298afe134c38a87590252075c0fb885b104e21d4099879913ca24041cd8a2b03a604940828a4a83a719cc34c86c68267075c3bb88a910b621d4413857f06fe116c7438dd70cfa0d4425f81d31dde1be409941d3940e2d740d5810516c904ce5ac83d908c2094c5014129947e1c54269873f06fe1b9c09489f915ee12fc34b8eef162a074c54683a10df604cc1b28b0b04b2056c19b89c483a71ae41cd82db1dd617da099c37f0afe0af40ad855f0eee22a46eb8132832f02141d8857f02a2075c3bb875b047222a40c2ca4d1d0e1a1c1aa41518eb62c5a082c3d90541021606c80850b662d22081c4bf0d2e11ca042c1df01b21b3c00480d90eb616cc5878295148a2cc45a2808507260e941d084f313fe2a4c45882ff0ee22d0c22d810315f9021638a810502a2) (ReplayFast.packedGroup 6 0x1d9c5268a4f051a0552045c013004e28fa042c165100639fc39b406f844a37ca013c013004e002c59d806f0ece2ce2037c02716760dfc009800b0b160074586805516621da459b8eb30df20e9c1d78b35157609f44fe40558b920072013c0130016021400e802700aa0f8456482dd0b9201e45a483850f9a134c42f87d71cf60e4c39b83591cfa282432f8b670d9a046202ac3a70b9239f403c8b49188e2d9c38c806e804f021400e80130016162c1bf87690ece024402a8019158e17b454d871d004e01762e48b4680ab162c3b4809106fe020c2e4808b072601740eb885f0eee39ec45480551bae1be4560405d93fe2af437c805d0d0e2d02048c3a70b92022e73e8eb30eae2d145b186a700771c6401d408580262c6c1bf80130016162c00e87690ece2c5c58c85ed1d661be454685c9074e2c4c38e82db161e095455b401d803a2944009800b003a1d74529406f8d66023a02bc573012d00ee1ec808e803b004c00585d30832004c00585d307c601bc1c783e1007602143ae8b1b16762b245b38bdd07f61adc04082d9165a28240458b070d2e015c2b585dd00f210c400e80ad1a85015e59d808f00ae2d22045c8950b82208c318881b093a379c4ea408587c22c7459e8b7515962da4072858b07b20214040802716122cbc5a5869700af166c44c8dba8077174c1f185ad07a600ec3ae8b3b0e2a024201dc5ad07a619141f08b1d167a25145ba8acb0cc6162c6eb88a7114a227c413883710f637ac16b880300762d2c4eb849d00ad01be009800b00de022c3ae8b3b17ba0fec048c0810711023e213809706b6216c2ef8fae811701bc009800b163a00ac59e8b7516d203942c583d901022cbc0428b090df22d846eb889f10f6075c7d48b4a810b04cc44a406f8026002c2e983e30b5a0f4c37d843500de1d7459d8b2d0e2a020616b88351bd901be009800b00562cf45ba86631bae229441b82d705f9015e5058acb00ae0b742474057963a282c59786bb08ee39a4584403581022dd2009c5d1002500565498a8506e2009a009c01304e2005459e87611671005613880130442174c20c86950d82005401a87610e2a293c4e985c7168e015c58287010b962cac31882d710723aac27686ff16b9015e269857306f6221c04c81e310b6217c24d85e508fa1edc37181a505820fcc137866905d603ea01ac271002608842e984190d2a1b0400a89d716e6294c1bd85c71696015c58480af04961bfc01a405789a615cc294870f06f6221c04c81e310b6216442f849b0bca11f443387b70dc61b7c0d282c10c6209bc178872e806b275c529825716c100ce7a281c91461005600a86c1002609c42e9841900661d845278b390e2a171c5a38057085a3e94728803480af1c543b085d308322c14443877700ae0e4c2ea8ac705b20e5c50380b5153500d656382d9140d00ce009827116e6294c59e80210e1e184456583710b8e2d2c013c57309a6059426d88c2802b004c1108270802709c400a8013004e1b04259806f0eba1f4c2e58035058218c401986f716be2b2452882d313a900ce2e5864f09661a5c77786c10fa600cc216808f059d01be00980270d2e12cc00a82710dee1d743e98eef14a22cec16380e514120b640378ac880f3162c2b98b4880df1b0442b40358d260e02009c6f704e200542e38013006a01bc05d875d09422b244ea885f0f9a0b7404a406f81760e443ae85d3038e16a45a48b070942275404c877718d6015c1c9808a802709c400a80270b8e004c037407587c228c41bc8a5080df0e3c13885d3038e1b043ae8c811592029c085825c80270ad412c86990b8e1b0403783a10cf61ec44568c81096a004c03d83e880df1d745a484a10102116201ac75d14a1009e37b82710ba60f8a00ac5c7004e09c459e8b4b0dee134c2b9873f13ae294c1c88b751dda229444f887b0cc6230c2ff815b02ca00542a68aca804f1bdc0138034807b05d40938324806b09c420d8b751596294c59e858b05ba171c5a58165118637e43bb83591152110a013c6f7004e00ae0158b74804f09c42e382590ba62dd459e8b4b0dce2c240578708801f011c004836d01b216cc1388087016e1cf408386ff004e1a5438086f7001e00f435b842700b212fc04e824900ea044c03780c505620dac03c8035072615e43aa8b25088a27ea037c05300de30c203cc09d018a0dac01a839303ed01d64e385790171016621386b70e7a035c2be80b90d22016458f8a41164a0acc59580cf09a6025c2fd83a50d8602a442c8b2710860fd40fe8a8e80b30264348857d084e1d4c42d8859103e20dc254813901fd00f637b87010dfe2c3451f8b19094e27140ae8b13020214942bc82490d16079c179841d012219ac0f28838801f2c3c5988b4716422d040088525099e0274124800f16861af42378230804f011c0838271001203642d98087016e1c0437f85b306da009c0ad8ff70dee00f408e80590af2021202cc6b7084e01e47ed885b10b2217c41b87b7010a01d43af8059149e024478b4075949a2cdc2238b6a80b31cf43af8a4f16ba040418d84cb1866067c11e8265084100460088afc804f1bfc2d9873d06da1bdc06380d705620b4401e811d0d6e109c03c812500b215e43a9809110b604547fc8d3b021e02ac03a802704d609a413281f5180621e203cc9d30ebe274202cc4270e7a)) (q (ReplayFast.packedGroup 6 0x106034800b0b9a16e42e285cf00061ecc01080b1008201dc043863716a6293c5a38a9b1656020416d810100de178c5fd40778e02000a034c0030016173c2e285b90063173401887b300d2008202cc2e91595009e02c84cd00ee2d2c5058a53004e2b2a03bc761158e0e6450340698562059c35b80b10ec201a454d8319140d01a645881710ec22d1c3a983b680c71fd400585cd0b7217142e78393075201663d9805916a62afc5008b57097a2cfa02cc0590ec2293c5a38ac70ae6025202ccb4b1416294c56580591121013e37286e308221af41f640418e023fda018c0310e02021a01ec221024100c63d98277004202b42138761149e2b1c1578a9a8007000c0da81bd04f6002c00181ad036a16e42e7810d005711ac06740038006002c2e785b907c500a63bd83628007002c2dc8003001617142e680d70df600a42d3800500560384625807d035206cc39c851d0dba191469583ed19760d94012838f00ea013c031402b8016173406b8029000600ac1c8800d059a0b2c39c8159060a1472015c5c50df600142d385cf019e06440cc81b901120b1c0338ed5007a0522001c00b0b72000a00ac25f047206ea001c00b01ae1bec38f85cf0b8a17342d3800507c600a400181a9035a06cc13d800b0a0a01a40688d991a0a01046db40038016035c2e685cf07c600a437d85c5000a169c00181b9036a06dc015800d071e0e4439c83f902b203e46b7864f0c8a086c18280510126029c06f8a010bca178c00a402b8016035c37d85c5000a169c00181b9036e06d42e685cf07c600a438f850500ce00c403b8075017611d401580f91ade1d7401a40779b323414020c22f0081000e00580d70b9a173c1f180290df6171400285a70e3e065405180cd061600341c7839104fe0a2c117873901ca193c1b281bd02b2147400180df060900a637d810d021e3cec69d80290e72147403b864507d903ae1e6811b16a1039682687d309ee08c206bc00b01a7173c20c40d180ea3ce405d40cf88260652066c4130199031e37286e10d82131a049c383081a024c114830f05090316062821481831a64060811f018b03ac10e40379a6e053467e8d531a9a31fc68780ed006e10040618e1e810b037404283c0818307740ec40679cde36da018ccd91a7e06346d54003814600fc185800b0a0a019c01880c1000502de0e082b101a502c63858717153500fe0a0803e808304d402040ab8156291a031cc6b00c6348a034cdab19b2060468d400780260cec2068383000e08a2020c30d00d100c6018804119f900c665c8d5319fa00c407b87a5022d000e11780b101a2002c2828003164624a452380b70202101467a40c18bc233d405cc1771a4d02de0e587bd109a0eec3bf40038162052c69f8cb91aa234dc6a98c7f045e00c42028002814f31fc6988cfd1a7e0c3c69b403f826212b409b8c94800700fc001408b8116029a058c0c1028602c204ec09d1a8d02d60ed82c5165d02c669e813b027e32da048c0911a8d02b652383ab16ae2c4459f8095157d02ae1b88abe81533484634817f19c5029e1ed8d44813b18f469040999a3e33840bf8c66812b109c106409199c6062c634408b811605ec0c68ca4811734340c08cb4810f1cb43a3407d80e601f200ec2e30039021606e80b11f41018e0bf8ce480c301c41014055999a314c0bf8d12805b3e3c0a9833e803b134c188401180c601841a68288801f1c6434e400b801e0044005802d003a01544408011003a002c02a85ed0e02051a02cce7f10050156008800b005a00443b08b3c803b002c008801d005b1bdc59c402785ba021200ec01d005a16fc0088b370ebe2cf200ec0110ed62cda00acdc719e2063c6a74011801e002c00e80110dee293c3b58a4d1d660e9c2f68701085d004600586f7004e007400780110ba6015416a8479010200541d38eb31012183c3b58b28802b11e40408015075a3acc3b58058802b11e4040834500290206595860f168d0056387801506660b6c6078c0d06ee2c840848ab880b32d14562810916d5009e2e4801d804e003c00e8a530ec2293a00ec01d00ab1c04005401d8022003c2e9800b00aa009c16a848700b2161416b88331ba2007438a876109e60204563839707320f4c1ec8a9b140e373c5b2401d82022b2c5b9874105ba0dc43e2801d038901665978761165501560078011001601642948055010e183c3b08b2e810f1d845a5405582de186c0b4876100a9016600780110016016402b8859106e0b5c37b8b2a80b30044007800b004e2dcc5958b4705ae05bc41c8833103e374427983930baa274c6f38d4b160901565978b0913ae0b5c75f8de6802733d46a9818b18e500460058701001e004c02c8b0f09a615cc39f8027163214a451f801100162c2c02a82d702022adc41982f310f6199c461856702b63c8454640598b92004202aca3f05ba12143a08b190a52174c58582d50b0a04040e280f3003b1d2c60a40118026003c2e980270f65003e00785bf01b1003e00e80110016003c37f80d91ca61c0400485b30026021c05b802701ae016406340278dee002a008c00b001e1bfc06c8e530e0200242d9808700210076005800f0dfe036472987010012004c043815c8017009c521802714a2004c005808b0b16009c00e8a4b0e320f643598055011e291200ec0130016009c00e85d30ed2) (ReplayFast.packedGroup 6 0x1bdc2f5800a804b002432585e70491007e00486f7097e007c398800b801617e200fc0090c9a193c39981d10092012c1934009867212fc260803d0206007c02381df0df6044437b879506121a5c36f86c30d4e19dc1608457036600a400481ad12f225fc195803f03fe392c3ec8ddd004a01044ca402599ba340c44880e8803f011c19c84bf098200f408180dd0d2e11b436f86c3003e1be40ef802505960cbc39c81531c9d009607380390a8a0f3c012905a803f12fc260803d0d2e11b437b8065003e1be41e7804d0085011e25f84c1007a1a5c23685f90a8a011c00f8342808f0ce425f803d0bf2152c2a4807b0982040c34b846d0a8a1be41e780251fa900f625f803c8087005c464404186e625ea01fc399132d00f637b800a80731ce413385f8806f173c06c402b8e3200aa01acdf3103201fa019c741101500c638085a1097e146c37f824906961b9435e905f082e009432880711bf900b638086951ca6168428d86ff08de0922015c3d90bfa1d042698427111a07c47dd882304a6196a011c0010e06008a009c5b9130d003e4cb800d93221d7c4c9400b8056008c00585971311002e2df8023132a008c015802d0062002c00684d10ad6004434b8eef0b7a260c4bf898f084e069c35b871310b61ddc0fb882711520e4c009829f12f216544bb400b8056008c0168031001a002c2de86971dde13442b5898f0bfa1c4c4c181a703ee0d7c42d8859104e21d442185b9084e17f41a784d10ad6261c1ec810508c2003c28983130a4e03bc05240318b3e2612017c6971ddd00b60118996805716fc2d985ab00461bec013c995001a265a011c5d30b72011a00bc5d3008d004e1cc897e8023002c4cb400782e6001a006c7591325002e4c8875b132900262e985b90011001e33981dd0189001603c83a28007077c000c0030016000407c83450dee001c002800b000203e4001806100a60d140d48d570b7217141c8803c8003000c0068735000a00cc1c5800d000e06d40dc81a90006355c00585cd0b72171400086f7007900061c5803900a602f4181849100e6018421c8cc9000201b406a83ed0dca3c941dc400d800e06dc0dc8003000a002c2e685b90b8a173c006834500223fec7fe8e370066016c013400d800a000c00585c5000e008c11f80390352355c2dc85cf001a3fec1c580330832024437f8701079e0f7405a832d0bc618dc65784e3165500367fe8052800f003400280070dee0e42003c00b00060034009803101f2001c2dc802d0539004e00680030e6a001c002800b0b72173c0018013071600cc14e80a9036206cc7c787750962038c02a80990dae177c26682bb16a1004e00680310005003600585b90006142c0058003001a001c009829d000a0e2a009c0031fca1c0401b4007801616e4001827500261bdc0058013000e00141c885b90df6033a009c00b0b72000c01b8017001a004a00bc157069a1c047724013800a0e2c0058005000e00dc38085b90b9e065407a808b00660f742ef809c801b03e41a24007800a000c7f2814f0f3a1bec1a64005802e1bdc017800b002e00ac0db81b5037206a40018d570b7217142e7803d06da0e3c00680f90df6169c002832107c635bc37c8007050216e42e781a90b8a1bec00285a7002606e419080f90b9a0fe43998d2b006a3a2c3e486870bc60a42003c0bf050a0304003403d83221bec2d3402f802e1bdc0158017036e06e4001800b0b7217142e7802f01f201847b586a508ba03f437d85a7000a0f8c42a8d6f1dba01445048a0b0eba2802017c017005606dc0dc81a90006355c00585b90b8a173c1c7807507c61bec6b785a7000a019c6a484cd0e6a178c6df4007881a001c18b8228802f00ac0db81b90006002c2e685b90b8a173c1a280f9002e0db4031803c802f002c2e785b900060d1407c802f083217342e286ff0256005c01e82c700b2009a017c00b0b8a00ac001834501f200e47fe8ffb037206d42e685b90b9e10e4035815700da0fb4313802f033600f2017c0030056002c2e785b903720d1407c8ffd036a171401c806b02ae3fec2e6806d07da106421c8f6b0c4e1a943a680b3010a013c01e402b801616e42e78003005e03e4015803f1f1e1dd437b80db01c60e3c0ce88c107c500fe0158003001616e4285402b801600bc07c803f00561bdc00585b90b9e00f4005802f01f200fc01585cd0b7217142e7804106da009c1d482b704261bfc1054041801616e400180410a7a00bc07c803f0b8a173c14e81950b4a11941ee805919910106005802f01f200fc380802b801616e42e7838f005500fe0018fe50e02000c7f286fb006f002c2dc80d2805f002c2dc8003005a000c01786f7068900be00585b9000600bc08681bd068a1bec13d80ce805f002c2e685b90b9e000c1a2804107c61bec01780cf019a02dc1c7402f8016000c02083450b7200bc37d80cf05060332017c003068a002c34c81bf008201843be82630b72171428288550df6033c20980cd000a0e3c0068287074a0be43998043007e0c2c36886e506ea031c1118463005e00dc7f7813d081202e2020c34500631bec7f240038006002c37b804103661fd401840639ade009a018c0030016173c2dc85c50dee01040d480308083010400580f90b9e16e4031805980b202aa013c0270f650166034876100b101a65278371158d))) (q (q (ReplayFast.packedGroup 5 0x1c5a4400b87c6001e0ef8001001625ea002c767000e001400785cf0ba2003427787fb0eee264c58c8b3900ae0172006c005001a00a2007c0050ece0ed2002c007003e003412887430df23acc2e883930b9e1724002801b001e0de43a28983131a261c35d803e80372a4c5a0898905c60f7a007c5cf0036003c546801d1305006e26286bb04fa109c54b8b3500660b8c38e84d30cb5003e2e785d11619001e3ae834f0e86106c14c834f001a05243ae8941153e007c3b382510e7613bc3fc87f71cf638c443a88ab000e2da435a82010e3609e4154861f00560aac04d822f018604d400d87ef001e0cf2003c0210ba61d0c35e831f000e1be45b08dd70ae23d9c1fb8b4a803f1da43ae8b6f002700343b48a990ba20e5458b81df149a3c2c3fd87770b9e172459b8b450ae2025a007c7ed05ba1ad412882010e3609e41548eeb0c3e00ac04d82ab063a08bc19880f1018614241fe85e8801b00343b485d30e860f8c0ef8a4d05ba0dcc0078b450ba20eb42f785cf162e39f43538b37004a2d8a007c00d0e86174c2e483e2801b1d742f680588017002c17386f70025002e1738001001600344c8400b801e2204173805105ce0004005898b05ce003c00f80010061007e000812312fa0eb4759876b1321003e17380010e3e007c005c5bf0015003638f801480171c0402d800f0b42394c02c800b0dee077c02a86ff09a200f43858003131a00bc1c3802d001900be4bd838b12fe00bc01a812f132202bc45984dd130625e41cc84c2807b1bdc02540138002264a007c1df001e00044c0400f80aa077c380803d0dfe1bdc000898d13263a8c009400b8e02016c37f805503be1bdc02f849b0002003c25f84b71302002c4c1405f80022632016c7011ca61684016405b8006261202cc003132d01560ef800100a716cc4c44051800225fa027c4a5009b1c6404785d7068d00560ef804b0ed6005436880cb000216fc007404b8006264a00ac6d101d616fc00a403f8bf600fa024c7691321011e3b38992808b1be44c640438eba262a002c5d3000901061bc8040806f16fc01b403f8e7e0682018c701130900b60168031097e0924073834b0192027a01ec001130900e60968ac4806b09fc7cd402f8dee1c0c01786d100020032017c7030002265a002c005053500ae38d81ec80531d9c54d402584a200aa00fc98b132e1d844c9401b8466011200bc00112f5002e2ba8034801316e42df8025003e0024326864f097e00bc37b80170e6212fc014801b03a2002a00dc01b00be231446d88cd11c2234c6fe82ff09ba25e2014c697085a1b043e9808d01423f52012c6fb004a00243258249097e) (ReplayFast.packedGroup 4 0x142df80230021001e1be8016800b00142e7800a800b006c06c800f0016036400d800701060012007c5d30032002c006c3a71db23acc007800d003a1da40098a04803b173c2df801f003a2cca00fc7570d9616fc588401d801a3acc2df8e7d1db2003c5a887410d02011c5a78251046e109c0b1400d8b7e00bc2e787570d96007c00e8eb3001a129400d400d9cfa00843ab86a7004a1724006402587b20132007c5c90076173c3ab86cb0d4e3b647598e7d0b7e00dc0078025006a3c840da8fab000200f4014402580420c2438d800d007e007c00e857b0065003e0168ac3001e00c401283d9009d00ee2e787570d961a9c7598e7d006e17243b48b45162e2cdc5b185710075011e5028769140100160028a04807300e44c54041808e00440208027008f011c0158049006d011e0208993006e1d9c015404192fe011c4bc8041131600140154047805601044c5875d0106265a020c009130200ac2dc898712fe077c02086e700a500e6023802a8067007c019803505920072003c0070071009e00380268023001c008403f800e0fea01ec007071900d60038a9c8067001c5044031800e2b62017c00716a900b60038ae28057001c4ca4029800e26da012c00715cd00860038b66803f001c58d401d800e2cea00dc00716d9003e0038af0801b)) (q (ReplayFast.packedGroup 2 0x1cec38a84d3130237d4373885906da39044be862f0089001e2d9800f0016002400689871312260437381df000d003e4c987590009003600285b900850016020800b000a265a005c04100160032000c1df000200e401385d3006d002e368800a800b2204002400980120012006c6d10021002e0068015000b) (ReplayFast.packedGroup 1 0x30056001402185b3000e00044c44007801a261a000c00b0082001c000897703be25ec12c8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27385 : (runProg 6 (evenMask 217) (s27385,get4 s27385 0) p27385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27385 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R (R Z5240 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1833 4),Z6153,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2576⟩,⟨⟨(R u1 Z181 1),Z3806,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1113,Z5411,Z1113,Z1113⟩,⟨(R Z2001 u47 47),Z6950,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2755 53)⟩,⟨⟨Z459,(R (R Z4264 u32 32) u96 96),Z459,Z459⟩,⟨(R u122 Z1329 122),(R (R Z5592 u32 32) u96 96),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u122 Z2182 122),Z7228,(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z658,(R (R (R Z4826 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1520,Z5665,Z1520,Z1520⟩,⟨Z2359,Z7579,Z2359,Z2359⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z5296,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6727,Z1871,Z1871⟩,Z2639⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1140,Z5454,Z1140,Z1140⟩,⟨Z2034,Z7058,Z2034,Z2034⟩,(R u117 Z2787 117)⟩,⟨⟨Z522,(R (R Z4432 u32 32) u96 96),Z522,Z522⟩,⟨Z1375,(R (R Z5609 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2243,Z7357,Z2243,Z2243⟩,(R u64 Z3058 64)⟩,⟨⟨Z676,(R Z4847 u78 78),Z676,Z676⟩,⟨(R u79 Z1591 79),Z5729,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2388,Z7663,Z2388,Z2388⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5342 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6781,Z1924,Z1924⟩,Z2693⟩,⟨⟨(R u4 Z339 4),(R Z3986 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z5515 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2072,Z7087,Z2072,Z2072⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z564 4),(R (R Z4465 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1430,(R (R Z5626 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2278,Z7445,Z2278,Z2278⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z752 79),(R (R Z5089 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,Z5767,Z1734,Z1734⟩,⟨(R u111 Z2438 111),Z7772,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z5365,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6835,Z1961,Z1961⟩,(R u53 Z2726 53)⟩,⟨⟨(R u68 Z377 68),(R Z4048 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),Z5556,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2149,Z7131,Z2149,Z2149⟩,(R Z2907 u128 128)⟩,⟨⟨Z607,Z4590,Z607,Z607⟩,⟨Z1481,(R (R Z5642 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2319 u47 47),Z7502,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u64 Z3270 64)⟩,⟨⟨Z869,Z5176,Z869,Z869⟩,⟨Z1790,Z5815,Z1790,Z1790⟩,Z2472,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5245 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1838 4),Z6493,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u122 Z2597 122)⟩,⟨⟨(R u65 Z206 65),Z3830,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,Z5428,Z1121,Z1121⟩,⟨Z2007,Z6976,Z2007,Z2007⟩,(R u53 Z2759 53)⟩,⟨⟨Z470,Z4282,Z470,Z470⟩,⟨Z1341,(R (R Z5597 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2204,Z7296,Z2204,Z2204⟩,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z662,(R (R (R Z4830 u32 32) u78 78) u96 96),Z662,Z662⟩,⟨Z1544,Z5680,Z1544,Z1544⟩,⟨Z2363,Z7633,Z2363,Z2363⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5311,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z6736,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R Z2660 u113 113) u123 123)⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1151,Z5476,Z1151,Z1151⟩,⟨Z2052,Z7066,Z2052,Z2052⟩,(R u53 Z2807 53)⟩,⟨⟨Z535,(R (R Z4441 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1392 u123 123),(R (R Z5613 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2248,Z7393,Z2248,Z2248⟩,(R u64 Z3070 64)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4865 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1596 79),Z5741,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2398 u78 78),Z7691,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R (R Z5346 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1935,Z6789,Z1935,Z1935⟩,Z2699⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,(R (R Z5519 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2079,Z7098,Z2079,Z2079⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z580 68),Z4474,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1444,(R (R Z5630 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2285,Z7449,Z2285,Z2285⟩,(R Z3183 u58 58)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5118 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7844,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,Z5381,Z1088,Z1088⟩,⟨Z1968,Z6843,Z1968,Z1968⟩,(R u53 Z2732 53)⟩,⟨⟨(R u1 Z389 1),Z4150,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,Z5565,Z1291,Z1291⟩,⟨(R Z2159 u58 58),Z7141,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z621 u15 15),Z4638,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5646 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7512,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,(R u64 Z3278 64)⟩,⟨⟨Z885,Z5207,Z885,Z885⟩,⟨Z1808,Z5839,Z1808,Z1808⟩,(R u111 Z2482 111),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5266,Z958,Z958⟩,⟨(R u68 Z1854 68),Z6517,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u122 Z2604 122)⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1125,(R (R Z5434 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2013,Z7005,Z2013,Z2013⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z492 u78 78),(R (R Z4318 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1351,(R (R Z5601 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2213,Z7307,Z2213,Z2213⟩,(R u57 Z3003 57)⟩,⟨⟨Z666,(R (R (R Z4834 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨(R (R Z1552 u78 78) u96 96),Z5708,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2367,Z7644,Z2367,Z2367⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5327 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6740,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2666⟩,⟨⟨Z304,Z3882,Z304,Z304⟩,⟨Z1172,Z5490,Z1172,Z1172⟩,⟨Z2058,Z7073,Z2058,Z2058⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z548 4),(R (R Z4446 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R (R Z5617 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2266,Z7419,Z2266,Z2266⟩,(R u122 Z3092 122)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4882 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1601 u96 96),Z5753,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2430 111),Z7708,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3730,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6814,Z1942,Z1942⟩,Z2716⟩,⟨⟨(R u4 Z353 4),(R Z4014 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),Z5531,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2089 57),Z7116,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2859⟩,⟨⟨(R u68 Z587 68),Z4538,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1448,(R (R Z5634 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2291,Z7475,Z2291,Z2291⟩,(R u64 Z3216 64)⟩,⟨⟨(R u79 Z793 79),(R (R Z5123 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1764,Z5795,Z1764,Z1764⟩,(R u111 (R u79 Z2447 79) 111),Z3530⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,Z5391,Z1098,Z1098⟩,⟨Z1973,Z6859,Z1973,Z1973⟩,(R u117 Z2740 117)⟩,⟨⟨(R u1 Z402 1),(R (R Z4202 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1302,Z5582,Z1302,Z1302⟩,⟨(R u122 Z2174 122),Z7158,(R u122 Z2174 122),(R u122 Z2174 122)⟩,(R u57 Z2927 57)⟩,⟨⟨Z644,Z4682,Z644,Z644⟩,⟨Z1506,(R (R Z5650 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2351,Z7524,Z2351,Z2351⟩,Z3331⟩,⟨⟨Z901,Z5224,Z901,Z901⟩,⟨Z1816,Z5846,Z1816,Z1816⟩,(R u111 Z2489 111),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5283,Z967,Z967⟩,⟨(R u68 Z1862 68),Z6623,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2622⟩,⟨⟨Z248,Z3861,Z248,Z248⟩,⟨Z1129,(R (R Z5439 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2026,Z7049,Z2026,Z2026⟩,(R u117 Z2783 117)⟩,⟨⟨Z517,Z4379,Z517,Z517⟩,⟨Z1363,(R (R Z5605 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2224,Z7344,Z2224,Z2224⟩,(R u57 Z3013 57)⟩,⟨⟨Z670,(R Z4839 u78 78),Z670,Z670⟩,⟨Z1568,Z5716,Z1568,Z1568⟩,⟨Z2377,Z7648,Z2377,Z2377⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z5337,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6764,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2673⟩,⟨⟨(R u79 Z327 79),Z3886,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1178,(R (R Z5511 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2065,Z7078,Z2065,Z2065⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z557 4),(R (R Z4458 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1418,(R (R Z5622 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2271,Z7435,Z2271,Z2271⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4902 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u65 Z1698 65),Z5761,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7744,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z5356,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1950,Z6827,Z1950,Z1950⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z367 68),(R Z4026 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1234 u96 96),Z5540,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2136,Z7124,Z2136,Z2136⟩,Z2895⟩,⟨⟨Z595,Z4566,Z595,Z595⟩,⟨Z1472,(R (R Z5638 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2295,Z7490,Z2295,Z2295⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z840 65),Z5132,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,Z2467,Z3538⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3799,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1104,Z5399,Z1104,Z1104⟩,⟨Z1977,Z6904,Z1977,Z1977⟩,(R u117 Z2751 117)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4238,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1312 u58 58),(R (R Z5588 u32 32) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u122 Z2178 122),Z7168,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z654,(R (R (R Z4771 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1510,Z5659,Z1510,Z1510⟩,⟨Z2355,Z7568,Z2355,Z2355⟩,Z3341⟩,⟨⟨Z914,(R (R Z5236 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5861,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2506 u128 128),Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,(R (R Z5241 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1834 4),Z6385,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2581 u58 58)⟩,⟨⟨(R u1 Z186 1),Z3808,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,Z5416,Z1116,Z1116⟩,⟨(R Z2003 u47 47),Z6961,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2756 53)⟩,⟨⟨Z461,Z4266,Z461,Z461⟩,⟨(R u122 Z1330 122),(R (R Z5594 u32 32) u96 96),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R Z2184 u105 105),Z7248,(R Z2184 u105 105),(R Z2184 u105 105)⟩,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z659,(R (R (R Z4827 u32 32) u78 78) u96 96),Z659,Z659⟩,⟨Z1531,Z5669,Z1531,Z1531⟩,⟨Z2360,Z7580,Z2360,Z2360⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z5302,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6732,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2646⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1141,Z5462,Z1141,Z1141⟩,⟨Z2036,Z7060,Z2036,Z2036⟩,(R u117 Z2788 117)⟩,⟨⟨Z523,(R (R Z4434 u32 32) u96 96),Z523,Z523⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z5610 u32 32) u96 96),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2244,Z7358,Z2244,Z2244⟩,(R u64 Z3059 64)⟩,⟨⟨Z677,(R Z4848 u78 78),Z677,Z677⟩,⟨Z1592,Z5731,Z1592,Z1592⟩,⟨Z2395,Z7683,Z2395,Z2395⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,Z6782,Z1929,Z1929⟩,Z2694⟩,⟨⟨(R u4 Z340 4),(R Z3988 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,(R (R Z5516 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2073,Z7090,Z2073,Z2073⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z566 4),(R (R Z4466 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1441 u96 96),(R (R Z5627 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2279,Z7446,Z2279,Z2279⟩,Z3158⟩,⟨⟨Z773,(R (R Z5102 u32 32) u96 96),Z773,Z773⟩,⟨Z1735,Z5770,Z1735,Z1735⟩,⟨(R u111 Z2439 111),Z7792,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,Z5372,Z1076,Z1076⟩,⟨Z1963,Z6839,Z1963,Z1963⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z378 68),Z4122,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5557,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z7132,Z2151,Z2151⟩,(R Z2909 u128 128)⟩,⟨⟨Z608,Z4606,Z608,Z608⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5643 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2320,Z7503,Z2320,Z2320⟩,(R u64 Z3272 64)⟩,⟨⟨Z877,Z5191,Z877,Z877⟩,⟨Z1797,Z5819,Z1797,Z1797⟩,(R u64 Z2473 64),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R (R Z5246 u32 32) u96 96),Z948,Z948⟩,⟨(R u68 Z1848 68),Z6497,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u122 Z2600 122)⟩,⟨⟨(R u65 Z207 65),Z3833,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,Z5429,Z1122,Z1122⟩,⟨(R u111 Z2008 111),Z6978,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u53 Z2760 53)⟩,⟨⟨Z476,Z4290,Z476,Z476⟩,⟨Z1344,(R (R Z5598 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2209,Z7297,Z2209,Z2209⟩,(R u57 Z3000 57)⟩,⟨⟨Z663,(R (R (R Z4831 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨(R (R Z1547 u78 78) u96 96),Z5684,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2364,Z7638,Z2364,Z2364⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z5314 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z6737,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R Z2661 u113 113) u123 123)⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1155,Z5478,Z1155,Z1155⟩,⟨Z2053,Z7070,Z2053,Z2053⟩,(R u53 Z2808 53)⟩,⟨⟨(R u79 Z538 79),(R (R Z4442 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5614 u32 32) u96 96),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2254,Z7398,Z2254,Z2254⟩,(R u64 Z3071 64)⟩,⟨⟨(R u79 Z736 79),(R Z4866 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1597,Z5745,Z1597,Z1597⟩,⟨(R Z2399 u78 78),Z7693,(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z5347 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1937,Z6793,Z1937,Z1937⟩,Z2703⟩,⟨⟨(R u4 Z347 4),(R Z4002 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,(R (R Z5520 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2081,Z7103,Z2081,Z2081⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1445 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2287,Z7457,Z2287,Z2287⟩,(R u122 Z3203 122)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5119 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1760,Z5787,Z1760,Z1760⟩,(R u111 Z2444 111),Z3503⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3782,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1092,Z5384,Z1092,Z1092⟩,⟨Z1970,Z6844,Z1970,Z1970⟩,(R u53 Z2735 53)⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,Z5568,Z1296,Z1296⟩,⟨(R Z2161 u58 58),Z7147,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u79 Z637 79),Z4658,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5647 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2348,Z7514,Z2348,Z2348⟩,(R u64 Z3281 64)⟩,⟨⟨Z888,(R (R Z5209 u32 32) u96 96),Z888,Z888⟩,⟨Z1813,Z5841,Z1813,Z1813⟩,(R u111 Z2484 111),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5267,Z961,Z961⟩,⟨(R u68 Z1857 68),Z6519,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u122 Z2606 122)⟩,⟨⟨Z237,Z3840,Z237,Z237⟩,⟨Z1126,(R (R Z5435 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u111 Z2014 111),Z7027,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u117 Z2780 117)⟩,⟨⟨Z493,(R (R Z4370 u32 32) u96 96),Z493,Z493⟩,⟨Z1352,(R (R Z5602 u32 32) u96 96),Z1352,Z1352⟩,⟨(R Z2215 u47 47),Z7333,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3010 57)⟩,⟨⟨Z667,(R (R (R Z4835 u32 32) u78 78) u96 96),Z667,Z667⟩,⟨Z1553,Z5709,Z1553,Z1553⟩,⟨Z2368,Z7645,Z2368,Z2368⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z5328,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6744,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2667⟩,⟨⟨(R Z306 u15 15),Z3883,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1174,Z5494,Z1174,Z1174⟩,⟨Z2059,Z7074,Z2059,Z2059⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z551 4),(R (R Z4450 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R (R Z5618 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2267,Z7424,Z2267,Z2267⟩,(R u122 Z3093 122)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4887 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1659,Z5755,Z1659,Z1659⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7719,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1945,Z6819,Z1945,Z1945⟩,Z2717⟩,⟨⟨(R u68 Z361 68),(R Z4016 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1231,Z5536,Z1231,Z1231⟩,⟨(R u57 Z2095 57),Z7119,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2871⟩,⟨⟨(R u68 Z589 68),Z4540,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R (R Z5635 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2292,Z7479,Z2292,Z2292⟩,(R u64 Z3218 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,Z2454,Z3531⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1100,Z5393,Z1100,Z1100⟩,⟨Z1974,Z6874,Z1974,Z1974⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z415 65),Z4206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z5584,Z1305,Z1305⟩,⟨Z2175,Z7159,Z2175,Z2175⟩,(R u57 Z2928 57)⟩,⟨⟨Z645,Z4714,Z645,Z645⟩,⟨Z1507,(R (R Z5651 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2352,Z7535,Z2352,Z2352⟩,Z3333⟩,⟨⟨Z908,Z5232,Z908,Z908⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,Z2491,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,Z5284,Z968,Z968⟩,⟨(R u68 Z1863 68),Z6673,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2623⟩,⟨⟨Z250,Z3866,Z250,Z250⟩,⟨Z1134,(R (R Z5440 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2030,Z7053,Z2030,Z2030⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z518 u15 15),(R (R Z4422 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1365,(R (R Z5606 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u111 Z2233 111),Z7349,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 Z3014 57)⟩,⟨⟨Z671,(R Z4841 u78 78),Z671,Z671⟩,⟨Z1571,Z5717,Z1571,Z1571⟩,⟨Z2379,Z7650,Z2379,Z2379⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6767,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2677⟩,⟨⟨Z330,(R Z3978 u78 78),Z330,Z330⟩,⟨Z1179,(R (R Z5512 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2066,Z7080,Z2066,Z2066⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z560 4),(R (R Z4460 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2274,Z7436,Z2274,Z2274⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z5060 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨(R u111 Z2435 111),Z7750,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z5357,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z6829,Z1952,Z1952⟩,(R u53 Z2723 53)⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),Z5541,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z7126,Z2140,Z2140⟩,Z2901⟩,⟨⟨Z599,Z4574,Z599,Z599⟩,⟨Z1473,(R (R Z5639 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2300,Z7491,Z2300,Z2300⟩,(R u64 Z3266 64)⟩,⟨⟨(R u65 Z843 65),Z5164,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5805,Z1787,Z1787⟩,Z2469,Z3540⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3801,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,Z5401,Z1105,Z1105⟩,⟨Z1984,Z6934,Z1984,Z1984⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z446,Z4242,Z446,Z446⟩,⟨(R Z1313 u58 58),(R (R Z5589 u32 32) u96 96),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u122 Z2179 122),Z7197,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z655,(R (R (R Z4786 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1517,Z5661,Z1517,Z1517⟩,⟨Z2356,Z7574,Z2356,Z2356⟩,Z3351⟩,⟨⟨Z915,(R (R Z5237 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1827 4),Z6109,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z2512 53) 57),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R Z5243 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1836 4),Z6453,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2582 u58 58)⟩,⟨⟨(R u1 Z187 1),Z3809,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1118,(R (R Z5418 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2004,Z6967,Z2004,Z2004⟩,(R u53 Z2757 53)⟩,⟨⟨Z462,Z4274,Z462,Z462⟩,⟨(R u122 Z1334 122),(R (R Z5595 u32 32) u96 96),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2189,Z7253,Z2189,Z2189⟩,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z660,(R (R (R Z4828 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨Z1533,Z5670,Z1533,Z1533⟩,⟨Z2361,Z7586,Z2361,Z2361⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z5306,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6733,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2649⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1143,Z5468,Z1143,Z1143⟩,⟨Z2038,Z7062,Z2038,Z2038⟩,(R u117 Z2789 117)⟩,⟨⟨(R u79 Z525 79),(R (R Z4438 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z5611 u32 32) u96 96),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2245,Z7384,Z2245,Z2245⟩,Z3062⟩,⟨⟨Z678,(R Z4860 u78 78),Z678,Z678⟩,⟨(R u79 Z1593 79),Z5734,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2396 u78 78),Z7688,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z6783,Z1931,Z1931⟩,Z2697⟩,⟨⟨(R u4 Z341 4),(R Z3992 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,Z7091,Z2076,Z2076⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z574 68),(R (R Z4467 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1442 u96 96),(R (R Z5628 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2280,Z7447,Z2280,Z2280⟩,(R u64 Z3173 64)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5116 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1736,Z5772,Z1736,Z1736⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7810,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1079,Z5373,Z1079,Z1079⟩,⟨Z1965,Z6840,Z1965,Z1965⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z379 68),Z4126,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),Z5558,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2154,Z7133,Z2154,Z2154⟩,(R Z2910 u128 128)⟩,⟨⟨Z609,Z4610,Z609,Z609⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5644 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2321 u47 47),Z7508,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u64 Z3275 64)⟩,⟨⟨Z879,(R (R Z5195 u32 32) u96 96),Z879,Z879⟩,⟨Z1803,Z5821,Z1803,Z1803⟩,(R u64 Z2474 64),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z5257,Z952,Z952⟩,⟨(R u68 Z1851 68),Z6513,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u122 Z2601 122)⟩,⟨⟨(R u65 Z208 65),Z3835,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R (R Z5432 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2010,Z6980,Z2010,Z2010⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z487 u78 78),Z4298,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,(R (R Z5599 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2210 u47 47),Z7301,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3001 57)⟩,⟨⟨Z664,(R (R (R Z4832 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨(R Z1548 u96 96),Z5685,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2365,Z7639,Z2365,Z2365⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z5319,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6738,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2663 u113 113) u123 123)⟩,⟨⟨(R Z302 u15 15),Z3880,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,Z5479,Z1156,Z1156⟩,⟨Z2055,Z7071,Z2055,Z2055⟩,(R u53 Z2809 53)⟩,⟨⟨Z543,(R (R Z4443 u32 32) u96 96),Z543,Z543⟩,⟨Z1394,(R (R Z5615 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2259,Z7401,Z2259,Z2259⟩,Z3072⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4876 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1598 79),Z5746,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 Z2428 111),Z7695,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5348 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,Z6795,Z1939,Z1939⟩,Z2709⟩,⟨⟨(R u4 Z351 4),(R Z4008 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,Z5521,Z1224,Z1224⟩,⟨Z2082,Z7108,Z2082,Z2082⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z583 68),Z4498,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1446 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2289,Z7464,Z2289,Z2289⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z784 u32 32),(R (R Z5120 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1761,Z5793,Z1761,Z1761⟩,(R u111 (R u79 Z2445 79) 111),Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3783,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1095,Z5387,Z1095,Z1095⟩,⟨Z1971,Z6848,Z1971,Z1971⟩,(R u53 Z2736 53)⟩,⟨⟨(R u1 Z398 1),Z4178,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5574,Z1299,Z1299⟩,⟨(R Z2162 u58 58),Z7148,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u79 Z639 79),Z4662,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1500,(R (R Z5648 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2349,Z7517,Z2349,Z2349⟩,Z3319⟩,⟨⟨Z890,Z5220,Z890,Z890⟩,⟨Z1814,Z5843,Z1814,Z1814⟩,(R u111 Z2485 111),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z5276,Z964,Z964⟩,⟨(R u68 Z1859 68),Z6549,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2609 u113 113)⟩,⟨⟨Z242,Z3854,Z242,Z242⟩,⟨Z1127,(R (R Z5436 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u111 Z2020 111),Z7038,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u117 Z2781 117)⟩,⟨⟨(R Z514 u15 15),(R (R Z4372 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1353,(R (R Z5603 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2220 111),Z7339,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 Z3011 57)⟩,⟨⟨Z668,(R (R (R Z4836 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨Z1564,Z5714,Z1564,Z1564⟩,⟨Z2375,Z7646,Z2375,Z2375⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5329,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2668⟩,⟨⟨(R u79 Z315 79),Z3884,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1176,Z5501,Z1176,Z1176⟩,⟨Z2062,Z7076,Z2062,Z2062⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z554 4),(R (R Z4454 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,(R (R Z5619 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2268,Z7428,Z2268,Z2268⟩,(R u122 Z3094 122)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4896 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u1 Z1663 1),Z5758,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2432 111),Z7723,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),Z5353,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1948,Z6821,Z1948,Z1948⟩,Z2718⟩,⟨⟨(R u68 Z365 68),(R Z4018 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1232 u96 96),Z5538,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2100 57),Z7120,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u68 Z590 68),Z4558,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R (R Z5636 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2293,Z7484,Z2293,Z2293⟩,(R Z3237 u47 47)⟩,⟨⟨(R u1 Z814 1),(R (R Z5125 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,Z2465,Z3534⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1101,Z5394,Z1101,Z1101⟩,⟨Z1975,Z6897,Z1975,Z1975⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u58 58),Z5585,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u122 Z2176 122),Z7163,(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z650 u78 78),Z4726,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1508,(R (R Z5652 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2353,Z7542,Z2353,Z2353⟩,Z3335⟩,⟨⟨Z911,Z5233,Z911,Z911⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,Z2493,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5290,Z969,Z969⟩,⟨(R u68 Z1864 68),Z6716,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2634⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨Z1135,(R (R Z5441 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2032,Z7056,Z2032,Z2032⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z519 u15 15),(R (R Z4426 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1367,(R (R Z5607 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2239 u105 105) u123 123),Z7353,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R u57 Z3015 57)⟩,⟨⟨Z672,(R Z4842 u78 78),Z672,Z672⟩,⟨(R (R Z1574 u15 15) u32 32),Z5722,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2382,Z7656,Z2382,Z2382⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3715,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6769,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2690⟩,⟨⟨Z334,(R Z3982 u78 78),Z334,Z334⟩,⟨Z1180,(R (R Z5513 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2068,Z7082,Z2068,Z2068⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z561 4),(R (R Z4462 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,Z7439,Z2275,Z2275⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5075 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1724,Z5765,Z1724,Z1724⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7754,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),Z5360,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6830,Z1954,Z1954⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z372 68),(R Z4034 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5550,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z7128,Z2145,Z2145⟩,Z2904⟩,⟨⟨Z605,Z4578,Z605,Z605⟩,⟨Z1475,(R (R Z5640 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2316 u47 47),Z7492,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z849 65),Z5168,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,(R u64 Z2470 64),Z3542⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3803,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1108,Z5402,Z1108,Z1108⟩,⟨Z1990,Z6940,Z1990,Z1990⟩,Z2753⟩,⟨⟨Z452,Z4250,Z452,Z452⟩,⟨(R Z1314 u58 58),(R (R Z5590 u32 32) u96 96),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2180,Z7198,Z2180,Z2180⟩,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z656,(R (R (R Z4800 u32 32) u78 78) u96 96),Z656,Z656⟩,⟨Z1518,Z5663,Z1518,Z1518⟩,⟨Z2357,Z7576,Z2357,Z2357⟩,Z3352⟩,⟨⟨Z916,(R (R Z5238 u32 32) u96 96),Z916,Z916⟩,⟨(R u4 Z1828 4),Z6125,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z2518 53) 57),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R Z5244 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1837 4),Z6455,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2585 u58 58)⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,Z5427,Z1119,Z1119⟩,⟨(R u111 Z2005 111),Z6972,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u53 Z2758 53)⟩,⟨⟨Z464,Z4278,Z464,Z464⟩,⟨(R Z1335 u89 89),(R (R Z5596 u32 32) u96 96),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2198,Z7295,Z2198,Z2198⟩,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z661,(R (R (R Z4829 u32 32) u78 78) u96 96),Z661,Z661⟩,⟨Z1535,Z5672,Z1535,Z1535⟩,⟨Z2362,Z7601,Z2362,Z2362⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5308,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6734,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2658⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1146,Z5474,Z1146,Z1146⟩,⟨Z2040,Z7064,Z2040,Z2040⟩,Z2806⟩,⟨⟨(R u79 Z531 79),(R (R Z4440 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z5612 u32 32) u96 96),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2246,Z7388,Z2246,Z2246⟩,(R u64 Z3069 64)⟩,⟨⟨(R u79 Z732 79),(R Z4861 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1595 79),Z5736,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2397 u78 78),Z7689,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5345 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,Z6784,Z1933,Z1933⟩,Z2698⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1212,(R (R Z5518 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2078,Z7096,Z2078,Z2078⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z577 68),(R (R Z4468 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1443 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2281,Z7448,Z2281,Z2281⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z780 u15 15),(R (R Z5117 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1738,Z5773,Z1738,Z1738⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7833,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1082,Z5374,Z1082,Z1082⟩,⟨Z1966,Z6842,Z1966,Z1966⟩,(R u53 Z2731 53)⟩,⟨⟨Z387,(R (R Z4138 u32 32) u96 96),Z387,Z387⟩,⟨Z1288,Z5564,Z1288,Z1288⟩,⟨(R Z2157 u58 58),Z7135,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z620 u15 15),Z4634,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1497 u125 125),(R (R Z5645 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 Z2325 111),Z7510,(R u111 Z2325 111),(R u111 Z2325 111)⟩,(R u64 Z3276 64)⟩,⟨⟨Z882,Z5205,Z882,Z882⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,(R u111 Z2481 111),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z5261,Z956,Z956⟩,⟨(R u68 Z1853 68),Z6515,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2602⟩,⟨⟨(R u65 Z219 65),Z3837,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1124,(R (R Z5433 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u111 Z2012 111),Z6982,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z491 u78 78),Z4302,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1349,(R (R Z5600 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2212 u47 47),Z7303,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨Z665,(R (R (R Z4833 u32 32) u78 78) u96 96),Z665,Z665⟩,⟨(R (R Z1549 u78 78) u96 96),Z5691,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2366,Z7643,Z2366,Z2366⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3694,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5322,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6739,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2665 u113 113) u123 123)⟩,⟨⟨(R Z303 u15 15),Z3881,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1160,Z5480,Z1160,Z1160⟩,⟨Z2056,Z7072,Z2056,Z2056⟩,(R u53 Z2810 53)⟩,⟨⟨Z546,(R (R Z4444 u32 32) u96 96),Z546,Z546⟩,⟨Z1396,(R (R Z5616 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2264,Z7407,Z2264,Z2264⟩,(R Z3076 u58 58)⟩,⟨⟨(R u79 Z739 79),(R Z4881 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1599 79),Z5751,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2429 111),Z7699,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z5349 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1940,Z6796,Z1940,Z1940⟩,Z2710⟩,⟨⟨(R u4 Z352 4),(R Z4010 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),Z5529,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2086 57),Z7114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z586 68),Z4502,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5633 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2290,Z7474,Z2290,Z2290⟩,Z3211⟩,⟨⟨(R u79 Z791 79),(R (R Z5121 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1762,Z5794,Z1762,Z1762⟩,(R u111 (R u79 Z2446 79) 111),Z3527⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,Z5389,Z1097,Z1097⟩,⟨Z1972,Z6852,Z1972,Z1972⟩,(R u117 Z2737 117)⟩,⟨⟨(R u1 Z401 1),Z4190,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1300,Z5576,Z1300,Z1300⟩,⟨Z2173,Z7150,Z2173,Z2173⟩,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z641 79),Z4665,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1505,(R (R Z5649 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2350,Z7522,Z2350,Z2350⟩,Z3323⟩,⟨⟨Z895,(R (R Z5222 u32 32) u96 96),Z895,Z895⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,(R u111 Z2487 111),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5282,Z966,Z966⟩,⟨(R u68 Z1860 68),Z6581,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2613⟩,⟨⟨Z243,Z3860,Z243,Z243⟩,⟨Z1128,(R (R Z5437 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u111 Z2021 111),Z7048,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z515 u15 15),Z4377,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,(R (R Z5604 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2222 111),Z7343,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u57 Z3012 57)⟩,⟨⟨Z669,(R (R (R Z4837 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1566,Z5715,Z1566,Z1566⟩,⟨Z2376,Z7647,Z2376,Z2376⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5334,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z6760,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2671⟩,⟨⟨(R u79 Z321 79),Z3885,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1177,(R (R Z5510 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2064,Z7077,Z2064,Z2064⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z555 4),(R (R Z4457 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2269,Z7430,Z2269,Z2269⟩,Z3098⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4899 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u65 Z1689 65),Z5760,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2433 111),Z7737,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5355,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1949,Z6825,Z1949,Z1949⟩,(R u53 Z2721 53)⟩,⟨⟨(R u68 Z366 68),(R Z4021 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),Z5539,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2102 57),Z7123,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u68 Z592 68),Z4562,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5637 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2294,Z7489,Z2294,Z2294⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z817 1),(R (R Z5126 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1776,Z5800,Z1776,Z1776⟩,(R u64 Z2466 64),Z3536⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3791,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1102,Z5396,Z1102,Z1102⟩,⟨Z1976,Z6902,Z1976,Z1976⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z424 65),Z4222,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u58 58),(R (R Z5587 u32 32) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2177,Z7165,Z2177,Z2177⟩,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z653,(R (R (R Z4755 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨Z1509,Z5655,Z1509,Z1509⟩,⟨Z2354,Z7544,Z2354,Z2354⟩,Z3337⟩,⟨⟨Z913,(R (R Z5235 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1822 4),Z5859,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2495,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5291,Z970,Z970⟩,⟨Z1865,Z6719,Z1865,Z1865⟩,Z2635⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z5442 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2033,Z7057,Z2033,Z2033⟩,(R u117 Z2786 117)⟩,⟨⟨(R u79 Z520 79),(R (R Z4430 u32 32) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1372,(R (R Z5608 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2242,Z7356,Z2242,Z2242⟩,Z3052⟩,⟨⟨Z675,(R Z4846 u78 78),Z675,Z675⟩,⟨Z1590,Z5724,Z1590,Z1590⟩,⟨Z2385,Z7658,Z2385,Z2385⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5341 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z6775,Z1919,Z1919⟩,Z2692⟩,⟨⟨(R u4 Z335 4),(R Z3984 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5514 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2070,Z7085,Z2070,Z2070⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z563 4),(R (R Z4464 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1424,(R (R Z5625 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2276,Z7440,Z2276,Z2276⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5080,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7759,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z5364,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z6834,Z1959,Z1959⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z373 68),(R Z4038 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),Z5555,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2147,Z7129,Z2147,Z2147⟩,(R Z2906 u128 128)⟩,⟨⟨Z606,Z4586,Z606,Z606⟩,⟨Z1476,(R (R Z5641 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2318 u47 47),Z7499,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u64 Z3269 64)⟩,⟨⟨Z864,Z5174,Z864,Z864⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,(R u64 Z2471 64),Z3550⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3805,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1110,Z5407,Z1110,Z1110⟩,⟨(R Z1998 u47 47),Z6942,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2754 53)⟩,⟨⟨Z453,(R (R Z4262 u32 32) u96 96),Z453,Z453⟩,⟨(R u122 Z1327 122),(R (R Z5591 u32 32) u96 96),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u122 Z2181 122),Z7205,(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z657,(R (R (R Z4813 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨Z1519,Z5664,Z1519,Z1519⟩,⟨Z2358,Z7578,Z2358,Z2358⟩,Z3353⟩,⟨⟨Z917,(R (R Z5239 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6127,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2560,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27385 ok27385)
