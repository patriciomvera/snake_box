import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113254932594712) (lf 57349) (lf 57349)) (node (lf 4094074925) (lf 882808885621522440) (lf 4094074925) (lf 4094074925)) (lf 1876163) (lf 3440973)) (node (node (lf 113809185431687) (lf 837765192095219740) (lf 113809185431687) (lf 113809185431687)) (node (lf 57729796874309) (lf 765693303332306964) (lf 57729796874309) (lf 57729796874309)) (lf 9298240007367613317292) (lf 89619861569552)) (node (node (lf 999903581552459918) (lf 9371729702649489375262) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 62127843418129) (lf 7010609518202224869418) (lf 62127843418129) (lf 62127843418129)) (lf 17114783987) (lf 1144021519413788718)) (node (node (lf 12819226795) (lf 9298240000213807661152) (lf 12819226795) (lf 12819226795)) (lf 5973385241) (lf 8657969249) (lf 8855355968876922372112))) (node (node (node (lf 1089541) (lf 1144024264971190296) (lf 1089541) (lf 1089541)) (node (lf 4228341791) (lf 103358119837708) (lf 4228341791) (lf 4228341791)) (lf 6778560549) (lf 3424599)) (node (node (lf 1140957193) (lf 102258474139676) (lf 1140957193) (lf 1140957193)) (node (lf 15772262603) (lf 9002857866071852417044) (lf 15772262603) (lf 15772262603)) (lf 9372026984762366017710) (lf 112163272884248)) (node (node (lf 6509764625) (lf 1135001672419278892) (lf 6509764625) (lf 6509764625)) (node (lf 132505178546321) (lf 9445831941913494585394) (lf 132505178546321) (lf 132505178546321)) (lf 17114816699) (lf 1144026468625399884)) (node (node (lf 1974417) (lf 116009885581348) (lf 1974417) (lf 1974417)) (lf 1810635) (lf 3178761) (lf 113254932381720))) (node (node (node (lf 9739988966106397196292) (lf 1135030259721961496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 140200551866527) (lf 1071950177184858124) (lf 140200551866527) (lf 140200551866527)) (lf 7449960491) (lf 3178857)) (node (node (lf 10000416900) (lf 954873077803057180) (lf 10000416900) (lf 10000416900)) (node (lf 130306960662733) (lf 1153014971685486628) (lf 130306960662733) (lf 130306960662733)) (lf 13577380161132323209296) (lf 112161125400604)) (node (node (lf 90068884532266470469812234) (lf 9372026947921477763116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762974726248130400632852) (lf 1071960072790016060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527037) (lf 918813493921251344)) (node (node (lf 64325524299797) (lf 1071972721200316458) (lf 64325524299797) (lf 64325524299797)) (lf 8389369941) (lf 3211559) (lf 1080950779503951896))) (node (node (node (lf 42334217707533) (lf 1134993975837704220) (lf 42334217707533) (lf 42334217707533)) (node (lf 97926681079912863791333380) (lf 129749620686860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792233005) (lf 3219847)) (node (node (lf 12550660251) (lf 1080980466318344220) (lf 12550660251) (lf 12550660251)) (node (lf 8781650092566125265038) (lf 129749620686884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329415253) (lf 1080971123556745246)) (node (node (lf 33538124849165) (lf 1008922871206674484) (lf 33538124849165) (lf 33538124849165)) (lf 103367511432038938879508502) (lf 140204578824383) (lf 954842291477118992)) (node (node (lf 138001528610987) (lf 1153044112770859068) (lf 138001528610987) (lf 138001528610987)) (lf 2089183) (lf 3522875) (lf 837765192095219736)))) (node (node (node (node (lf 1204357) (lf 139646432886808) (lf 1204357) (lf 1204357)) (node (lf 8389107757) (lf 1071960072789655560) (lf 8389107757) (lf 8389107757)) (lf 1892547) (lf 3408207)) (node (node (lf 113811198828687) (lf 1080959575597105180) (lf 113811198828687) (lf 113811198828687)) (node (lf 99135754527527676485877828) (lf 1098959680723779604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856700463) (lf 10938974232)) (node (node (lf 6509813789) (lf 1080950779504148510) (lf 6509813789) (lf 6509813789)) (node (lf 114912858316945) (lf 8707709972986590625834) (lf 114912858316945) (lf 114912858316945)) (lf 2105561) (lf 900827140340645946)) (node (node (lf 16040583343) (lf 116009885581320) (lf 16040583343) (lf 16040583343)) (lf 15101272277) (lf 17249067249) (lf 9371954874934276915216))) (node (node (node (lf 2483134469) (lf 1135019264605519896) (lf 2483134469) (lf 2483134469)) (node (lf 8523341879) (lf 6979616780) (lf 8523341879) (lf 8523341879)) (lf 7449944167) (lf 3490139)) (node (node (lf 14026940559) (lf 131948911968284) (lf 14026940559) (lf 14026940559)) (node (lf 1679437) (lf 9003074038853966594068) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 123158389325848)) (node (node (lf 319523) (lf 8264979109117012951084) (lf 319523) (lf 319523)) (node (lf 8855446076609906966672) (lf 9002866895261339729980) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 114852675792889672658419804) (lf 1135030264486920288)) (node (node (lf 102266595197074) (lf 129756532932644) (lf 102266595197074) (lf 102266595197074)) (lf 2056403) (lf 3195149) (lf 138546786828312))) (node (node (node (lf 9740205143287027277830) (lf 1144052852273938456) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 139650796044446) (lf 1062947375842476044) (lf 139650796044446) (lf 139650796044446)) (lf 15906726059) (lf 3244397)) (node (node (lf 116558232961156) (lf 1144024264971190300) (lf 116558232961156) (lf 116558232961156)) (node (lf 1695823) (lf 1153019369732063268) (lf 1695823) (lf 1695823)) (lf 17248952559) (lf 116559171977244)) (node (node (lf 6862972516324592599178) (lf 8265069182209072152622) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470204565) (lf 9445804925813288452156) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212) (lf 1080943082922508304)) (node (node (lf 11437260579116744491030) (lf 1062965522482430002) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8389369885) (lf 3162411) (lf 94561490010136))) (node (node (node (lf 81000834017446539126980612) (lf 94561624227868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412670172896167502018) (lf 6936642382528994508814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104396091621) (lf 3441021)) (node (node (lf 15944730714125) (lf 1135030259721961500) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750412365) (lf 1153055653616320548) (lf 53331750412365) (lf 53331750412365)) (lf 13724936101522781798452) (lf 107213926858796)) (node (node (lf 12684992683) (lf 9298167921729048674362) (lf 12684992683) (lf 12684992683)) (lf 2023641) (lf 9445881521099197104318) (lf 1143993478645252112)) (node (node (lf 9224227824150619963546) (lf 103358119641096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 106390194929471084095537232) (lf 3473729) (lf 1080959575597105176)))) (node (node (node (node (lf 1335431) (lf 954865381221548056) (lf 1335431) (lf 1335431)) (node (lf 12685099180) (lf 765690004797243404) (lf 12685099180) (lf 12685099180)) (lf 1990819) (lf 3539279)) (node (node (lf 7600842271574581174406) (lf 102258474123292) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 972891882211819716) (lf 8707628896098669903892) (lf 972891882211819716) (lf 972891882211819716)) (lf 140203907735783) (lf 107213926793240)) (node (node (lf 794655) (lf 8855274911780210950174) (lf 794655) (lf 794655)) (node (lf 123709085573265) (lf 8781713122063677227050) (lf 123709085573265) (lf 123709085573265)) (lf 8389615675) (lf 1080971125435793466)) (node (node (lf 1433773) (lf 14160265228) (lf 1433773) (lf 1433773)) (lf 1843417) (lf 17249050849) (lf 86863432089624))) (node (node (node (lf 13221666949) (lf 1080977167783411736) (lf 13221666949) (lf 13221666949)) (node (lf 69823216705591) (lf 140746078584844) (lf 69823216705591) (lf 69823216705591)) (lf 16040911047) (lf 3408225)) (node (node (lf 10403094675) (lf 927843783054671900) (lf 10403094675) (lf 10403094675)) (node (lf 100344827939109294114947140) (lf 801734195516096548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 70926084202601) (lf 107212987154460)) (node (node (lf 10773348923200854310916) (lf 8265042159511796252716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1745107) (lf 8707746011679214305340) (lf 1745107) (lf 1745107)) (lf 114852675792886373586534460) (lf 79166716444688)) (node (node (lf 33538661834789) (lf 950357389318963242) (lf 33538661834789) (lf 33538661834789)) (lf 2056347) (lf 3293455) (lf 86864908501016))) (node (node (node (lf 2885787659) (lf 86865042718748) (lf 2885787659) (lf 2885787659)) (node (lf 1056829) (lf 103361072824332) (lf 1056829) (lf 1056829)) (lf 16846250155) (lf 3408241)) (node (node (lf 10671546515) (lf 1080976068271767580) (lf 10671546515) (lf 10671546515)) (node (lf 100949364644900102929465358) (lf 103361072824356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175177937) (lf 131952334995484)) (node (node (lf 8633913991695749628042) (lf 9298167915131978907694) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9002984002601856041108) (lf 9445804952201567518828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 70927023726655) (lf 774698303697944592)) (node (node (lf 94905178124558541550665754) (lf 950367286131720252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832804045) (lf 3375413) (lf 918828887084204056))) (node (node (node (lf 25840603766799) (lf 927836086473162780) (lf 25840603766799) (lf 25840603766799)) (node (lf 8412670172895966150788) (lf 6936741461720796839950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127590573) (lf 3359103)) (node (node (lf 1302559) (lf 1144052852273938460) (lf 1302559) (lf 1302559)) (node (lf 62127843434569) (lf 936852081955274790) (lf 62127843434569) (lf 62127843434569)) (lf 16980549845) (lf 1008900885470511148)) (node (node (lf 34637770743847) (lf 9298239987019668127816) (lf 34637770743847) (lf 34637770743847)) (lf 1728663) (lf 70927023841393) (lf 9371657637358869921808)) (node (node (lf 4094124085) (lf 1071934784021839880) (lf 4094124085) (lf 4094124085)) (lf 1013431976714764496) (lf 3195205) (lf 112155286732824)))) (node (node (node (node (lf 1597579) (lf 1144016568389681176) (lf 1597579) (lf 1597579)) (node (lf 16912982188) (lf 846758097832804364) (lf 16912982188) (lf 16912982188)) (lf 7047258149) (lf 3473749)) (node (node (lf 1140973581) (lf 123151745187868) (lf 1140973581) (lf 1140973581)) (node (lf 118761216090308) (lf 9445534687845413175316) (lf 118761216090308) (lf 118761216090308)) (lf 140203773485263) (lf 13086670872)) (node (node (lf 237585) (lf 9371954882630858309662) (lf 237585) (lf 237585)) (node (lf 132506252353741) (lf 8781496953679609561138) (lf 132506252353741) (lf 132506252353741)) (lf 16980599019) (lf 927851487487967304)) (node (node (lf 1974447) (lf 122608163454988) (lf 1974447) (lf 1974447)) (lf 1007699) (lf 3187075) (lf 3624108056))) (node (node (node (lf 10134610055) (lf 1080980466318344216) (lf 10134610055) (lf 10134610055)) (node (lf 69823216672799) (lf 855777391849848844) (lf 69823216672799) (lf 69823216672799)) (lf 13282160193960349040712) (lf 3514795)) (node (node (lf 29139004497941) (lf 1135009369000722460) (lf 29139004497941) (lf 29139004497941)) (node (lf 130306155323595) (lf 93465468026916) (lf 130306155323595) (lf 130306155323595)) (lf 62129722695761) (lf 102265520603164)) (node (node (lf 10847144912192639614982) (lf 8855446056262632734764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 8707800054874742849596) (lf 1744981) (lf 1744981)) (lf 141304224719037) (lf 79168327057424)) (node (node (lf 64324987412517) (lf 950367284923760682) (lf 64324987412517) (lf 64324987412517)) (lf 6510321741) (lf 3260709) (lf 918821190502694936))) (node (node (node (lf 11476885643) (lf 927828389891653660) (lf 11476885643) (lf 11476885643)) (node (lf 1630403) (lf 1153024867290284044) (lf 1630403) (lf 1630403)) (lf 68726792478765) (lf 3277173)) (node (node (lf 1269787) (lf 1080977167783411740) (lf 1269787) (lf 1269787)) (node (lf 131405532717199) (lf 1153024867290284068) (lf 131405532717199) (lf 131405532717199)) (lf 16443662515) (lf 139651063988252)) (node (node (lf 59926403964965) (lf 9372080992216517935150) (lf 59926403964965) (lf 59926403964965)) (lf 974931) (lf 115457138711701987074490430) (lf 837748699420655632)) (node (node (lf 103916399648939) (lf 1062965523153518652) (lf 103916399648939) (lf 103916399648939)) (lf 778319) (lf 3408183) (lf 1080958476085461016))) (node (node (node (lf 81604190059559036492267526) (lf 1135001672419213340) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15503794375) (lf 846754802251038734) (lf 15503794375) (lf 15503794375)) (lf 9298240007368016167084) (lf 3473791)) (node (node (lf 105014032031887) (lf 9297933719155262193694) (lf 105014032031887) (lf 105014032031887)) (node (lf 53331750395977) (lf 1153024867290284070) (lf 53331750395977) (lf 53331750395977)) (lf 8523800631) (lf 107214061092910)) (node (node (lf 34637770711055) (lf 8855446074954330406990) (lf 34637770711055) (lf 34637770711055)) (lf 2023575) (lf 8658083937) (lf 7527172381168909221904)) (node (node (lf 33539064504349) (lf 130849265975304) (lf 33539064504349) (lf 33539064504349)) (lf 106994141370981130044981282) (lf 3408201) (lf 138546787024920))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745204248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094074909) (lf 936852081955274760) (lf 4094074909) (lf 4094074909)) (lf 1876131) (lf 3457357)) (node (node (lf 96217938927759) (lf 918829986595848220) (lf 96217938927759) (lf 96217938927759)) (node (lf 44535120437257) (lf 801722100888141844) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 79169333723152)) (node (node (lf 999903581552427150) (lf 1080950779504132126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 62128917192777) (lf 7231970447087142141994) (lf 62128917192777) (lf 62128917192777)) (lf 17114783975) (lf 123151745310772)) (node (node (lf 11745452175) (lf 9372026976508780085344) (lf 11745452175) (lf 11745452175)) (lf 6510288969) (lf 17249067261) (lf 8855364976076177129488))) (node (node (node (lf 872488965) (lf 954875276826345496) (lf 872488965) (lf 872488965)) (node (lf 8523341883) (lf 104457765683212) (lf 8523341883) (lf 8523341883)) (lf 16443613413) (lf 3490135)) (node (node (lf 44531361882121) (lf 112155286749212) (lf 44531361882121) (lf 44531361882121)) (node (lf 13758980235) (lf 9445579723841686962196) (lf 13758980235) (lf 13758980235)) (lf 8855513644349823500462) (lf 113262784528408)) (node (node (lf 794649) (lf 1144008871808237612) (lf 794649) (lf 794649)) (node (lf 132506252353681) (lf 7231979464182001549372) (lf 132506252353681) (lf 132506252353681)) (lf 16846250171) (lf 1008922871206674499)) (node (node (lf 131953073684624) (lf 122607492284452) (lf 131953073684624) (lf 131953073684624)) (lf 2056413) (lf 3211529) (lf 116553869918232))) (node (node (node (lf 79791760533807327459983364) (lf 1144037459110920216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 140200551768223) (lf 1098971775351734284) (lf 140200551768223) (lf 140200551768223)) (lf 16040960235) (lf 3211625)) (node (node (lf 116558232961156) (lf 1008916274136809500) (lf 116558232961156) (lf 116558232961156)) (node (lf 990906280989769924) (lf 846774590507466788) (lf 990906280989769924) (lf 990906280989769924)) (lf 132507192107217) (lf 112163272884252)) (node (node (lf 90068884532267569981440010) (lf 9372080991117006307372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 1153024867290644540) (lf 119311307415701) (lf 119311307415701)) (lf 9445872513900345131228) (lf 927820693310210064)) (node (node (lf 64324987297813) (lf 1098994318964588586) (lf 64324987297813) (lf 64324987297813)) (lf 6241820701) (lf 3227943) (lf 1134993975837704216))) (node (node (node (lf 42334217805837) (lf 1144001175226662940) (lf 42334217805837) (lf 42334217805837)) (node (lf 97926681115941660810297348) (lf 1071986461069115404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 110016382146554406048989228) (lf 3375485)) (node (node (lf 12550627475) (lf 1135023662652096540) (lf 12550627475) (lf 12550627475)) (node (lf 8781650092016033906830) (lf 1071986461069115428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329415221) (lf 1135014319085289502)) (node (node (lf 59927477723173) (lf 1135030259721961524) (lf 59927477723173) (lf 59927477723173)) (lf 1777875) (lf 140204310388927) (lf 1008885487810871312)) (node (node (lf 7010609527555859234970) (lf 1099008065611399276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1826975) (lf 3350935) (lf 918829986595848216)))) (node (node (node (node (lf 1335429) (lf 900822184887795736) (lf 1335429) (lf 1335429)) (node (lf 8389107741) (lf 1153024867290284040) (lf 8389107741) (lf 8389107741)) (lf 1990891) (lf 3440975)) (node (node (lf 6420178585566483398790) (lf 1135002771930857500) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 114912455614661) (lf 1153002877057531924) (lf 114912455614661) (lf 114912455614661)) (lf 69826438094895) (lf 13086457880)) (node (node (lf 253977) (lf 1144001175226859550) (lf 253977) (lf 253977)) (node (lf 123709085573321) (lf 8781496949281563050026) (lf 123709085573321) (lf 123709085573321)) (lf 140753999134936) (lf 918841538850160698)) (node (node (lf 16040452239) (lf 116011093688328) (lf 16040452239) (lf 16040452239)) (lf 14564368585) (lf 17249067233) (lf 9298239956233342550032))) (node (node (node (lf 4630618117) (lf 1144026463994478616) (lf 4630618117) (lf 4630618117)) (node (lf 4228243487) (lf 129749620129804) (lf 4228243487) (lf 4228243487)) (lf 7047274535) (lf 3539291)) (node (node (lf 13959831694) (lf 138546787041308) (lf 13959831694) (lf 13959831694)) (node (lf 44535388872717) (lf 9445804903823055896596) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946281) (lf 131954482479128)) (node (node (lf 352291) (lf 8855274919476792344620) (lf 352291) (lf 352291)) (node (lf 8855446076609906933904) (lf 9445588753031174275132) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 114852675792889672658419772) (lf 1144037463741677664)) (node (node (lf 133053390676130) (lf 129757338239012) (lf 133053390676130) (lf 133053390676130)) (lf 1728667) (lf 3244301) (lf 139646432673816))) (node (node (node (lf 9740205143287027277828) (lf 774706000279355420) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 139650795946142) (lf 855787287454646284) (lf 139650795946142) (lf 139650795946142)) (lf 16846282987) (lf 3285391)) (node (node (lf 14228299908) (lf 927853678659469340) (lf 14228299908) (lf 14228299908)) (node (lf 61028331806735) (lf 855787287454646308) (lf 61028331806735) (lf 61028331806735)) (lf 16175194321) (lf 116561319460892)) (node (node (lf 8633913991695816810658) (lf 9298086850338686091310) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9003002018649834406084) (lf 9445831947411052724284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9335178535360133824700) (lf 1134986279256260624)) (node (node (lf 11437512784544503578662) (lf 1062972119552196658) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305045) (lf 3195179) (lf 94561624227864))) (node (node (node (lf 81000834017453136196747268) (lf 837764092583575580) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7822338331541218279556) (lf 846754799298052110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104396091597) (lf 3473789)) (node (node (lf 1946329101) (lf 1144037459110920220) (lf 1946329101) (lf 1946329101)) (node (lf 62127843434573) (lf 846770192460890150) (lf 62127843434573) (lf 62127843434573)) (lf 16980549875) (lf 94568939175980)) (node (node (lf 15906218155) (lf 7600977402648716738632) (lf 15906218155) (lf 15906218155)) (lf 1777815) (lf 9445881518900173848766) (lf 6420178585559972954128)) (node (node (lf 9224218816401005428890) (lf 107756703023112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 141302345474257) (lf 3506497) (lf 1135002771930857496)))) (node (node (node (node (lf 1597575) (lf 1008908577555300376) (lf 1597575) (lf 1597575)) (node (lf 138551150198956) (lf 846754799297871884) (lf 138551150198956) (lf 138551150198956)) (lf 8929278100447367282850) (lf 3375445)) (node (node (lf 7600842271574514024582) (lf 109955995041820) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 114362699792580) (lf 6936777493816350752788) (lf 114362699792580) (lf 114362699792580)) (lf 140203907735759) (lf 107214061027352)) (node (node (lf 1946361873) (lf 9371783745845017919518) (lf 1946361873) (lf 1946361873)) (node (lf 132505178595473) (lf 9003074050948594499626) (lf 132505178595473) (lf 132505178595473)) (lf 8523833403) (lf 1135014320964337722)) (node (node (lf 11745468561) (lf 14965571596) (lf 11745468561) (lf 11745468561)) (lf 1777865) (lf 141304224686305) (lf 94560953008152))) (node (node (node (lf 1006706695) (lf 1135020364117164056) (lf 1006706695) (lf 1006706695)) (node (lf 69823216705583) (lf 103358119854092) (lf 69823216705583) (lf 69823216705583)) (lf 135255904018630) (lf 3440993)) (node (node (lf 12013707411) (lf 954865381221548060) (lf 12013707411) (lf 12013707411)) (node (lf 100344237589254090412032012) (lf 846770192460890148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856913489) (lf 10939170844)) (node (node (lf 10773348927598900822020) (lf 8265060173910305767468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 8781532987974186729532) (lf 1728707) (lf 1728707)) (lf 141304224768237) (lf 711647907975200784)) (node (node (lf 33538661834773) (lf 950362886877184042) (lf 33538661834773) (lf 33538661834773)) (lf 9224371956932425629850) (lf 3178789) (lf 86865042718744))) (node (node (node (lf 2885804043) (lf 837756396002066460) (lf 2885804043) (lf 2885804043)) (node (lf 175930450886716) (lf 1062952873400696844) (lf 175930450886716) (lf 175930450886716)) (lf 15772246187) (lf 3457393)) (node (node (lf 10671546503) (lf 1135019264605519900) (lf 10671546503) (lf 10671546503)) (node (lf 100949364644900102929432590) (lf 1062952873400696868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17248952529) (lf 131954482479132)) (node (node (lf 1417261) (lf 9371954891426951331886) (lf 1417261) (lf 1417261)) (lf 729159) (lf 115457138711704186634747998) (lf 783705503086903312)) (node (node (lf 94905178124558541550600218) (lf 1004410481660166204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16980353237) (lf 3506485) (lf 927836086473162776))) (node (node (node (lf 43432789811215) (lf 954857684640038940) (lf 43432789811215) (lf 43432789811215)) (node (lf 1630279) (lf 6936777490517815869454) (lf 1630279) (lf 1630279)) (lf 130307497500845) (lf 3383707)) (node (node (lf 4228112399) (lf 774706000816341022) (lf 4228112399) (lf 4228112399)) (node (lf 44535523123217) (lf 103361072824358) (lf 44535523123217) (lf 44535523123217)) (lf 16443547861) (lf 1008913530458210348)) (node (node (lf 25841409253391) (lf 8855365009061525962828) (lf 25841409253391) (lf 25841409253391)) (lf 1827015) (lf 70927023841377) (lf 783705503623921680)) (node (node (lf 4094124077) (lf 846758097832804360) (lf 4094124077) (lf 4094124077)) (lf 1153045214564942040) (lf 3227973) (lf 113254932578328)))) (node (node (node (node (lf 1335443) (lf 1008916274136809496) (lf 1335443) (lf 1335443)) (node (lf 1564735) (lf 1062930883167813644) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 3490133)) (node (node (lf 44531361898509) (lf 131948911951900) (lf 44531361898509) (lf 44531361898509)) (node (lf 1663051) (lf 7010609506107596963860) (lf 1663051) (lf 1663051)) (lf 140203773452495) (lf 102265520603160)) (node (node (lf 6509797393) (lf 954857684640104492) (lf 6509797393) (lf 6509797393)) (node (lf 123709085556881) (lf 9002857882564526833714) (lf 123709085556881) (lf 123709085556881)) (lf 16980598971) (lf 927853686511222860)) (node (node (lf 1417361) (lf 129757338238988) (lf 1417361) (lf 1417361)) (lf 1007691) (lf 3195139) (lf 102258473926680))) (node (node (node (lf 13355835527) (lf 1135023662652096536) (lf 13355835527) (lf 13355835527)) (node (lf 69823216607263) (lf 936842186350477324) (lf 69823216607263) (lf 69823216607263)) (lf 1621353597059760200) (lf 3539297)) (node (node (lf 46731190542357) (lf 1144016568389681180) (lf 46731190542357) (lf 46731190542357)) (node (lf 130305886871749) (lf 1062942977795899428) (lf 130305886871749) (lf 130305886871749)) (lf 70926084186193) (lf 107214866432028)) (node (node (lf 1400875) (lf 9298167914032467279916) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 8781587031169715273788) (lf 64327135043605) (lf 64327135043605)) (lf 141304224653533) (lf 79168461275152)) (node (node (lf 64324987412501) (lf 950373881993625642) (lf 64324987412501) (lf 64324987412501)) (lf 8389402717) (lf 3309861) (lf 927828389891653656))) (node (node (node (lf 13624500363) (lf 954849988058529820) (lf 13624500363) (lf 13624500363)) (node (lf 1663171) (lf 1062953972912341004) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 3252619)) (node (node (lf 3959660571) (lf 1135020364117164060) (lf 3959660571) (lf 3959660571)) (node (lf 8781650092566125297862) (lf 1062953972912341028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880243) (lf 878304192522305566)) (node (node (lf 33538124898317) (lf 1008908577555300404) (lf 33538124898317) (lf 33538124898317)) (lf 679959) (lf 115457101795695841518534718) (lf 900799095143366672)) (node (node (lf 103916399583387) (lf 1062972120223285308) (lf 103916399583387) (lf 103916399583387)) (lf 1040479) (lf 3424567) (lf 1135001672419213336))) (node (node (node (lf 81605370651179753903570950) (lf 1144008871808172060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15503843527) (lf 8707709957593427836942) (lf 15503843527) (lf 15503843527)) (lf 8855504637150434525356) (lf 3506559)) (node (node (lf 105014031999119) (lf 783713200205316126) (lf 105014031999119) (lf 105014031999119)) (node (lf 62127843418185) (lf 1071986461069115430) (lf 62127843418185) (lf 62127843418185)) (lf 2023667) (lf 900827139535339566)) (node (node (lf 61027123585063) (lf 9371954909019137376334) (lf 61027123585063) (lf 61027123585063)) (lf 9076798002143725928598) (lf 70926889525345) (lf 7600959357463881646096)) (node (node (lf 68723570860085) (lf 846770192460890120) (lf 68723570860085) (lf 68723570860085)) (lf 1892581) (lf 3424585) (lf 139646432870424))))) (node (node (node (node (node (lf 1106053) (lf 131948911968280) (lf 1106053) (lf 1106053)) (node (lf 8389107765) (lf 103361072824328) (lf 8389107765) (lf 8389107765)) (lf 1925351) (lf 3490125)) (node (node (lf 113810124972175) (lf 927837185984806940) (lf 113810124972175) (lf 113810124972175)) (node (lf 57729259970569) (lf 846758097832935444) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574799) (lf 107212047613968)) (node (node (lf 8191210140077751713934) (lf 837756396002263070) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 62127843385361) (lf 7674692304856976687146) (lf 62127843385361) (lf 62127843385361)) (lf 2105589) (lf 112163272884278)) (node (node (lf 16040452267) (lf 9372081019704308629600) (lf 16040452267) (lf 16040452267)) (lf 6510288921) (lf 141304359002353) (lf 8855446040869469945872))) (node (node (node (lf 2483101701) (lf 1008918473160097816) (lf 2483101701) (lf 2483101701)) (node (lf 4228309039) (lf 107756703219724) (lf 4228309039) (lf 4228309039)) (lf 15906676933) (lf 3359067)) (node (node (lf 5435957261) (lf 113254932594716) (lf 5435957261) (lf 5435957261)) (node (lf 13893197963) (lf 9002866873271107174420) (lf 13893197963) (lf 13893197963)) (lf 9372026984762365821102) (lf 116561319460888)) (node (node (lf 794641) (lf 1008900880973873196) (lf 794641) (lf 794641)) (node (lf 8855446076609906966728) (lf 7674701321951836094524) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2072701) (lf 1008922877850550356)) (node (node (lf 1466419) (lf 116011093688356) (lf 1466419) (lf 1466419)) (lf 1810587) (lf 3293449) (lf 123151744991256))) (node (node (node (lf 9740205138888510980100) (lf 1135039055815114776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015844126878) (lf 1153014971685486604) (lf 105015844126878) (lf 105015844126878)) (lf 16846266603) (lf 3309929)) (node (node (lf 14228299922) (lf 1080973869248479260) (lf 14228299922) (lf 14228299922)) (node (lf 1062970472298815690) (lf 1062947375842476068) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16175194349) (lf 113260637044764)) (node (node (lf 102816082665643) (lf 837765192095285294) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206597) (lf 8781713131959281877052) (lf 134705007206597) (lf 134705007206597)) (lf 9445872513900345131196) (lf 954842291477086224)) (node (node (lf 11363716799950764785684) (lf 1153037514493132842) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 8389369933) (lf 3309863) (lf 1144001175226662936))) (node (node (node (lf 80999653353768227677749252) (lf 783720896249823260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 117111747322053) (lf 1099008059235991564) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639757) (lf 3391869)) (node (node (lf 12550627467) (lf 1144030862041055260) (lf 12550627467) (lf 12550627467)) (node (lf 1712209) (lf 1099008059235991588) (lf 1712209) (lf 1712209)) (lf 64329148440629) (lf 1144021518340046878)) (node (node (lf 59926403915789) (lf 1144016568389681206) (lf 59926403915789) (lf 59926403915789)) (lf 1827033) (lf 9445881521099734106334) (lf 1080943082922541072)) (node (node (lf 9224227824150620029098) (lf 1099008066416705644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1843297) (lf 3375425) (lf 927837185984806936)))) (node (node (node (node (lf 1597573) (lf 918836583665713176) (lf 1597573) (lf 1597573)) (node (lf 68723570810909) (lf 130849266532360) (lf 68723570810909) (lf 68723570810909)) (lf 1925315) (lf 3457359)) (node (node (lf 7600842263877932630150) (lf 1144009971319816220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 119311039013061) (lf 846758097832951828) (lf 119311039013061) (lf 119311039013061)) (lf 110621361578709332567834670) (lf 107212987154456)) (node (node (lf 6509813785) (lf 7822257243650597011486) (lf 6509813785) (lf 6509813785)) (node (lf 114912858284177) (lf 9002857878166480322602) (lf 114912858284177) (lf 114912858284177)) (lf 2056315) (lf 954870335869190202)) (node (node (lf 131403384971407) (lf 122608163454984) (lf 131403384971407) (lf 131403384971407)) (lf 1777877) (lf 141304358904033) (lf 9372026932528314974224))) (node (node (node (lf 2483200005) (lf 954876376337989656) (lf 2483200005) (lf 2483200005)) (node (lf 8523341871) (lf 130849265975308) (lf 8523341871) (lf 8523341871)) (lf 7449927719) (lf 3318163)) (node (node (lf 1204243) (lf 139646432886812) (lf 1204243) (lf 1204243)) (node (lf 59928820162573) (lf 103358119854116) (lf 59928820162573) (lf 59928820162573)) (lf 70926084202605) (lf 138551552344088)) (node (node (lf 1400995) (lf 9297996777246626889772) (lf 1400995) (lf 1400995)) (node (lf 8855446076609772716176) (lf 7674728343549600366652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 114852675792889672658288700) (lf 1144046259834699888)) (node (node (lf 133052920774802) (lf 134155384815652) (lf 133052920774802) (lf 133052920774802)) (lf 2056395) (lf 3293453) (lf 774706000279355416))) (node (node (node (lf 1138699) (lf 783713199668314140) (lf 1138699) (lf 1138699)) (node (lf 516157) (lf 882808885621522444) (lf 516157) (lf 516157)) (lf 16040943819) (lf 3342703)) (node (node (lf 1237015) (lf 954875276826345500) (lf 1237015) (lf 1237015)) (node (lf 100949364644900102929465414) (lf 882808885621522468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419347153) (lf 123156241842204)) (node (node (lf 8633859947400709554314) (lf 9371873826633658515502) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117540287063797563540) (lf 8781713133058793504830) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445872510601273245884) (lf 1143993478645219344)) (node (node (lf 11437512784544503578646) (lf 1099000916571226162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305037) (lf 3309867) (lf 837764092583575576))) (node (node (node (lf 81000834017453136398098436) (lf 900814488306286620) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8412634141899923931268) (lf 1062927584633061390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104396091565) (lf 3506557)) (node (node (lf 4093878293) (lf 1135039055815114780) (lf 4093878293) (lf 4093878293)) (node (lf 44535523155985) (lf 846774590507466790) (lf 44535523155985) (lf 44535523155985)) (lf 16443662549) (lf 837764099630121004)) (node (node (lf 129754989961386) (lf 8855355999663247949896) (lf 129754989961386) (lf 129754989961386)) (lf 1728711) (lf 9408965512754617893054) (lf 711647909585862672)) (node (node (lf 9224227823600260169882) (lf 130849265778696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 141302345441489) (lf 3522881) (lf 1144009971319816216)))) (node (node (node (node (lf 1204363) (lf 1080966172666970136) (lf 1204363) (lf 1204363)) (node (lf 16912982202) (lf 1062927584632881164) (lf 16912982202) (lf 16912982202)) (lf 7315726437) (lf 3391829)) (node (node (lf 1187857) (lf 112155286732828) (lf 1187857) (lf 1187857)) (node (lf 118760746303684) (lf 8707664924895688933396) (lf 118760746303684) (lf 118760746303684)) (lf 140203907735727) (lf 10939170840)) (node (node (lf 237593) (lf 9371873817837565493278) (lf 237593) (lf 237593)) (node (lf 123709085556937) (lf 7010609522600271380530) (lf 123709085556937) (lf 123709085556937)) (lf 17114833147) (lf 1144021520219095098)) (node (node (lf 16174669997) (lf 116009885581324) (lf 16174669997) (lf 16174669997)) (lf 1007709) (lf 17248952545) (lf 95660598853656))) (node (node (node (lf 2617319431) (lf 1144027563506122776) (lf 2617319431) (lf 2617319431)) (node (lf 34638307647519) (lf 801734195516096524) (lf 34638307647519) (lf 34638307647519)) (lf 62129454227529) (lf 3473761)) (node (node (lf 12013723795) (lf 1008908577555300380) (lf 12013723795) (lf 12013723795)) (node (lf 100344827939109294114947084) (lf 855777391849848868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926084202577) (lf 10939187228)) (node (node (lf 88255274414894044026257412) (lf 8265069181109560524844) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1990867) (lf 9445615774628938547260) (lf 1990867) (lf 1990867)) (lf 141304224768189) (lf 774698303697911824)) (node (node (lf 64325524299827) (lf 1004406082405629994) (lf 64325524299827) (lf 64325524299827)) (lf 1810525) (lf 3195173) (lf 837756396002066456))) (node (node (node (lf 11476787339) (lf 900806791724777500) (lf 11476787339) (lf 11476787339)) (node (lf 565315) (lf 1071960072789655564) (lf 565315) (lf 565315)) (lf 1941613) (lf 3482023)) (node (node (lf 86871553228934) (lf 1144026463994478620) (lf 86871553228934) (lf 86871553228934)) (node (lf 131405666967751) (lf 1071960072789655588) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731837136) (lf 138551552344092)) (node (node (lf 33538124898341) (lf 9298239972726016966702) (lf 33538124898341) (lf 33538124898341)) (lf 974937) (lf 115457138711704186634616894) (lf 79168327090192)) (node (node (lf 105016045559987) (lf 116011094048828) (lf 105016045559987) (lf 105016045559987)) (lf 16980353229) (lf 3522869) (lf 954857684640038936))) (node (node (node (lf 43433863553039) (lf 1008900880973791260) (lf 43433863553039) (lf 43433863553039)) (node (lf 5302198343) (lf 7231970431693979353102) (lf 5302198343) (lf 5302198343)) (lf 139104127393965) (lf 3408255)) (node (node (lf 87421577519247) (lf 8264916051025648255006) (lf 87421577519247) (lf 87421577519247)) (node (lf 62128917192783) (lf 1062952873400696870) (lf 62128917192783) (lf 62128917192783)) (lf 139104664461525) (lf 1135001675037114412)) (node (node (lf 61026049810471) (lf 8855446073854818779212) (lf 61026049810471) (lf 61026049810471)) (lf 2023623) (lf 8658083965) (lf 9371729694952907980816)) (node (node (lf 4094124061) (lf 103358119837704) (lf 4094124061) (lf 4094124061)) (lf 1153045214564942032) (lf 3293509) (lf 123151745187864)))) (node (node (node (node (lf 1597587) (lf 1080973869248479256) (lf 1597587) (lf 1597587)) (node (lf 4228341815) (lf 93461307228172) (lf 4228341815) (lf 4228341815)) (lf 7315693605) (lf 3539285)) (node (node (lf 1140973577) (lf 138546787024924) (lf 1140973577) (lf 1140973577)) (node (lf 5302231115) (lf 846758100785922068) (lf 5302231115) (lf 5302231115)) (lf 140203773255855) (lf 107214866432024)) (node (node (lf 794653) (lf 1008900880973856812) (lf 794653) (lf 794653)) (node (lf 132506252353737) (lf 9445579740334361378866) (lf 132506252353737) (lf 132506252353737)) (lf 17114816755) (lf 1080976073842098252)) (node (node (lf 1974445) (lf 950352989393338382) (lf 1974445) (lf 1974445)) (lf 104576584825608356753915930) (lf 3252619) (lf 109955994845208))) (node (node (node (lf 40133315338247) (lf 1144030862041055256) (lf 40133315338247) (lf 40133315338247)) (node (lf 105015911243935) (lf 93465468026892) (lf 105015911243935) (lf 105015911243935)) (lf 1925227) (lf 3162467)) (node (node (lf 46732801155093) (lf 918844280247222300) (lf 46732801155093) (lf 46732801155093)) (node (lf 121510062301381) (lf 1071950177184858148) (lf 121510062301381) (lf 121510062301381)) (lf 70926084153425) (lf 109962102112284)) (node (node (lf 32438747504683) (lf 9371954890327439704108) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632900) (lf 9445669817824467091516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224653501) (lf 837748699420622864)) (node (node (lf 33538661720085) (lf 116009886089258) (lf 33538661720085) (lf 33538661720085)) (lf 6510321693) (lf 3326245) (lf 954849988058529816))) (node (node (node (lf 42334217674763) (lf 1008893184392282140) (lf 42334217674763) (lf 42334217674763)) (node (lf 1613893) (lf 1071964470836232204) (lf 1613893) (lf 1613893)) (lf 68727060930605) (lf 3449251)) (node (node (lf 10671579283) (lf 1144027563506122780) (lf 10671579283) (lf 10671579283)) (node (lf 8191291231262545068174) (lf 1062963868517138468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699) (lf 918841536971112478)) (node (node (lf 59927477723179) (lf 1135009369000722484) (lf 59927477723179) (lf 59927477723179)) (lf 974919) (lf 141304358985919) (lf 918813493921284112)) (node (node (lf 105015911276715) (lf 1099000917242314812) (lf 105015911276715) (lf 105015911276715)) (lf 1843423) (lf 3391803) (lf 1144008871808172056))) (node (node (node (lf 81605370723237347941498886) (lf 95661001654300) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 13893165191) (lf 8781496933888400261134) (lf 13893165191) (lf 13893165191)) (lf 9298240007368015970476) (lf 3539327)) (node (node (lf 999886538786652302) (lf 6862972508620426952734) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535388905489) (lf 6936777505910978658346) (lf 44535388905489) (lf 44535388905489)) (lf 2089207) (lf 918841538044854318)) (node (node (lf 61026049777679) (lf 9372081009808703979598) (lf 61026049777679) (lf 61026049777679)) (lf 1777753) (lf 8658067569) (lf 8855337954478412857360)) (node (node (lf 68723570860077) (lf 1071950177184858120) (lf 68723570860077) (lf 68723570860077)) (lf 1925349) (lf 3375437) (lf 102258474139672))))) (node (node (node (node (node (lf 1138821) (lf 138546787041304) (lf 1138821) (lf 1138821)) (node (lf 4094009373) (lf 1062952873400696840) (lf 4094009373) (lf 4094009373)) (lf 1990887) (lf 3359055)) (node (node (lf 113811198713999) (lf 1008901980485435420) (lf 113811198713999) (lf 113811198713999)) (node (lf 57729796874249) (lf 1062930883167944724) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574767) (lf 878288798419763216)) (node (node (lf 253981) (lf 1008893184392478750) (lf 253981) (lf 253981)) (node (lf 123709085573325) (lf 846770195413827626) (lf 123709085573325) (lf 123709085573325)) (lf 2007257) (lf 139651063988278)) (node (node (lf 12819226767) (lf 9372081028500401651824) (lf 12819226767) (lf 12819226767)) (lf 5973286937) (lf 141304359002337) (lf 9298167898639304491024))) (node (node (node (lf 4630585349) (lf 1080976068271767576) (lf 4630585349) (lf 4630585349)) (node (lf 4228309023) (lf 114354578292748) (lf 4228309023) (lf 4228309023)) (lf 16443547845) (lf 3391835)) (node (node (lf 5435957257) (lf 123151745204252) (lf 5435957257) (lf 5435957257)) (node (lf 8634004080183119200394) (lf 9445615752638705991700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762097385646) (lf 123156241842200)) (node (node (lf 303139) (lf 1135001672419295276) (lf 303139) (lf 303139)) (node (lf 8855378520966094717072) (lf 8707718990081450033212) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727329366077) (lf 1135030259721961539)) (node (node (lf 32439284441139) (lf 122608163455012) (lf 32439284441139) (lf 32439284441139)) (lf 1728715) (lf 3326217) (lf 131948911755288))) (node (node (node (lf 9740205143286557491204) (lf 1144046255204073496) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 139650796044462) (lf 846774590507466764) (lf 139650796044462) (lf 139650796044462)) (lf 15906726091) (lf 3342697)) (node (node (lf 116558232961156) (lf 1135017065582231580) (lf 116558232961156) (lf 116558232961156)) (node (lf 1062970472097464516) (lf 1098976173398310948) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 141303419363537) (lf 113262784528412)) (node (node (lf 129205167055019) (lf 1008901980485500974) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206549) (lf 9445795918614033694780) (lf 134705007206549) (lf 134705007206549)) (lf 9445872513900345000124) (lf 1008885487810838544)) (node (node (lf 34638307680295) (lf 1004406082942500914) (lf 34638307680295) (lf 34638307680295)) (lf 6241755165) (lf 3326247) (lf 783720896249823256))) (node (node (node (lf 81000833945388945089052676) (lf 94561490010140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377215173) (lf 1153051255569743884) (lf 125908377215173) (lf 125908377215173)) (lf 139104127639725) (lf 3416479)) (node (node (lf 837756402512576650) (lf 1080987063388209180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535523156041) (lf 1153051255569743908) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461) (lf 94568939159596)) (node (node (lf 59927477723149) (lf 8265096210403906191418) (lf 59927477723149) (lf 59927477723149)) (lf 1777863) (lf 9445881521099733975230) (lf 1134986279256293392)) (node (node (lf 9224227824150620029082) (lf 1153051255569743955) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8657838161) (lf 3408193) (lf 1008901980485435416)))) (node (node (node (node (lf 1138823) (lf 927843783054671896) (lf 1138823) (lf 1138823)) (node (lf 139100906021037) (lf 78067741605900) (lf 139100906021037) (lf 139100906021037)) (lf 1925283) (lf 3490127)) (node (node (lf 7600842271574581174410) (lf 3624304668) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 972891882211819716) (lf 6936741465019331723284) (lf 972891882211819716) (lf 972891882211819716)) (lf 140203907735787) (lf 94568939094040)) (node (node (lf 253969) (lf 8264979101420431556638) (lf 253969) (lf 253969)) (node (lf 132506252353743) (lf 9445579735936314867754) (lf 132506252353743) (lf 132506252353743)) (lf 8523849851) (lf 1008913531397734458)) (node (node (lf 131404458745999) (lf 130856044576776) (lf 131404458745999) (lf 131404458745999)) (lf 15101272265) (lf 17249050865) (lf 9372080975723843518480))) (node (node (node (lf 4630814725) (lf 1008919572671741976) (lf 4630814725) (lf 4630814725)) (node (lf 8523341855) (lf 134148203511820) (lf 8523341855) (lf 8523341855)) (lf 16577847527) (lf 3375457)) (node (node (lf 10134659219) (lf 918836583665713180) (lf 10134659219) (lf 10134659219)) (node (lf 59928551661581) (lf 129749620146212) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946257) (lf 89620801110044)) (node (node (lf 1466531) (lf 9371783753541599313964) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 882808888037507132) (lf 696403) (lf 696403)) (lf 114852675792889672121417788) (lf 1144052856904466556)) (node (node (lf 1089973376418857106) (lf 116009885581350) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1663131) (lf 3162383) (lf 783713199668314136))) (node (node (node (lf 1006739467) (lf 86864908501020) (lf 1006739467) (lf 1006739467)) (node (lf 1056831) (lf 936852081955274764) (lf 1056831) (lf 1056831)) (lf 16040943787) (lf 3375473)) (node (node (lf 3691192343) (lf 1008918473160097820) (lf 3691192343) (lf 3691192343)) (node (lf 100948774286038799349235726) (lf 936852081955274788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248952557) (lf 123158389325852)) (node (node (lf 8633913990596238000266) (lf 8855446057362144362542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406036) (lf 8781713142954398154832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087) (lf 711647907975233552)) (node (node (lf 1531963) (lf 855787288863948860) (lf 1531963) (lf 1531963)) (lf 16980386013) (lf 3522863) (lf 900814488306286616))) (node (node (node (lf 1171471) (lf 918828887084204060) (lf 1171471) (lf 1171471)) (node (lf 8412670170696942895236) (lf 846754799298068494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590605) (lf 3539325)) (node (node (lf 4093878285) (lf 1144046255204073500) (lf 4093878285) (lf 4093878285)) (node (lf 53331750412361) (lf 882808885621522470) (lf 53331750412361) (lf 53331750412361)) (lf 16980549861) (lf 878304193461829676)) (node (node (lf 1433647) (lf 8855365006862502707272) (lf 1433647) (lf 1433647)) (lf 2023635) (lf 2105473) (lf 8264852992934283558928)) (node (node (lf 1548349) (lf 846754799297871880) (lf 1548349) (lf 1548349)) (lf 9445746397716005191888) (lf 3547567) (lf 102258474123288)))) (node (node (node (node (lf 1335435) (lf 1135009369000722456) (lf 1335435) (lf 1335435)) (node (lf 138551150198956) (lf 765693303332175884) (lf 138551150198956) (lf 138551150198956)) (lf 7047258181) (lf 3424597)) (node (node (lf 9346855575561) (lf 113254932578332) (lf 9346855575561) (lf 9346855575561)) (node (lf 118761216090310) (lf 9002812830075578630164) (lf 118761216090310) (lf 118761216090310)) (lf 132507191861423) (lf 10939187224)) (node (node (lf 6509797401) (lf 9298167906335885885470) (lf 6509797401) (lf 6509797401)) (node (lf 114912724066449) (lf 8707709977384637136946) (lf 114912724066449) (lf 114912724066449)) (lf 16980599027) (lf 918844288233209928)) (node (node (lf 1433745) (lf 116011093688332) (lf 1433745) (lf 1433745)) (lf 680011) (lf 1157564759124345056) (lf 3489890328))) (node (node (node (lf 2617368583) (lf 1008922871206674456) (lf 2617368583) (lf 2617368583)) (node (lf 69823216672815) (lf 846770192460890124) (lf 69823216672815) (lf 69823216672815)) (lf 1621357445551800420) (lf 3490145)) (node (node (lf 1220629) (lf 1080966172666970140) (lf 1220629) (lf 1220629)) (node (lf 100344827939109294114897932) (lf 936842186350477348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 70926084186217) (lf 13086670876)) (node (node (lf 10847144907794593103878) (lf 8265096202707324796972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728659) (lf 936852083566051388) (lf 1728659) (lf 1728659)) (lf 141304224719085) (lf 783705503086870544)) (node (node (lf 29140480991253) (lf 950363986388828202) (lf 29140480991253) (lf 29140480991253)) (lf 6510321749) (lf 3227941) (lf 900806791724777496))) (node (node (node (lf 13624270987) (lf 918821190502694940) (lf 13624270987) (lf 13624270987)) (node (lf 1614019) (lf 1098981670956531724) (lf 1614019) (lf 1614019)) (lf 68727060930667) (lf 3506545)) (node (node (lf 1677893641) (lf 1008919572671741980) (lf 1677893641) (lf 1677893641)) (node (lf 131405666967695) (lf 1098981670956531748) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219) (lf 139648916504604)) (node (node (lf 24741897609229) (lf 9372026949020989390894) (lf 24741897609229) (lf 24741897609229)) (lf 729111) (lf 115457138711704186097745982) (lf 79168461307920)) (node (node (lf 105016045559979) (lf 122608163815484) (lf 105016045559979) (lf 105016045559979)) (lf 794719) (lf 3359031) (lf 1008900880973791256))) (node (node (node (lf 43433863667727) (lf 1080958476085461020) (lf 43433863667727) (lf 43433863667727)) (node (lf 13893181639) (lf 7674692289463813898254) (lf 13893181639) (lf 13893181639)) (lf 9298240007368016167116) (lf 3441023)) (node (node (lf 105014032031895) (lf 8855211861385427648542) (lf 105014032031895) (lf 105014032031895)) (node (lf 62127843434513) (lf 1071960072789655590) (lf 62127843434513) (lf 62127843434513)) (lf 1135041812513980628) (lf 1135014320024813612)) (node (node (lf 61026049810447) (lf 9298167931624653324364) (lf 61026049810447) (lf 61026049810447)) (lf 1630359) (lf 8658083953) (lf 1143993478645465104)) (node (node (lf 8389107771) (lf 107756703219720) (lf 8389107771) (lf 8389107771)) (lf 1153045214564909264) (lf 3342661) (lf 131948911951896)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135017065582231576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228341807) (lf 97859890610188) (lf 4228341807) (lf 4228341807)) (lf 7852564517) (lf 3359063)) (node (node (lf 44531361898505) (lf 139646432870428) (lf 44531361898505) (lf 44531361898505)) (node (lf 13893214411) (lf 8707709960891962720276) (lf 13893214411) (lf 13893214411)) (lf 9372026984762366017742) (lf 109964249595928)) (node (node (lf 204817) (lf 1080958476085526572) (lf 204817) (lf 204817)) (node (lf 123709085524113) (lf 9003074055346641010738) (lf 123709085524113) (lf 123709085524113)) (lf 17114816747) (lf 1135019269370642508)) (node (node (lf 16174653585) (lf 950352989795991572) (lf 16174653585) (lf 16174653585)) (lf 1810643) (lf 3514795) (lf 112155286536216))) (node (node (node (lf 40133852274697) (lf 1080987063388209176) (lf 40133852274697) (lf 40133852274697)) (node (lf 140200551866543) (lf 1062942977795899404) (lf 140200551866543) (lf 140200551866543)) (lf 7449976939) (lf 3195235)) (node (node (lf 46732801187861) (lf 927851479636181020) (lf 46732801187861) (lf 46732801187861)) (node (lf 130306155323589) (lf 1098971775351734308) (lf 130306155323589) (lf 130306155323589)) (lf 13577380161132323242064) (lf 109964249595932)) (node (node (lf 90068884478223274941366282) (lf 9298239971626505338924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762089264516544363790356) (lf 1062952873401057340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304224522429) (lf 900799095143333904)) (node (node (lf 64325524299813) (lf 1062965521945559082) (lf 64325524299813) (lf 64325524299813)) (lf 6241820749) (lf 3162407) (lf 1008893184392282136))) (node (node (node (lf 24740957921293) (lf 1080950779503951900) (lf 24740957921293) (lf 24740957921293)) (node (lf 46734412161093) (lf 1062963868517138444) (lf 46734412161093) (lf 46734412161093)) (lf 62129722466349) (lf 3187075)) (node (node (lf 10671579275) (lf 1008922871206674460) (lf 10671579275) (lf 10671579275)) (node (lf 8781650092566125297806) (lf 1071971067906097188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157) (lf 954870333990141982)) (node (node (lf 59926403964941) (lf 1008916274136809524) (lf 59926403964941) (lf 59926403964941)) (lf 974871) (lf 141304358887615) (lf 927820693310242832)) (node (node (lf 105015911211163) (lf 1153037515701092412) (lf 105015911211163) (lf 105015911211163)) (lf 1827023) (lf 3440955) (lf 95661135872024))) (node (node (node (lf 81605370723245044522893318) (lf 95661135872028) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1646665) (lf 9445579720543152078862) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140) (lf 107212047581200)) (node (node (lf 999903581552459926) (lf 8264925058224903012382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 62128917192781) (lf 8707664936990316838954) (lf 62128917192781) (lf 62128917192781)) (lf 2023655) (lf 1080971124630487086)) (node (node (lf 11142328850567594852366) (lf 9298167936022699835476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5973385289) (lf 8658067553) (lf 7600977371862391160848)) (node (node (lf 68723570860061) (lf 846774590507466760) (lf 68723570860061) (lf 68723570860061)) (lf 1990885) (lf 3391821) (lf 112155286749208))))))
set_option maxRecDepth 524288 in
private def p17251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99e198826687d30f8c226426187be2ec2017c421005d04fe1e4847c826f04a409b412b825604fa0a0c12b0281050e095814284ab0954130426384aa098a09ac12702690b3e1ec82ce86830cbc1a043d787ae0fa22aac3db0aa9155e1ed85568aa70f6c2a9455b87b6156a169c3d905a50b361ec82cc85a30f641684133824e04ca2f0c5ef0bc117562f785d48c4f18e431346238c72188a314c6610c51000e33080028be319842f845b58cc216d2301c6550c050d8632e83608c43199c31045ff8cce17fa312c6730c49178e2f1864c8c57178c32345f78bc617da2d8c62d0b61169631685a487f3197c1fc45af8cbe16ba1fcc63d07f118a631f83f8873b18ac1ce46278c520e72312c62507391886313839c86c318841b046238c460d8209cc12902712ece1eb8bb297bb07740a5840b029200540d740b5816a06b25cfc38b07a22e7a2acc3db0ab12eb61ee8bac973704bc5cd4b7382562dca4b5c12d12d52d9e0968b6696c70f845b144a7825a129a134c25704d109be12b826e829304b40a443f587ba0fd21f8c3dd07e10fbe1ee83ee869b0cc41a6435186620d42153c25b054d09ae12b826a84db095c13642dd87be0b721fbc3dd07ed05460968150829704b40a5414f825a053a0a6c12d02990b7e1ef82de85b70f7c16d42e187be0b82171c3df05c515b61f0856c8acb0f842b2456987c215a20d7c12f035d06b609781ac835304bc0d44a25825e2892081c3e3020503f61f180fc81ff0f8c07f456787c2159a2b5c3e10ad50ade1c782b6978b14545e24b61871e2d825aec3e316b90fce1ee838f07e52f6e1ee839107e504161f1810497130a7c162461b8726163c285461781061806070823d02030f8c080433f89ce2e2215bc3dd17b503be1ee83930b2a2f72076c37f065e0f2422d825f01da0cfc30d86170c72197433686010a5e03bc15b40ed879203b4075852f056e181633686390c092e2619783c9041a2e225d7c3dd175d2e2629680bf171117e62fc828897bb0c741fb4bdb879a0c541f84bd9822a1f625ebc1150fb92f565bc825297a7146428b84128bf719742fd47358232045439a4bc9879e2f222c9c3dd079e164c1f946718ce60f6c3388554976b0f745da4b7f8a260f6c11884f90aa917765bf85dc97a3144c1188b5e86970cbc19f426786962e7c133847a979f0f741f9434f871a0d3a5e6c08716c92f2e31c861a8c0f19cc3034b97825a2e5a5e4c59317750d3e198834e973f0cc45cf4bc3823a2f0a329c6550ca5150e1ea846b0a8513fe27f850a978f146c1208bc587c2160c27e8566869f13c41a74b5787c62d5a5e1c1150fad173e2f785ce978319942f34bbf853e0eca5dec2d7001d17662ec861f8cce177219ec32f04be0cf22ebc6730bad140e339861f06c11406280850308252eee1ee831d071e0fba2f6c5ef0bd92ee633c860d8caa18325afc1a716bd2ede1f1824116ad2ed61e783f297670e0c18183e897630c4c1704baf879a0c641f7434f87a60d3a4b9c33112e52eb61e6831b07e12eae0df8ac8975307342edc65d0bb52e9e27f84fb08252de65bc8670974b0f8429082410ad92e8e19883d1069d2e86198834e973f09941a54b9d86620d2a31bc6390c6d2e6e05981a889df0f3c2a344918b1213f41f084eb09de14542484b99834e2c52248c565091f123c2488412972f11240a64b958ce619c25c9c51b07aa11ac2a4447d841611f25c8c3db09f208a42aa4b8f81c20f8c5ab81e701a206b25c6c4f904522e0a5bdc3dd16f52e2e13b82968ccb199c3324b898cd22e141a04b878c2e14b432e86688c2b069c0e245f98c2a199c2fc4b858cba185a5c1c3db0a1e15d423e8555170319945bfc6670ce92dee1c88b7a96fb13ac277841296f70f3c2c883f296f319cc2f2447d8aea143c296413187ba11f2017c02f026116fe02285bf0cbe16825bbc05907652dd6211854696e711040bb8053027d00e601c837a92e70f2c1a7496b80aa25aa4b7c12f09b206b24b6c12f09ba06b22fac62d0be925ae0c1814c8f07170c2d9477f885610ea3bec05100d506ae09781aa8ef710644fb434980620d2232cc44308f116a633085a88b370f542a3454d88161282001c59b000515162a283a30a9909c612b82708c97192c32c45c38cbe16fa240c4810b7d16762ce85c28cb711dc2f9c445088e0eca2e5c5c10cc2172a2e4c65f0b9116b631685ac8b6f16ac32d85f28b33196c2db44818b32190421b447d87960e241f8409188fa0ff4240408f825600dc0b98136801f023c007809085e71dec179877f05f60b9c3c1477b92d61dfc3be82eb0ef525ae4b5896d05da25ba4b5c30105ee25aa179c30505fa0bcc4b9477f8efe1e04178877896e300d4215813696df016c1d94b6d87ba0e3c18f83f096d70f741c8859507e52da622784a296cf11440a6444d96ba041414cc0df003d0a4e14c836705250d2612b8349084e09c2225c44d08960eca307c6670c29167e2cf860e96cb09dc1ee830b05b92d8e290856896c30f7418a83cd07dd129e2278150894b129c20284a496bf036c0fc81d083cb114c1d941e383ca0ec40f14b5d81a203740824b5b88ca11bc2094b5988ce11c42094b5781c203fa5aac21d034e07325a9c1a703e20712257c4b3095e2cfa512c0b3035927de093813093d727dc014802513d527de512802313ed) (ReplayFast.packedGroup 6 0xbac25f4caf86220fc41b3836b05ba0ebc07e49cd877e2732485c21d0446242a651c11f191f048c3b14c37878a30da2fcc37f0bf131962248ca28c7313e431c4b918a1e2e42630c3cd18c92fee2278c6089bb0e045fd402f824e00ba26dc4db0816101c25184dd0ad931461c48c8e97c70f3c5f142d9890a31442ab40578766015c16c444d853a113223ec29d078a11f2656c0e107c6146c1ea83b2970f038407e42cf853a0b3a4f2c1f7186d272e4e589ab037227921a0c4e7170e0d02655c38907962e72654c25b081a0964204831105ba021c25082da994f12841714ca589161bfa51fc489090a1c0251dca3f1475042608681090d151c6e62a8c0c8e3328ac0b186ea8e2f077c1d942f98e2e0ba417c87188e2f1c6c1778716984b0c4c12d825918490a3e12b8259051d328e0b5847a81ab03541bd4ca18d52327e08a86ce993b1624606465598d611dc2228564869709d41e3838704be02ec1a585f90c26181c32a466186021982647c3cb06992e462ba8b908a6308fc5fa452b8a560e542984c6f88ba12fa4cdc055089e31ba4c9cc8f1332264c0b1899a96e3042c3ce412982522dc264dcc4d086d326608588f4992f045408e87be992b24ec2bc8942991f323c0b2816113b5324e02285a50b753246202847a991f269c0b389aa9097042c4254987930e15e44c04135990a04d24a5c4851295118e21f8462991b15fc2ba89529917025c01980408edf047408c876e99132174092874e89d3043c08381110ec5135e20f84d709d1321e117822904462412642cc3500c9320e079807898f300d463c49858b0215dc2be8984827300d409c4c81850e10e263fc429087131f601b817d18f131ee214843698f310b409b44c7898e1292313c055094d0d7e21c862b0b8d072e05f86268393072c1af81c88b6f00ac12a85b700cd31de01289f698eb11240b5896a98e710a420c8c4f18e300a44fb4c6f831a0532636c48b0aad0b3e13a82ef059d31ae221847698d30e341e984f11739319e211850a980b0eec1eb42338a2608ca1a9c6790cf6183431b82cd06a60f5a316c4850c5a13e46024c61830a053255bc6530c692ac61e983d504e128d621284270a89287e50f8ab115fa058451a4ab182aa055c5234a1f95622b0c0ad8a1e947f28fc5678157149d28fe0ad8155144d28ee5828a3b02c22ada515ca2b147e28dc0ac8a20947f057c6304a2b94a62b4c0ab8b088dd71bac0ad816115751bae51f815514551b9e37386eb034e1bb2632c30707dd318e52c8157161d31860b28ab298bf061457fc44f0295292657f8c5f02b2055c5244c5f958a057c50f4aff95fe2ac40b28a3498bb0f2c1c48bce98b7046c3cb4c5987720f5a62bc3b905fe0f5a62ac409081a128a629c3fd094531461cd82cc854b2e741528ba097c306ac26e84db0acd0fa65d08b9d01660a9601880c081a72d74069810507d20ebc13e82dc81a70ddc06982dd054a007a2adc48b04ea0a745f0855a85333124081810101a60a62296c5110a59313e21c8c4d8c5616f2625c0e10201020613e808105b9312606e80d101fd311e27c81cc988b0f5423a8548988710e4620c04517a3169432245dd97a217745bf4c3f85ae0ca261ec29d05a130ee05f8aa0828b05140f14bdf81c606b2316c2fb053a09d4316465585f60a7432a8bde87eb0f341fa40ed85f603b261cc38f063e0fda1fac31b07e930de288845b0a5d2a961c7831d07ed19b6205847a8c4f139c55245d38c4e19b2049c0930622022a0e2c3410ba6071261ac5990b552f2e230852e9757174c0fd4b2186d62f3a574c03104e127764ee8ae917562c72574c1b503722b624eecae916422d2a065c0cb07ad273612f834a938f079c5b381e2935b0c3c1fa49a3934627744d381b9138d268e4d689cd037e268a4d6c1b5036226b2590c1b1164118560a281e88ba72f2c2e941fb83f618525d4cb7f0462033c0d384f9175219da2ecc1a7046213e45e885d9039919c624a856a819719c431740c581960024062428f87260a3a619c37f17bd30c62438558985f0b5c195433f8a1e0cfa616c4d107dd30ae1d083ee9853096c1d94c278de21242612c49305b5308e1bc8104846708cc5f84c218a42079a209c49b0932104a60fc42504d9307621382688cdf17843374c1b85460b1a60cc5210ad9305e13b82da97fb116c5fe82b096d306345b44c15884e09ba609c2750c8d304613784250589303e2c18515181b13f42b2455589f21552605c60d0c69302613b8328980f110c23d4c058c1a19e42ac462387b6033c27c86230cf6154a601c2cd1772154a600c37901fd2ffe1c783f097fb0e6c2944bfb878202f4273834097f30eb41634bf784822fd6290856697e719dc067836097e3121c2ab4bef8736154a2f7c3890bdd2fb6070810497d70054060444b8a420eca16cc44b05b20a9a5f4c27705b913fe27f8bd30a8d18a621b86290c852f9e1c8859507ed2f961c88bac97c70e442c883ee97c32ee41664bdf84be0d2c15886030c312ec61698bb90aad19ce1218bc48bf30efc12f85f90695195e2cf86568aab143c2aa466781fa0384123466188b612fa32fc42704d9197603780aa8cab12ac166464d8a2a1592323c29d059918fe018826c8c7b0a7c16e4639890e08dc2ac462d890a0b322f7c3cb07dd11f6175845b089b0ac416686070bf9)) (q (ReplayFast.packedGroup 6 0x48c48e410d8bb22dec2ec87c7021a1f5c47bc11510e902de05b80bd069e24da086c5810af2043409187dc821b303c24a87d9021a23da2ecc7c71a1e1f6c4908927019e34344a1810b11f208f449685d910f1343e2be85751a1e06643ec4d0f8216066447b4941822a21ea47bc8f704862502686c243021623e2047c173006e023c685c0790b62171266ac443098a11ea045c08b001d32de4a7857f0af2255460789568287342c0a14641885210e432085c302ea04a21afc42b050a009c20d8c230252117c1af40478bee169c023448188561202651c78100c61d92615c2ab01461de25f8cbf100be018c3a04bf18e6201843cf4bb191aa04544154b1b871e0c2c6158c1695af045444c4ac7958e2732308c48b17610ad614e82b48b9f173c3084ac78c26181c6094aa18b1622a627e8bf4900b201408a88a8952f13f45fb4a9389fa162c5fb4a8987a60eca541c58b0a610d4e1dc82e906a527ae16b84a4889713f42258b829223105c651490981c2148412081e8920b2c1c579817314f1120624081369207009c4f548fd87220fda082c243011215b41d683b105c60ddc08245738ae61da232bc0750cad23ee4818911034e24220e0c1c104a5167e2cf8252845708ac47e8905043e23ea47ec21d044a23f2115c221045504d60278099026928ae15785b6826b059420e81348f07134c0d144af8f0612bc59b84ab16711e0e59d8b4109722d1209cc02502721e0c4fb4a1d883a059463845538c0e2e54323835d0aa51dbe1e68cd48c3f2e0461b41fd834e187c5bf41d38a2207f40e941d18a2207fc06d81d08ec3143c5f8435389160a741a98c6c8e8b1d1408a87608d6b08f40f34667996e2dfa2b5c4fd0ad5063e2af818f094913a60a9847a837b15fc49c41b58cce092a0d9c4e90ede1ad20d8c1b3037a28740df81b1152d06ce0da81b315ae06ec56141b38366070456341b595062a140da8a88943b06f454981b9154106f60e181bd036e2c6a375c1f5041624b20aeca2b0dd6059c0ae8a1c805b107c0e1802d0265342e03e85b10b99342620c81329a0f15d42974caf863e0e3c1f74c5b88b62e2a604c311195d2ee61758bb88e8f047408c874695931fd462d873895333404604832c9517341c54c8a8b03662b2254cc1bd03622a62683cad9154606dc58e4d0594160a1459a4d0384f20a52680c39307220cb261dc4e7187533fe02a815099fb09040708bf516c60de44cd810499f701540a44cf98066008c04b80449847105c09482550be2170202bc057184533de0708521174a266c0f44bef8c0e2e545f7427d889211140f4408b85b60b7c13e808a88a311440a54cf589f215e40654cf386620cd427b4c31845a30c25f7c2d305a20d745f74b6b89fa2dac5f383a309961592657c085195e0e841d282dd19e30ddc07e4cbb8a421592651c28504a92f3e1918be697070e442c58bce90cb0d545c1445388a605323e3c865022a1f1a489c4910a8518864898620971f045465149e58afa279215dc2bb197527361bf89cc8ab70b9c2ad45858b0a2e3a1a5c2eb069527961e289e4983315e42c0878c847f08fc60c4cef892a3272297c50f0a5d33b619b833503590b662ac835d05b133ae2c484fd0a1533a6287855698530ccc6144ce786120a7c16f4cc98a2211746644bbf87be2efa65cc3b919710b3617882cc99cb1094138422b844e08aa2f1c5e30b8d338e113822f1159244e117891299c3227c05e88e48b0b04bc09681e28a87161428a8542892f021c24b826088970e8c2b342a3854603942254cdf884a108c5ce46578912195a66ec3090c790d061e08340999307f4297403b8782332201cc03b00712ff61e28bfc99b705dc0a148e391c6231c12f88d2982330441614b65863604c24a2c3a116c908ae11589448a530a7c18482c486330f3418c83f085630ac412e8528935b26b4249830f07420e8c16d83750ac9304e1738c1299b3042c3cb4cd78216044408387a499ab0c1c1f84cd3863e04c2335c2031171195e260865705a50b5616a837a87370f14297839b056117ae329866a8b3f167c2f54cd185d6236a667c1f104a53336212826897832f041294cb796f232da5e5c3c504122f2a2cec59d0b55332e1c7830b07dd0a9e22982a692e70fec2514291871225ca13bc38f04ee0c2c14845a98b52168a4d6c58d1359097612e84df1955332605e8340998f0a7402545bf825200d42df4cc5845e08ac4a9440587f61012653c40904b2103412d8ca6998705ac0484cc1946a09a265fc42318c932f6201840f08f519b61ff866c997710942238476880b101423b436586ca0eca65cc29d05d2122c644c3530ab1321e224814a98b30ba462c4c3d810e0b7a15ac46100c20ad2604c29518120a4a574c42515d12dbe16f82e304ee0cb24b2c3e10a422dbc0f441d3827a074a133c38b04cd17a632985e89227089c11089648c43321c3108912971712245c58657097d198618084891716195c3304b8b891230f2485c38f06162e2a365c1f103ee07cc49046c988be12fa35bc6b102221b3a35ac4e919111886110890a8c3f19d430f81d080970cbc1df8620803f1b24365801e80931adc35a801e80030124000804a977312142ac8bb918792c8611e8b568207040408183a516412fa61868be8996f07cc1294cb5871e0c2c1f84cb3844608744564cb1890a) (ReplayFast.packedGroup 6 0xa3c1c1827505d20ee41ec83d7019618bc31983990c0e0b3c1b0806f019a2fb411e8692851f1aac147869e872b0d4c30b86f886bb086c1a982e90772185c625869300de0e141eb862f0c0e2fbc167848506670ccc37d435385d2122c1a98cb9043608dc625806f17de18bc62c83850d310d4e17483b906aa0d741eb8c0b0c8d0be622586a30e160be430b87050f5a1bf4390848b046e13e42bc83530ab219ec31b83d7070a1a8217cc6a305ea0be4147871c86a70f941da839507761bdc1a940bb818602ec55545d389fa162465d45318a62174a009c5310026174a298c1210d7d004e22580130d76112c00981170d390cce14786fe8027004c084c109023a1ac200fc4fd0a61004e35186170f5a0f9400f825b066632b4006801d0032004c3a8811d0d4a1b6402482290a1e33d41c2868a8f5b13f438f8c5517491d4636a86ad07ca1eb2394c20b1a0d1c7e27e858917ed0b0e12b825b06360f3416143538e521c7c1a9872e877b15dc1de472582461d422eac51107b20a742ea471b8e4a1a2a38cc10b0d151b3e5c08d068d7f046c34546a585de0bd435f828f0da5174e33f81170d09057638c815c803f007c36783c907861c6a00fc3bb003d112e3e5844b0ba61a92354c4e717191a9635486ab179e1a2c08c867e8ba71f2c22586a307b21aa41c886c70d161a9406d832f07861f3c33f8bad16f61a84356829d0a22174a3e7c1190d151cd62bb857d0e5d174e2e989e4877b088c39a401f877a0edc00f47cd823a1b623e5c44b0ea304743454725823e1a1218cc39106310a3e190828e8897112c39247358a2612142ab47258e4a045436a8b7b0ea11c6e12b871a8e4b003400e80190026045436c8735072201245c88675023e19943428bcf175a1b4c4f286c28897112c08581150d611c6e3948c690e49007e12b800d003a0064009801f18d21b52225c7510b16045408f8b8308961a141d18243179e1c6a3d6c1170e511d460918c9e8e6b048c36746c784ae003400e80c118a11a8e36386a28def146c37946c7822a1b1a37ac381040a00ea379c3e301c230a2378c53708ed1bbe039894c8ddb0f4c5ce46eb879a0fba000c0a7050e0002374c3910b16142a23ec27504be11f2031c06300c21d4a05cc0b904ae31a205cc38d01711b9e55180d714151b2e4e3814d081606b2348c3d5177d1a3e5ea82328c3b048c3c9460d8cf21834609461b8bd212fa2c6c58d13591786191813086b70d6c43c42d9972a181c24282f705b117660c581a28baf0bac22d850f1a0e12142a986628bab174c61b4217842e1f3c08a886c8b37022430042178b36085c3c985d5079e2db439a45d5856e1f443c983c70fb6082c22d85d50bae1f746838663172a2e443e545d78b1630e22eac7350f25085e10b8b6d022a043210bc59b022a212c25482b7079e024443785d507d6047c3a8858b10f621e422d84a9181221c41758485169e129430b886b042e07dc59c45d5987204322cdc59b01de21da2cdc0ef17b1156e27c82370ab515ae2218973180d145e1e68b8289ff060c67d41e583ca07b224ac5d716a9123e28b859b0cd90d66013891083f70e8c5c141bd806209aa05ccc6909e20f4c51a84fe816f125405b81bd091e07ec108856f0172219c435887b043a07c40d38be1162902e605b81bd091e07ec10883910ade17645e2856b09fa2f8437585d50ace15f428e8359018a178454d80b90f9202ec48d45e1844a08743e38199125502e654d8b150172069c3e645d9924624bc101821d034e2c545cd87dd01722a6a2eac943125a24843758be109bb08745cc41fb8ade22a40fd44958f960454434448f8aea0e761ce8b7b10f10e765bd835b822a1f6a1accbc506b61b2c109821d162a1b9c0d386e906b2247a1adc6ef0dda24ac1accceb09e6123a0fdcbd710f506f60de861b024623dc30d41bd837a07ec2ec87c8837b06f449d8581127d06f62be81bc83f715bc1ce80b709fa2fd45f082130ad612543e381fb06b215fc10287d7124a178449b822509ce2ca21acc927125a08943658b9883f70e7405b856f0ad612543e384fd0ace14745fa838d19d613cc0fd857f0dee1bd424741fb8fae178449d410d823e1d4205bc0b706b20d6c08681231275043605b810d06b60e741ac856f0afa15fc49c891d124a1a3c675836b071a24dc05e84e709ba042c30e88f50baa2edc0fd89288d1f17841208c988bc3137c48e8205124a1bc437982131252069c2f08937017a2eac26e45e182de13cc276848f0356303458c845115fa05d4576439d992a15fc2ba893c86b70d641ad839d0aea25021adc35906b60e7608a887886b70d642be835b022a21da1adc56f16d50d662b787c90fb615f42bf85750fb21f5c3ee8359135a1f4a1acc391175e1f441e287cb07b20a741ac87ad020e1e4a1acc21b04821f343c98511034e074406d85df0bc20e742ed835b06b22d5205bc0b716f6186e348868f0f921f5c2c085790fb21f744898c0f09fa12443e88483092633ac30d87d3071a1f3c3ea8ac7017e1e4a05bc0b70af22dec47b40b796f623e405b858111ed02de05b8c27181e124c49840b7816e048c49a40b7984e303c24180b6984f048c49e40b7816e24c60918938816f24c42a180b69263048c3798c26816f13f4675861b016e048c49840b7871a048c05b8933158e24da47ccb7b0bb3))) (q (q (ReplayFast.packedGroup 6 0x6fe1148bd50aa906be22d886e831f08941148956827315d4477400180022682063c0bd0e89010620c842b087100064de8001131202844ca4001931200940d785bb0b4a16b4020813902a6063c4dd81bf1382031c265827f132a00041548069009e26740548c2e8003262414289b904fe0cc40de899f01ae00020dfc989004a10640d785bb0b4a16f4315818f137610a406381d5137e12ac21b418f850e031e0228035135d01064c48025027206440cd81af137a26bc2dd80350856169402089bb050e145c4ca4041866a00940d785bd0c5616ec2d28419037e0cc419b8213137e063c14289b9132a028402080d7018e267a0c7c3ab07520e9c1cf8439008a12ac04e89c1133a0b5c0c78299001d0cd601281af0b7a18ac2dd85a508320e7c1b189c507de10dc25b89bf042726540ea80a100890756198827f050a26e415f8ccc837f00942548647137e10744de81af0b7a18ac0df84c909a627044dd8429190106fe4de8647137e1074254839f06c60fbc2658c7b138106be09c815313ee10644de41398c6615044de8139035e068c0b78989135e04a42e085b50c6e34220d7c1af0cc20e7c1b184d307e104e63308995027205940df84cf137d04e604a8661137a11642a0841f06e227dc0cb85bb131226bc3e385a5006a04e40228225050e26dc4dd80a903aa26740be89c0837f06bc4ca81bf06c605944df8bad012106fe0d786610a4a0e740df8994835f26242a0841f004a06bc31b81330a4a16e432583b8837f05940b089bf0a7a26ca0d7c9bd035e084c4dd89bf097211642a0841f037d084e0d789bf0cc2134c4ca81650cc2165c0d789bf07f215041d583a9066a0cdc1ad85271366084c0d689b103da04440dc824111e506fe64d867a835f19844de84cf0b2e024415481af137211642a0841f037e17d4322843b050a26220dfc359131106be33084cf012218cc22c8541083e0ea41b78425057e11e44dd8443138215b425984370c8616d409981bf037226cc0d789b087f319844de84590a82107c093833107f2133c048845709c2138c21282bf08f226ec21e84430c5212cc4e044e3937226f42a08335066e0db41b18989052a06b4142895f037226c2270c33109c225fc272896288af1a1439343f98cc226f422c8541137e1934270845707f219fa22cc42b135d115e22b843f08b22704264893889c30cc427184e112c10fe62a0841f024e0cc41fc86858e46139c381467f8b6619ee50e89948c9b26fc326835a8cc315041b784df06c6142a1ebc28507ad191e1cf8363099e30b22a0c647138614144e28541136602dc0b089948c8f191c4df864d82ca2652323c9c3016e14144e243b9866a0cdc1dc81ad136118de0dc8ced136118ce01489948c4f131422184a2800326541e3899d133e03ac05080010e6202a44dd45418a82189a0eac1890abe06d20d7c335066e07540d7436586c60d9203ecc7d0b8a16c403e462f885200941438c4f13ed189e2118cf28c130fec1fe84a0867b0dfc19e42db87420b6a2e5c283185515661e683cf18d504ae220817518f2172c095453183c21c5a28bc02301460112281ca5515aa05945a244d7971e1d1c3d281250e61127e0708c2088a73074285444b8826303a206c30f17cd10262658c3e826b00a409a4401848233da1ebc02718450f1e0118c8a851f0f1414743c187921ca205cc58f01710ee60dc84d6876b15dc61843998b162daa1cac4fd0dd10e16653800c86bb32a400642a780b60a9a1a9c05b08a50cce612800c85f301d433042ed8afa31ba159c0e512c904861df8c32818f00c4063411b986a2872089c11b0f0a20fc08988e6823704843a4811b0f4d048609082b285330f8c1d9837101fd006609680070032015414c40df99f6052406f810085871ffc3cf880d0bba20aa15ac41d18ed0ace3c281170ec90a3e17682b4831b0634313410599ae325c3c8812310b903a62be822d0ec102ee24e810480970da4326401d974a0de45db4013982618242ff83c7053a0f6412f8ac7009603a4159400d8026112c17c86db051e1a8c206840906ba0ccc24f86e50d620d741a986e10aee121400685910dc6082c1e485d705861b72006c00d003a1a3436380bb0dbd0d765e786b106a70464343434b84162e32199c28f081a102427e858b19762a0c25142f9820e1c62174c4850aee1562084c3c1040a1aa2009c0130197032c08c871a819719fc08a86848027004c22586a3019604241478b7b179e0ba430b82f9090a3292174c54f0e221c4c35d8735078a0ba217ccb7b179e0be408a86d50da615d428782eb08b6154c3278cb085f31a2c1e3854f0d561ab439a82e98416175a167c0a911f90a3e0098ca0821332841c88bad0d86045435040cb8026032c084872b17ca1c82084c01308960a3c38785170e15032e009844b0d46032c147870f0d3a2f3c2c586c70e2230e435d870d06961c22065c2a90026112c351840d0812100439587150e0e2f3c396849f16f6185c17587350e5e11dc3808a3f08b608945a88b4f17162bec5a683eb02e61bcc0f08b10802714c4084801301961f34147c6170f59032e22580ca8027112c00980cb823a1aea009c0130a62042417c86a30af20ba41dc829d06ba0e5427c8c8909f20d741a982e907720f64242828f070a033c1eb80cb0c5e0e6428182750c2e0cca147c35d06a6) (ReplayFast.packedGroup 6 0xf0c0e2833909be124434a869b017e1a5a19cc0ff193a124c24184e10a8604743fa882f10360a2441241c58786071426f811d0fea200c05f8812838b085419c80c5023a1fd461d8356817f02fc0e24357822a21021aac58909fa2fdc0824289817e2b1a0e9c40703a507160d38b53038a17441ab83550929045e57984b715e9004e0098117022a0a2408c87488513045414481cb8232072a144cb7b051107d60fa82030fdd0a26144857d089b04541d5c1190e950a265bd81151526162c08c8b8311fa1d2c39e83a3079a0b9460687410906116c4f285eb097d072e0838732822f135c009c3c30756072c5498b7b0722162c6048c390c8a0fdc5c182e50746303424181150caa004c08b857d1066207c4148c1304ea0dfc12f860b089a17ec25b8288822f162c1c8864507ee0b945c183a3181a120c08a8655022e004e418881d108a209c2888012822f162c60684830caa07d406d83c306720cbc0628215154602fc08b87f88cab205440b880f101611f440641cb8756072c08e811509fa15bc5fb8643181e19cc3f38813067203143fa80bf033607d45e18aff042204f4547440b8726142a0e9c40b0945072e08e83ab022a20fc0e581d31082160c60786730fce204c0cd81f517862bfc09e8211161d19360428ce683a7200c409821d032e1f9c0e9819b0fad072e1d58617022a090440187e7044a2f1c42084fd17ee0ce406287f50a0a072a325c08519b90eae1d58115020a0e442c58645020e1ee2323c1f50416205a322c31b0dd50eae1d58645181e120c08a81070f8216043df8be3063e0c443db87bb158e02fc3d84645822a041c3e1857d0f81190e41f857d10810eae1d585b996f6041224ec2ff097d0eae08e849d020e0eac10581150f821efc550821b04a6179c33285b908c5127608e83c3065e041c08a87b50f861f043df80db03ea17542c5861f0f750da62c5849d06d20eb4606454d8406153230dc61b04a518de1208c4a8c6709d432b462988be0d6a311c30b07ed187e18888fc8c2313f4302cc670ca917f65b7832883a7036c1e481d28beb114460641d3999219bc0e945df96f218e2171c2e3001915b627e856c8b7f33f448440578a42015a2dec823022a233202bc0e107c609045fb805716c516e626f8394851f0a3c3028bca8ac315842dc8ad102ce28a22dcc16302ca29422b0ca6115c2058459f42a7854e14c21cbcc03072e188a158c4850a1e0f1422d829d0aa617f433182b08abb15744be848912b11576243894a8aab1f2423687f8866b081419a4213842622740fa895c8a9b1fe410587968a8323ac2ba88e884c3124c13043af8d4e0454366431382461a22130c08506260b7c13083af19e1147e01a842b188507ae28d81ea877f096c28f433d877e0cf228fc2590a3e0032295c3d9198d149e1988a888a3f0c4c16e4121853a0482025c04b1769147648584a48a2f101c2a6450d8c9e12fa279c1e312da07a2272c0750c21138e1c883f086df2dfc0ff861e829714542c1854881cb05341a9814b01ca0eca159c14b0566053202bc36f00ad13861c98cea893f32ac31f829088c7116c2be852a88b3090424f42558956118a015c41b0056095222bc627010a041221bc7a70f2a12243d0441f919e0fe6091879e87df055c0ad89a487630fec648412b80a2055c09543a987c20f7c25243a7804616fa1cfc57d12a10df62bf858112a90da61888c3c86830a940624171961e05c457c433787120a92127c00717d5089e1c684f30a1503fe07f81fb044e1e5c08e87f4844f03fc0fd812315ad045e3f885d50fe503fe1d18b83020a03fc1d18b830a42045c110c8b50393048c3cd41178a4214740d580ff066e081428a8215022e15fc09181c909ba1e620e4c55d163a069c3cc41178a4214740d580ff07462e0c19b82050a2a085428f88a709ba069c2b082431632221c1cf8aec81ff03fc08a83a31706148408e881281ff0e8c5c180ff066e081428a8521042a147408b81ab022a04740e484dd100507261d18b83022a0474290851d0356081428f8561048608840e88b190bbe176c40181c9073e1f9a110c3a31706069c401411787462e0c0824101817a1e9207fc21b01fe087c11085150a42085419b82050a3a06ac26e83b107462e0c11381170202020c26b411790fe1f7c08b8946844f214408e890681ff0e8c5c180fe838f162c62e40ff866e081411380ff06820da4290851d0356086c28a821507463124152850506fa071c1278af886fb093c58e4369844214841b4885286830884290834110a607ec1b4c11d121d0d06113821b07620e8c0808b830a420d044598967022e20421a0c225066e148428684d7049e020c37a87e081ff086c1d8836b01fe0ec42908337040a08841d3837d06d2086c286822b10a624341e480bf09ce0d040e2856f0afa19c447d43a786d6086c1c480ff0209089e29088a1022a1ff2110c521044e088408388a0866f0cdc1d3851507462e0c1d443b982e605dc57b43ab822a1f0a1d4c11d020e245a1d3c3370a4214541d38115102d0e9e19b85210a3a06ac28a8335042a0e9c0d38115100d0e9e28a8115100e147c28a85210a1a08745af8b150bbe158412185db163207243f5839f82fa05d45398cff15f90cde28a83a3066e0d8e09187a8866f2e0c474433583e219aa109c20b03ee22420eac3071711)) (q (ReplayFast.packedGroup 6 0x1eaa0d7c1af10ee234423088ec835f06bc1ce845f11a506be22e81ae86970d2c4c0862912ed0d4620a848086970d2c49c845b12650d2e22e846112e90cfe01d8744866f2a1454f816514310b8e0a9821881db337c076403b8a1e00ea166c48512910b0e23d8447182d0ac656a8a5502ae2c2a157c0710ddd0a96178825d870e13e412e429b85d60ac212ec48504ea0e5a103ccc5040e246212ac00d010a0efc1c24137826e178c2464231855e2d1a109c22905d1082e24883b482330bac08c4115878a0452083c513020d080e19a821283fb105412a41d18152102205fc521017d012e2c3804a839700943bd402b855e00aa0c7c18b01522ef208cc57d18b504562ba85d6820f08c40fe408f80a6023a06ec48f0a8900ee1c0803a81b7096412d82e28027004c08c80db01ba16545e78c5d0e8903761aa80db820e046408a801301b6037208ec25d08c5036e5bd80db079631740988b830ade0b9408e87330f821f0c3e28b6506221ee415887ba823b047462e856f07962e0c0c78847100a20542ee87f6831f31742b783cb1706063c39e873b0e9a177439c418f96f604c41728c5d0ade0f2c5c18be519a6072c4048819043a063a0e5cbe51812191c1058be518120e441e4833f06b6177416182b11001063e42487fb101220ac40c81a713ca19bc0e8411d98ba15bc1e58b8316f604740e587e9108e20140c78749108a30245f28cd30a1e20c4413837f1039072e08e83cb17062dec2a681cb0e761cdc144874c83972dec2a68c5d0ade0f2c5c18c0917ca334c0e5820304170f0c403420387920d5c07486750cca0f0422d82890ffd072e40487ed106a20ac41082250912167c609411d87962e0c5bd8617047a1d2c39d874d18920f241a584df066d036e5bd88390f7a20ec3a2835104160f246048be5105a16f422d85d7107a2a4c2c58b8310220e8c06d85d5181a12744f340dd823a045441b844d023a045440180dd10861fd42bb8105023a045410185dd0512204c20387e681bb13f408a811d10060e3426b8105089a065c3f382250fea03fc24a82031082190c1e482530bca179c30386650396037441289e51026066c16641cb9082137c29688130a0a2a5a06ec3d106620f8c1528b9f17460374057881b07662efc1bd829b105e09cc0e5450d8b2a3172270c0ff19dd12762c584fd0722319c2ac449589e20e3427e85830a1509261248621165510060f18bdf03d10ffe2c0857f0f150f0e4198829103e0eae114862c86ff122c3068c6c86df0cc466f865a86a320e42be883a85ef057405b42dd85ba0032166cba504820864484845908020d4c227814d16ba001c12781ad06a20ffc26d8be904d908be22d849c8397122416640ed8be611e2009c01301da04540828bcf0395081e116822f11fd004e07683c30722164c07683c300260dfc08a8207179e0c642708119081a1cec3a582f70e862e4428780db06dd081e5e7820686ff045407683c3092a03bc18c8bcf09c20eac1ed8bcf065e143c08c840d0e761cfc3a18b9109f20dfc2ad82750cee1cdc1b080cd1641138608c8740892b045407683c3179e004c10343c381da0d560d084d681db03b45bd835508990a26116857705110d561e18013022a047442187e70fea200c1aa85770c72080c5ea44938c72124633e85ed045a094a1e1c0ed16f60f0c226c115023a20fa203c61709ad0f0e076801307862dec2bb8581022a210a1e1c0ed16f60f0c0098115023a204c42188030bba1fd21e1c0ed16f60ef626b861702090bde08a873c85b30bdc24282d90a190ce64a28cca8513177c129420782321d32076c20701da1132103c0ed040e046414481150e750a2608a81090e71081e0768013023204543a6413f81c208f430a40ed827e0a241c88339022a041c32380ed108a205c3e180db077903b61c88bad020e04541e1850f080e036c07687c1104e302441888050a5619d45c840ed81b615d42878391175a041c08a83db07860cbc10387b90bae30dc07687bb0cc61edc5ca862501d20a6c5e687ae840f088c10383c318120d6e2ba835b0fe1101e40a833f0f690ef62898c0910662eb41de882906df14ac33a435b8bae0dbc400433f8aea30244078bad0bae203219cc289072204fc00983c3065e045408386471032212442387c501b615f46048835175a17545d84289827e004c08a811d1082210c4098223040e1fd209fc013027d081e2ba820b0786139c432833e827f041c08a828907222eb409f87c3100e212442288291812185c27c85770aba20cc3f583b505d619e432986c903360d6a09fc391175a0f0c1058339040e302430b813f100a04243fb413f84160f0c1ab80e90cea199409f83c109ce116c3f843578aea1f8c2eb87e486ab08b411487de840f1f043d982070f710ce642387c5105615f46048617106a1fb4175848918b611f40378821063e02aa144c11d022a07d4401884310822e44114820b17a9081e5c8845b0d9d07d64c289870afe15d44c141ed84ea0b9c2fc41d5879a07520e2c24116c502fe12080e103d9004e00981c5020e045410381f5072233ac26f8bcf02320f0c39c873b017e1cf2103c0ff193a120c18c858d0b1213f45fb80ef0f621edc3dd82890f7107d607f8c9d092600342c481ef040e080c105854d0aaa1a542488544838b004c1aa811503ea03fc64e8493001a) (ReplayFast.packedGroup 6 0xa1c02e811b166a109409a401f94162b64012802f09a2296400f827f0082054c0ab81350cda2c3c2118c7516962d0c53f8cf90b4616d4684802d13ba2894551401f805e296402584d114162b6400f83e5065a0c9404a80a9059229fc0198b430236054c0ab8091161e31940388cf90b4216bc088807a8237009464281ca805f2d1c52c802f167a0ab41fc801e80af106c515402f94b2282c0118b47003e2b640b2812b00ae00bc0548a7f023608c2095ca5902562d1a0a1cab718ad05062618c06827b12ac63f413595b2282c0a9815719aa2c3c5a48c7518ca29fc2548b43083210a467c8bd1087104ae56c81651416008c13f801f07ca04ac59e8b43039616ec2d6823114fe07445a484ab18e504ae56c8165083a282c01180a3055a01b42d5859913ed04660528b3c8083012c5a181cb008216ea02ec2810556105c2db40578952282c02b8b3d09962d245a18429082a282c56c816519360ad202bc0a3055a015c0d0877880af0a1c5a1404b80a2013c09a8b0e805f0f941968b3d01460ab43c083030ef1007e02e8057005e012c08c8321061a02a447388d714fe04ac300885d01e62cac00f818911d612145a4412b91ae221c1158077152e217208cc02f0342015c4678a59167a0ab45a382ab166a109402e802f11ce0bac46b819b19aa0b0a02ec05d034200ba02eca0b00ae230c52c88cf005e012c0e788e705f62cf419282c9033621d41a5805d08be2d1c038847b180e10f45a48095015229fc0198c65161e05dc0a14071946a046202bc02f00ae0c8c47e40578096015c0cd802e80cb0184468402f80ca29641da802f0096282c038838f17922eec18e83a5167a091c0518b47098a2d2458d8293052e1d7c2128375059611fc65d8a7f04fa061c06840719416019452c83b5005e01c45a384d10bde2cf409e817080e3282c0328a59076a00bc0258247167a0c3c2658b49033201c42df80a101a31d4c3af848b0ed101960ce802f89ae012c017805786fe14941e7851b0a8e29641ce854908463194587815715b101062d680a100c900be0a9804b039e0644020816b161e296456c805101a2015c1e78405141600bc2128559169204ac57c402f966a09dc01786270b662d242e4844102810346587804b039e0bcc50580d1166a317466640d18052014401785b30b7617242d68141046201ac2208a7f05562d2416b8b3c80af012c665807100ae12941668b491112236424588ee808306f413f8b470322054c56c8a59143a16ec2d28a0b19f201041e78247167a0c2c050876501a21d4a123c2ad02e1010613f804b199601c402b82cd008106f65a3815315b2296450e85bb0b5a00a41798a0b046229fc0de8765118a00fc3d341bd837a2cf416b8b4309562d22118c04f012e01920dec39702e3028c3ae413d855a0aac1c3413598ea29fa039c2d716d1012e0258073179e2a9462e83c9026a065408f8a5917e21e4a09ac0fb16560e64123407380e606840254073876a0674025c073027a012c61c8c5d02e2302409a82cd03262dec1bf417191a22314470825f166a06f437387a68207020c1218102826b012c0b882cf026a03f20b8c36b176a066c1bf4135874a2e0a063ccb3117608a4450407f8e621d5c5d487548097031c025813505e60e3c1f98bb507460dfc0a9817100fe061c5958cb30f36047c3ac407f82de03c453f8103031206045a48b0f15f2014c5b980370b9a16c403f8079090a087608f87aa82e3090c081818b0ad104d6044833881f703ec440821d10fd04666828b4281f7087c11288a08097012c063c7650187047c3d3404b80960bcc166838f07e60fdc5da83a3074a030c037832701a2031c600856681a31d743af81190ecd031e16680d11692031c08f879e81a3047c21b40c781f6277c4f0856306f609e41458627166a08c452c40c398ba29fc07e832706f203442b28af902e62c3c2538cc3000e296456c8b470186026409a8aa3018e1cc2025c3390096091c595832707862d240c6817087870d6c08f835680970ce41e1804b167a101c1cbc30105f61d6a025c3c305ae012c1cb84078f3e0f4608f875c872f31741cb43c3871e188a19ccc5d14fe0ce41e183c98eba1cc43a2875b04be2cd40de86e68787026452c43278f2a047c3a942cd894a2d24124c3c1090a121c442413d80e6233c26b88b5027a229c10e8b2b048623ac3d28ba9113104f645a88e7110e04f40cd8874827b054c09e845f161e321c5a340419686282c56c8af9083231dc6268040845708ac2528b490492121c166424992f612244a9422b92f2260c2528b490916253a039c3270456138412440718786003c53f80710ebe01dc3a9407180e201cc44243c3909a21643a7800f07850c9e2dc8326878701d453f43c191de223424488dc877f055c52c42458ed2018446a422b8456091459543b590ea233c3b1806114b10d2e048834b168d0e5e27e8391076a114c5a38b3508b6238a193c397077e041442f8857064e21821dfc3970216335c3d487a70f3e0c9e22d83b5168d0bce179832716790ed627e83910c090e5e082810f18ba30e41da885f10ae218442d839710a90ed608587a90f561e9c3cf88fd022a0c443d0439788b6097c1c3cb47199a2cd21c2c3c50a5d043e087874f023e1e42087c10f02161cc21bfc091035e2d1a1adc769090e1d4a1abc795090e)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c02e418d949e0284501417b966e280c1428b2c822f12f4068411399ba0ec2075c9fb02ae27d206ecb0702ae2b4206dc4c50049026e01284c50081018e1c684ed0a15013612c825b05b901060268040809711240bd8c868083012c0fa80410136009463a80db02d6012c224812d01ba065c5cb8c87002a016428d81ad03ce06d41bc80ea8083026c0128c7502d6012c224812d03ea017406e80db004a01a4089846f057e01045ad8ba70a0e340c219827b0655017608b8c190aee1e22025c1a1004a134404d8c7500ba11ac034804a80bb018c02e40eb86d60ddc075850a80c700942368469013604b42688c75017206640d08353172e0b7c003827100d20a4c03183b504ee07f42e582cc82f7146c072405d802601720bac0130aee1604475409b89ae06840cd8197013602dc0ba80a9056228ec25a8348808311942378b5b174e0104219411980020fbc4cb411798321e12089c5fd02260e841d68b7481bb13ac06e411388f6111c2fe40eb88662df2068cad114a2055c58340a395962c040ab8a4a813732dc17b8c0f0b0215dc4a940738afa1e1a034c0a30135018e504809b00260342025c01300e50096012801f8026007a012c02515ea018c0cd804a80c7009403181170225018e0128af5033a012e13c80b6804b012c04a81a1032e066c1238025059e2fec62f8015000e02dc2b084b714a62b4c5038063070e0ab40ee82f301820cdc06b80eb036e1e5a031c4b705ee0e9c2a284f104fe0a1460a8b30804b012c0cd80b703420ce401280a907ce08c2012c04b048e06840cb819b012a0e5c05b856104fa0e1c2278bfb18be0ab4003805903c20b2c05b899306a600944ec8a53140e0394011851f04fe0a1c1428b3900c62cc2012c2cb016e264c1a9817b004a059401189a50a3e039413f8287050a08ac0318acc804b0b2c05b899306a6265c51080e5004a147c13f8287050a08ac5268063857a09ac29380130379012e123806302320a5c167806900960632034c2cf030a068c0a98297038a2cfc5298a7b15a60b2c0148c710b7616b42d28069140d071616781850346054c14b84b714f229445688a1d005216ec2d685a5140a01a6027809719f201a413f82a9065904660898063848e067408c8b3f03be13fc4cd819914a6018c14181b3038a276c4ec83530a6225ac1fe84d509522b4c1658029140e028428f827f050a2cc415e801304d20f4c02e4063816e0ed4145806300be2e4c44141df94f6294c0ce80b7033212a456982cb0052281c04b83b50a3e09f414384cb167104660cc819d048e12a41dc899b09aa13fc4b583fd00aa2d9c4cd8353016e15844c9850308560b2c0bd803502320ab40ee81df05e606cc0e28345014228844cb802507660d1c64d8d08868f06dc0dc8a1914ae0d1c06243458596264c1a281650046269428f83b304fe0a1456682bd04d2004c1e98072868b0b2c4c98a21132e00941d9851f04fe0a1452682bd04d218fc1a283370362035c56443b9833a02dc2548561059605ec1dc84cb0456028c143851f004a008c51043b9856a00dc165827d09010ed600987528147028c527809714ed028e051809f14250e7e53b817316090e5e0098888871f004c3b2417b93ea05944f44119887e15440bd811880d700d403542c38586284c04e89e8870f05ec0bc850313360ad2053c0a713d10dfe27e8c0d0312159a1bec3a317f10dd607e81048697004c3d3434987ce0ce600988e6864f303c0c48bc48643004c44342f786fa0e7a179cb17148e059456140679a02019c54c42cf859e2cfc2568b40859f12c425b8b44852f0a5c59c84b7166d0a5e25d84bd167d0a2e14b828a859b2ccc577817d14e9026e50189e9013627ba141cb4515ea05ec59341fd83fa2bc2140c281165e0a1c500428185020a0c50242cb882a106456942c3813202844f7427784ee28ca15aca7b1426059453542ad95962c9c155c165149509f613b827d02ca2d140be8a7a852f174c2fa41cb8832326c0e5428b991a25442bc895884fb2b540be8a6a84f328cc0b28aac84ef29540be8a12848f05b417b4231967208ae5678165149d05d60ba8af715d605dc537417584560ee40ba8a7c84572c2c0be8a7083fb2cec0be8a76837b23b42bf88e6831f1d9c2ba876882e3317427b413782162182095c3ff0f09046e5358a73036e29a208cc42d026d01ce3b185730ecd01b63c685750f1501ae011804480cf0d24285405d8a8215fc2bc88f0809b03fc606404186ce142a017c27f04d9007e5058ad9003e2c3c52c815702562d0a00fc01f18ea29fc0178a58803f2b6400f8041168e29640148165055228742dd85ad00ce01ac0368b0f009a013c0c284a714fe0464025c1850996063c03989eb085e2fda020c05d15b2046c0208a7f18ea318a020cad915f201745a4801f05520102017cb43003e0aa45058097005e0a1c68282bf1679010652c804b00520264020411b95b2007c1548b430832046c5878a59026b019c61a8c708257007c15481cb0b7616b40338a5882372b645a1841900ba2d2463a8a7f15f231f42e085b518e2296203dc2870c81017602e8b4715b201c60b28a5880bb2d1c5a1805d1691019e014877c80bb007c15481fd0c92166456c8a1d14b1010663e859d00cd00be011804f19f216a4033401f9686282c00f8b3d14b2028c017804b15b2) (ReplayFast.packedGroup 6 0x5b4065800d06220d740d7c58b11f905b6006840d04b200340658497066609540f2415d84a20092086c16d02ba02de009823510e2187443a839d0a4a021c08680b7042e0c7c191831b10da21dc04881af10de08bc43d858b046e2d1a117c39d037a121411742178c3a21d41c8810d175a187443a810d179e187443a8217073a14940438091035e2ce411bc20510cd08be23e822e846b1e4c30e8875021a302442542178c3a21d40868235046e21c430e88750722085c3b782fb10dd08de30e8875021a085c5e782f110ed08d65e78876821b04343c9422f802621ca115c013119d089600988ca843b004c35942198432283c0b38a6c8433058c0b08a148417082c10c420d80261e62105c20d0ed608dc10542198eee1dc411a8774841b08e410541ff88ce2e9c28541f983fe25a40fc896283ff08340ff895a84171dcc11d876c82571b2c279401d84820074095890880f712cc03d40d38aee082a026c04d01a5079e04a84d6827b105409e41e580261ada031c4fb00c5077e29181e483a30c1431941bd8ae20a6a0c7c1f109b906362bd822e804b15bc012417f82fe173c169417b8026229a09cc01311e102263a980890ebd04de09187aa823b004c09187a6822b0414043c013010d042619381a2810f2dec043819b0431021e5bd811d010e085454b810e810f004c04340f78ae205ea043cb7b010d03ae05e8aa6810f0e4407581e703de03dc478818d11de04e410a81bd10c6338c085808681ef07bc08e81e701d603dc0e8818d11fa0c4408a81090f51045608a8136831b2f3c07541158216077a07bc11d01d607bc61c8bcf18ba087460480f711b6231c47688ab0aee0eaa07bcc09027204240c680f711c103ae5bd80ea82131e8408a87a681d703ac3d5818f01d6047462e87970f4604243cc418f8f5203ae075811f031d03ae075811d03de047c62e8755067e1d9a10ec1e7023a087462e85bc843b079c112821d11a5089611281e70f3d08960f781e711a6235401d8894843b15d446a41df83be217a103c01311b507f600988ec83eb004c430406d80da15dc2be878e83cf0f3408e8bda827315f409c40f787020cbc46c88c511de03dc4024187830e068a06dc6cf1721021e00987ab0a1e2eb43cf811502f61e843318311172a03a42ab87950906021c06d41e1856e224a0efc01310ae045442c41dd80261b020e2c01310b506fe0098758836b004c3a7417780262152053c0130eb5029605280a681db0cc4076412b9336312a08ec391023a2eb42c58013025608743b4412b836a05dc08e83910ade07bc2878013025606fc3cc40c38026030a095c3cd0026047c15b876f09c61d5c3ad875f05ca097208ec58b02ee149400985950ade07bc08e8215043204ac0de81c510c6042c3d541c5802607140e8c79f0026042c42b41c5802605ec3318b9501d22e440c9887e837b004c6048617037a235446e83c1115a223422d82eb044a186a0dec013031a228c14488828257004c477889b11a204ac28780131812185c46c8805111204242ad88e119a623120c6cc09002605ec08a8663172a2e44452411d8b1605dc2b781ef036a06f40e281d10cca04740c641d1802619d43d5801317221e620e2c01311aa06fc45141bd83de15bc0bb858b036a06f40e8818d0cca07120e8c1ef0ade05dc2c581b5037a04740e2c1c50cea004c5c880ea838b004c08f8756837b004c1e8418d802605ec231889f09ce239208ec0130cca04740bd83010ed1047622d8665023a06320dac0130b2a1e9c2ca811f071d06362ff86650735062e5ca80e882f7116c1c241778b22004c0bb85950ade07bc476858b021621840bd80130b1623c42b7811f0ece185c4558493111505ee00988ed11e2042c43081ef1172144c1118013023e1d9c6048be511b6234c24282eb0aa6179412941778b221ea2095c7a70026045e085885e81ef09d41ed84f917e62e42075c11f0ed1036e17082df06ce0e841f840a5814a05640ab8a62814f2c44520816515790296571815f1459007e012801e80e70a040bd406995aa29ac0bb8ab280cf29c40ab8a6a80bb03ac4f4404193ea27cc0db89fe804b010406d8067004a010402e8069014a026c03940a583160094221819b08f20fec22b40698316110c05482d703a2128c19582bf08620e4c14a405d80ba019c27e802500820294053806900e5029e22181970336024423c83fb18ce189c1b3863c814b01040338025014a0b0c039c12b07fe01ca052c443032e066c0da406780ce135a04dc18d014a029a033c02500ce31d40cd80a9016e28ec1f381170671019e033802503ba03dc0d1816b00d20ed40de838e80cf010401281dd01ee068c23a832900ba126c23a832d08e213f40338a9901360d3c12b827109d6002c5ac40f781560174020819b01ee071462f40f7808200940cd81dd03be15ac02e851507aa151c22184a3085e159c15c8431016e0f842838119020a0dec07b83b283bf066c02e8041004a0c2466a8515004a108c2a383a509fa319c1b5837483bb0c9c02e41c58b7e04120dec905097a0e7c57841b5812211e4184897282272c0c547833b1619026e27e840a80bb026c012804100ba31d40c584a513d6135c0cd8085016e28ec12583e7040e028a02ec0410136009422181b5094210c4252811303360172089c113034506d604d819700bb)) (q (ReplayFast.packedGroup 6 0x12dc0e5409d818a004c101811b0082027406b8730838b162c0fd837e82e32dec1cc858b01fe084c0e9823702e20e520a5c087029505de2c5839109fa319c1ca800b0732318430884eb0495040e0e383990b162dec1ca8177020630245c183a303b905de0d782e5063e162c07f821309060bac1ca83910c8a0da45bd84df0732004c0e2817702160d2c11a825f0f3d0bae175858b0c3d0bae0fd839916f60e540eec21303a60baa0e2c85903ba215442f886108fa07120bbcb7102ed052e1e7814a85d708dc27b425f84be0cf43098619170a181c30186691826081c2be8bfc85cf08140f042cd87221dba15cc0130e6101b603680130af21d8a036c54f01d62dec03642b180261a0a14ec4c505710a6e00988d2846b004c3d1415582aa26420b0c29b156a058411a429b8146056c11a425984b2055c0ad8a8484b32a3c0b08a80846b028c51c8155144504be158812f02b60a6a064c0c9046a2b040b0825885370554516416d950a035c4fa40f58c120b3206fcadb14b6058459340198532037c00c827901e9011e1428359004e011a033c06705390346068816d02b60a6a15ac3dd06620f2c0a442af855e245403a8900853b2844507815514250a6e0aa8a28842f021c1e78216851f0a642988148846b0324522414985320a6c5bb814882db05b451e408b81160c3c007421984320ad210bc19b0a91084e2c58c0c83c3004c0f08cd9109d078600981e1042e22620f0c31303c22f3c11a41e180261e5c0f0828e83cb13e410941e1802607941898c09112e0bac17881e083cb004c0f2889718120c4a0f2c01303ca22545f2831283cb0c4c00981e50afa0b9a0f2c29d00261214244889f03ca0b462c58102853b0a74009888f16f6227422d84bf0c9e19443038b950cca0b445c889e500de227c31b889083c3078444a42e796f62272147c123113109262bb8271018504d60ab8134828715ec0a140bf848202fa090c2e70241065612480c281df03bc13880eb00260c6420682ff0f3e1e743d082fd16f609d43d4850f051e0cb40ca8794865b08b427242ff823e03aa138c0eb0aea004c08f8b7b0f5103ae0098bcf01d615d45bd876681d72f3c5f3831d014e004c18c875d0b2a021c39882ff0ece09c4660874504be1d5406280ea85ff2f3c00987310a1e14343a286f50ea90bd600988be85ab004c463410f8026043a029c44100a6336a0f9c20103e60c0211fc3df05a908e611c823e844b0bfc17a8224865708ac00982eb11ad0bce00982f2823b047419c4329810e135a117c087031b08bc0c643278bd20bb2189c0130f2e047c3aa43018026224217dc0131169077e0ef80e483f307e447481f711690bde10480ca85e70bcc46b82f111850bce18182f5117d04de09b88ea85c3048c3ce41e38f2a048c19041258cee176c12b40c38186047408b40c3824a030a006c5910019054e0a981e28337054c0cd401d82a600720a2c1530cb102de0a280b68257054c095418782a6061a084c153021103b60a980ec8097054c025414182a6050209fc13f016d0b7e0a98b9685bb311405b42d982a60ec2072c15301c90ace0a982b281bf054c06f42d382a613fa167c1530ad50b360a98c068597054c66a42b982a61762156c1530f050a6e0a984508533054c1a9429782a6271a145c153190d0a0e0a9866c8503054c65e427d82a6266a13dc15317b909e60a98b66841f083c05b416b82d602da0b4c169016d05260a981488347054c0d1419f833e02da0cec19d016d06560ca80b68327064c05b409182a602420a7c153029d05360a9814c84ef11cc05b426782a611e2108c153042106460c880b684bb11d405b40c38186045a006c5ef07960e24043834f09e231a412e80170a8a00c428c82bf183e0034133425d810e28d427a8caa822f0ce408b825d16f615d40fe4271810e13c46348a35093d045e19c838f0696004c4778b7b03fa143c11a86f511c20f2c08b8c0917ca2db446c88d1118a20145d4855b116e185c444425d802623ba12dc0d7153d09660128b0e84af08a46234101820222620ffc025168d04ce6498132801b00340ff4255801a2e9a125c00d0895091e0068412847700345e94239801a1402118c00d16b5088e0648b0f148a0584560421d99a2234a032c23100ca058c0b38a268437030406280310dd9078e5fd810c83bb004c42b41ad96ba25ba05fcc49035a02fa07acc4b053203d45ab415f8026230a097cabd02c22902064c0c902aa0efa064cad902b628c2038c07115b228c40b38ae680e303240388b468193058c0b08a6680cb2b740b08a5e80bf0a141d34049957e2b940af8a2e8037328c02f8064802f021c277400b8016004c189400b875e002c2c5821d18ba0322005c21b03c60ebc009800b0d5e042c344400b843a004c00d800b002e00440248013025e021c207812d080603241c4813118ba134c2b786d103ba1b14185876f093e1bc408641dd80261a0409682d908aa0432097cc090d8a032466985e116ca317435e86d103ba15bc31640c9810e006c005812f019208e40d841e383c6086e00986d683c70ebc096812f010e086c0f1801304461ae211cc41108062dec27b423787f6314a11ac013113508be009821782461e5a0f2c01310f9066e28d8450831b004c44c416d82c22ae20a1c1430319032e0cd80b6801b00343928ca0801b) (ReplayFast.packedGroup 6 0x6403d808b000215bc0438319172605da000c0c10116029400c84a9017e022c03d800114760c240cb819e80030064254807b01a212cc00c807b025e0304045850905ca0434232800b08de09542998537000202fc05680af046210c4200818900fa01241d4829f0102192c07180d4815f006403d812f017e022c06440ad803201ec0868001017e02b404580af0193065c28b40af80321194005846f04aa0f5411884310356268c0d8837b015e0d02060c019044601ea05fcb7b09ad000600c80010232056c0aa40ad96f60632045cb7b020a00645bd807b121207cc2c18019004a032203ec189094901ee00c825d0219017e2648189017d00de20c877e803b004c07d40038006022c00e803700ab004c075808e80070064045801d00062d1401b838f07220104009876900da2d1c2c8876700aa33a433a866501ee1d7402f876f0949017e00c8037003a022c02080130ed2000c02a8b2703122d1202ac01304521d5a00ec019140e00640508a528007006402f8003140e01ec529810d015a01f4050801905a6294c01b81a3055a07fc5a38055063201b400e8013048902b600c8429167d01f600c8b3f0032281c56981cb00fa022e01b84d680fb00645038a5300f600dc0508041038d01ee00c80030306043202fc019140e0064569805f00322ce42418b3f095e1064317405f80322b4c59c8003167e106402f8b0900f62bd202fc037030600a600781a28007006453d801900062cc459f8a53140e0a140148cf8800700645038019000600a62d085c318fa2bd2001c01914a60f1c12d801915a6294c04b8033005200dc158804f024e00c457a8c7d0b82000c05680c0806f006457a8019019603640558a07006e2cfc0868a7b14a6013c0d0809501fa2c9c02f807d03fe2d1c10b808a80fb00644ec80cb140e00dc08689db051e06841f585970a0a04b4062827b036e078202fc01913b2032c5038037021a276c04a80d914f6294c0278b3f01fa2c9c14780ab00be01f207ec03302f203cc685812880fb006407e405f8032281c59f80d914f6294c02781a1012a157c1f58b4502fa01f402f83a705922cc413f82bd064900de00c80d914f6043457a803703022c9c0c28b4502de294c0278095028e31e203ec03702fa01f2083c041011503f602081fe81eb010408b40d980322b4c05a8a0714a6008c0548095019609f400c8b39167e12bc14384190a3e2bd205ac0190219029e00c801c811f01043b4408b80c6030a043c0c316f605d202ac29900aa09f4045400f801e135a038c01902b9012607a86910949006600c80cb0651006604381050422006454b808700920d540b44049822a023c0918013010e04dc26b88a700e201240d08338811f021c0f78115002604dc26b820d00e21e5414481a1018501c611781ef0c2e020c04781a7020e2dfc06c867701fa176c066825680c715f42bb8138802b0c4418580a6801f06642ca83190722010404383dd00c62f3c0a48331079606bc2f7834d05222eec038810d061e197c15a8015051e001c05a812b01c2003a0a4c1e100c62f3c10080410632021c00980ef048a1eac6708a1880c72f3c06285950332010404383dd06620f2c0d785ef00c601c4086830f144a052414780b5001e03841278296801f021c007820b043209c415741c780260d6a081c1030445005600a8299029209e407183b28377112413341af89a2133c2f7419f894a04bc0cac013032905ee18f831b04d905a60ba80c282b3004c063414b8082135a096c33107a60a3a05fc55f0949006608a801905c602fc043814a817f00640438597017e18dc10a40bf810e00642cb84fd042a0b8c5d284d7010602140e98169017d02ce17d821f064100660098019041e021c0f7856f01660bec194819f03260ce4190821f04a617945ca82330b0623aa059c08709ae15bc00c8013041e07bc091879b033e064c1a587950b06087c34787aa814b163c061408f8026021c1104049810e07bc190817b051223aa00cc211065214fc02481d7022a185c00c404980920ca429e853f010e163c2c180c308be041430b8013083e14a425281950149012629e85350a7e14e4117808f0652084402481d91396065c0d7812c809308bc047853d0a7201240ac81b9149202cc062821b068631a20d7c9e303722722047c3290a7a06ec55d821115c2021c04a810501e2185c2c7858301862abc215808f14da02a404284a5035d0716009884c8377084429e89a9135614d429f8087077a04b20b9c17300bd06de0dd81c5163e06dc55441c5838606e454a41bb95ca2a1c0dd8ac4835f06bc25c84b315c506be56e84ab15bd05de0f9802482e30c6c2f7414b833e135a024c0490296055c0b28b1282cf032c26b4163860e01042634161840207820acc15902ae2c4c0e18a9082b3052c0e18a1b02b2285a0a5ca4302b229920a3c5c50b62320a096c1d703b2076c0ef411b85ba09741be4103825e12c406840df961a055c52b40a382c2028a06bc12d028e08e205ac0df013b02740b38163144502761558aca808307140b880ff0426027402081e0813b0e54005858b09fa089c2768246808307140b8839101fe084c1ca84fd035e010467684d9016a08fa020c103021e07140b8858b02060e6407f8213035e021c0628a8b05ae05dc0a581a31526027419a8a9d00822a1454f8a8d0856))) (q (q (ReplayFast.packedGroup 6 0x254054807300ce14dc01980df038604ca016cc6500fa034402e84190122050409781a302de076c09486410b82040c2da8537005a037a00dc0d100ba0244047827f0416055c045807b0a6e01cc081801a8117055c01685b30b76170c2d28cf9011602a40d1816f0252021a053c1d3021a055c0eb404d809a109400780a7015603ec63a8001028a06a204fc09f012e035205bc1ff0029029e0078425059602442748c65011e111c0f48c17016e2f8c05340b797fe0472059c1a10029029e112832a811f0f3c29d801e8113071c0d7828501b1020607b8177050a06da03fc31b0b220242039ccaf003d01b604082850319003e0d0800f0339015614781f2809b026c00a4049899a165a012c3210222071200cc2930032057a00ac015037e004c039876900da01fa00ac013009a00540248025011d0126009804d00921d5c27c808e8093004c3ab80150026013402a80fb014e0ae4009804d011e05bc067804d021606d4024823d0e8a0e04114801501c60f6c009804d00aa03ec625806f01122ee40f2875d0cee02cc1b040a7876a034c04740738082013200ac013009a023c05383b5009a043c0248745065e004c3ab80e1049a094402a80fb07ba0f6c2a784f90c7219d433b86790cfa0ae430785db0ca617b40678381039a0d840d2827301661d74039815f0a3a00543af8cb11772116c0378767170e312c1e781eb06e20a9a00ac15f002a0b6c65a407380e60782059c04d056e057c13a82cd0ebd029e026810f00921d1419780130eae0934128805501f62c842cd8601057203343af806f07020f64053876909f20ba45dc86770eba0d8415b827502bd029e29080a7027d013615c8013191d012602481bf01ea0ae2024c05500261a04006801300921d74070805501f60e241e583e30ece0dbc22d82e70005012607083e30026013411e82b900821da4024851b0ece02cc05b81a5024a1d5a024c04d047a03841c483cb041e01241f48183035902ce02a80fb07120f2c009876701da1174059404d8082013415c83b500261da402a80fb06b61a04006876701d219e432980fd05ca084a07ec01300aa1a0400687670a1e01b407d84bf08aa07543af82a50ead03d60f08b8f00261a0402a80f5001a0104031876917521d5a07dc0c30082047207ac3e501e90316009879e8177004c46e40b38412000a042c121158e12ac0f64083802622c2039c9cd03820cf2026c2b702bd00761088041023a010400e818f00e2020c0a580c50026057c02682431892021445a8073114d02160428383180a18d4329848305da064a042c24301fe15b2026c04d008203f2026c041003a063c0a580c502be02140208071002601340918436809b0e0c0268c04810b0104009801d11ae122400e80830082031429281f90166063c0a5807104a60c9c065401d8106052c27e8041018a004c0af80bb04c201c408e801d0c9a03ec04281431169021600983bb176618c43328085115e3324065408587762ecc3188665002627940e4404d8c6a032c32982ec803b0214080855f0082098424182f7093213f405d811d00e2004c00e8105075e22d40ee804d000e054405180ca83bb0c240a1c1f70455041600983830606050c082812306121e7a080c04105ee007a07ec01303c5020e1208c4b0296090438f8083010a07bc26d852103b9031610a8013008223a40388041178e0bec24a85830026237c0f080c5020207c407e42158026048c3d483e500e2048c5e38673003a1254009815f0f361e8c10883b706962ecc31d85ed199e07820afc21500262324020815e842b085c5bd8214842f0854009879d05aa004c10c8221042e231210cc0130f3a004c46082d50a1e086437a81e0844303bc10a42198aea01c42bb827112e1085e0988013023e1d6c00a8b6505ea06f445e40258a9e092401242158026057e170815e824b2e44067812483ef07dc5e089e484270f34271421180820d5209ecc41027906a60f4812f096603420c7c2f30026231446c82ef067101ce0f081a9031d006600c80728207006408140678032019a04ec019013904be00c812e841f006435a420b803209620b6c01902d9037e00c80de8237006408d40d180320342100c0190431017600c805c827f006409f41138032044a0a9c01902a5019600c8064816f006405b40258032009200fc019003d028e00c80a28233006408c40dd80320372034c01900d1026e00c809a83ff006416141fb803215820f5c01903d507ce00c82b2831f00640c741ef8032116205cc019017107a600c8a3a83bf006450f41dd803216120edc0191465076600c8aac83af00644d341d3803226620e5c01914a1071e00c89d6836f00644ea41b18032292a0d7c01913a506ae00c8a4c834f006453a419f80322c8a0c6c0191605062600c8b2e82fb00645774177803227420bac0190a9505a600c854482bb006453b415b80322cca0aac0191411052600c8a54828f00644d2413780322b52096c019156504ae00c8a20824f00645664117803227d208ac0191431043600c89b4820b006459240fd80322a8a07bc0191315038e00c89ce81b300644c640d58032293a064c01913d1030600c8a02817f006453740af803229e2056c01914d5029600c8a1281170064538408780322baa040c019160d01f600c8a3680f7006458640498032038411e81e88003) (ReplayFast.packedGroup 6 0x654506400580e20c6408340038322000c0138167002e03ec00280190012003c5bd80fb0016047c00e80c505f20082002c56f176a0032001c03103ce2dec01d800301f600cc206831909a606640128005000e00dc0ff402598ba00a2006c04100c5000e01d80310016010c254811f004a0034001845b0189003608f83dd084a0aec23b802f00561114002800706620f2c1d981ff0322024c07080f9003a003410f80a10361009608f800b008612a40c88041018a116c001842518d600940aa4043857e02d40c8813b060e0b94011c11f0952008c010801d04ea01d40bf8041045a007a01dc2e7001500d605980fa8027004c09a402580260d5a011c013086d007600987948037000401840158002059a006c00d05f6048c011400d8096010400e8023001a01140248301017a006c5f18019002a00d401280850105006e0058063040600ea006c0490082012c00d800d0016010c00e404b809203ec02080eb0039012608f8022808b004c4594043826200d400a8083037a009201bc0950119005618d8014806b0c4400a403386460052018c0cb002900b6000811a801b02e4006402b84fe09a2014c27f04d5009e146815e804b004c457402380261e6a010c0130f41007e00987aa803b004c45d401b80261ae200cc15f063e005200bc31d02bd003e18a815e8017004c1b188e90f52042c08f81f5002a002c44582d10c2e22ac09c88b9018e0924333819280170d8c47487a9023e005408581f51812081c0058139049203ac0fe8be511a60874455848b0c7219e432986c90195002e1b1804111d10026185815e80030584004801d0016006c00f80ad012e04b4000812701a205cc0ec4009803a002c00d801f015a025c00a814703ae002400780190042005c03f8023004a0242010c01d0016006c00f80ad012e013200fc01f00360074007800b0002008400a81a3005a025c030816f017e0f5c05740218012007c224800f000200840cb82df002e0a6402c807f00460244047819b06ca009c0af829506da0dcc072402780020224040804a8047112400082c1062e057c0448081009601540244021803602aa00fc009001e007c1548091011e0a0c00e800b0036019c04b801502ae00040c68421120600cc036815f008a04cc03985a30a6e17c403d82630372044c51281de803f0074005801b00ce025c0ab8001031a240c019801f0b4601b4022401f8be20d6406e401b803a0024005800118ea007c0b7801901520054030802302ae006c010818c8047018409381d900430f5c06e40198002006200fc00f0002068c0548018803b002400e80a5000206ac095800f0016076c00c81cb01520a140d1829d02de052463c85c70c5600da00ec021001600cc00081ab02561084004800f1206005400e8197003e09fc18b830d008a0b3c0e585a7029218ac214843a803f057c14281ca803b197400a4009800200640008003004602d4007800b03f60a140af8009000207ec005800300460a1405a800f003a007a011c1ab02ca049a00ec01d035605f40c4802d006a008c0af809501520c341d3813d034e05e40ad805f033d00760af801d012a02a41868027005617dc2d3802900d602fa014c04f0026015a013c027014a072c0ed803306be04f40bc814900be06c200ec1a302de06140c18029029202940e581db095600cc00e40298346060c0b780150052025c1af80be80130c7c004402d802a068c04b8183034d00a600a81a3012e060c057400b80160172010c06f03fd002e00580010032134406c80f70042065c16f828b002e01fc014809100860b04151402981b203dc012c08f0095005e00f83f5012232fc0cd80168043002c63a80b68013005401081a28003000405a8009002a00a4010c18303fd00761a881ca8017000c0648165022d00260d080010016007405a816901f6000c2c1802102ea07ec255800902a6061400386091561008605a819703350076000800301f6117422f829b0042010c05a802d01520c5c1848201003a081c0fa80f300ee02740c08024805b000c03284b903f50086000800301f6117422f829b079a0c6c16280b5032e0a62005c001000603ec22f845d084e002c14d80b5004200240a9800700b6141400f8b6102e205ec1e68c10804312ac0fd400b96f6141400f40098292059409b4001804200240008031069d0006007800b084a0004274800906620084047802d014e17cc60f838b00e614dc5d080b104350006010802d00010086016805d0012003c048826502be0afc016802103d1002e00780150016024415f809a8087165c00f400b801e042400a81ff001e023c0168009030e0cc42128001014e028c27485f3001606cc07081588017002c006402d8012003c2128c750376319415f826502be00b400a80430212030a016c425001e319415f8c750155002600784250012057c1378269000e0afc0168c75089205340c2814f01ae030c021804d832e0052021c3050182027c182815c805b057c0f4805d00430a1c068401b810e055c0ed4009801e109413f804d057e050404882d9050213a46328ce515d2023c11d84470232017400380090042029c1d9801b025600b40508014805b04ac096805100ba04bc04a80a900ce01a40b68033008616842e485af00a601e40e780f101cd006e048808f18ca0174068814104fe106400d8115005a)) (q (ReplayFast.packedGroup 3 0x260f38034800f010400f811f0069000e00a83cd0006138a002c0ef01f5000e00d80030632079a001c01b03ce00040018277060e003c07d80b502760b9400d81910045000e00d81e70002001c0c8800f003600f401f831901f60c1c0008003000a0b941548041032a12940048047001900162b7802d000900265bd800b00120072006c0a114b9002626081d10c9e062c05d400780820f345ed8001000e06440b14007801e0c6407d8007086a0fb40008191060e0f3418c83dd0002000c00d82a9032a27b44c7809913e200240b589f9002627f2004c01b058e306c15080370022095401c400786320c1c000819102c6) (ReplayFast.packedGroup 1 0x10062000c0058b7b03cd000e08f8007003e000c00283c503c2081406d820c800f01040f3400588b60012001c003018900160048005000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17251 : (runProg 6 (evenMask 217) (s17251,get4 s17251 0) p17251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h88 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u83 := (R u92 (R u88 (R u84 Z1020 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1026 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1032 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1033 84) 88) 92)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4995 u76 76) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1530 32),(R Z6849 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2509 113),Z3674⟩,⟨⟨Z333,(R Z5104 u78 78),Z333,Z333⟩,⟨Z1849,(R Z7189 u82 82),Z1849,Z1849⟩,Z2786,(R Z3978 u78 78)⟩,⟨⟨(R Z774 u80 80),Z5234,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2065,Z7597,Z2065,Z2065⟩,(R u107 Z3037 107),Z4420⟩,⟨⟨(R u88 Z1176 88),Z5864,(R u88 Z1176 88),(R u88 Z1176 88)⟩,(R u43 Z2246 43),(R u32 Z3284 32),Z4879⟩⟩,⟨⟨⟨Z35,(R Z5028 u76 76),Z35,Z35⟩,⟨(R u32 Z1575 32),(R (R Z6937 u70 70) u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2532 49),Z3719⟩,⟨⟨(R u16 Z364 16),(R (R Z5127 u78 78) u91 91),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u109 Z1924 109),Z7263,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2835,(R Z4092 u76 76)⟩,⟨⟨(R u16 Z795 16),(R Z5441 u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2094,Z7732,Z2094,Z2094⟩,(R u109 Z3147 109),Z4648⟩,⟨⟨(R u88 (R u84 Z1246 84) 88),(R Z6298 u82 82),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u109 Z2315 109),Z3351,(R (R Z4914 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5049 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1614,(R Z6968 u70 70),Z1614,Z1614⟩,(R u49 Z2694 49),Z3793⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5159 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1983,(R Z7422 u82 82),Z1983,Z1983⟩,(R Z2865 u24 24),(R Z4158 u78 78)⟩,⟨⟨Z1067,Z5505,Z1067,Z1067⟩,⟨Z2178,(R Z7788 u116 116),Z2178,Z2178⟩,Z3202,(R Z4743 u76 76)⟩,⟨⟨Z1326,Z6438,Z1326,Z1326⟩,(R u45 Z2335 45),Z3500,(R Z4933 u76 76)⟩⟩,⟨⟨⟨Z263,(R Z5071 u78 78),Z263,Z263⟩,⟨Z1754,(R (R Z7027 u70 70) u116 116),Z1754,Z1754⟩,Z2754,Z3868⟩,⟨⟨(R u109 Z660 109),(R Z5179 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2047,(R (R Z7479 u82 82) u116 116),Z2047,Z2047⟩,Z2952,Z4240⟩,⟨⟨Z1112,(R Z5638 u90 90),Z1112,Z1112⟩,(R u43 Z2225 43),Z3252,(R Z4762 u78 78)⟩,⟨⟨Z1507,Z6600,Z1507,Z1507⟩,(R u109 (R u107 Z2420 107) 109),Z3596,(R Z4968 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5001 u76 76) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1534 32),(R Z6853 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2513 113),Z3682⟩,⟨⟨Z346,(R Z5111 u78 78),Z346,Z346⟩,⟨Z1858,(R Z7200 u82 82),Z1858,Z1858⟩,Z2797,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u16 Z781 16),(R Z5254 u91 91),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z2079,Z7601,Z2079,Z2079⟩,(R u124 (R u92 Z3097 92) 124),Z4520⟩,⟨⟨(R u88 Z1183 88),(R Z5978 u68 68),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u107 Z2269 107),(R u124 Z3295 124),Z4897⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5034 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1579 32),(R (R (R Z6941 u70 70) u82 82) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u49 Z2576 49),Z3739⟩,⟨⟨(R u88 Z389 88),(R (R Z5134 u78 78) u91 91),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1943,Z7288,Z1943,Z1943⟩,Z2840,(R Z4104 u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5459,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2099,Z7774,Z2099,Z2099⟩,Z3179,Z4704⟩,⟨⟨(R (R Z1301 u90 90) u91 91),(R Z6334 u82 82),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u109 Z2323 109),Z3373,(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5056 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z6988 u70 70),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2714 113),Z3813⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5164 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1996,(R Z7443 u82 82),Z1996,Z1996⟩,(R u88 Z2875 88),(R Z4166 u78 78)⟩,⟨⟨Z1089,Z5567,Z1089,Z1089⟩,⟨Z2201,Z7795,Z2201,Z2201⟩,Z3208,(R Z4747 u76 76)⟩,⟨⟨(R Z1381 u28 28),Z6518,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2339 45),Z3517,(R (R Z4953 u76 76) u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5090 u78 78) u91 91),Z270,Z270⟩,⟨Z1778,Z7044,Z1778,Z1778⟩,Z2771,Z3876⟩,⟨⟨Z676,(R Z5185 u78 78),Z676,Z676⟩,⟨Z2051,(R Z7488 u82 82),Z2051,Z2051⟩,(R Z2968 u60 60),(R Z4320 u90 90)⟩,⟨⟨(R u88 Z1123 88),Z5745,(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u107 Z2229 107),Z3261,(R Z4767 u78 78)⟩,⟨⟨Z1516,(R (R Z6722 u68 68) u70 70),Z1516,Z1516⟩,Z2456,Z3617,(R Z4975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5006 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z6888 u70 70),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,(R u113 Z2519 113),Z3688⟩,⟨⟨Z351,(R (R Z5116 u78 78) u90 90),Z351,Z351⟩,⟨(R Z1885 u68 68),Z7223,(R Z1885 u68 68),(R Z1885 u68 68)⟩,Z2818,(R Z4064 u76 76)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z5264,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z2084,Z7627,Z2084,Z2084⟩,(R u45 Z3115 45),Z4540⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R (R Z6042 u70 70) u82 82),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,(R u124 (R u107 Z2274 107) 124),(R u124 Z3302 124),(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5038 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1585,(R (R Z6945 u70 70) u82 82),Z1585,Z1585⟩,(R u113 Z2613 113),Z3759⟩,⟨⟨(R u65 Z437 65),(R Z5141 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1964,(R Z7412 u82 82),Z1964,Z1964⟩,Z2845,(R Z4124 u78 78)⟩,⟨⟨(R Z906 u20 20),Z5476,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7778,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3184,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨Z1312,Z6406,Z1312,Z1312⟩,(R u109 Z2327 109),Z3388,(R (R Z4924 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5061 u78 78) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (R Z7004 u70 70) u116 116),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,(R u113 Z2725 113),Z3827⟩,⟨⟨(R u107 Z551 107),(R Z5168 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2020,(R (R Z7456 u82 82) u116 116),Z2020,Z2020⟩,(R u88 Z2882 88),(R Z4174 u78 78)⟩,⟨⟨Z1094,Z5579,Z1094,Z1094⟩,⟨Z2205,Z7850,Z2205,Z2205⟩,Z3220,(R Z4753 u78 78)⟩,⟨⟨Z1489,Z6574,Z1489,Z1489⟩,(R u109 Z2360 109),Z3563,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z308,(R Z5095 u78 78),Z308,Z308⟩,⟨Z1782,Z7098,Z1782,Z1782⟩,Z2778,Z3880⟩,⟨⟨Z724,(R Z5192 u78 78),Z724,Z724⟩,⟨Z2055,(R Z7533 u83 83),Z2055,Z2055⟩,(R u124 Z2984 124),Z4350⟩,⟨⟨Z1159,Z5812,Z1159,Z1159⟩,(R u107 Z2234 107),Z3266,Z4783⟩,⟨⟨(R u32 Z1520 32),(R Z6745 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2483 u80 80),Z3633,(R (R Z4983 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5011 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z6908 u70 70),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,(R u49 Z2526 49),Z3712⟩,⟨⟨(R u16 Z355 16),(R (R Z5122 u78 78) u90 90),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1889 u68 68) u116 116),Z7247,(R (R Z1889 u68 68) u116 116),(R (R Z1889 u68 68) u116 116)⟩,Z2827,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z5306,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z2089,Z7702,Z2089,Z2089⟩,(R u109 Z3139 109),Z4596⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R Z6068 u70 70),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,(R u45 Z2307 45),Z3318,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5043 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1591,(R Z6963 u70 70),Z1591,Z1591⟩,(R Z2651 u20 20),Z3763⟩,⟨⟨Z471,(R Z5146 u78 78),Z471,Z471⟩,⟨Z1972,(R (R Z7418 u82 82) u116 116),Z1972,Z1972⟩,Z2852,(R Z4146 u78 78)⟩,⟨⟨(R Z960 u20 20),Z5499,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2155,Z7783,Z2155,Z2155⟩,Z3197,(R (R Z4738 u76 76) u90 90)⟩,⟨⟨Z1316,Z6422,Z1316,Z1316⟩,(R u45 Z2331 45),Z3493,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5066 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7008 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2743,Z3847⟩,⟨⟨Z618,(R Z5174 u78 78),Z618,Z618⟩,⟨Z2038,(R Z7460 u82 82),Z2038,Z2038⟩,(R u113 Z2928 113),(R Z4188 u78 78)⟩,⟨⟨Z1102,Z5586,Z1102,Z1102⟩,(R u43 Z2217 43),Z3236,(R Z4757 u78 78)⟩,⟨⟨Z1497,Z6586,Z1497,Z1497⟩,(R u45 (R u43 Z2393 43) 45),Z3574,(R Z4962 u76 76)⟩⟩,⟨⟨⟨Z321,(R Z5100 u78 78),Z321,Z321⟩,⟨(R u107 Z1818 107),(R Z7140 u116 116),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2782,Z3884⟩,⟨⟨Z764,Z5220,Z764,Z764⟩,⟨Z2060,(R Z7538 u83 83),Z2060,Z2060⟩,(R u43 Z3018 43),(R Z4376 u91 91)⟩,⟨⟨Z1165,Z5843,Z1165,Z1165⟩,(R u107 Z2240 107),(R u32 Z3274 32),Z4868⟩,⟨⟨Z1525,(R (R Z6790 u68 68) u82 82),Z1525,Z1525⟩,(R u49 Z2505 49),Z3653,(R (R Z4989 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4997 u76 76) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1531 32),(R Z6850 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2510 113),Z3675⟩,⟨⟨Z334,(R Z5107 u78 78),Z334,Z334⟩,⟨Z1850,(R Z7191 u82 82),Z1850,Z1850⟩,Z2787,(R Z3979 u78 78)⟩,⟨⟨(R Z775 u80 80),(R Z5243 u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z2066,Z7598,Z2066,Z2066⟩,(R u107 Z3042 107),(R Z4451 u90 90)⟩,⟨⟨(R u88 Z1177 88),Z5865,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u43 Z2247 43),(R u124 Z3291 124),Z4885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5030 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1576 32),(R (R Z6938 u70 70) u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2553 113),Z3722⟩,⟨⟨Z366,(R (R Z5130 u78 78) u91 91),Z366,Z366⟩,⟨(R u109 Z1925 109),Z7264,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2836,(R Z4096 u76 76)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z5442 u90 90),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z2095,Z7769,Z2095,Z2095⟩,(R u109 Z3151 109),Z4675⟩,⟨⟨(R (R u88 Z1251 88) u96 96),(R Z6308 u82 82),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,(R u109 Z2316 109),Z3352,(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z5050 u76 76),Z163,Z163⟩,⟨Z1618,(R Z6969 u70 70),Z1618,Z1618⟩,(R u113 Z2708 113),Z3794⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5160 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1991 u70 70),(R Z7435 u82 82),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2869,(R Z4160 u78 78)⟩,⟨⟨Z1068,Z5508,Z1068,Z1068⟩,⟨Z2196,(R Z7790 u116 116),Z2196,Z2196⟩,Z3205,(R Z4744 u76 76)⟩,⟨⟨Z1327,Z6442,Z1327,Z1327⟩,(R u45 Z2336 45),Z3501,(R Z4935 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5072 u78 78),Z267,Z267⟩,⟨Z1755,(R Z7031 u70 70),Z1755,Z1755⟩,Z2757,Z3873⟩,⟨⟨(R u109 Z663 109),(R Z5181 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2048,(R Z7483 u82 82),Z2048,Z2048⟩,Z2953,Z4248⟩,⟨⟨Z1113,(R Z5645 u90 90),Z1113,Z1113⟩,(R u107 Z2226 107),Z3255,(R Z4763 u78 78)⟩,⟨⟨Z1513,Z6694,Z1513,Z1513⟩,(R u109 (R u107 Z2421 107) 109),Z3613,(R Z4971 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5003 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1535 32),(R Z6855 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2515 113),Z3683⟩,⟨⟨Z347,(R Z5113 u78 78),Z347,Z347⟩,⟨Z1864,(R Z7201 u82 82),Z1864,Z1864⟩,Z2807,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z5257 u91 91),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z2080,Z7602,Z2080,Z2080⟩,(R u124 (R Z3099 u116 116) 124),Z4524⟩,⟨⟨(R u88 Z1184 88),(R Z5994 u68 68),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u107 Z2270 107),(R u124 Z3296 124),Z4899⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5035 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1580 32),(R (R Z6942 u70 70) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2579 49),Z3741⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u80 80),(R (R Z5136 u78 78) u91 91),(R (R (R Z401 u68 68) u70 70) u80 80),(R (R (R Z401 u68 68) u70 70) u80 80)⟩,⟨Z1956,Z7291,Z1956,Z1956⟩,Z2841,(R Z4108 u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5460,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2100,Z7775,Z2100,Z2100⟩,Z3180,Z4708⟩,⟨⟨(R (R Z1302 u90 90) u91 91),(R Z6336 u82 82),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u109 Z2324 109),Z3375,(R (R Z4920 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5058 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z7001 u70 70),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,(R u113 Z2718 113),Z3823⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5165 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z2006,(R Z7453 u82 82),Z2006,Z2006⟩,(R u88 Z2876 88),(R Z4168 u78 78)⟩,⟨⟨Z1090,Z5570,Z1090,Z1090⟩,⟨Z2202,Z7796,Z2202,Z2202⟩,Z3209,(R Z4749 u76 76)⟩,⟨⟨(R Z1382 u28 28),Z6520,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2356 109),Z3519,(R (R Z4954 u76 76) u91 91)⟩⟩,⟨⟨⟨Z272,(R Z5091 u78 78),Z272,Z272⟩,⟨Z1779,(R Z7073 u82 82),Z1779,Z1779⟩,Z2774,Z3877⟩,⟨⟨(R u16 Z682 16),(R Z5186 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z2052,(R Z7492 u83 83),Z2052,Z2052⟩,(R u124 Z2973 124),(R Z4322 u91 91)⟩,⟨⟨(R u88 Z1125 88),Z5789,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u107 Z2230 107),Z3262,Z4770⟩,⟨⟨Z1517,(R (R Z6724 u68 68) u70 70),Z1517,Z1517⟩,Z2475,Z3618,(R Z4977 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5007 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z6892 u70 70),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,(R u113 Z2521 113),Z3707⟩,⟨⟨Z352,(R (R Z5118 u78 78) u90 90),Z352,Z352⟩,⟨(R (R Z1886 u68 68) u116 116),Z7239,(R (R Z1886 u68 68) u116 116),(R (R Z1886 u68 68) u116 116)⟩,Z2821,(R Z4068 u76 76)⟩,⟨⟨(R u16 Z788 16),Z5267,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z2085,Z7628,Z2085,Z2085⟩,(R u45 Z3121 45),Z4548⟩,⟨⟨(R u88 Z1230 88),(R (R Z6044 u70 70) u82 82),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u124 (R u107 Z2276 107) 124),Z3304,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5040 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1587,(R (R Z6950 u70 70) u83 83),Z1587,Z1587⟩,(R (R Z2626 u83 83) u116 116),Z3760⟩,⟨⟨(R u65 Z440 65),(R Z5142 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1965,(R Z7414 u82 82),Z1965,Z1965⟩,Z2846,(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R Z907 u20 20),Z5483,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3186,(R Z4734 u76 76)⟩,⟨⟨Z1313,Z6414,Z1313,Z1313⟩,(R u109 Z2328 109),Z3488,(R (R Z4925 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5062 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(R Z7005 u70 70),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,(R u113 Z2726 113),Z3829⟩,⟨⟨(R u107 Z556 107),(R Z5170 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2021,(R Z7457 u82 82),Z2021,Z2021⟩,(R u88 Z2886 88),(R Z4176 u78 78)⟩,⟨⟨Z1095,Z5580,Z1095,Z1095⟩,(R u43 Z2212 43),Z3232,(R Z4754 u78 78)⟩,⟨⟨Z1490,Z6576,Z1490,Z1490⟩,(R u109 Z2361 109),Z3569,(R Z4959 u76 76)⟩⟩,⟨⟨⟨Z309,(R Z5096 u78 78),Z309,Z309⟩,⟨Z1784,Z7119,Z1784,Z1784⟩,Z2779,Z3881⟩,⟨⟨(R u16 Z732 16),(R Z5209 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z2056,(R (R Z7534 u83 83) u116 116),Z2056,Z2056⟩,(R u124 Z2986 124),Z4352⟩,⟨⟨Z1160,Z5819,Z1160,Z1160⟩,(R u107 Z2235 107),Z3267,(R Z4814 u91 91)⟩,⟨⟨(R u32 Z1521 32),(R Z6755 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2484 u80 80),Z3635,(R (R Z4984 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5024 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1572,(R Z6913 u70 70),Z1572,Z1572⟩,(R u49 Z2528 49),Z3713⟩,⟨⟨Z357,(R (R Z5123 u78 78) u90 90),Z357,Z357⟩,⟨Z1890,Z7257,Z1890,Z1890⟩,Z2830,(R Z4078 u76 76)⟩,⟨⟨(R u16 Z792 16),(R Z5437 u90 90),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z2090,Z7703,Z2090,Z2090⟩,(R u109 Z3141 109),Z4624⟩,⟨⟨(R u88 (R u84 Z1239 84) 88),(R Z6088 u70 70),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,(R u45 Z2309 45),Z3319,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5045 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1592,(R Z6965 u70 70),Z1592,Z1592⟩,(R (R Z2652 u20 20) u60 60),Z3764⟩,⟨⟨Z472,(R Z5147 u78 78),Z472,Z472⟩,⟨Z1975,(R Z7419 u82 82),Z1975,Z1975⟩,Z2854,(R Z4148 u78 78)⟩,⟨⟨Z1042,Z5501,Z1042,Z1042⟩,⟨Z2175,Z7784,Z2175,Z2175⟩,Z3198,(R (R Z4739 u76 76) u91 91)⟩,⟨⟨Z1317,Z6426,Z1317,Z1317⟩,(R u45 Z2332 45),Z3495,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5067 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7012 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2748,Z3854⟩,⟨⟨(R u45 Z628 45),(R Z5176 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2043,(R Z7464 u82 82),Z2043,Z2043⟩,(R u113 Z2934 113),Z4212⟩,⟨⟨Z1103,(R Z5603 u90 90),Z1103,Z1103⟩,(R u43 Z2218 43),Z3237,(R Z4759 u78 78)⟩,⟨⟨Z1500,Z6588,Z1500,Z1500⟩,(R u45 (R u43 Z2394 43) 45),Z3575,(R Z4964 u76 76)⟩⟩,⟨⟨⟨Z322,(R Z5101 u78 78),Z322,Z322⟩,⟨(R u107 Z1827 107),Z7141,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2783,Z3885⟩,⟨⟨Z767,(R Z5223 u91 91),Z767,Z767⟩,⟨Z2061,(R Z7561 u83 83),Z2061,Z2061⟩,(R u124 (R u107 Z3028 107) 124),Z4388⟩,⟨⟨Z1166,Z5846,Z1166,Z1166⟩,(R u107 Z2241 107),Z3278,Z4869⟩,⟨⟨Z1526,(R Z6809 u68 68),Z1526,Z1526⟩,(R u113 Z2506 113),Z3654,(R (R Z4990 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4998 u76 76) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1532 32),(R (R Z6851 u68 68) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨Z335,(R Z5108 u78 78),Z335,Z335⟩,⟨Z1853,(R Z7193 u82 82),Z1853,Z1853⟩,Z2795,(R Z3980 u78 78)⟩,⟨⟨Z776,(R Z5247 u91 91),Z776,Z776⟩,⟨Z2068,Z7599,Z2068,Z2068⟩,(R u124 (R u92 Z3091 92) 124),(R Z4484 u91 91)⟩,⟨⟨(R u88 Z1178 88),Z5868,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u43 Z2249 43),Z3292,Z4894⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5031 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1577 32),(R (R Z6939 u70 70) u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2554 113),Z3733⟩,⟨⟨(R u16 Z368 16),(R (R Z5131 u78 78) u91 91),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u109 Z1931 109),Z7270,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2837,(R Z4100 u76 76)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z5449 u91 91),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z2096,Z7770,Z2096,Z2096⟩,Z3158,Z4676⟩,⟨⟨Z1254,(R Z6314 u82 82),Z1254,Z1254⟩,(R u109 Z2317 109),Z3357,(R (R Z4916 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5052 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z6970 u70 70),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,(R u113 Z2712 113),Z3799⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5161 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1993 u70 70),(R Z7440 u82 82),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u88 Z2870 88),(R Z4162 u78 78)⟩,⟨⟨Z1070,(R Z5521 u91 91),Z1070,Z1070⟩,⟨Z2198,Z7791,Z2198,Z2198⟩,Z3206,(R Z4745 u76 76)⟩,⟨⟨(R Z1330 u28 28),Z6446,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2337 45),Z3505,(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z5088 u78 78),Z268,Z268⟩,⟨Z1768,(R Z7032 u70 70),Z1768,Z1768⟩,Z2768,Z3874⟩,⟨⟨(R u109 Z664 109),(R Z5182 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2049,(R Z7484 u82 82),Z2049,Z2049⟩,Z2956,Z4252⟩,⟨⟨Z1114,(R Z5662 u91 91),Z1114,Z1114⟩,(R u107 Z2227 107),Z3258,(R Z4764 u78 78)⟩,⟨⟨Z1514,Z6696,Z1514,Z1514⟩,Z2435,Z3614,(R Z4972 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5004 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1538,(R (R Z6875 u68 68) u116 116),Z1538,Z1538⟩,(R u113 Z2516 113),Z3684⟩,⟨⟨Z349,(R Z5114 u78 78),Z349,Z349⟩,⟨Z1874,(R Z7206 u83 83),Z1874,Z1874⟩,Z2809,(R Z4056 u76 76)⟩,⟨⟨(R u16 Z784 16),Z5262,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z2082,Z7603,Z2082,Z2082⟩,Z3105,Z4532⟩,⟨⟨Z1190,(R Z5996 u68 68),Z1190,Z1190⟩,(R u124 (R u107 Z2271 107) 124),Z3298,Z4900⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5036 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1581 32),(R (R Z6943 u70 70) u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨Z406,(R (R Z5137 u78 78) u91 91),Z406,Z406⟩,⟨Z1959,(R (R Z7402 u82 82) u83 83),Z1959,Z1959⟩,Z2842,(R Z4116 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2101,Z7776,Z2101,Z2101⟩,Z3181,Z4720⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z6344 u82 82),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u109 Z2325 109),Z3378,(R Z4922 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5059 u78 78),Z194,Z194⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z7002 u70 70),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,(R u113 Z2719 113),Z3825⟩,⟨⟨Z512,(R Z5166 u78 78),Z512,Z512⟩,⟨Z2017,(R Z7454 u82 82),Z2017,Z2017⟩,Z2880,(R Z4170 u78 78)⟩,⟨⟨Z1091,Z5571,Z1091,Z1091⟩,⟨Z2203,Z7812,Z2203,Z2203⟩,Z3210,(R Z4750 u76 76)⟩,⟨⟨(R Z1383 u28 28),Z6528,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2357 109),Z3524,(R Z4955 u76 76)⟩⟩,⟨⟨⟨Z273,(R Z5093 u78 78),Z273,Z273⟩,⟨Z1780,(R Z7078 u82 82),Z1780,Z1780⟩,Z2775,Z3878⟩,⟨⟨(R u16 Z683 16),(R Z5188 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z2053,(R Z7513 u83 83),Z2053,Z2053⟩,(R u124 Z2975 124),Z4326⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5792,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,(R u107 Z2232 107),Z3263,(R Z4772 u91 91)⟩,⟨⟨Z1518,(R (R Z6728 u68 68) u70 70),Z1518,Z1518⟩,Z2478,Z3619,(R Z4978 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5008 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z6897 u70 70),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,(R u49 Z2523 49),Z3708⟩,⟨⟨Z353,(R (R Z5119 u78 78) u90 90),Z353,Z353⟩,⟨(R (R Z1887 u68 68) u116 116),Z7244,(R (R Z1887 u68 68) u116 116),(R (R Z1887 u68 68) u116 116)⟩,Z2822,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z5297,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z2086,Z7697,Z2086,Z2086⟩,(R u109 Z3134 109),Z4552⟩,⟨⟨(R u88 Z1231 88),(R Z6050 u70 70),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u45 Z2300 45),(R u124 Z3307 124),(R (R Z4907 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5041 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1589,(R Z6960 u70 70),Z1589,Z1589⟩,Z2640,Z3761⟩,⟨⟨(R u65 Z446 65),(R Z5143 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1967,(R Z7415 u82 82),Z1967,Z1967⟩,Z2848,(R (R Z4142 u78 78) u91 91)⟩,⟨⟨Z908,Z5489,Z908,Z908⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7781,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3188,(R Z4736 u76 76)⟩,⟨⟨Z1314,Z6416,Z1314,Z1314⟩,Z2329,Z3489,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5064 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7006 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2734,Z3830⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5171 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z2028,(R Z7458 u82 82),Z2028,Z2028⟩,(R Z2887 u116 116),(R Z4184 u78 78)⟩,⟨⟨Z1100,Z5582,Z1100,Z1100⟩,(R u43 Z2213 43),Z3234,(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z1493,(R Z6582 u116 116),Z1493,Z1493⟩,(R u109 Z2363 109),Z3570,(R Z4960 u76 76)⟩⟩,⟨⟨⟨Z310,(R Z5097 u78 78),Z310,Z310⟩,⟨(R u43 Z1789 43),Z7138,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2780,Z3882⟩,⟨⟨Z761,Z5217,Z761,Z761⟩,⟨Z2057,(R Z7535 u83 83),Z2057,Z2057⟩,Z2989,Z4362⟩,⟨⟨Z1161,Z5828,Z1161,Z1161⟩,(R u107 Z2238 107),(R u32 Z3268 32),Z4825⟩,⟨⟨(R u32 Z1522 32),(R (R Z6784 u68 68) u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2485 u80 80),Z3639,(R (R Z4986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5025 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1573 32),(R (R Z6933 u70 70) u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2529 49),Z3715⟩,⟨⟨(R u16 Z358 16),(R (R Z5125 u78 78) u90 90),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u45 Z1892 45),(R Z7260 u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2833,(R Z4080 u76 76)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z5438 u90 90),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z2092,Z7704,Z2092,Z2092⟩,(R u109 Z3143 109),Z4636⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),Z6118,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R u45 Z2312 45),Z3322,(R (R Z4912 u76 76) u78 78)⟩⟩,⟨⟨⟨Z148,(R Z5046 u76 76),Z148,Z148⟩,⟨Z1612,(R (R Z6966 u70 70) u116 116),Z1612,Z1612⟩,Z2681,Z3765⟩,⟨⟨Z475,(R Z5157 u78 78),Z475,Z475⟩,⟨Z1980,(R Z7420 u82 82),Z1980,Z1980⟩,Z2857,(R Z4154 u78 78)⟩,⟨⟨Z1044,Z5502,Z1044,Z1044⟩,⟨Z2176,Z7786,Z2176,Z2176⟩,Z3199,(R Z4740 u76 76)⟩,⟨⟨Z1324,(R Z6430 u116 116),Z1324,Z1324⟩,(R u45 Z2333 45),Z3496,(R Z4931 u76 76)⟩⟩,⟨⟨⟨Z257,(R Z5068 u78 78),Z257,Z257⟩,⟨Z1731,(R Z7019 u70 70),Z1731,Z1731⟩,Z2749,Z3861⟩,⟨⟨(R u109 Z657 109),(R Z5177 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2044,(R Z7475 u82 82),Z2044,Z2044⟩,(R u113 Z2937 113),Z4224⟩,⟨⟨Z1104,(R Z5606 u90 90),Z1104,Z1104⟩,(R u43 Z2222 43),Z3241,(R Z4760 u78 78)⟩,⟨⟨Z1503,Z6596,Z1503,Z1503⟩,(R u109 (R u107 Z2409 107) 109),Z3591,(R Z4965 u76 76)⟩⟩,⟨⟨⟨Z323,(R (R Z5102 u78 78) u90 90),Z323,Z323⟩,⟨(R u107 Z1828 107),Z7142,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2784,Z3886⟩,⟨⟨(R Z772 u80 80),Z5224,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2062,Z7579,Z2062,Z2062⟩,(R u124 (R u107 Z3031 107) 124),Z4392⟩,⟨⟨Z1167,Z5852,Z1167,Z1167⟩,Z2242,(R u32 Z3279 32),Z4872⟩,⟨⟨Z1528,(R Z6815 u68 68),Z1528,Z1528⟩,(R u113 Z2507 113),Z3671,(R (R Z4991 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5000 u76 76) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1533 32),(R Z6852 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2512 113),Z3680⟩,⟨⟨Z336,(R Z5110 u78 78),Z336,Z336⟩,⟨Z1856,(R Z7198 u82 82),Z1856,Z1856⟩,Z2796,Z3984⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z5253 u91 91),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z2077,(R Z7600 u116 116),Z2077,Z2077⟩,(R u124 (R u92 Z3094 92) 124),(R Z4512 u91 91)⟩,⟨⟨(R u88 Z1182 88),Z5871,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u43 Z2251 43),Z3293,Z4896⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5032 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1578 32),(R (R Z6940 u70 70) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨(R u16 Z371 16),(R (R Z5133 u78 78) u91 91),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1939,Z7277,Z1939,Z1939⟩,Z2838,(R Z4102 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5452 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2098,Z7772,Z2098,Z2098⟩,Z3176,Z4703⟩,⟨⟨Z1255,(R Z6316 u82 82),Z1255,Z1255⟩,(R u109 Z2322 109),Z3359,(R (R Z4917 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5053 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1620 u91 91) u96 96),(R Z6983 u70 70),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,(R u113 Z2713 113),Z3800⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5163 u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1994 u70 70),(R Z7442 u82 82),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2874,(R Z4164 u78 78)⟩,⟨⟨Z1083,(R Z5527 u91 91),Z1083,Z1083⟩,⟨Z2200,Z7793,Z2200,Z2200⟩,Z3207,(R Z4746 u76 76)⟩,⟨⟨Z1371,Z6500,Z1371,Z1371⟩,(R u45 Z2338 45),Z3506,(R Z4952 u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z5089 u78 78) u90 90),Z269,Z269⟩,⟨Z1771,(R Z7033 u70 70),Z1771,Z1771⟩,Z2769,Z3875⟩,⟨⟨(R Z665 u78 78),(R Z5183 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2050,(R Z7485 u82 82),Z2050,Z2050⟩,Z2965,(R Z4318 u90 90)⟩,⟨⟨Z1115,Z5738,Z1115,Z1115⟩,(R u107 Z2228 107),Z3260,(R Z4766 u78 78)⟩,⟨⟨Z1515,Z6697,Z1515,Z1515⟩,(R u16 Z2455 16),Z3615,(R Z4974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5005 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1554,(R (R Z6886 u70 70) u82 82),Z1554,Z1554⟩,(R u113 Z2517 113),Z3686⟩,⟨⟨Z350,(R (R (R Z5115 u78 78) u90 90) u91 91),Z350,Z350⟩,⟨(R Z1884 u116 116),Z7218,(R Z1884 u116 116),(R Z1884 u116 116)⟩,Z2815,(R Z4062 u76 76)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z5263,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z2083,Z7604,Z2083,Z2083⟩,(R u45 Z3108 45),Z4536⟩,⟨⟨Z1194,(R Z6018 u68 68),Z1194,Z1194⟩,(R u107 Z2273 107),(R u124 Z3301 124),Z4903⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5037 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1582 32),(R (R Z6944 u70 70) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2612 113),Z3758⟩,⟨⟨(R u65 Z434 65),(R Z5140 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1962,(R (R Z7407 u82 82) u83 83),Z1962,Z1962⟩,Z2843,(R Z4122 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5463,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7777 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3182,Z4732⟩,⟨⟨(R Z1306 u91 91),(R Z6350 u83 83),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2326 109),Z3382,(R Z4923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5060 u78 78) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z7003 u70 70),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,(R u113 Z2720 113),Z3826⟩,⟨⟨(R u43 Z522 43),(R Z5167 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z2018,(R Z7455 u82 82),Z2018,Z2018⟩,(R u88 Z2881 88),(R Z4172 u78 78)⟩,⟨⟨Z1093,Z5577,Z1093,Z1093⟩,⟨Z2204,Z7837,Z2204,Z2204⟩,Z3211,(R Z4751 u78 78)⟩,⟨⟨Z1466,Z6569,Z1466,Z1466⟩,(R u109 Z2358 109),Z3543,(R Z4957 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z5094 u78 78),Z300,Z300⟩,⟨Z1781,(R Z7086 u83 83),Z1781,Z1781⟩,Z2777,Z3879⟩,⟨⟨(R u16 Z685 16),(R Z5189 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z2054,(R Z7532 u83 83),Z2054,Z2054⟩,(R u124 Z2983 124),Z4328⟩,⟨⟨Z1148,Z5798,Z1148,Z1148⟩,(R u107 Z2233 107),Z3264,Z4779⟩,⟨⟨Z1519,(R Z6739 u68 68),Z1519,Z1519⟩,Z2482,Z3620,(R (R Z4980 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5010 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z6904 u70 70),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(R u49 Z2525 49),Z3710⟩,⟨⟨Z354,(R (R Z5120 u78 78) u90 90),Z354,Z354⟩,⟨(R (R Z1888 u68 68) u116 116),Z7246,(R (R Z1888 u68 68) u116 116),(R (R Z1888 u68 68) u116 116)⟩,Z2823,(R (R Z4074 u76 76) u91 91)⟩,⟨⟨(R u16 Z790 16),Z5305,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z2088,Z7701,Z2088,Z2088⟩,(R u109 Z3137 109),Z4592⟩,⟨⟨(R u88 (R u84 Z1233 84) 88),(R Z6066 u70 70),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,(R u45 Z2306 45),(R Z3314 u96 96),(R (R (R Z4908 u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5042 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1590,(R Z6962 u70 70),Z1590,Z1590⟩,(R (R Z2650 u20 20) u60 60),Z3762⟩,⟨⟨Z459,(R Z5144 u78 78),Z459,Z459⟩,⟨Z1969,(R Z7417 u82 82),Z1969,Z1969⟩,Z2851,(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R Z959 u20 20),Z5494,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7782 u116 116),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3195,(R Z4737 u76 76)⟩,⟨⟨Z1315,Z6418,Z1315,Z1315⟩,(R u45 Z2330 45),Z3491,(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5065 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7007 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2736,Z3831⟩,⟨⟨(R u16 Z576 16),(R Z5173 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z2032,(R Z7459 u82 82),Z2032,Z2032⟩,(R u49 Z2902 49),(R Z4186 u78 78)⟩,⟨⟨Z1101,Z5583,Z1101,Z1101⟩,(R u43 Z2214 43),Z3235,(R (R Z4756 u78 78) u91 91)⟩,⟨⟨Z1494,(R Z6584 u116 116),Z1494,Z1494⟩,(R u45 (R u43 Z2383 43) 45),Z3572,(R Z4961 u76 76)⟩⟩,⟨⟨⟨Z320,(R Z5098 u78 78),Z320,Z320⟩,⟨(R u107 Z1815 107),Z7139,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2781,Z3883⟩,⟨⟨Z762,Z5218,Z762,Z762⟩,⟨Z2059,(R Z7536 u83 83),Z2059,Z2059⟩,(R Z2997 u90 90),Z4364⟩,⟨⟨Z1164,Z5830,Z1164,Z1164⟩,(R u107 Z2239 107),(R u32 Z3273 32),(R Z4848 u91 91)⟩,⟨⟨(R u32 Z1523 32),(R (R Z6786 u68 68) u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2486 u80 80),Z3641,(R (R Z4987 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5027 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1574 32),(R (R Z6935 u70 70) u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2531 49),Z3716⟩,⟨⟨Z360,(R (R Z5126 u78 78) u90 90),Z360,Z360⟩,⟨(R u109 Z1918 109),Z7261,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2834,(R Z4088 u76 76)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z5439 u90 90),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z2093,Z7728,Z2093,Z2093⟩,(R u109 Z3145 109),Z4644⟩,⟨⟨(R u88 Z1243 88),Z6182,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u109 Z2314 109),Z3337,(R (R Z4913 u76 76) u78 78)⟩⟩,⟨⟨⟨Z159,(R Z5047 u76 76),Z159,Z159⟩,⟨Z1613,(R Z6967 u70 70),Z1613,Z1613⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨Z478,(R Z5158 u78 78),Z478,Z478⟩,⟨Z1981,(R Z7421 u82 82),Z1981,Z1981⟩,(R Z2864 u24 24),(R Z4156 u78 78)⟩,⟨⟨Z1065,Z5504,Z1065,Z1065⟩,⟨Z2177,(R Z7787 u116 116),Z2177,Z2177⟩,Z3200,(R Z4742 u76 76)⟩,⟨⟨Z1325,Z6434,Z1325,Z1325⟩,(R u45 Z2334 45),Z3498,(R Z4932 u76 76)⟩⟩,⟨⟨⟨Z261,(R Z5069 u78 78),Z261,Z261⟩,⟨Z1742,(R Z7023 u70 70),Z1742,Z1742⟩,Z2750,Z3866⟩,⟨⟨(R u109 Z659 109),(R Z5178 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2046,(R Z7476 u82 82),Z2046,Z2046⟩,Z2946,Z4232⟩,⟨⟨Z1105,(R Z5620 u90 90),Z1105,Z1105⟩,(R u43 Z2224 43),Z3246,(R Z4761 u78 78)⟩,⟨⟨Z1506,Z6598,Z1506,Z1506⟩,(R u109 (R u107 Z2419 107) 109),Z3593,(R (R Z4967 u76 76) u91 91)⟩⟩,⟨⟨⟨Z326,(R (R Z5103 u78 78) u91 91),Z326,Z326⟩,⟨Z1837,Z7144,Z1837,Z1837⟩,Z2785,(R Z3976 u76 76)⟩,⟨⟨(R Z773 u80 80),Z5230,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2063,Z7584,Z2063,Z2063⟩,(R u124 (R u107 Z3033 107) 124),Z4408⟩,⟨⟨(R Z1172 u24 24),Z5855,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u43 Z2244 43),(R u32 Z3280 32),Z4876⟩,⟨⟨Z1529,(R Z6830 u68 68),Z1529,Z1529⟩,(R u113 Z2508 113),Z3672,(R (R Z4994 u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17251 ok17251)
