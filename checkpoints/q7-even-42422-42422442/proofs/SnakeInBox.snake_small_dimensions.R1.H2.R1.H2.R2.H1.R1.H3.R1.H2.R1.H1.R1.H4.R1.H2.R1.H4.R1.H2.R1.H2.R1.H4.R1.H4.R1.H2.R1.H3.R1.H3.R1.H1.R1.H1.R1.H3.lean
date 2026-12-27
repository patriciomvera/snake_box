import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (node (lf 62125695639569) (lf 74769609555976) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 882808885621522488) (lf 1728595) (lf 1728595)) (lf 9445872513899808129212)) (node (node (lf 113260302041231) (lf 105563719991326) (lf 113260302041231) (lf 113260302041231)) (node (lf 66524279119897) (lf 9445579719443640451084) (lf 66524279119897) (lf 66524279119897)) (lf 1663131) (lf 3244301)) (node (node (lf 4228112399) (lf 138551351017536) (lf 4228112399) (lf 4228112399)) (node (lf 4362592317) (lf 114354578456612) (lf 4362592317) (lf 4362592317)) (lf 110016824868412175078228012) (lf 3490135)) (node (node (lf 33538124898317) (lf 9150666020136072118318) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 855787287454646314) (lf 42336231399437) (lf 42336231399437)) (lf 2007157) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 8855301925681393827856) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299827) (lf 936823494652805128) (lf 64325524299827) (lf 64325524299827)) (node (lf 974919) (lf 8560226102284798001212) (lf 974919) (lf 974919)) (lf 9445881521099197104318)) (node (node (lf 44533509398537) (lf 131952670539816) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389140541) (lf 1098959680723779604) (lf 8389140541) (lf 8389140541)) (lf 761937) (lf 3227943)) (node (node (lf 29140078370853) (lf 131955220676686) (lf 29140078370853) (lf 29140078370853)) (node (lf 17181450428) (lf 1062963868517138468) (lf 17181450428) (lf 17181450428)) (lf 69826438291535) (lf 3457383)) (node (node (lf 15839109260) (lf 9150666030031676768320) (lf 15839109260) (lf 15839109260)) (node (lf 8117504253868195217548) (lf 103358119952432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136355885252788) (lf 2064508))) (node (node (node (lf 109962438246537) (lf 100065759117336) (lf 109962438246537) (lf 109962438246537)) (node (lf 16376103093) (lf 7231970428395444469768) (lf 16376103093) (lf 16376103093)) (lf 5973385289) (lf 8658067569)) (node (node (lf 10182836929063844724740) (lf 105564793733166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 9445579723841686962196) (lf 1564735) (lf 1564735)) (lf 7449927719) (lf 3506487)) (node (node (lf 31339370061863) (lf 9371702681051725103134) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302198343) (lf 103358119952422) (lf 5302198343) (lf 5302198343)) (lf 62129856946257) (lf 3375481)) (node (node (lf 61027123585067) (lf 116007603879944) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 936852081955274800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943320) (lf 98967723868206))) (node (node (node (lf 112161729937549) (lf 7379472332187444281368) (lf 112161729937549) (lf 112161729937549)) (node (lf 16510337207) (lf 1062926485121433612) (lf 16510337207) (lf 16510337207)) (lf 761931) (lf 141303956250817)) (node (node (lf 3825410057) (lf 136351522422836) (lf 3825410057) (lf 3825410057)) (node (lf 96114251527134608588390430) (lf 3355836452) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136904835670185) (lf 3178821)) (node (node (lf 1384584) (lf 7527136365566029725736) (lf 1384584) (lf 1384584)) (node (lf 128107132035269) (lf 103358119936042) (lf 128107132035269) (lf 128107132035269)) (lf 111225898279995991730552880) (lf 3359103)) (node (node (lf 26941189365777) (lf 129756532932650) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583965201) (lf 1071986461069115440) (lf 7583965201) (lf 7583965201)) (lf 1040507) (lf 139654083887216)))) (node (node (node (node (lf 155659) (lf 6420223621556246741008) (lf 155659) (lf 155659)) (node (lf 91882494582086001678942224) (lf 882780298319003656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632900) (lf 1062953972912341048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093889002893577470062)) (node (node (lf 26939175854093) (lf 116558836432926) (lf 26939175854093) (lf 26939175854093)) (node (lf 94298575369917379513745432) (lf 1152999578522697742) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 761941) (lf 3424537)) (node (node (lf 999886538786652302) (lf 116561655005256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575929) (lf 140746078748708) (lf 4362575929) (lf 4362575929)) (lf 139104127393965) (lf 3318163)) (node (node (lf 26941055082509) (lf 9371765743541136310324) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 1071960072789655594) (lf 51132458639373) (lf 51132458639373)) (lf 68727597867061) (lf 1376296))) (node (node (node (lf 40134926016521) (lf 7527172381168909221904) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538930286629) (lf 855758700152225800) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777863) (lf 9445777904215524180028) (lf 1777863) (lf 1777863)) (lf 70927023841401)) (node (node (lf 114908697059465) (lf 95669054717996) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738221977645) (lf 81367216291860) (lf 35738221977645) (lf 35738221977645)) (lf 876645) (lf 3162411)) (node (node (lf 10773348927599102173188) (lf 131955623329876) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 46734412161093) (lf 3221569574) (lf 46734412161093) (lf 46734412161093)) (lf 110620845065368920025317422) (lf 3178861)) (node (node (lf 26941189349415) (lf 9372062987713613070400) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 134148203626544) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 100066161770526))) (node (node (node (lf 2885804043) (lf 113259898847256) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 9445579717244617195528) (lf 1499191) (lf 1499191)) (lf 991321) (lf 70926621089857)) (node (node (lf 14228553877) (lf 116559910174766) (lf 14228553877) (lf 14228553877)) (node (lf 69823350956087) (lf 114354578309156) (lf 69823350956087) (lf 69823350956087)) (lf 1908841) (lf 3391803)) (node (node (lf 57728185999399) (lf 7379517371482252951582) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 104457765847078) (lf 1646665) (lf 1646665)) (lf 70926084202577) (lf 3473785)) (node (node (lf 61026049777679) (lf 14160314404) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 1153024867290284080) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072) (lf 136351119769646))) (node (node (node (lf 43431850270727) (lf 7379562404179991855128) (lf 43431850270727) (lf 43431850270727)) (node (lf 35737953558581) (lf 76969169731596) (lf 35737953558581) (lf 35737953558581)) (lf 1007691) (lf 1157564758855909568)) (node (node (lf 84122707067016) (lf 109963377180726) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691307167) (lf 114354578391076) (lf 106115691307167) (lf 106115691307167)) (lf 136355079848104) (lf 3457353)) (node (node (lf 15570641032) (lf 9371810772940340330536) (lf 15570641032) (lf 15570641032)) (node (lf 8560262142083443769540) (lf 130849266073642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192107217) (lf 3473791)) (node (node (lf 62125695688745) (lf 116011093688368) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 134148203675698) (lf 132505178595529) (lf 132505178595529)) (lf 114852675792889672658419772) (lf 7084234350616960499728)))) (node (node (node (node (lf 4630585349) (lf 8855193839290336739344) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158069854226) (lf 74770549096456) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002018649834406084) (lf 1153055653616320568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529086)) (node (node (lf 44533509398543) (lf 139648580960286) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228276267) (lf 8781496933888400261134) (lf 4228276267) (lf 4228276267)) (lf 8389369941) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575985) (lf 1044938474622779428) (lf 8657575985) (lf 8657575985)) (lf 1135039063399170220) (lf 3473761)) (node (node (lf 59926672416781) (lf 7527172407557188288576) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1153025966801928234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 112434528969722038816768052) (lf 1490998))) (node (node (node (lf 79791760605869319544422404) (lf 9150666003643397701648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 936823494652870664) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 9003074061943710777406) (lf 2023635) (lf 2023635)) (lf 70927023808625)) (node (node (lf 114358941237384) (lf 112161729380396) (lf 114358941237384) (lf 114358941237384)) (node (lf 106115557138605) (lf 846758097833050132) (lf 106115557138605) (lf 106115557138605)) (lf 7047258181) (lf 3457327)) (node (node (lf 10847144912193109426215) (lf 138554572243056) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 97926681115943859833552900) (lf 3355836454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140203773255855) (lf 3342703)) (node (node (lf 34637904994343) (lf 8855365006862502707272) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 107756703383600) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114783927) (lf 138549069316126))) (node (node (node (lf 42334217707533) (lf 138548666662936) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638441930791) (lf 8781587002582412951560) (lf 34638441930791) (lf 34638441930791)) (lf 8120901657) (lf 141304359002353)) (node (node (lf 3691192343) (lf 139649654702126) (lf 3691192343) (lf 3691192343)) (node (lf 8523341879) (lf 3355787300) (lf 8523341879) (lf 8523341879)) (lf 66528037642281) (lf 3162431)) (node (node (lf 57727649128485) (lf 6715398561528040243240) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 855787287454646310) (lf 57729259970569) (lf 57729259970569)) (lf 62129722499121) (lf 3219847)) (node (node (lf 91277957943850287122137102) (lf 14160363562) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 936856480001851440) (lf 5436448841) (lf 5436448841)) (lf 1153058410315284712) (lf 109963377180726))) (node (node (node (lf 43433863536647) (lf 9298023787849274884120) (lf 43433863536647) (lf 43433863536647)) (node (lf 35737953558569) (lf 1062926485121482764) (lf 35737953558569) (lf 35737953558569)) (lf 1810643) (lf 3350935)) (node (node (lf 118757524684936) (lf 136351656640566) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200551833775) (lf 140746078683172) (lf 140200551833775) (lf 140200551833775)) (lf 7181262891) (lf 3408207)) (node (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 104457765797930) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856721) (lf 100065222246416)) (node (node (lf 35737416605737) (lf 1153037515701092412) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 1062952873400696882) (lf 114912724066449) (lf 114912724066449)) (lf 114852675792886373586534460) (lf 95667175669776)))) (node (node (node (node (lf 4630814725) (lf 8855220860888101011472) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 74770012258312) (lf 31339638579221) (lf 31339638579221)) (node (lf 729171) (lf 9445588753031174275132) (lf 729171) (lf 729171)) (lf 140204578824383)) (node (node (lf 3288473613) (lf 105564391079976) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751533024952346) (lf 81367216193556) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 16980353229) (lf 3309861)) (node (node (lf 204817) (lf 136353133035596) (lf 204817) (lf 204817)) (node (lf 140750441922748) (lf 1062953972912341028) (lf 140750441922748) (lf 140750441922748)) (lf 69826572574767) (lf 3162467)) (node (node (lf 90673421238059478307651620) (lf 9298059838636526469184) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1062963868517138474) (lf 130306155323533) (lf 130306155323533)) (lf 136905641074869) (lf 1687630))) (node (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299797) (lf 1044909887320424456) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023575) (lf 8781695128555888640080) (lf 2023575) (lf 2023575)) (lf 8658083905)) (node (node (lf 3422773267) (lf 136350985551916) (lf 3422773267) (lf 3422773267)) (node (lf 105565801316524) (lf 1098959680723943444) (lf 105565801316524) (lf 105565801316524)) (lf 7852564517) (lf 3162419)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (node (lf 13691846853) (lf 114354578391078) (lf 13691846853) (lf 13691846853)) (lf 1144046262788145326) (lf 3482023)) (node (node (lf 34637770743847) (lf 9298276037806919712880) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297862) (lf 134148203675696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 70926621122665) (lf 105564391079976))) (node (node (node (lf 9887797121270329483268) (lf 7526983234382605828120) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855654) (lf 76969169682444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16711885001) (lf 141304358904001)) (node (node (lf 12282224791) (lf 112162266251316) (lf 12282224791) (lf 12282224791)) (node (lf 34638307647519) (lf 114354578341924) (lf 34638307647519) (lf 34638307647519)) (lf 108807456308923179341512744) (lf 3440961)) (node (node (lf 57728186064937) (lf 9297942731852075089960) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754491495030974873608) (lf 1153024867290284070) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 70926083956785) (lf 3441021)) (node (node (lf 15973343374) (lf 116011227922474) (lf 15973343374) (lf 15973343374)) (node (lf 62127843418129) (lf 1062963868517138480) (lf 62127843418129) (lf 62127843418129)) (lf 1153058410180968664) (lf 136352327729216))) (node (node (node (lf 113810124972175) (lf 94568603549726) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524279136281) (lf 846753699786522636) (lf 66524279136281) (lf 66524279136281)) (lf 1728715) (lf 3293449)) (node (node (lf 221203) (lf 112163071557696) (lf 221203) (lf 221203)) (node (lf 1144019871287656622) (lf 134148203626532) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 68727060930605) (lf 3424597)) (node (node (lf 59926672416811) (lf 8855301942174068244526) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167996939) (lf 104457765847082) (lf 5167996939) (lf 5167996939)) (lf 1153054011731837136) (lf 100065759117336)) (node (node (lf 62126769446957) (lf 639585917635510280) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 1062953972912341042) (lf 941365585509941392) (lf 941365585509941392)) (lf 139104664527037) (lf 109960827043856))))) (node (node (node (node (node (lf 90117) (lf 138548129792016) (lf 90117) (lf 90117)) (node (lf 62126769446929) (lf 74770012209160) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 1044938474622779448) (lf 696403) (lf 696403)) (lf 9335178535360133824700)) (node (node (lf 113261375783055) (lf 109961766567966) (lf 113261375783055) (lf 113261375783055)) (node (lf 66524816023593) (lf 846754799298068494) (lf 66524816023593) (lf 66524816023593)) (lf 2056347) (lf 3293453)) (node (node (lf 10551816850382935736334) (lf 139650862661696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356228145) (lf 127550328602660) (lf 35738356228145) (lf 35738356228145)) (lf 139104396091597) (lf 3359067)) (node (node (lf 59927477723179) (lf 9298239972726016966702) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162629) (lf 882808885621522474) (lf 59928820162629) (lf 59928820162629)) (lf 68727597867123) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 9150449830861283524624) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1044909887320309768) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 8707800054874742849596) (lf 974871) (lf 974871)) (lf 9445881518900173848766)) (node (node (lf 5436219409) (lf 136350717116456) (lf 5436219409) (lf 5436219409)) (node (lf 4094074925) (lf 1153002877057531924) (lf 4094074925) (lf 4094074925)) (lf 1056849) (lf 3260711)) (node (node (lf 10773132750418941878276) (lf 136353267253326) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 565315) (lf 1099008059235991588) (lf 565315) (lf 565315)) (lf 69826438291503) (lf 3211625)) (node (node (lf 129754989961356) (lf 9298239982621621616704) (lf 129754989961356) (lf 129754989961356)) (node (lf 8707800064226900869260) (lf 104457765797936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135043461982617780) (lf 2080894))) (node (node (node (lf 109962438312073) (lf 105563317338136) (lf 109962438312073) (lf 109962438312073)) (node (lf 134153036538004) (lf 7674692286165279014920) (lf 134153036538004) (lf 134153036538004)) (lf 8120901717) (lf 70926889525313)) (node (node (lf 117110136316053) (lf 109962840309806) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592311) (lf 3221536804) (lf 4362592311) (lf 4362592311)) (lf 7986798631) (lf 3522871)) (node (node (lf 26940786663433) (lf 9371720695450234617886) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912811079) (lf 104457765797926) (lf 6912811079) (lf 6912811079)) (lf 62129856946225) (lf 3408249)) (node (node (lf 61026049810447) (lf 116007872315404) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1044938474622779440) (lf 1712209) (lf 1712209)) (lf 113643749955258445950943288) (lf 100067235512366))) (node (node (node (lf 112161729937549) (lf 7527046284777389129752) (lf 112161729937549) (lf 112161729937549)) (node (lf 135252682399894) (lf 1098955282677268492) (lf 135252682399894) (lf 135252682399894)) (lf 1007709) (lf 1157564759124410608)) (node (node (lf 84628054252196339615170568) (lf 138550545711156) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691372719) (lf 3758489636) (lf 106115691372719) (lf 106115691372719)) (lf 136355549880520) (lf 3293509)) (node (node (lf 1900713) (lf 7600923341861002149928) (lf 1900713) (lf 1900713)) (node (lf 114912455598217) (lf 104457765781546) (lf 114912455598217) (lf 114912455598217)) (lf 111225898279994892218925104) (lf 3383707)) (node (node (lf 62125695688749) (lf 130856044576810) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858317001) (lf 1099008059235991600) (lf 114912858317001) (lf 114912858317001)) (lf 17114833147) (lf 139654620758136)))) (node (node (node (node (lf 9518817189505810874372) (lf 6715371526736136437776) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 91882494649641645356941328) (lf 936823494652755976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762089264516544363790356) (lf 1098982770468175928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14093889002893577470014)) (node (node (lf 26939175854089) (lf 131951999451166) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228358195) (lf 846754799298150414) (lf 4228358195) (lf 4228358195)) (lf 761933) (lf 3359007)) (node (node (lf 999903581552459926) (lf 131954818023496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575921) (lf 855787287454646308) (lf 4362575921) (lf 4362575921)) (lf 138554573168844) (lf 3375457)) (node (node (lf 59926672416805) (lf 7379562420672666271798) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1153024867290284074) (lf 59928551661581) (lf 59928551661581)) (lf 66528305913909) (lf 1409068))) (node (node (node (lf 40134926082057) (lf 8855337954478412857360) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538930286613) (lf 882780298319101960) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023641) (lf 9445795918614033694780) (lf 2023641) (lf 2023641)) (lf 70927023841393)) (node (node (lf 114908697043081) (lf 98967589650476) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723839311925) (lf 81367618945044) (lf 68723839311925) (lf 68723839311925)) (lf 876647) (lf 3195179)) (node (node (lf 30239724216359) (lf 136353669906516) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505183301) (lf 3355787302) (lf 55530505183301) (lf 55530505183301)) (lf 140203907735759) (lf 3244397)) (node (node (lf 34637904994347) (lf 9372081002112122585152) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028331806735) (lf 140746078699568) (lf 61028331806735) (lf 61028331806735)) (lf 8523800631) (lf 105563719991326))) (node (node (node (lf 2885902347) (lf 116558433779736) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796967) (lf 7674701293364533772296) (lf 31339772796967) (lf 31339772796967)) (lf 729113) (lf 8658034753)) (node (node (lf 116560313385109) (lf 131953073193006) (lf 116560313385109) (lf 116560313385109)) (node (lf 69823350956079) (lf 127550328455204) (lf 69823350956079) (lf 69823350956079)) (lf 66527500755017) (lf 3440955)) (node (node (lf 57727112241161) (lf 7527091324072197799966) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 114354578456614) (lf 57729796874311) (lf 57729796874311)) (lf 62129856716849) (lf 3506553)) (node (node (lf 91276186993368266130636814) (lf 116011093688356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 1062953972912341040) (lf 62127843434569) (lf 62127843434569)) (lf 136905775554793) (lf 138550143057966))) (node (node (node (lf 25840603766799) (lf 7527136356769936703512) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772813353) (lf 76969572384780) (lf 31339772813353) (lf 31339772813353)) (lf 614427) (lf 1157563659344281792)) (node (node (lf 972861642219094152) (lf 112162400469046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117039) (lf 127550328537124) (lf 140200686117039) (lf 140200686117039)) (lf 1117024664621220008) (lf 3391821)) (node (node (lf 15570641032) (lf 9298239969427482083368) (lf 15570641032) (lf 15570641032)) (node (lf 7969930299079227113608) (lf 134148203610154) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141303419363561) (lf 3506559)) (node (node (lf 35737416622097) (lf 103359663538232) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858284177) (lf 140746078748722) (lf 114912858284177) (lf 114912858284177)) (lf 114852675792889672658288700) (lf 86871082516496)))) (node (node (node (node (lf 2483134469) (lf 9297915697060171284496) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 846751500763185160) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 8560145037491505184828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304358985967)) (node (node (lf 1140957193) (lf 95668786282536) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455200006170) (lf 9445579720543152078862) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8389369933) (lf 3195173)) (node (node (lf 253977) (lf 113263388508236) (lf 253977) (lf 253977)) (node (lf 96718788228421268288241712) (lf 1062952873400696868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 138554371571884) (lf 3490145)) (node (node (lf 33538124849165) (lf 7822320312737077985344) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 936856480001851434) (lf 130305886871693) (lf 130305886871693)) (lf 112434676543674628493180980) (lf 1572928))) (node (node (node (lf 79791760605869320014209030) (lf 9372026932528314974224) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325255864341) (lf 846751500763332616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 9445804926912800079934) (lf 1728663) (lf 1728663)) (lf 8658083961)) (node (node (lf 114358941221000) (lf 113261241024556) (lf 114358941221000) (lf 114358941221000)) (node (lf 139101174472885) (lf 1098959680723894292) (lf 139101174472885) (lf 139101174472885)) (lf 7047258149) (lf 3178801)) (node (node (lf 10847144907794660253702) (lf 139654083887216) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 117111747322053) (lf 3758489638) (lf 117111747322053) (lf 117111747322053)) (lf 139654084813006) (lf 3375473)) (node (node (lf 26941189316623) (lf 9150666034429723279432) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758518798) (lf 114354578456624) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 139654621749430) (lf 94569274638376))) (node (node (node (lf 42334217674757) (lf 139648178307096) (lf 42334217674757) (lf 42334217674757)) (node (lf 31339772698647) (lf 9002947931467330224136) (lf 31339772698647) (lf 31339772698647)) (lf 14564368585) (lf 141304359002305)) (node (node (lf 3691241495) (lf 100067638165556) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 3758440484) (lf 4228243487) (lf 4228243487)) (lf 62129453998121) (lf 3350935)) (node (node (lf 31338833158153) (lf 7084333443002902364200) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 936852081955274790) (lf 57729796874249) (lf 57729796874249)) (lf 70926084153425) (lf 3375485)) (node (node (lf 131404458745999) (lf 14160379946) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 1044942872669356080) (lf 62127843418185) (lf 62127843418185)) (lf 1153058410315284696) (lf 131953610063926))) (node (node (node (lf 43433863667727) (lf 9371810764144247308312) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524816023607) (lf 1152998479011069964) (lf 66524816023607) (lf 66524816023607)) (lf 1810635) (lf 3514795)) (node (node (lf 118757524668552) (lf 138550679928886) (lf 118757524668552) (lf 118757524668552)) (node (lf 140200551833759) (lf 3758506020) (lf 140200551833759) (lf 140200551833759)) (lf 1941613) (lf 3457359)) (node (node (lf 26941055131685) (lf 7379562416274619760686) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 129749620244522) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419347153) (lf 116557896908816)) (node (node (lf 26941055115281) (lf 1153044112770859068) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178579089) (lf 1071960072789655602) (lf 132505178579089) (lf 132505178579089)) (lf 141304224719085) (lf 98965710602256)))) (node (node (node (node (lf 1006706695) (lf 9371765723749927010320) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864371) (lf 74770549129224) (lf 64325255864371) (lf 64325255864371)) (node (lf 729159) (lf 7674728343549600366652) (lf 729159) (lf 729159)) (lf 140204310388927)) (node (node (lf 44533509398541) (lf 109962437656616) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548349) (lf 81367618846740) (lf 1548349) (lf 1548349)) (lf 1827023) (lf 3326245)) (node (node (lf 532505) (lf 138552156323916) (lf 532505) (lf 532505)) (node (lf 140750441922748) (lf 936856480001851428) (lf 140750441922748) (lf 140750441922748)) (lf 62129856700463) (lf 3195235)) (node (node (lf 90673421238059478307651596) (lf 9371846814931498893376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1099008059235991594) (lf 130305886822541) (lf 130305886822541)) (lf 139104664330421) (lf 1736788))) (node (node (node (lf 110512261177481) (lf 94568200896536) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 1062924286098341896) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002143725928598) (lf 8781713142954398154832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 70926889590897)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 138551351550132) (lf 1153002877057695764) (lf 138551351550132) (lf 138551351550132)) (lf 6778560549) (lf 3359031)) (node (node (lf 31338833174565) (lf 6420223629252828135454) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228717765) (lf 127550328537126) (lf 14228717765) (lf 14228717765)) (lf 139654017433774) (lf 3506545)) (node (node (lf 25841409253391) (lf 9372063014101892137072) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 140746078748720) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926621122617) (lf 136350717116456))) (node (node (node (lf 112711552868493) (lf 7600770210677578252312) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855638) (lf 76969572335628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564270233) (lf 141304224751857)) (node (node (lf 1253401) (lf 113261777895476) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 129749620178980) (lf 69823216672815) (lf 69823216672815)) (lf 136905372803273) (lf 3506497)) (node (node (lf 57727649128457) (lf 9371729708147047514152) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1044939574134423590) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 111225898279995991999184976) (lf 3473789)) (node (node (lf 130854635823246) (lf 116011630624810) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965257) (lf 1071971067906097200) (lf 7583965257) (lf 7583965257)) (lf 2056315) (lf 139650862661696))) (node (node (node (lf 113811198713999) (lf 95668115193886) (lf 113811198713999) (lf 113811198713999)) (node (lf 66524816023605) (lf 855760899175481356) (lf 66524816023605) (lf 66524816023605)) (lf 2056403) (lf 3326217)) (node (node (lf 221195) (lf 113262583201856) (lf 221195) (lf 221195)) (node (lf 1144019871287591070) (lf 140746078699556) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 62129722466349) (lf 3490133)) (node (node (lf 33538124898341) (lf 9150449847353957941294) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893214411) (lf 114354578456618) (lf 13893214411) (lf 13893214411)) (lf 1153054011731804368) (lf 105563317338136)) (node (node (lf 62125695672337) (lf 7674485120582419595272) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360118928) (lf 1098982770468175922) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 9445872513900345131228) (lf 112159850332176))))) (node (node (node (node (node (lf 90119) (lf 139647641436176) (lf 90119) (lf 90119)) (node (lf 91880723694654925561987088) (lf 74770549080072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 1098981670956531768) (lf 1745107) (lf 1745107)) (lf 9445872510601273245884)) (node (node (lf 927837191354318991) (lf 112160789856286) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 66524816023577) (lf 846754799298101262) (lf 66524816023577) (lf 66524816023577)) (lf 9224371956932425629850) (lf 3162383)) (node (node (lf 105014032031887) (lf 112163608428616) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592313) (lf 129749620293668) (lf 4362592313) (lf 4362592313)) (lf 139104396091565) (lf 3440987)) (node (node (lf 59926403964941) (lf 9372026949020989390894) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 936852081955274794) (lf 44535388872717) (lf 44535388872717)) (lf 68727597867109) (lf 1294366))) (node (node (node (lf 40133852209157) (lf 9298023783451228373008) (lf 40133852209157) (lf 40133852209157)) (node (lf 64324987412517) (lf 74770549178376) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557378146326) (lf 8781587031169715273788) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 9408965512754617893054)) (node (node (lf 79724190736521) (lf 138549740404776) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 936830091722571796) (lf 8389107765) (lf 8389107765)) (lf 1585337443753328720) (lf 3326247)) (node (node (lf 10773348927599370633253) (lf 138552290541646) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 581699) (lf 1153051255569743908) (lf 581699) (lf 581699)) (lf 61029808201775) (lf 3228009)) (node (node (lf 129754989961356) (lf 9372026958916594040896) (lf 129754989961356) (lf 129754989961356)) (node (lf 8707854109071898132620) (lf 114354578407472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543) (lf 17046683715))) (node (node (node (lf 1006739467) (lf 109961363914776) (lf 1006739467) (lf 1006739467)) (node (lf 16376045716) (lf 8560136001704948105224) (lf 16376045716) (lf 16376045716)) (lf 5973385241) (lf 8658067521)) (node (node (lf 12080840853) (lf 112161863598126) (lf 12080840853) (lf 12080840853)) (node (lf 4362592303) (lf 3758407716) (lf 4362592303) (lf 4362592303)) (lf 6912794663) (lf 3277113)) (node (node (lf 57727649128487) (lf 6715398556030482104350) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 140746078699558) (lf 13893181639) (lf 13893181639)) (lf 62129856913489) (lf 3424633)) (node (node (lf 34637770711055) (lf 116008006533134) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 1062952873400696880) (lf 44535523156041) (lf 44535523156041)) (lf 113643749955258445950812216) (lf 105564793733166))) (node (node (node (lf 13691617421) (lf 9150359763266782461976) (lf 13691617421) (lf 13691617421)) (node (lf 16510279830) (lf 1152998479011020812) (lf 16510279830) (lf 16510279830)) (lf 761883) (lf 1157564759124410560)) (node (node (lf 84122774184073) (lf 139650057355316) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 103358119936036) (lf 106115691372703) (lf 106115691372703)) (lf 136355549880488) (lf 3342661)) (node (node (lf 15570641032) (lf 8855301938875533361192) (lf 15570641032) (lf 15570641032)) (node (lf 128106595131529) (lf 114354578391082) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107241) (lf 3408255)) (node (node (lf 35737416622121) (lf 134154579509290) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595533) (lf 103358120001586) (lf 132505178595533) (lf 132505178595533)) (lf 2072701) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 7084306408210998558736) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 1044909887320260616) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1071984262045827128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093889002893577404478)) (node (node (lf 3288473615) (lf 136350046027806) (lf 3288473615) (lf 3288473615)) (node (lf 4228358187) (lf 7010609502809062080526) (lf 4228358187) (lf 4228358187)) (lf 1024093) (lf 3490079)) (node (node (lf 999903581552459918) (lf 136352864600136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 882808885621522468) (lf 8657575997) (lf 8657575997)) (lf 138554573168812) (lf 3408225)) (node (node (lf 33538393350157) (lf 9371810780636921724982) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 1062953972912341034) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329169461) (lf 1425454))) (node (node (node (lf 79790579942186610048679940) (lf 9371846788543219826704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325524332597) (lf 936823494652854280) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777815) (lf 9445804925813288452156) (lf 1777815) (lf 1777815)) (lf 8658083965)) (node (node (lf 79724123619464) (lf 100067101294636) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311917) (lf 846758097833033748) (lf 68723839311917) (lf 68723839311917)) (lf 942183) (lf 3457325)) (node (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 103358119886886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140203907735727) (lf 3342701)) (node (node (lf 26941189349391) (lf 7600977402648716738632) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 103358120001584) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114800375) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796951) (lf 7674728314962298044424) (lf 31339772796951) (lf 31339772796951)) (lf 8120901705) (lf 8657969217)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 140746078601252) (lf 4228309039) (lf 4228309039)) (lf 66528037642341) (lf 3506491)) (node (node (lf 31339370061861) (lf 7600878300367170224158) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 127550328602662) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 3539321)) (node (node (lf 91277957943850287122169894) (lf 14160314406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965263) (lf 1098982770468175920) (lf 7583965263) (lf 7583965263)) (lf 141303956283625) (lf 139649654702126))) (node (node (node (lf 43432789811215) (lf 7822284261949826400280) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772813337) (lf 846753699786473484) (lf 31339772813337) (lf 31339772813337)) (lf 1007643) (lf 3252619)) (node (node (lf 118757524684948) (lf 113261912113206) (lf 118757524684948) (lf 118757524684948)) (node (lf 140200686117023) (lf 129749620228132) (lf 140200686117023) (lf 140200686117023)) (lf 7315742763) (lf 3490125)) (node (node (lf 3154485291) (lf 9372080988917983051816) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 140746078683178) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192074449) (lf 3539327)) (node (node (lf 62126769446959) (lf 116011093688376) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595473) (lf 855787287454646322) (lf 132505178595473) (lf 132505178595473)) (lf 114852675792889672121417788) (lf 92368640737296)))) (node (node (node (node (lf 4630618117) (lf 8855211853688846254096) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 936823494652772360) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406036) (lf 8707718990081450033212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304358985919)) (node (node (lf 26939175837705) (lf 98967321215016) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104751533025017898) (lf 81366679322644) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 14832804045) (lf 3227941)) (node (node (lf 253969) (lf 116561923440716) (lf 253969) (lf 253969)) (node (lf 141300197744829) (lf 1098981670956531748) (lf 141300197744829) (lf 141300197744829)) (lf 1957999) (lf 3514795)) (node (node (lf 59927477723173) (lf 8855337980866691924032) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1044942872669356074) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028053) (lf 1638472))) (node (node (node (lf 79791760605869320014209028) (lf 9298275985030361579536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538661720085) (lf 882780298319167496) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023623) (lf 9445777908613570691140) (lf 2023623) (lf 2023623)) (lf 70927023808577)) (node (node (lf 3422724115) (lf 116559775957036) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472877) (lf 1153002877057646612) (lf 139101174472877) (lf 139101174472877)) (lf 7315693637) (lf 3211569)) (node (node (lf 10847144912192706764806) (lf 138555109113976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 116561924391109) (lf 103358119936038) (lf 116561924391109) (lf 116561924391109)) (lf 139654084812974) (lf 3441009)) (node (node (lf 61026184060967) (lf 8855365009061525962828) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 127550328602672) (lf 131405666967695) (lf 131405666967695)) (lf 2039929) (lf 98967321215016))) (node (node (node (lf 9887652990688889487364) (lf 6420178589958019465240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424767508519) (lf 76968632811532) (lf 65424767508519) (lf 65424767508519)) (lf 16711885013) (lf 141304358969585)) (node (node (lf 10671562903) (lf 105565196386356) (lf 10671562903) (lf 10671562903)) (node (lf 8523341871) (lf 103358119886884) (lf 8523341871) (lf 8523341871)) (lf 66527500509225) (lf 3375425)) (node (node (lf 57728185999397) (lf 7600842277067709333544) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 1044938474622779430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 70926084153393) (lf 3391869)) (node (node (lf 12752117902) (lf 14160429098) (lf 12752117902) (lf 12752117902)) (node (lf 7583965261) (lf 1153029265336860720) (lf 7583965261) (lf 7583965261)) (lf 1121531563521933528) (lf 139650191573046))) (node (node (node (lf 81605370723237347941498886) (lf 9150503878454858579992) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772715033) (lf 76969169780748) (lf 31339772715033) (lf 31339772715033)) (lf 2056413) (lf 3211529)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 140200551768223) (lf 103358119952420) (lf 140200551768223) (lf 140200551768223)) (lf 68726792478765) (lf 3490127)) (node (node (lf 33538393350187) (lf 7527136368864564609070) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 140746078699562) (lf 1663051) (lf 1663051)) (lf 1153054011731837160) (lf 1245208)) (node (node (lf 62125695672361) (lf 630578718380752904) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178546321) (lf 1098981670956531762) (lf 132505178546321) (lf 132505178546321)) (lf 141304224719037) (lf 100065222246416)))) (node (node (node (node (lf 2617319431) (lf 7379562399781945344016) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834789) (lf 846751500763217928) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 8560172059089269456956) (lf 974937) (lf 974937)) (lf 9445881521099734106334)) (node (node (lf 3288473609) (lf 112161460944936) (lf 3288473609) (lf 3288473609)) (node (lf 4362575925) (lf 846758097832935444) (lf 4362575925) (lf 4362575925)) (lf 2089183) (lf 3162407)) (node (node (lf 532497) (lf 139651667968076) (lf 532497) (lf 532497)) (node (lf 140750441922748) (lf 1044942872669356068) (lf 140750441922748) (lf 140750441922748)) (lf 69826438324303) (lf 3228003)) (node (node (lf 12617883788) (lf 8855355995265201438784) (lf 12617883788) (lf 12617883788)) (node (lf 130306960629901) (lf 1153055653616320554) (lf 130306960629901) (lf 130306960629901)) (lf 138555110105300) (lf 1966192))) (node (node (node (lf 110512261243017) (lf 95667712540696) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460757) (lf 1071931485487300616) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 8781713156148537688168) (lf 1777753) (lf 1777753)) (lf 8658067577)) (node (node (lf 46730922074117) (lf 98967723868206) (lf 46730922074117) (lf 46730922074117)) (node (lf 138551351550124) (lf 7674692292762348781588) (lf 138551351550124) (lf 138551351550124)) (lf 7449944167) (lf 3408183)) (node (node (lf 22542605918217) (lf 7084306415907579953182) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750533) (lf 140746078683174) (lf 14228750533) (lf 14228750533)) (lf 1974385) (lf 3277173)) (node (node (lf 61026049810471) (lf 9372081028500401651824) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 855787287454646320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528306077753) (lf 139649252048936))) (node (node (node (lf 11543904397) (lf 8855148807692109463576) (lf 11543904397) (lf 11543904397)) (node (lf 93696104730989123407757334) (lf 846753699786424332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16711884953) (lf 141304224751809)) (node (node (lf 3825410069) (lf 116560312827956) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672799) (lf 134148203560996) (lf 69823216672799) (lf 69823216672799)) (lf 136905372803241) (lf 3522881)) (node (node (lf 57728185999369) (lf 9371765736944066543656) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 3355836458) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279995991999184944) (lf 3506557)) (node (node (lf 26941189365801) (lf 116012436029482) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436416017) (lf 1062977062656868400) (lf 5436416017) (lf 5436416017)) (lf 8523849851) (lf 116561923440716))) (node (node (node (lf 113811198828687) (lf 98966650126366) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638497305) (lf 1062926485121531916) (lf 31339638497305) (lf 31339638497305)) (lf 1728667) (lf 3178765)) (node (node (lf 1294491) (lf 131954281152576) (lf 1294491) (lf 1294491)) (node (lf 1144019320927797406) (lf 103358120001572) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 68726792233005) (lf 3359063)) (node (node (lf 24741897609229) (lf 9298023799943902789678) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 129749620293674) (lf 1679437) (lf 1679437)) (lf 1153054011597586640) (lf 112160387203096)) (node (node (lf 35737416572945) (lf 7674512142180183867400) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080978823360086160) (lf 1153055653616320562) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 9445872513900345131196) (lf 113259361976336))))) (node (node (node (node (node (lf 155655) (lf 6198817656675055681552) (lf 155655) (lf 155655)) (node (lf 91882494649641645491191848) (lf 846751500763168776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327403610181) (lf 1153024867290284088) (lf 64327403610181) (lf 64327403610181)) (lf 2089087)) (node (node (lf 1187857) (lf 113260301500446) (lf 1187857) (lf 1187857)) (node (lf 66524279021593) (lf 855761998687059982) (lf 66524279021593) (lf 66524279021593)) (lf 1810525) (lf 3277077)) (node (node (lf 105014031999119) (lf 113263120072776) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592305) (lf 134148203675684) (lf 4362592305) (lf 4362592305)) (lf 132507057627309) (lf 3490139)) (node (node (lf 33538393350181) (lf 9298276001523035996206) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162573) (lf 1062952873400696874) (lf 59928820162573) (lf 59928820162573)) (lf 68727597867093) (lf 10603749406))) (node (node (node (lf 40133852274697) (lf 9371810759746200797200) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 846751500763267080) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777875) (lf 9445669817824467091516) (lf 1777875) (lf 1777875)) (lf 2105473)) (node (node (lf 114908697059469) (lf 139649252048936) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107757) (lf 1153002877057581076) (lf 8389107757) (lf 8389107757)) (lf 843877) (lf 3457321)) (node (node (lf 10773348923201055662084) (lf 139651802185806) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1613893) (lf 1153055653616320548) (lf 1613893) (lf 1613893)) (lf 69826438094895) (lf 3342697)) (node (node (lf 1433647) (lf 9298276011418640646208) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 129749620244528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523817079) (lf 92369580261406))) (node (node (node (lf 2885787659) (lf 112160387203096) (lf 2885787659) (lf 2885787659)) (node (lf 134153036538004) (lf 8781496930589865377800) (lf 134153036538004) (lf 134153036538004)) (lf 729161) (lf 8658034801)) (node (node (lf 14228324501) (lf 113261375242286) (lf 14228324501) (lf 14228324501)) (node (lf 8523358271) (lf 103358119854116) (lf 8523358271) (lf 8523358271)) (lf 108203214782563847118569510) (lf 3359035)) (node (node (lf 31338833174537) (lf 7084369466302363254814) (lf 31338833174537) (lf 31338833174537)) (node (lf 13826064583) (lf 103358120001574) (lf 13826064583) (lf 13826064583)) (lf 62129856913457) (lf 3449251)) (node (node (lf 61027123585063) (lf 116008409186324) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436465229) (lf 1071960072789655600) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445145505848) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 6715398552731947221016) (lf 1171471) (lf 1171471)) (node (lf 135252682399894) (lf 76969035513868) (lf 135252682399894) (lf 135252682399894)) (lf 679963) (lf 1157564759124345024)) (node (node (lf 119307280490633) (lf 105565330604086) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117047) (lf 104457765781540) (lf 140200686117047) (lf 140200686117047)) (lf 131957033337000) (lf 3424585)) (node (node (lf 15570641032) (lf 9298023796645367906344) (lf 15570641032) (lf 15570641032)) (node (lf 128107132035209) (lf 129749620228138) (lf 128107132035209) (lf 128107132035209)) (lf 141303419363565) (lf 3441023)) (node (node (lf 26941189333009) (lf 140751649374250) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858316945) (lf 104457765847090) (lf 114912858316945) (lf 114912858316945)) (lf 114852675792889672658419804) (lf 5829855753602429288464)))) (node (node (node (node (lf 2483101701) (lf 7379454313390888255504) (lf 2483101701) (lf 2483101701)) (node (lf 7717969971) (lf 74770012225544) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 1153052355081388088) (lf 134704470204565) (lf 134704470204565)) (lf 14093889002893308969022)) (node (node (lf 5435957263) (lf 138549069316126) (lf 5435957263) (lf 5435957263)) (node (lf 4094058539) (lf 7674692289463813898254) (lf 4094058539) (lf 4094058539)) (lf 6241820749) (lf 3244321)) (node (node (lf 999903581552427150) (lf 138551887888456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543153) (lf 936852081955274788) (lf 4362543153) (lf 4362543153)) (lf 131957301805228) (lf 3440993)) (node (node (lf 59927477755949) (lf 9371864823832450269238) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 1071961172301299754) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 112434676557187077582389300) (lf 1474612))) (node (node (node (lf 79791760605864921497911300) (lf 8855355968876922372112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 1044909887320358920) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 9445831947411052724284) (lf 1728711) (lf 1728711)) (lf 70927023841345)) (node (node (lf 114358941237388) (lf 109962706092076) (lf 114358941237388) (lf 114358941237388)) (node (lf 68723570810925) (lf 81367618961428) (lf 68723570810925) (lf 68723570810925)) (lf 13060808272824844976194) (lf 3359023)) (node (node (lf 10846928735012546469894) (lf 136355548954736) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 97926681115941660810297348) (lf 140746078634022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507191861423) (lf 3285391)) (node (node (lf 61026184060971) (lf 8855355999663247949896) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322785372643846045710) (lf 104457765847088) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 16712130743) (lf 136350046027806))) (node (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 8707800026287440527368) (lf 65424767508531) (lf 65424767508531)) (lf 5973286937) (lf 141304359002361)) (node (node (lf 2080579607) (lf 138550143057966) (lf 2080579607) (lf 2080579607)) (node (lf 4228309023) (lf 3221569572) (lf 4228309023) (lf 4228309023)) (lf 66528037642313) (lf 3522875)) (node (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 140746078748710) (lf 44535120437257) (lf 44535120437257)) (lf 62129722695729) (lf 3187075)) (node (node (lf 91277957943850287122169870) (lf 116011093688358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465169) (lf 1153025966801928240) (lf 5436465169) (lf 5436465169)) (lf 136905641238745) (lf 105565196386356))) (node (node (node (lf 43433863553039) (lf 9150449835259330035736) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279136309) (lf 855760899175432204) (lf 66524279136309) (lf 66524279136309)) (lf 12765696388744587329562) (lf 3293443)) (node (node (lf 972861642219094152) (lf 116560447045686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642808479) (lf 134148203610148) (lf 105015642808479) (lf 105015642808479)) (lf 7449960491) (lf 3359055)) (node (node (lf 10994736874783114616842) (lf 9150485875051465343020) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262138234951729288) (lf 103358119952426) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347177) (lf 1179664)) (node (node (lf 62125695688721) (lf 1153024867290472508) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579145) (lf 936852081955274802) (lf 132505178579145) (lf 132505178579145)) (lf 114852565098911132447113276) (lf 94567664025616)))) (node (node (node (node (lf 2483200005) (lf 7084333429808762830864) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 1044909887320277000) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 8781505966376422457404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358887615)) (node (node (lf 44531361882121) (lf 100066832859176) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751533025017882) (lf 81367081975828) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 16980353237) (lf 3260709)) (node (node (lf 532511) (lf 131955086458956) (lf 532511) (lf 532511)) (node (lf 12953567420) (lf 1153024867290284068) (lf 12953567420) (lf 12953567420)) (lf 69826572574799) (lf 3539297)) (node (node (lf 59926403915789) (lf 9150485886046581620800) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1044949469739221034) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 1671244))) (node (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299813) (lf 936823494652919816) (lf 64325524299813) (lf 64325524299813)) (node (lf 1630359) (lf 8707908152260916215888) (lf 1630359) (lf 1630359)) (lf 8658083953)) (node (node (lf 3422740499) (lf 131952938975276) (lf 3422740499) (lf 3422740499)) (node (lf 139100905971885) (lf 846758097833099284) (lf 139100905971885) (lf 139100905971885)) (lf 7315693605) (lf 3244337)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 104457765781542) (lf 116561924391109) (lf 116561924391109)) (lf 131957436039342) (lf 3457393)) (node (node (lf 61026184060943) (lf 9372026965513663807564) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532684431) (lf 129749620293680) (lf 131405532684431) (lf 131405532684431)) (lf 66528440393785) (lf 100066832859176))) (node (node (node (lf 9887797121270128132100) (lf 7084261376612771282968) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93694038668630720082395158) (lf 76969035464716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564368537) (lf 141304358969537)) (node (node (lf 12282175639) (lf 109963242962996) (lf 12282175639) (lf 12282175639)) (node (lf 8523341855) (lf 104457765732388) (lf 8523341855) (lf 8523341855)) (lf 108807751488355205487820840) (lf 3408193)) (node (node (lf 57727112224777) (lf 8855220874082240544808) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1071960072789655590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129454063665) (lf 3416479)) (node (node (lf 15973466287) (lf 116011093688362) (lf 15973466287) (lf 15973466287)) (node (lf 5436448785) (lf 1044949469739221040) (lf 5436448785) (lf 5436448785)) (lf 1153058410315186392) (lf 131954281152576))) (node (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524279136297) (lf 76969572433932) (lf 66524279136297) (lf 66524279136297)) (lf 1810587) (lf 3227913)) (node (node (lf 253979) (lf 109964048269376) (lf 253979) (lf 253979)) (node (lf 864796144030826654) (lf 129749620244516) (lf 864796144030826654) (lf 864796144030826654)) (lf 68727060930637) (lf 3391829)) (node (node (lf 26941055131661) (lf 7822284274044454305838) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 103358120001578) (lf 5302231115) (lf 5302231115)) (lf 1085498367919587536) (lf 10201096216)) (node (node (lf 35737416605713) (lf 7674476113383164837896) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080978823360118984) (lf 1153024867290284082) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141304224653501) (lf 105562780467216)))) (node (node (node (node (lf 2617368583) (lf 7527136352371890192400) (lf 2617368583) (lf 2617368583)) (node (lf 33538661834773) (lf 882780298319052808) (lf 33538661834773) (lf 33538661834773)) (node (lf 729111) (lf 9445615774628938547260) (lf 729111) (lf 729111)) (lf 9445881521099733975230)) (node (node (lf 5435957257) (lf 113260972589096) (lf 5435957257) (lf 5435957257)) (node (lf 4362575917) (lf 1062930883167944724) (lf 4362575917) (lf 4362575917)) (lf 1826975) (lf 3211559)) (node (node (lf 1297071879068254224) (lf 116562057658446) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 17181450430) (lf 1044949469739221028) (lf 17181450430) (lf 17181450430)) (lf 61030076637231) (lf 3309923)) (node (node (lf 15839232173) (lf 9150539929242110165056) (lf 15839232173) (lf 15839232173)) (node (lf 8707854109071898132676) (lf 3758506032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138555110105268) (lf 2031736))) (node (node (node (lf 109961364504713) (lf 98966247473176) (lf 109961364504713) (lf 109961364504713)) (node (lf 12617949332) (lf 1152996279987929096) (lf 12617949332) (lf 12617949332)) (node (lf 729173) (lf 9445804950002544263272) (lf 729173) (lf 729173)) (lf 70926889590849)) (node (node (lf 46732801155093) (lf 100067235512366) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551150149804) (lf 9002857866071852417044) (lf 138551150149804) (lf 138551150149804)) (lf 7047274535) (lf 3424567)) (node (node (lf 57727112241189) (lf 9297915704756752678942) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 3758506022) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 3252619)) (node (node (lf 34637770743823) (lf 9372081032898448162936) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 882808885621522480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528305946681) (lf 105564659515436))) (node (node (node (lf 13691388045) (lf 6715371531134182948888) (lf 13691388045) (lf 13691388045)) (node (lf 12752183446) (lf 855760899175383052) (lf 12752183446) (lf 12752183446)) (lf 761939) (lf 141304224686273)) (node (node (lf 31337759285257) (lf 131953475846196) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216607263) (lf 140746078634020) (lf 69823216607263) (lf 69823216607263)) (lf 132506789159081) (lf 3547567)) (node (node (lf 89464347826477860678582280) (lf 7379562412976084877352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 3758489642) (lf 128106595147913) (lf 128106595147913)) (lf 111225898279995991998988336) (lf 3539325)) (node (node (lf 35737416622125) (lf 127557509644330) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843385361) (lf 1071984262045827120) (lf 62127843385361) (lf 62127843385361)) (lf 1024123) (lf 131955623329876))) (node (node (node (lf 95668115996815) (lf 100066161770526) (lf 95668115996815) (lf 95668115996815)) (node (lf 66524279119913) (lf 1152998479011119116) (lf 66524279119913) (lf 66524279119913)) (lf 2056395) (lf 3195149)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 104457765847076) (lf 1581121) (lf 1581121)) (lf 110016382146554406048989228) (lf 3424599)) (node (node (lf 59926403964965) (lf 9371810776238875213870) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 140746078748714) (lf 44535388921925) (lf 44535388921925)) (lf 7852679219) (lf 131951596797976)) (node (node (lf 62126769446953) (lf 74769341120520) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823225868432) (lf 855787287454646328) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9445872513900345000124) (lf 131951059927056))))))
set_option maxRecDepth 524288 in
private def p24091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a380c7150e0119de39f86768e0b1d4438246938ea21a4a263c739098d1ab639c86ac8d4f1ce435344258e8e109238cc7470e891bae3ab86ea8dff1d8c37f46c78ec61b1a357c7630d5d1b4e36987308e131b4c39346e58da61b9233cc7090cf11b1639786c48d0f1cbc34344af8e9e12ba368c74f0da11a163a78684898f1c8426344af8e3212ba383c71f095d1c1638d84ae88df1c1423747038e0e11ba37fc70308dd109637f84248e031c042124d39897e04d2208c453092a104269bc0d5021531062d48c40988f0fa46234417880a105a1ddc49b07750ef624d83bc8773126c1dc43bf89360efa1e0c49b0781189624e86248c3b127430e4621893a1882087c49f021d042624f81088217127c085461f893a187a311c49d0c4533ce2f18cf299830b9c6604111893e044269ac34507d60dc2086c49f021934ce66285c49a6312342ee85a71a3d0976068825c9a5f10e40764d2d89360d1421d4d2b86be10ea694c2010ac1349e01c8d2581aa3142376c7150dd9348e37d875c9a3f112431e8d1e9a4309dc2d485c49a3f1d542f547438e86170266dc0c319b534761e48d089a37315c1894d1987b6158268bca4b062534561f3839e8dcf1d1c3734c478a5e311a67cc5e305ea33e2689c12b166534462e387410ec31d8c3b0860a9a1f16bc2cb85d29897178416885ab0c151b2662586c8993f127c1a283eb193d343613b8d0b8b52171a20ac45708291aa624f82f30d51311e24f807d188d102e201840a9a130d041ad4d078e8a1d1c39a4c97992e17f2682c64f0cdf16b42e9400b80161c2433744158b361052681c03907ea02c2651c3451945340601c806501651bee38a86fa8ddf1d8c377481583fe07f440a4cfd8b4e33f267fc2db19d533f628c85610c1e31fc3994cf9893a33e267dc41f083a0972208c4050821104e202841299f3194429686208e6f1ce439b4cf7885a10e42e94cf589a2171a679c49d0c9e16b430f4cf183ca33be0958b3699db1aec3854415880a125c20a4ceb825609721b9c3e906e533a63b486b18e721ac2673c40508291d562e2826184c21d52672c4cf06b5338e24b860299c314b433542618eae1d0a12fc25f0872098266fc5df0b12337615285ea8637196418d4cc18b62330266dc0d719b3115c0764cc1893a194c6604cd78806161c2064cd5876a0212669c03918a133466268742999f197c1904a158b4e2852666c0f704b5332e22d80ec84b7096c664c2970d7a331e3ab86c898f3177463c46bb8ec61aea62ecc5d0d75331663f87408dfb0d043b186fd08491b7636f86dc99871da4379c7390de533062f1861e997f166c24b85fe988b16a41378c44997b0acc19044158186105265dc44d1973133c2e34cb785be322a65ac44707b61292659c079189132c61f683be995f10841ad4cad8b5e174a655c07b189132a61778262994f08dc57d4ca584b61afe3a386be8d131d1c3444a4b94961d82651c52b0771328624e82ed0c3e120c0854c9f80f20eea64ec405092a105264dc4050829104619984109933101420847138e2a1c4a64bc499192b15942874c93893a0bd429686229923177c15085ea991f08345f64c8d88ba03b2645c5190c193226136825a990f127c17280d90215321622e8a4e8d871b7c3614c8388b2136c2eb46f798961bda640c70b18ff1d8c3b04c7d89b615f263dc4990a06180263cc5ab05ba182a63bc5ab0592285263ac34506e131ce3ab87548df31be42f587470eb1294e22e8a52942b17743178a1518db182c632c75518971d5c3b24a5381aa03b2528cc4b0ea9293e06b80ec8d1b1c543464a4d8e261c543a54a4b8ec61b52518c0d70b62098a50ac62f141717742f549fd8b5a27ee2cc89f788aa174a396c019024d104e24a833308251aa62d8861e8bb317645258a31052228822ecc5d918ca282a2ecca151462282c4fb85d91442282c396869d0d2227ec3a781d30d5229424fbca21141605cc516472d9416048c0928019002e004c25b84b9149a27f44fb8a4f14a60e6c62946ab8e5a1a4a2ddc5f90a2503be22e80ee8b1f16ec2c746a989de1aa234ec01f03761a7409984a7095604946368c708d3b1a7434f874f0ea21a443558125095231c602481bb02dd1aa60de84c10d5131be22c84e10ba931b623986908dc71c24371448587260e742424c6b90fa31a6089883e808b0114044805498cf14f42854c65945a053451b4c63881e0322630c56509cd176610b8a368ba3174421585d88e4b1cfc39246a98d3a1aa462fc133000a05ba62ec7630e81041e083807e98b70e6c19e46b98e9e1ae2302c61705f117f62fe84750c091cf6397873c8cff19fc396c7510d6919c6338872c8d431d3c34e466d8cda1a8262cc3b7068d081e1038c3f8d3a1d3c3594c0f8ea21aaa606c6170cd111ce3a786a8874f10b413343a3874e11cc1d146838e121a0a34ac73f0d291c76336871d095d1a2e00f81bb026516f63b1868a8b7330342de85b9181d303661f85bb1819315e3a287470db131563a486e98e721ba21b9c49b188d0db61b9842906d9314e207833c98a3116c0784c4f8e1a31363ab86f698971d5c38646f586ee0e3a339c6730de9312624d834506f60f8c1dd4c47868a0efa079c45d01e103a6079842d01d114a625e84ef0a513116106825a98870c8c1ed83d50659310622882790b89) (q (ReplayFast.packedGroup 6 0x392e070802c92c70124607493d927a0454406496192c60f1c4b04e49805e19dc35b46a58e121a92723c877022620e2722c0130245096622e85d684af096421182569c87003c0934c3f8026049a607c4ef035e0824607816e8dcb007c25f81b3041230fc099467b8dca19ea720c047035205ba557ce41155e08d45794e41843e087454d4df785d237da71fc5a70c6218224d9c449088e26ca4dac0a500bd26c64d889af079226d271ec22f04322b824d6c3d5079a0f6c4d649b1878e0f444d84e3b81520ffa71cc455092e165464c4d438c52350a1b2c365067538de22383c9094938d62238e33891a1292645c5e1191538c606c82e5021d38be1e685170de6182420e8421094a35bc1d646f38ed21dac3798713075a106c2524e2d888e0f6c3b04b7186ca0ce242fc27f04de0a0442f4a3995ee223250bca1716062b2c0a38a0c942f28e409d8153142d28e651c813d16992d7639b87109657125c24c833c835706ac5b88b2b03622d72715c49900c9386e48584d11135283e45084cf113527fe5078151028a056c4ff4a0f9c36055c09f8a0e9c37386c5014e2995e2064c53f4e27827e05145724e25973e2ebc1488b5e974f05b45d34b2395ba2c8c0bc8aee9c47048413f8b089c431fd470fc119108138760f18b629b9337242e34e1b82962b0a5d3c1dd159d2d0e470820d11e12bde089884e8d7b03dc62282cf0d792b465688b43174e05cc57b4b4382f205fc5704ad196e62d740c58ad083572d0c0d581b916612d0e5d181a9168529d6329831e846729d470d8af904662a6270dc231045e2aca53acbe9155e08ec5794a599c3629640b98a749c3705f40bb8ae094d329a45ae818915a11af635e8cc7052520562d388149c33122c2524e1789160f542524e1589160f442524e138b0210422bac57d076a15d2382c70509b1326e23483ac88a7031464d441388a6104a708c45306e1330e293834106ee330c3084e0f8bbe17aa1f4c3e90a5615ea706c03b0161382e2f087609c1310b421b836e9c0f062c56b4e05822621f2701c1150fc936fe01d8dbe9c03034c6e3cc4b0d86371a6ffcda1064537f61fa80b29beb03dc15285df1be91b0616780d3188a03dc360868d020537ee24c85090c0137e61da83fa9bef01dc0864df5841a0b3c6648c449b7716a46dd40cf81a2033c43f4df38b52169c47a4df185d201dc0874def85da187a6f6c2e9021d37ae2ef84f70bd9311606982cf188937a631e848d14f1379e381875c9bcb0b340b68b909bc713f42f64dbf89be0fd41b64a798b1236fa536c58914bb0a946984181830229b452e8b610326299a536c1730312061c5364a5d82f605f453c418194ba2b9452b8181159d297652e8a55031a2b526f0c1730316061c5c34bc582f605fc5e24a5d82ee05d452e494585aa0b5c4a24ddf899e1c7a6eec505033d376e03d80b09b7718c46dd4dd98c1e32042524ca782e60cb25fec17b030e2db2593cb2717fa329c5fb4bfd8442089458b4b27964e2ff46174dd78a06375628280608ec31d842524dd3893e127417e481b8b4e16a440d4dd181a231126e7c3290815348e6918a0a9b9b1624699c5dd1a66182a6e5c7130949372652684a497fb08745fe46c38d861db26e3c2d1188937166208dc3998a312a6e0cc7f189536fe3aa8cde9b7b16ac652cca50ecd303e60786b49b7734cc6254db9807a035c6284db78a5a188a310c52d0c411d863b0870a9b6b008c0b54db38b0e17126d8c5190c1d36be2f082d50c1536b629583b89b57163466e4da98652306a645c2d51915369e2d385c48cdf195c3374cdd8bbe33726d2c28709a217226d1c4e10bad3686372869a9b3f019c0844cd199a217026cec2970d9f1b3c3af4d9b84de17126ccc3450771365e06b80f09b2b00f40744d93807203a26c8c3770dfd363e28183f30af9363624083a49b170d043a34d8988ba13742eb4d45891210fc1e883291a89361e26e85d09b0b13546864d83806e03a26c0c64f0bc635fe2d6861c9afb02ec6bdc02301d135e601b80f09aef16ac6a04d7589be05aa6b9c1e71a2535c621c80f09adf1bcc3884d6d81aa03c26b5c3270b0232626b4c2f302150e3e193838e9acf348c2f34d539aa61da26b2c4390215358e06c85b105e6098a6b0c5b105e618926afc4e10671355e2d38d569abb1754264835a9ab7108c2e24d5989c217426abc5170c11355623486089aa71bcc1d84d518bba169c3044d4f8bc2169c319860a9a1709e46854d4d86820eba382c7050e45352e2ee85e6989f313c2044d35807611642708d349987330c1d64d498d763112658c4890b1632c26a3c2f519e535162058c4d0e1a1292339c6730e75350e2d38d418bba182a69fc10909020f0269ec2f9021d34ee27b855e9a3f008c1ab4cff86f60ee267ec51b07651aae09386ab041532e61bb83ae99631294627840c9947178c31047078c8e32e2005c00b0e0d20562f0860a8ec716c430f4757899e0d723a8c63d0b0e31023a7c5e30c391d1e1bb83ac8e8b175419384c906a91cfe1bd83ba8e7313841b647318bba32da397c6990d060162396c65519051c9e1a283688e43123468f471f8c6233f238dc5ab19fd1c561f48ca28dbf07c440a449b893632c2196c4bb0e590c8e191832c865f0c8c197433186460cc2206c4030819102620184088d9f1b7c36747038e2a) (ReplayFast.packedGroup 6 0x33fa7abc2b7048d369e2c08da69eab00ec7a2467383c619ca4c8c3db07aa26427a9ccc705313d4605d80e29e9f02940ce4f4d988a317465d428584e60a144204d7191de0ca4475442b885635c268cc4cf1a3134462d38d10874b126402d850907493ba63a084631dd10ebe139827b11a502b605680b300ce0f0c1d74f4b8a060fcc2bc4f4996ba15826e7c0671b9d3d1e20888469e8b0fc47894ce38b36338a7a1c07b0a5e126a62acc5519753d0628381a486af0d041e283569e7f035c6694ceb82263c9442142d981a60b646754f3d9e4a1e4a79dc5891b3519ce1a080730a3619ca39fc3e70e7d0e3e1bb838e9e730b9c76d4f378ece3cd638c85c08def350c37b8cd69e67294471b4f3185ce0c7a67ec34119f93c661578f189e5f0a9c2f64efd89223bf2796c12115f90e861f8833307413cae14d83169e531d743898cb49b67110c6d94f2787ea0daa792c0ff173536162268d849e470fcc0594f21899e211278fc33b07413c7601b81609023161c64846df87e602ba1d2c37b07ce0e920fbc6df03ee2e1c4084f1b86820d5278cc4f90bd13c5e0f288a09b170f146c542f18b620bc41334cd78922335a78ac3cb0ac1170e68d85c293171d6438c898a9e27016c0594f1188ae3ab2369c6d30d3519ce2b0867307653c3e24985ed08d20e32786c7370eb53c2e44981fd0fe1356e20f8d5a8b93133c22687190b92108465d4ccb8176332a65cc3c719713c262268f07899e3c0a4c5c27f1dfd257e4c5827712bd3c160f883129d533a8c5258ea899d333a40e74f038b4e03dc16b85e11dde3a843b28767198e1c642e0822d04360a5a780c7191dff13442e14d5b8e32356a6b5c4cf1a15172638c86e70b9235ac1aa4efd817e1be277dc173162d3be62d482730b893bde01d84e29bc7124c6f14ec98b0e17aa670c61f19c2189255bc5df09263b22557caaf15fa2f941118ab69b3b367466e4ef589c6058a6dbc2eb1b6d37f601c8dfc9de731fc307446f884a11ba778c4d51ddf169c2f082d71a21376e1f58dda9ddb00ec0b44ee7899e3b9a775c4fb03f6014453e4ee998fe3a82773c1ef0e3d3b96190831705ce198a771c3610671335e2218cd69d1b1774746476385ce1d8a746ce8d1a853b861bb83c70a4e1bcc3074edf878e38626bac03b1ae93b7632c83209db7196418f4dcd8b4e3732121c719188216041214ed997162db40c38ade9daf14bc03d83bc9dab05b45b64ed383ba2db2766c2a31d993b46224848b0b16313a767c0dd1d1d3b360908b169d833b043a94ec99bc60a9c0b68ec89d970b543b04de38bbe378a1d3c42b074d3b2636782989d8f0b5c40a431b85ce0c6a6f1c2a71bc53b16176807902193b0e2ee87609b3716a46cd4c4f87a20ca462784a49d8331fc6a14ebf8bc23af61e8876090570f444154ebb8b16103275cc2eb14e93ade1518e5782da0a6270dc2d71c15305613085c297e30aac2c485ea83ef1b7c0fb87b2970f07fc0fc87b296e72bb45e28b66851b0a345c68bf9051e3052146c28d170e0a2c5b9428d85220a345f84be387a20f1c483416789c6059a507ce1b09aa283a5cdc1170f092dae08b8e5696472c8c5b5818b02e62e6a5b5cbe302fe2daa697c42b1a5d3a5606b8e9501e13ad675a8309061e2f2275acbbb0616301a180c30106120c141878bbc86030c045d7830b17fd0c06183830117593ace2f1852d0ca21872758c765198e0a5a757c53d099e386a01ac0c31b0500ce01980010069170e2e1841d0b913ab606b8d7888db110c2364a3185e228c2755c0d704cd3aa614f81f906253a9e16382c311e90bbe06c82ef021d373e1fa8e0c891f123c6e74ea58a66075a720c117023a1f9a372c1450dc938be31b8e2e8d7b083435e4deb892637aa6d2c4511b491c1e22387069963112465849b182ee39024d6c9ad13610c76158831c978b05cc5e2494585a22512398c62b0e61342e2288d0a9d4718d475145f1891217c26b4c0d91ad11c5624e87149d4717841638ea09937145c64d860c9d43169c3054e9f996a0f6c38887370ac50eb61e4834107591d562d3875514153a762f08e2e9d370a846f54e998b2e17f274bc66106413a5621582649d2700dc27346f98b1a1be2748cdcb0eb93a3e21f84910b0e18f437cc6f908193a363b28c730bcd3a2e72d8d429d130ac41904e8785820c7a742c5ad0cae096261cc657186f0bac18f446d8b0e11b2337c45d0cdd0396072843a8a8730dc5eb854318713a0e1198ab9042e2a82740c3db03c61c7a704ce0918a139fe15a8320976f2edc5be818b16bd2ede0b9817f176d39f628282b70bf9368e1738a309acf11646d14d3b81aa10ea50bc59708ba34124ffc6551afd17c621f84a488db12446b3840c87b30f6469d440f93fe285a14ac40f06750a4e14a846d052517a62f484630be139ee31383209cf311446e18d0a9cef044c41d47e9822a1fa24a1c2d31285380e0898e029ceb26e4739c62d137539c611e85d29cdf15ac0b146858cf21a6203ac68500e939b631c89bc9cd715bc2724e6986ce0102733c2e3062d399647f86331205253e167894e9cc713cc0d04e6189da05ba72fc1131099397641e811310f5396e16083169cb30d241fb4e57823a1faa72ac68300a9394e35a82089ca3007409a4e4f89de05ba25ec547097a1362726c08700bd24ee4ad82d71275))) (q (ReplayFast.packedGroup 6 0x3e8e2b2850c9937086c64d40859f4602124c2c9790c96191431c8981130636044c2495992b219144a94ee3872e3b8a7e0c4571931135e25f84d69f7f1fcc2c488029f7b00dc0794e57853e395a197c4bb065e3eee6d0832c9f73198418f4e639cc617b26b0cd6909063582177c07705dd02b61a08377015a1bd27bcc2eb1db50ec61d885f088d311242d3846908c21d82699c5870b4e34ca6aace370a4e1c2c3778c7f1aaa0eb2725c5991ef1184629386109bdb03546f64c7187ba1d8262fc03d02c92e4e7b281d318912bfe57f8b4902722eba4a0c2d305aa2502004c009000a092c10884ad02691a960498e4a89df130427781bd18bd1a2e35084730d1612ac63844d782661a9426b460f8c6a169c3074a2197260d44510439f892a0ccc1cf4d5b985a2e2c0de8b5882230bd403e862508fe120c1e0843702212856248858714293526316880498a300f46284d2983ce07424d1c181033a1efa4d0c9a10c7a191c4d14bf1841a09b45f24a7989a234a21fec3fb08220ff2406c2b30d971974190441f81aa04220fbc5df0b120aac13d820d0b5207dc2328bf114f21d4c20f8d4883ef16a414b825b1ab61b2a0f9c1f70f7e07cc4b281fb101907ce0f981f5104106160c28ace978b035c06a82f692e31464293897096272c4c6f08bc516c12c4e5728b1302f22b527dbc0791c613d7e2d38f371d8d3d160a98147158d08de11b8af29e4f08846024ee99dd2086c1188af49dd32bf41128be4987f12dc0cb8c3e9aa7149c0378d530c111d1e3778c7f0e8e10843044eb18b5e098a364c2d51a021b246d74eab85620c5a74ac2e9062d390622383d11bc638665288e189c130b9418b4d9d8b5e3aaa6c8c2e3063d34961e48dc89a0708347588c4a9a03177c1538e5697eb2eec18a8bae962b1aa457cc4831ad12afe2d48de89567177c10682a51b390ec61d8870a949b11242d38637099e293477485c09497292c6254aa185aa3d7a4d2c3c71c323644385497d8b5a188a48ac1710a1d0e8e4d28647122908ee28383a2847308e4322863d12f508e64c3864b12f908d63258dc8843f087c08b81150fed087e5b58880843b087c11a823b046e087455942278fe6045443e421f9542087c58a822715e9087e10f823915f12a8654c8a9d04422a8211dc2351562089455f4235847608d41118bf4993715fc108468580221a140174b27896604a255dc13b025118be3178f86956b1e9c6804a758c560f624ddc2ed14e926a6385885798fe322a40cc5ab01a603dc15185e1041a096a080cc7f0dde145c1d8810119350306060822f04462faa060cabb042e2ad205ac0b501811fa672087e910ad205e5248351183d07f640b81fd040225e240bc81903fe205a4d2c9a90c9a18e44dd49158c9618cc4d247b18912122c48a46f9854a1be23d4c63d0c6624e23d3c7a700723d140b0833d0072116c6288e09086e3c9c27247a7807205847db8d0300ce03a46928e9501861e7c3c78b27056a1e9c36087908f4f1ea43d387b10b5209dc6f44b27833e14142cf87890f42103c31e856f164d3ede01c816109ca103c3c446858d0a0cb26e4c4491b9119ee48d83c7124912c631e864712610c8e2588351006619ec19149898b4e16a44c44fb585da3b6a526c449099e32d452685c09f671d7438985f09943035432b85ad19413ec61258cc705253ebe0ee8b289f5b10140644fab85ca097a7d4c0f701a60b3c0814fa78bc619443544ce788ae339a602cc0515f22fd41148be8980b3e9c58a821718093e9e10a821d160d2cfe106826b167d3e96135812b041a2cfa1d8c6ef18fe0ec20e8c12b03a13e8e03f83bc8ba711742e94fa182a230fa7cfc01f036604ca581cae3160605145624a9b9536089c583472787c61c9a6c8c48b1b210ece2d586390ec10b662d4827705b10ec61d983b1084235527cec43702113e6e2978f709f3303540874f97810e20727cac5ad0caa36226f4c4491bd13cd624684490b4e18ec6a187611d1a1d9c2a68f349f2725f432089789f23035c7bec5af04c9269e7be8645134d3a6e24686411e5d190e3218e9a8c430bac3104f6b887e3daa247c441091d3e3e05280409c5b18dc7164cc3878a330a74ec6371d393a6e2498e9a9b6f16b432b8db69f1b115432e8595195920ce411864d1061209e41386390c9a20ca413c8270c6e20824d3c9a70c7226fa7c5c5151ee13e262c68f188df3123421f86f89f0f17742f64f858a623dc264dc60f0842326a7c1c4dd02c53e062ee860c9343269c32089a0935326a431b89a09eff3dfc4d5864113493dfe31b862d13453df64d4862d134d3dee13a871a9ce73dec3208e729ef726e431b89be8c4319643104f7988aa32727bbc4db06d93aee2248eba9de71c2c28c8ef28eaf0ca43ab4f75891a337a4cac45b1a5920767ba881d07c226522adc4cf0ab53dd61ee83db10413dce2468a0a9ee301ec7b7c3e706f60ef2301c5090c053db62c58d9a9d77122475d4f6b89121022797c5df09f23cba1dcc39907260ee27b4c16d1ecf078c5b6435b80520d6a7b2c37b07c636626d6c37b07ca36b238ac37b0e293d0e1a28f428ce70f2c3394f63899e3a7a7a9cf530ec93346668840c83b701ec0ed4f6183d21c7a770c48b1dc13d7e2f08d109ebb13446864f5b8bc6194463d40ad809e02b27acc50900b60adc0d24cff8786) (q (ReplayFast.packedGroup 6 0x274204bc9c113b6025c4e889c108fa058405a8cd5076a15b429c8d69013a202a05ac9c113b610bc21389dd06d60d3c050880e812f021c053802f069e2772003c01f13a2001c0d98097014a2712003c131025e12b4003821113a5025e2188433036606d44e289e301060ed413289dd01461dc200fc1a7026204bc260801f13c6074c4e24057886210cc13281630f6d002600b803113b6006434c86830d2e1cf434386910d721a84000813b012e02d40c989d3049610c42198265016e271c004840500ae225c47780c7007a0ca447440b7853602ec11f88d2816b1b8c4eb80b713ca274c05c89c701ba02d205cc23d1f5902de4eb82c1080210c4219826513a6092c64d857f016e001c05c8135025e130426281a7024a130c4f184070e021b3414c85df0b1e279c18a8604824b0cc41c083890b2616442ef85b70b7e11ba04bc0170062276c00c86990cf204ec09289c080631a6433c80311386101404b81b113820d8c19d41b1802604ec092c01d0d49025e01889c3002604ec4ee89c30d361c2434c867908f21014238809713be12fc09283491e3e0cda092c4d90aae274204bc40506ca0cec4e08349003a025a018c69b0e121a6433c813b080a06c44ee812513be0d9419d89c10692003c00e80e1006106c62028397067904962028c5b13c212fc2a684d906920cea00bc13b080a005c55d81250032004c4ed89c318b627840c589d0802f04ec20281b0800304ec2028a7100021a7c3498017036312ec25b89db13c2316c4e18e450312274200bc0010d461b1434f869314e22764128813b080a2aec00b89c7060a0a2406d80c6800329c44ec8251027610140d886b90d22000469c813513be129c55d8019001e276c1b289c0800304ec2028001003a2aec59389c10976277c1b289da94e3085c4e941b193b2094409d8a71036204c2538c9d904a204ec25689d30422001c09781b183622742530ca6114e229f46ff8aec94e3295c6ff818494af299c0bf8a5694c329840c4819102ee2b6a530ca5514c205cc5384a5582f2062c52a49af87ba0f844d749ab8b6a18cc4d54c7588b600f463a4c05926a1634495422d845a3ba4602422d9e4e08b2805c00d012f025c0174f35823604743f24a5b869a2d32191ca5b06462b8c0bb8ad2864706240be8b5e83ef18fc0fb401180220c8a6abc5dd1e69206616788188eaf0f4c3ab4b4d80322d32318c6311aad359632c8d64865f006419744698c6611a27bac63d1ee92afe1378abe9f4306247d04ad789162b5a7e9c4bb1fa54026052807e9aa318a46a8500783d607843df475788861d5a668c44319a13d8e3238f629d1b18a47464f4180b63d027b6c4431ed93dce3168f72874312541d04fd380320cc25aec56116ba17c2708cf291c1d31f61f7866118f937fe0cb817d16cd2d3625d8dff06592cee17c8fed05f92c0e62d839b1c220ce2575c4b7024d2b2e08c8802958b213408c87fe958720fc08c87f282932b0c7e98b03028205245754ac395862d340a6815516752b0e5628ac302b22b2a7e9c139027e3f4a802c5ab1c59400e25b8e42a003046441c466d8272023410286b70d2a19b409384a71f3d3ffe471862d11c933ae6758881023620da088c53102211d1e22e8d6c85970b2c50a46f380461324684460989160ddc37987470c121c2c20e84a49c5f122c1bb85dd1c5d3ff62698d089ff71c4c70b4d578bc2355a765c5a71d953fe606a8df09d9711242f086331d953fde0b68fae9feb0bb469b4faf82563eba7f9cb8516ca061c56c4e839d0620427d9c5870bd53a0e1308db285e303641784ca98bbe0ddc6544e57858e2852627c077083d2c1e1628e5684770fcc02d823a8e87315c6c245eb8bd631cc3a14ad7887e313a54dc6571f9108ce58382330436089454d4a6f85d60c6252fca6f15ce2b5c0bb8a5e846f0bf418b422d980a08b411b8ee8845b30141168ee89b1319846c4497d8cae25f26d5c27103fe0c4a68ecc810be1324e2d686551925105e2cc8457082d2c1e1198e830432088c5834a7b888e3472537ca6f031205f45b14a6f94f605cc53749ab934e192c31e89aa94ef13b44d84a6b891a3ecc6d54a5b94ee296c0b98a6a9b9b18a46e64cd9818633627f8c83d02321fc27f7c5d11b0e3d4626d80408297052c7a84d338c5234ca7f6c2e90f193fae13b88be9fd301dc0ea4fe780ee0ba40ea4b3d829a2cf27f2c5a904ee37227f1c0d51f793f8632f8fcc9fbf32d44574fdd878638327edc3cd0a2e0ec27ccc2d10b563e646254fd98212120464f4fd7899e34427eac5950bfd3f4e09d8bb49f331b0c644c0d1041a322220bc0c3082d392e17a80771f31379e0618e4a9987035401e80f29953379c6f5435781aa042c084807705f102b61e28357004602b25a5c5ab05b6330a59fc0d90b5e32a2579c20d167e2bcc09c8b9e9673136c22e8259086a17441b4859506792c061b383fe84b7034c12d4ac995922ecc5a5813916012b2659c8ae902822b2259cc13b029a2ce27bdc0d11ef53f46174831e9f9f04643f74fcd85ca0c7a7e5c1150fdd3f26176831e9f8f39dc43c4b4d969a05445994fc59e8a284a598cb35151606ec5b0428f96522cd41478b30974b08345d2425b841a03dc152825a956b0fd455a4d6585da188464984831ac9332666482569f871afc12b4c8f8586323a666c20d1999) (ReplayFast.packedGroup 6 0x3e6417788f08fd30a04362cbb70d8a38921fecbb707f9145e3c687e9125e05b416a828116f10ff64a08ae2876305b41d841fb8ca6197418a865f0bea189c14d880b03f60ff469b8517125e1fa446645178b4e03d44ad878c87fb20f43f4884c87630b545b141fb83f61e7c13789a704be21020fdc79f134e07ec06680d91b8e21020fdc84d021e37c4033807d0fca21240fd83e10a2e0ec45d983fd1095269e6f6807d1d49202e2fb865d062a197c2fa862705361d5e3ab888d04be21fc16881c88eaf178407b82d70eae1b3466387130eca3b1c305860d125e107428a85190a2e262c4668923123204547b888008eaf1d5c14c47b78f6e202a4c5c6371c2d25ee32f831e92f3197418f495d85661e3a4adc5e102da0b547a98dae92a3112425247578eae05e45fc8c09043630c24a1c17302f22c9229ac173031229ca0becaf116da05f453f41978aca14d20c2ca57032e0612405c80b15cd25065db86c4927f0f846e4417794c605dc56e46c595a605e4582413f82e6062c36240c1818204fc551493b807a13840b548dd953e05e454a480f901e23745558223173d237611782171551203e5718e3d152d202e5e5817f16c5201e5328af102ee2b7a3f4c16d05aa38723abc757175d1ede3db8b1902e62e323dbc1791c0d1dc616a82d710f51d5e5e6821b17451cf622e8cac8d8b2df410b8ad0863b195c18e861e8d73030c07446a59a3a322a351c64114d518ee80087ec8c07126430145db8c76176c403469f87c23a4234bc115127d1a1e5ff8b0b042e2fb233fc941127519b6336895105a2256a336c2d5059a257230fc5ad01be187a31dc1150fd9186624a84551931185606182448c270ac453746059a0213e436387530bdd176e08a88768b7f0fac29b45b78b0e2b5a1d9c37b1a290b2616483b28b4716047b945939afa1d5a2c7c7e90232163a118c2410195089611282311752085c57742318462086c570422597722b8c1128b9e8b230794189458f8fd2046c3fb457f8966055c09344c387aa2132260c84d107a146c42444ad91f2046c423443b820e10ea253c4a712f2192c4c044a78c8e19344bd447988b20daa23acf930c8a19344c14471936a292209ac6410269114e0cf8b130f1510ce173825e885f30645fb829117150846166812b199104fe584821915f504d61ea8e191bd5042e31d8cde81bf037c10884830f1e04fc0858ff5026a10bc3cf87851bea1e42217c5ad0f221e746db8d890f1a0e867d28788826b120c06f810b1fea04fc3c782110bc611fc2ed83a1026a19bc4be858105821234320842f15661e42217c0f70f0904d6152848d0c8204d41068abf111a03dc1678115052e200436686c70e261d4c65a8e9b121a1e9c45c41358c82123429e887f11e210bc08a84491eea1fd43ae8d830e261bec05d8cb51c2e129466b88e911d60f0c09a88ee885f19044788897084f16244c58f74880304543fa43a18c26186418f80de8217042c3ba413f81be042c17383a1027e3b6c426413f82160e8406f82e70f1e084423f813f0801101e1ed8a6a88031904246897d109e11247ba875d0e26129465a83c3079a21146cc88488743368c06f42d998ba0b621c4c641109906ae06b85b104c9037e06f879282171e3c10880df02160a942f182bb01b6120c6758d6917e2239a085c1ab02160b9c19bc657063d06ae3c7833705120bb43c8820d03561e321c0c11310fd0cde61c810a8517044c445428982261e12085c0db0422037c241810b11fe235455f88e71ad233aa085c28b1c0a2be4145811310fa0a2c47088d304f216a406d82110512176c176810b0b023cac390428b8512036c10885e30516044c19b836505da167c0854365957e21fa19bc4831ad21e12145c2890bc6044c44682ed0b3e036c085c48308ea042c21684528513036c10885e30196168c144828b066e23c45a18c0504da2fa219bc589050202fc5f4820d11dd0a2e2f185a30422176c47088dd11a616a413c863d0b0e1c846088be90c2a0a2c605428989060a240898d6910f90a2610882890c7a112c24185db054a3bf40898d6911110a2624181131ad22232128c113111d02fe14080bf0b162ae2108c5e30f410726106826f17cd04fe309831e826b0e841cf805b0a19037e2f180df11c6037c09a88bd0392084424182f51a6d04d62f182ff05760a841628645026a04fc30a8d5a8423037c08d883e8393037c792887c836306740c9c1810f15037e5cd84831ad2064c06f82ab0bc60bfc15d8645023604d40d88c8f1a6e21020d8c4831ad2185417a8bf7041a356c45f4193858204fe2f182ff05760c0209ac6190c263062098cb3503922f1a092c1bd16dd037e2f1829d05fe0aec09288f304d2037a092caf90bc6045c44740df841a2f9205cc2d5128502de33f8208816b026402c4093828a024a04bc1af1c9d000600089c8812712fc7cf408b896604fc25f84d880af02ac0d040318416046c019401f8ae2139a000c00113a9005e4d589a6800300044e640098036022c017400194e204ec20280170d3219e400084bb096e12e425989db13c227944ef8c5b06ca270c4e08013003a024c017802d0692037c14a89c68003000412589d2800f06cc33640018012270c00b803113b6006434c86790d221ae435080010276015c00f800713820074728812f0982278c04b89c50366)))) (q (q (ReplayFast.packedGroup 6 0x3846034bf9907a05b441d447188e223025f8cea712060b444734bed97da0b1416188be97db230416688e6976f2edc5f4c2c5058e23425f2c8171851080e5f288c104061fc25f2c1ef03da1fda238c16d0f7d024604d8091014211c2036cc731c1d01ae03587fd00e61fc2035c06b00da231a5e6cf21109d2f2e445888d099e220a5dcc1a916b12ede46082d512051af60d686bc9757161c60a4ba989263e1a238ca9308e22a0243ac83d0a32214a42cc8751d8e21625d1c5a70bba3eca5c6c0a502c12df6171825e96eb0b6c6bb459382821e22247c593091d1b7e02d86de96e70b7c54b439f86f60e7a5a2c7670d7e1c6a59ec50b033d2ce632e8e7e83a307a40e84aa984ee2aa2537c0d714dd2c9e06c8eb0937f16342c589be84630adc1184b258b5209cc2e34b238b4e36c46628f5c963313546884b1395de0582585cbab168a06a45ba4b09892a339a12bc2570e812c161ef85c896070fcc281857695f7016c791423184623d5a2c8c2830b2119263248f5d18ae36aa573c2731a363be2304c3c70c1118fe248863e84b70b3c12d4a558bc22b9a0c2c18503222952408c49110212be62218d3295e318947bf457f801e15fa577c0a500b92bb62598fa095d30b3c666463f8c7e3a0a12dc5df04b52b9e1688d02902318fc4084445888a3bf20fbc2c303ed2b8e209823d08212b8606a8cd895a70ddc570441788ba16640618de7082e03a46978ad295c30f146a640ef8b3203ba56ec51b1e2903be67b80ee80df149c03740ef8b32030c20b8de701de2dc42e84adb8b023272569cb710ba9165622a85951a0927ee2d789fa93a71b1c63f8299035e1832079c03713a603ca567c0d91ef92a8e15b82409497292c6d549d781aa3df22ebc4e70bad1036691840c8c4b19343228e6c84af1aec36382568c4719445b6430398320c0c60343cb8796275a03ec2f5022201f421c810e8bef17dc33545b18b620bcc3118aa30c4904c60988a8a81d7015c075406f80de34a2566c0c70489095e12b81a905252aee69384e6957308345cf4ab580f23dba39fc0790e7d2aae2698560875b146c1d64aa9825633ec7ae4aa38bc619aa54fc139161d2a5e2688f60952b0fb476b4a7f8e26262a53ecc651d8d29ce01c8dda8ec7037c3b146058bbe1812538c5af01b20b941314a6f85c63ac2534c05b0339299632b832094c70f7c7734a5989a20a1c5504a578892193424685df05420c4c36b86d90db631cc38c87130bda171c2a684a4943304ac5a241a18a0e016c0d049ff8b56256a4f3c0391d2527967c882fd1f71278e32e8d9093c309e40f18bf493bf3cbc367c6cf1a01277608b888893b719846c849d981be27fa4ebc07319f927561f18c7487e30fc401c8f1293a710e421684dd0ba925e61728978938b32dc6408cb493870b5c07b85e1054a340a4bdc16d0525113e01b8d6c80570f2c1438c55089e00ac7fe49699f763f4a255c4ab02dd1ed63d082a10f251d5e0c0819d0f6511fe1e8884481cf126c297852b0f6a01e4073843701b21d5c240810d05f204fc23f40e787da01e424d852f0a561ed407381090902327c3ab8435021e25a413282f91cde0c824b4c04301611ed6073807901aa126c084810f09021d5c2148969027e35e419086610ad6167c0a4822d0f6925a62408757086a14bc295826505f1039e2dd80e6928718b44b445bb8a56126a073c49b0a5e039c03c85bb086e03643ab848105f20432405c7930fab046c3ba45bb893614bc03c8109021e120417c8757086a0992073c49b0a56039a24dc07907da0ef424d84811f39039e1f6807901623edc07380d5006e043c7f6878f07421e42073cfb701ce11fe3c787910f421dd43d1862d1f310ff64bd8139027a272210dc5a91b9105de7f9817702f6270a0bbc9c5161d04fe66780e7856a1e2c0bb813f0cbe363c281880b197a2b444ae847f07fa086c591829501ce38e40644177856a05dc3c5806514c105de3ea82b50b7601940bb895c827f04fc28182b50b7608cc4ae47d5856a1e2a09fc2b5027e1e2a23fc7d513a6140c63e83f50cbe32f463d894308fe0e7a3eac80b1bfa274c02d865f07ea140c79f8d8f09be1e2c4ae8ad113aa04843ea84a315b22ba40bc8b2093ab083444b49d390160fd44e9865f1671274e55a880b8fd2202c3c54177864605dc4e8ca5914d1202e667895d0566202a0bbc225042e086c0bb49cd96060db24e4ca2702f628624e3cb89036e2a120a0c141138e2eec09c8b4e938f04ec59e414196122bc40a08acc938b3fcc0ba8ae893872e140b98bc093833b644e08efb179127065fe817515e1063e58989c1138605d40c78ada93872bb40c18ace93832c4c6f0819516e526ae089887692f725ec5968173166925ee0c3817b165106260c48e29030e0634532418995022c5c0c48bc89287197c28185a10bf92506063823e827f0ff409f895c91bb25ec66782b50cbe32f41728fc712ba202e062880b0cbe32f466780c512ba17e4119480f83662cb209fc13f101d202e40783fd027f2b4409f821911b91fa632f8e7e8fc71b1444847d595be250c578475787da0eea073cf1d09d103960738fad01c91b16089885283f707ec2fb86530cba0c544ae87e30d8a09bc2fac25f0fa907ee0fd895c8a2f017453041fb8bee197418a865f0bea189c14d81fb0eae145c08c87e91002) (q (ReplayFast.packedGroup 6 0x1460384ed096a1a4434c869b0d4211cc3718671025e3984198850104aa094c025804d0922177c237400d94922f24004837d162e003c0a7800d00362a040c4809500b21a0433e869508e6390c2548b8b13622d6200dcbc9162e053c1be83990736309c60f834f13822d32006cc2b033e2c5c5e4818b1492053c0b087b280132f240048b170036309c0068a810312007460f8b71067230a41a4855715da1a6c384808b16b1007658b801301220e1402c86810d2a3052006cbc90036309c0488b17001226d4549800d185212cc2ab8151003a0d240328171171606b402482090d6e1acc39284730956136200ecbc9184e30a42ab8009136a2a4c19c8c1f069a24144858be30af614bc5ff88c2801b00244da801b184e2c5c5e4800d003a00b41af802f006232540068bc9162e006c6138009136a0074016802f16e20d2460f81710f3a0f544178b4c80632a4c6138c2d077e152c602402f801200ec549800d0aca0dcc61683ab105e227a016c009001a2f2400d8c27136a2a4c0488065162e2dc460f84bb02e200b46168c61026e1aac75a8321132100b65e4854b162e2f2441784ee803b12f4031401b962e2f24004800d02de2a040c4801300360d241b38c29096619da00dcb17001200340b78a8103122f2419c8c1f182a302c349853d0ae21ad4614815101323ad410540099492011400d8009179227046138349162e053c007801d183e00b47218123097230bc6298046805b021c34c867901c200ca00ec087029e0cb45a686990d260f5433c86b5006100261a4808717922c5c0a7800f001a002454081891832307c1b08c2915da007434c8681005d00265e48b17029e003c0538a93001219d4349802d185227042bf402d97922c5c0a78ee318aa307c0b8832c8037006c6138a4917922c5c0a78c11113605ac00d8c271492304448283d512162f2458b8045010e00342b28c2d13820ce460f814f065a025c342401b801a011400d8189150229245e48b17029e003c016832d1811011e560822f180d00b604386990d0619e402a80050059006e0438a490672029c549801b102e30a200dc01b0672307c5e48b17029e15c462a83f702e20ea41968b8b0d2201240d68074808b29245e48b17029e00340228a81031202543f787fb0fda02241a48c19183e011c613882b07aa1a643ff8aed09be30a2023c34906c2011a044c7fb0916003427987f907a2111c61384a507fe1c342b885050dd631cc614880306a23c3a022cb1717922924006806302e201141a48089184e02443fd83c707aa1ff43ff8345181e2732044cb1717920de4023cc2902b615fa022cbc9149200340228c27012230443fc404594920de448a8c28801b13c45408c2b179206440068c27070e068c458400d8112003452480a9152613c45408c2b1792064458b81a5002622c4022838b0d02307c34a8b7115da30a2006c08909e22a04006808718562f240c88b17029e30fc34c868300aa011c5c54089979213c45408c2b0112309c04883870ff5022627881a50a5229242788a8118562f240c887ef116202241c584c51526307c1ff83f916e215d2294c4f1150230ac5e48191012a2ff43f7438387062412278c4f1136a2a4c02f80ab162e2f244178c2b1792309c2a885290afa228448b803b07a2242a294cbc9031612dc2a886aa89e329245e48c2b162e003c0a7818b20061a6434986790d6a13c42948087179230ac6138c310aa20d240184529810e029c549801b005b038401644f1833e018a277cbc9171627044b144bd971605c45b88c1f097a30b42b2882f10520d245b88c1f169a0f545dc84ee897b152c0d784bd069220bc277cca7169a1a4c1eb8e52897b0cbc09b8040865f329c34886a108e613bc5ac416f962e2f24055806101562c046148151078613cc0278171171612f461685691bf20ffc549834906c606b40248c1f194e0cbc5a68691091217c4239870d02de1bac2788390897b2c0461484b302a214a41a48363097a307c3918693194d14a60d78b011852151c0a883f906720ea460f85290da6329a580c5711601205e58b8a4900362f240a78c1f102e27043424c558ae2143a607c349029e003c29e8565185a2e2c0d78c0f0412001472440978d220014239809682b712cc0a7800f0d321a6c33c8709001212f4549815b1859245658b84b314922f240a783ff0ad230b419c8c1f102e12f4391869313820cb21bccb17179215c448a8ee3183e12ec2b883ff06920f0c0a7800f09e6013c721832f169a1a4434c84890be211cc33c870d00121bac549839102b60de46168097812e2e2a4d7c0ab1cd11aae5e48b71183e0064355482990520f5c4d746ab811a3ad43554c31979230ac613855118220284018482b801a1a0c33c882b00a900be33c8055000a00ba33bcaed02a21a6434d86830e12011425e8a93185a02a40adc5691bf100760ad8677005e00745ac4c1995022f2404a8015162e06240a7832d0d0a1a640028e54982b305458b4c0b950200545e48b170312305434c8683008a2a4c6058e3b184d302e04d8c0b00b13056196882f82722d62415c005201520a641483d5105520a641783db105130461a78c0898170e14604c339183d30161d5892097ff06b45c54bfd809e0692262c3870716309c1b18c1e826728543b94021898a008409943c5918a231c1e288c281c3) (ReplayFast.packedGroup 6 0x154c5e1402d805a0572042cbc10aaa3082016c02d00ea114c00a8c610a660fac190815b04160214197402d8642056c0ae8453002a01d42998c611892209c0ad81c716020cbc01680858ab2003a03ac32100e902062b2816280eb114c00a856502c6114c00a856502ba056a026c4e502ba049a01fc03719d500b61eb822e802f13747a8401580ea06c400a8017007e0c84016403f89ba053c2bd4017864200540d88075002e00b65c68130802f005400b8f4b0065005e01981b108a6141403240158642005c0168d81002a025a016c015002e06c4229804d007e01841c98399005a02440d482ed010900b622981b1073200b4284878b02ee07143e3404d802a005c026849d0362114c09880891946178c3a7843500c212141dc8105010100561908014807f0bac0eb4015802e01d400a84dd1f2a05940508189007e0fa404141898122064a050c1d9192600fc1f48080802b114c0f280a10a06141c11c8015200e0622050c1e5036201d42298dd50472005404889b5031205940d68571014208620f2c07508a606c40ec8161136a141c58940178642018400b8af10362114c28483990f1605dc10581c58a9215645e3406180be06c200bc32100ea01847c18016837b208432588308327360412a4001939627a40b9800080eb0c8403a408b939e272c09d89ec80eb01d40de8193011506f60d880750262071c052809702ba114c2728d81027904c604881d9026104f60ae81c7135e0cbc00781f30ab2209c1eb8509045d01d609e8075037a25640c483110f7106f603a8193824e36040ad4075827a071c03a819304aa02440c480a503ca268a0c9c453027a0cb404882051b021f1432587c880eb04f403082550312079403a4189966a2d840de8bc680c3114c28185050f1601840c0413d88a6076409e8757032601ec05381890a0614143c5817712c2056c6c08252832704f40eb8193038a0bd449e86450d2e204a0c9c13d0eae375c229413d83b2071c09e8f4f014a064a197cbc1153e2d4a09ec13d033a071c0ec84530a0e26d209ec45303b20cb40eb878b030204f47c7806107de3d942bd808109b60bd400b432d8a0614143c58181027a0294030413d827a0ff456342538c961eea098c985094e11d46c0864d04a5004e009813086330244465416b974205ac57242078bc637ea049c1b3040e024a048c091166101062e585cf1a560102181c17100b9088e05584a3178100b6111802c84a718dc4bf422f936e18e44ce40e19132193445040b788ee363204bc0e1016d022e129808a8113025c044401d845e007212ac7cb0c8a1f12129c64d0c82259a117c6471ce5088e3238641130d08665a98b85037a3092070c64d01c1082e3eb81eb8c721f820e3c13d1f8a2d1a09ec1c7027a3d1457e41c7940e04ec51941ad943a071c523415d835a0574601813b162106fe0f58c1d06a629020d1c1bf034507ae1a6834f148907160f58645128506fe0df8a8303722a120dfc1c5037e2cb2104c1bb15ea086454e41bb842e08bc55841a3951a2d440dd8b8082bb389c0d641578346308a0a9c1531622281c0ae8afc82a7055c0a98155148908163e686390f89055e60181571465080e13f8f2c83d725b431c8966838f06f450941a9838e06a45ab81b91711071e5c08c17037a2d420e0c45b0b1d06b65aa8ac702aa2d1a0d4c1c703822cb20d1cb8502fe2c3a0c8c8a5119e04ac479418991321914452416f9c4e135a0b5c2231559056e44c8639114d053e055816482733994097c64b0c7224da093c8a30c962262091c8cb1e2e23f2070c641120102de498864511f900161018004816b229431688a68137026c78581eb03ca1fb204dc8c1113201d60f387f6806700cc325807481330c841d140978c9a268204acbef161e088c55e401b8b5e320a00ac01b002902460488a8503522a0a048c1ad101d022e4b2864512d502264d0864b0c8a26e203ac645126901666a4880280ab233c31e88cc809b10c423d861c8097034c5744049822a222a023c8510c5a214a022c7a9126e18b449a403391fe18f44804031926618b4498402f920223fc3148902805b260431e8982804318cc499401d9cea18f431989bc803719143258834802b209431e88228027271c0d781ad1521003e5728b3502762eb2006c7ff03ce232a004c349067100163ff88cb03d623f2001c9c1162e2f240068c2902a2003c613800300120df4002400d962e27045e48009001a000c00a8b590272003c613837d1716006c540801301360164340867d0d2a11cc09384a91361006e5e48b59035204e42b28c2706fa27c44f9839b183e0cb45a686910d260d2434586b509c62a4c0528c59007e006c0e9831906063e5c102401b88ba065c80485ad1a7500564e08014800b0014540839b14b6307a00acb17001e309c5e48c2d0a96000c004837d16b204e40da801515020e6c60f832f17150056009809b016e0162007c00300120e640c48a81072a307c00a8bc906fa305434c86830169001604d80130e5e2bb2001cc2b17920014613855100122c5c0c584b706fa2d6409c8b8b09da06a427f87290e5611cc34a8e6100062baa002cc2b162e00145408b5900262f240c5813915d61a442398a7717150016004837d072e307c58b801918562f240c589ef16b204e45758b4d12d21a4422086a108e62e2c0d48e610042))) (q (ReplayFast.packedGroup 6 0x82e224863d091a177c76487530eba1b1c38984a5040a1fac1e783dd07ae221c44187151109081607b81150fea1fc41678d0083fb02ec0618e8f0f35074e05e81d3089218f424685df053607f43cd80c308ae00d466d8d93141e1e24102890b0fa639042d4891715b617aa102c4490c7a123427c8e9b03ea1d647b187191eba23a20fec0bd03a6112431e848d0bbe0a6c2c38e8f1d9202ec3ae87591b26360c3898719141e17042d48da30fa607ce65a88e883a702f431e844903a61e740f2c48d0d3e3a6a0e9c4490c7a12342ef87ff09f23a6c0cd875d0eb21c4c38c8cb50ff2116c6ca8a4f0fda3d743fa419b8176030c236879a83332c243cd413d80d21e6a09dc16d03ba2e9c5af813b165104a63c484eb029102f605e80fd85621e2a05ec7a103a60a6c05e884f106e18f422480fd109a19641768d65162a20f46f2884081fb123474d81350eba211c38984a5196a0f841e688450fca32cc42440bd83a602f407e8fb5111903f605e81d30c7a3de47da8f390cb221ec43f816d04f22dfa05ec79f03a61e7408c81e50c7a123422882130c0e0a6c27c8e9b026a1d743ad87130d5a129465a83c3079a07f405e879b020e03f40b681e30336013c1588b670a2202bc5718079120d03f607e88c4820f041c44240bd88a218f42468e9b0eba1c4c252875b0d5a1d6438c86fb09f2177c14d858708da07cc2048da501ba02f40b681e3027a066426681291b42310a0fecfe7110a3e1444341f38c7a123422882ff05361d442c3846d0812037405e813d099a155c6218bf50dc21b4417041e58c7a1234228829b0ffe1fac74d81350eba1d643fd87130e3232d43fc8ae30f361d446b187f483a70a6c089884f10a2123431e80f70bbe074c42686591c063de441e82d31a022adc36686c7108e1c4c3a983f300d217b43cd84f315c615e4422852b1c6e21220e9c0f7089218f42468e9b026a1d4c3ae88471c061b1c38984a5079a21247c2883d038b0b4c68041c1892632a20dfc1f903be232a0dec51314c106e640888ee835b18ac42640a18c5602820d4c1a1057905be2c384911b660984707402f805e210c0b788fe832f178430641938bc20a620c4c8f5142a23ba0b7c45112061e6c248802d17460a1c26481631131024e3f68283012505ae13f8876807b00f44164169889a33920b0c0f714a9056e43e826f10fd054e3f988050fd6270c3fa414f926e0b5c446413d975601a2093c127129e2632093c2d7024d04de4358ae310d1049e1688946820f2b8c44141058b52097207ec8c915c6230a070cd1b1649028627b8ba8813309cc049c2c71d51022e16e826f1b99021672b884a810312442064075904a01d43b9407b90e621c443680758bba350c632806989223b22026c04d1185018646689370a4e248a026c911121a243c1658908807f264c4cd8997133200b6248858708861d5200ac4431745000e0008002801f06fc0504001805a0054000852b0a5a00fc0078082807f005422980010aca0574016852d001e14ac2b4853d012200fc4048955079e2f045478c21161e05dc5a980690966024c325816e807f114c00080810029003e0168015000214b42298565001e00fc0d880a502ba024411183210622254a01fc0150002114c007856502a61e22007c02d002a0004295852d08a615a42b281b1007e029401d814f0122021c29e81710a0e0f14007403f8aca05a2007cbc1151e30843728b5280030004190809680030004190804d00ea00fc229802d0642000467985ad002a318422c807b0a6e003c0838d2d01160382007c061012207f4007407b805a0c8401f8d47043d00fe01f8075864200040ae80e080c302444ab864d12a500fe229802d064200040d88cf30bc600540308075014a074c03d803f18b501d6190809100ea0c6432687c480eb0004190802d1a8e03840e389e719d5018605581c701c100fe5958fd480030c8404b80990362114c01f850900c20004042816515de0c62000c03f093206c4016849d0bc6114c284878b002a0c840308001090a02640bb85370bfe0e4c03a83b7171a03f427184a7012a401c59a8b6103722ef430d8107020a070469640fd893a16b467985cf087501d600a8537005a178c24c85ff0642312404883bb0632138c21b84350ab2165c5d682650f8a1f0c13487c080c306c401f84530a122c4c01f81b1005a12742f184530a121e2c000848503aa0bd407e403f80c206c404c803f00ea02140b280a5063101d600a803f0a6e06c4190809900ea2e340484075894e232c69a8d5f1c7219344ba897312ee26446d4403f80ea005401680990642351c67981d3007e02c204cc45303620e64190802d002a02641fd8df90a6202443e2864d0f8d02660d880ab02c102560de8647106501ee6308537076e11e203ac1631dee0582016c07502c600b203ac321036204f40168161006e02ac04c807515e2114c00a802d029e142427083391c72065c09e853300f605c409b820b1282031409383110ab202543e7414f8f16128c0bb413d864206c403a8af108a604f4284805e827b114c03a850f073201d43c5882702ee0f8410541319e6a0464421409980ea0262093cb3515162b945b0816b0d3900b6190802c814330845218351183500b60168075002a114c0ad8af102ba065c29981b100f604f2016c02d0642056a042c0850ab2) (q (ReplayFast.packedGroup 6 0x1f4c47a807511e2112445681e50fe901d62ef848d05360c7c7f68c8b0eca1dac63987131d3637ac65a807a807f01ac013801d0cc600fc24680751266312c3b28c730536177c4978ec90f362b844264075856201d203dc2b1053601ec764879b15c2218c571886080f725bc693886480eb0c7c7f68f690f1500fe47e80ad00d6177c013801d091a0a6c48182d10b56312c71687650ed631cc3898deb036a01d403d8d27132e257c570803e80f7009c14d886f026e01ea056c8fd057a01ac2ef8027003a198c246829b0fb60b4462587650ed631cc38985ed1bd606d42a88075015a0be45e741b5891a12942f88449133e2b844374075804e007414d83e1103a208c40f8ae300e902b603b80ad087a1124227886e815b16ac246876107863834057805b132101ae013801d00d6112c05687d311ce0ac447a88ad1d361d6444b88f10e32169c1438cf4815b112c05682b1036a1e2c7f381f111962284166827503ba2fd20f8ce9b0ea61d6463f8719189624dc7ae88a6836b036c562844b1f9e3a6c0f287531b822012056c8fd120623fc44c84d11cf101ae013801d0cc601ac0b882bd1fa202b43e98e9b0ea623d442b88be815b04640da87ff0fe2201440081e305b602b20dac44b01a2123414d831f05823fb40f885ab189627fc3b287670ed6119c63986bf0e02282c74d8de3067e24bc48b873f04f239e4082853917ea13240da85b883e324cc4f08936815b09e45fa406b80d6239c15888ac80d701ac013801d0cc602b43df848d063e0b047f688b9117622dc13c8ecb1cf2155c5fa40ad85620be4246890311fe2fc447e88c11d9639e42ab8bce80d7009c331806b015a3f443df40ad856204643fb406b804e198c7e882bd11ce0ac4035803b1eaa376c48188fd11f238bc47d406b8bbe12345f8890311fa401447b4027804e2e6c0358027015a07c42d680d508ba0474646823d0baa1dbc7f18aba83e316b432a8a53047a174a086c4c3108d02f65c388b703e22282056c7d5004d01ae013810d00d60474400406b804e0bfc0868935043222e40358033017a0954246829b0356349c570890d1256111c077870b0e1a1c3c38b86ef0dd61b9c36e8205125e06842dd891912460ca4056420591e223341628dab1e3a1eea077c447094a32d41e8892f0342246205ec10d004e01ac725825480d7009c086811b109d009e3c9806b004e0ac405e8db70b5a36243c5878902761e3205ec0270f260ac4035866f0cae03bc3cd843f187202f4244858119420a6c18f82c104160814129c88f022a200a102c1d301ee04543ff86050fe1074e44581d30fd502f6013879300d619bc32b823d0b5a11746c18d930bad009e3c984330f26094c7da82b1004e3f1c05e82b11b6e08143c48bf910823ebc41e4205817a36dc4d5811310fe21ec13a816d0409094e3c980bd0cae3cc43c980bd0cae27f43cd84890562009c1a482cb1f8e0d7c129885086bf26ac145811304a207d4320887f10f609d41668bf484a70e2412942cb85961e4a1aac85d10b6190411743498f2630e405e43378fee0f3465988fa865f0f3428d8b5c82df07a413a8d12804f009c0b782e7066e02f20e2c0f7038905be6758d63004f009c3c980bd1f0605ba196ce03106e0b8608c87ea82df05bc17b82510c820a2a0b7c0bd05da25f42d686271bde120c158878b0a1a05bc29b8ec505c20bde3bf86410f010b865628641159505be2d68def090637dc28b4027804e05bc05e82e11f8e0bdc18cc25110a10bde32b89fd0f3612241448657186e3e0c12942e182de0b2e54d80bc84a720dc07b884d108220f416789de8373044c252888b07b6220a0b7c0270579057e22a87450c31009e158810d0536240447f8843091a16b422580270f3604643fb815f0b02383c3ae87130df61024193816f11f23d5411d88f7196a23f20b7c5ad026a2b5c47e872d11ed057e42181190fee16b422585df091a31bc0af88f711fa32d409a870d11f231cc02d8e6282bf19546c3402782262204225848d0b3211546378f830baa23dc47e84c9196a04d41ed870f11f21b9c30c832706ba0d54013833f06821fdc39f88fa805309dc6c284d500521d24353815e821b043414d816f0596192c46782c5022e046c08e888f10a2200c0d58d2711e6243c78e8253114905be08685b500d60a6c31e82cb0372087c6758f3d10f6177c162816f10fe336c44488111d1e1d7c05d86dd1b06164443b416f90f60b1431e829b049216a413982f702de222401a8cf10f1106e6165810d0b6a01ac08e85df05c20c643b7863d053606ac5f688bf15c223bc0dc8e8f0ebe02ec36e8d830b22225a18ccae10b5209cc31f879a85c31f5416542999dbe38dc4238411108904362da8299059616d4035811d021a0b4e03b876e859716d40358792826304c43fb410d85ea043408784830872338214ccb9b00d6097679e888084ab045c44642538e86164211cc2d31c1e03dc367422f891a3a6c1e68e90844713f424985ee843305c415e806b80d603f2105cfcb10f106662c08587033101ae03587a0840b07745af406b80d61e7a0e9c64103c901ae05e81d30cb20a6c2ef863d03fa01ac6c1859280d70a6c31e86591e723ed47bc820b0f363364066843700d61fac43d816d03c22db2035c63d01ee10041678115040a1fc43668ab70d1a1fec0818dad00d5) (ReplayFast.packedGroup 6 0x112c089887f18961d943b582e118e61c4c7c38de309e6221409e8f9b110e38dc0e988830f3631f4034888c827b21fc16882fd10f605b47dc888d04f22de2083c62d0bbe123414d8837108203dc63c89ff1c061d943b5883d18e61c4c7c38de309e6211c7cd88491c6e211463e8ae3027a213a077c77501de3f9c08c876e81df007400d877501de18b4246801d02f218b414d831f05823fb40b6810702da18b4246829b11e2353c3b28c7316da3e1c0c58ade82f30c540bc83b103ba0b543db856f02c61e220bcc29b117e23341688c4b04f21d945fa8b7918e605e47c340ef8eea1984316829b063e0b047f6816d01de00b60b6802d020f312c5bf8b2f1f621d92077c661089618b4246829b0b0216643cd840d01ba2dfa016cd871da6225a012c2d105aa219a00dc01d0536006c7d580ef05c606d4089888d005a1e6c170829b005a123431681130f0e112c0cd888703a61c2c386870f18fe31cc3738d511ee63e1c6f185150a4214742c1858509e6221408384af07e60f243708577099229ec01283311e35074e71b8edf020d06d631685df091a0a6c41b884f010a1124701870b0ea6066c7b980691092160414c879a81df3eac00d862d051220dc07b80ee833714bc0ed40ef907a213c2d386c881b331cc7b9401b8c5a1234330801b1f9a27ec3cd8403087e276c06c811310f605b443d866105362db45bf81dd10ee361c2c080dd0819036631685df091a211441e88371c820b7c07b81c5108e380c36486cd198e0fcc21187130d1a1c0c3b281031c6e0dd43068067109214541de408598fe3b1c51c402f89f2078c2ae401d8f4206d4077802f01b200740cd892f010a23f20dac0ef005e03642ee862d003a0a6c66d819b0f363eac445892f14fa01a2077c02f01de213408d88fc81df009c0178ac5003a01ac1778fb70a720ac446582e501b218b416a80ef18662e440b6897081df0074017806b05ca009c5938662805f007401780ef0337009c6428d9d047a1cf418a866681df036414d80ef19d60ac47e38e9b0ea631fc0da819b1c06074a0dac62d083a112c6a082d7106d066e246862d1d361d743898cb50ea631fc6458135045e062408981b910f6221465588868313211c41e884519562122077c01d159e00ba01ec9a9196900be06c862d003a123414d802f05fe045c16382bd023a00f406b8cdb031203bc4464189891a04742ee85a7142a38b43b98cd3121103be03a880101de0bbc3858857119900f614d85dd058e046c246884f0b4e11247168135007900be013866301b20074017879319b61e6c3cf85871d0e355a017c0270cc603642ee862d003a0a6c01782b103123f347e38a391d3611243a9813503ca31fc7638c8b1c7e21641aa87e71f1621520c4c2b101b218b400e829b0896044c08c819b0f3600b40c4888c805b17743168ecf0059066e06c829b089604d4316848d02260ac40cd8fc7020e3ca474d419b803a009c0ccc6631f99062645c8801045e3edc491402f9086009c06c85dd003a123414d844b026a00bc675811911fe23e43fb85a715c60bbc47b8bb71c59036601387e1003a009c06c82ff0cce062408d88530e7a08f464241898c82123414d8937089204d448e811b10a6035c0c48c91023a1d744028713196a334c48841898b02161c584892c81b3007401380d9031204dc7d581991d361d4c3638d9d1122071417188d083330ac445d418981b20074013813714e21f8a09bc027120503662ef8641003a1234013829b01b204dc49b81fd11763a6c3ae8713196a293c22d8910826f0ac43ed40d992061f8c15880d905ca214c320844b0232043c45d880500f208bc49340ad8236214a00ec01d0f39021608b888b058e0a6c50a8ae11251007600e80270c4a1e8c17f8667004e021417f82bd0f220a6c2ef82c7091a045c2d58c77149602b471685810f12356444140ad858e0a6c246811d0bbe046c2d58c4b149638b43b28c730c8602b406a81270fda31443fc41279fc61e22056c2ff0fca12b441c8f551089021604282c7091a045c2ef829b10fe22342d58449142a38b409a810713b90216163829b010a23c40c4811b15c22102042c2c70536123408e85df023616ac6258e2d0eca31cc321862f007a01d422482730ec2154452b4075921a349c400403d85fe0a6c4278845095a2b8c042401d803a00f401a406b9cbe222a01fc381108100f63ce82b10f2218b4625876518e63a6c3c54035804e1e8a00ec01d004e199c5788035024e240c67588e711fa177c246829b0b56312c716876518e6282c2c08cf711ee334c10f4035804e2bc43eb829b0fb6177c2468bf111ce35dc2d587650ed638b4639871311ee37ac47c8ae30f3617c41f08336803b00fc013801d091a0a6c03582b1007a01d401a87d318961d941458c73109a282c0cc88b71bc6245a01ac4490562177c246829b026a00d4456822f1d361d4c3ae8c7f0e263b1c71f8cb51296253428a8f65129100d622485a70bbe123462582d10eca1d9c6ab876118e61c642c38e9b1eba1e6c7e387b3006a030c0cc8d95105101d645c88f118961d946398e9b125d00f649b8933056223d445d85df00ea13e4429819b0892123445d8e9b03ca1d743ac87130e3232d47ae80e90f12360c01e407581b61f8a035c25d007f01ac013801d0cc600fc03a88e680f7145455a40758562))))) (q (q (q (ReplayFast.packedGroup 6 0x105414d892f125601d4478864d080610fc2448cb50e161c3c38b86af0d8e1b7414983130496093412781cb039a109437e80670a2a0cfc69f8922815b129c46588c9119a230c45f8489099e0f6c139821a809b035400582b7056602b43f787f10ffe209c0268804815b002c5f482b701aa1054159878b1a4e06fc00b83a30cd202b476a88cb119223444618489016f17842d38e2c815b24bc49b88cd009b05b4026401780160adc06a82b313ae005c69e40a98bc2322c07b8f5280e31f54021405d90923b7c423404d8bc20b140ef851919161d943b48cc70d622c1c0e780f51b3d010e00582b30f2500d624483c90591002e00587a0805b141c02d83f3016d009e0218afa80370b6c59b401788ba3f8c6b6878b0f121e4457782710645002e01a800b1736006a005c017001600b406a801b058e0a6c08e8cd902662002005c02d002e006c005801d004e349c02e8ae1058e177c246829b009a06a462780f509022a54038892b11de1f74484844907a20b22038c62d080610fc50a8919134a248a02ec0171a4e00b400d800b003a009c1778cdb009b0b1c31685df091a0a6c0d4804d088e1e7c2d38a150ec20f443ee402d8016005c00d82c70c5a0074013811d13ae1dbc093879104e2052457f814105f215ac03b81d88037002c3c94017801633ac00b8027015a005c0058136802f005c79a800b0262005e3ea8027001600b4332862d002e177c246801d00ba112c47f85a7003601dc17786df17e212b43b083c707a223ec62388f68037169c225862d0bbe123414d88c1176e3b2c6d783c30eca1dac63987131f0e006c27988f70afa137c2648899050e344202ec00b0ef500b60168f35005a002c098402d8faa2b3c31680170016177c246801d004e1dec2258bf111ce16ac62587610ece1dac35f8713003623dc01680771e861b7c47d83c7095900b647388c11f063dec44c401b9c6e0f4447d84ad00f21b7a00bc2bd001703f40b882bd0036009c03881b5005a01c400d8027001624dc0b8863d00ba05e2005c00b003a00b40388747002e06f2038c02d01de006c00585df004e0a6c03880a9020e076c6c14107801603bc01680710152009c0228789005a0502054c01d063e009c17e81b7037a074c01b8789015203762518ac8815302a42b681d880e3009c005801b005a0c7c7f68f1d020d00b600d8027027606d409d831502e2007402e802d00162b843cd8403062a34dc24080f508ee05c409d80d500ba0074330862701de006c2ef848d004e0a6c0388c5101ba1f3449b80690b0e1d4c3ae86c70dfe1c4c37d8d010be23dac166837f131d01c609d801d0cc203bc038413b862a0074330862701de006c00585df091a009c14d81db1b06364c3c4813b033624dc48888f5124e37cc26a82771a4904ee4688ff711e9041e09d87bc81df006c0138fab036a002c7c8801b0bbe009c14d81db001603bc18f8d8305c6041a0edc1fd126d06d644881b3822a2012077c3150036092401385f4803703bc316831502f2002c00d81b301de05c40da805c83a706f426e8592837b09642e8823d1a5d06d618a862d0536074c0de81b483a706dc0dec0370b2506de22e842b1ce203a2077c1b3003603bc1818a5f030b0b4416b887e81df007400580ef063e19840d9801b02e20a6c0cd81b5007206dc316848d14be061416882d71f0e2524799894c836f2bbc0ea41b58c5a177c24686b901d21e6c0fe843f11e216ac1688c4b0ec21dac1e1868d0162019c7d487ae83672df4077c0ef003600740da818b062a01fc316816d15122db40d98b2e836b0c7c03f877103161edc0b683b10ace2a1c0db8b8e831721ec08a87f082fb035c215826281df002c78e80ee82f305f429a880681df002c077801b004e0bf4083cf9101ae177c14d82651a5e07f43dd813b0f9103be00e800b0036097c4a28f1d01de1e2207dc17100c903be18f80830f6d006e0058171003a006c7fc82e91fa20174016c1d70ace298200dc62d0016007414d8fab003600b407780fb020e16047b9875318fe04f66258d4f11e1041e316802d15c21e6c18f8fed02da2e745b6858703c2200207dc2d101f30b5445f40ef803a002c00d802d1f5603540b88ae1062a34dc23b848100e2314402e81bd01bb3c7c2b98a6080e3002c18a8171003a009c038806314be298433680838ade0522038c3151a6e120423e847701aa2b840b8801d004e01c41f2805d1e3e16cc4ca4071862a0354041810e805b035464686610e8e08f47f7401b9f56002c570862d003a3c7400d859d0bbe0a6c06a8cd3048a13a40fe81490f75006e06a829b191a19847dc823d058200b47f6400b8016006c01387e2801705c415e800b0036009c7f3805390a60464402400b82e20af4077801b0bbe123400e8027053605e431384a3020e04643d288d111ea0114402816d01ba0fd41f983ed12222474493800b044616046c38faf114d002e1bb84fd059a05b43a9875d0d8e1bbc3768d0105262b4c6c58391071a03ec07c820f00e2149428f80530656002a06ec02711a200745b28b7b03ba0374453813d154905e6077801b004e041c46888f502da0b340bc893704f22de418a8b7e82f30074330801d004e2dfc13a80dd114e2a9c09ec23d1b0d041e00d80270f0503be0b88fab0579006e0b882bd0c5a177c246801d004e0a6c00d80ef020e) (q (ReplayFast.packedGroup 6 0x2afc1068386871724e447988e31f3221421c4c059100a1fd43f98f990fc90e1e49b82bf14aa03d469b43859eea162455f87591e021f4a1bfc4d1127d0ade40282d5056d0de608c88508217200c40087ff1f7e1fcc246810b04c3098477f437583ce33ba1b9c8f3054a234a1b3c35f03ce233c45e887b1bea23321afc8030fd620046fa87f285b30b643f243558fea079c45f42b79006201440082b70fe50d2616682d111a10c8e176832c801b0c8c006434794d624d219cc84d0c6e214a19bc28b02260f544424331907a213442281e910ea07aa195c89511462274768889a864707a410087f085f704541f0888a857f223415f88f085f3341c2e342e18fd61fd416e880485b3200c3fa87f110020ae440242cb909e046440042bf81a60b746de8c788563391c15882bb112218b444742bb8226011a158c2b1112220dc43d82bf111d0ac615887e305760b26089883c85770aec0898840857f21fc15ecf7b05b61b0c6bb42bb81a62d1463c42b99ef60b6c35f87671a850ade2248dcc8567113458c42b18226214214cc227089206d40c582531b9a0b6c16f887e852b200408a888c85270f0c78989ac84e3100443f4265911604543ff4263879a0f843fe425d8892062c16c8f5c8043008449b8637125d0086323802084b312c449a8641125d022e224811310a621040458850847f030c11f425585ce072a127c00514d109361ed85c8849719643b141cd839a2aca124c5990211091e17581ca835309dc0d4417d80ce05f2122c62d0fc5090e3298320848304ec603423d85fa01c20d2c05b0a120692117c3d51c1508a60b88062844714646ec421f888e1d8210cc3d11c69083e06180da840b0a5408441fd81e619ac00141f18b0204220f5ccb507b6134c7a441e58b2e04220efc0791fb1015e06a8cd903a5007e09f80d50e8e3a5c7de8039020e02d40a48ac9003e015a072c45701da0d1c2d980e483b714fc5ed41d38b3a04220e6c58113ed07060e084190269072e32b861e837f0f6c2678dc8837b16ac16d861083770b940dbc107062d06ae2f1864f1b0217fc64b85d0803704ac00d41a983ce2eea0cdc0051d2d065e3238d1882fb18dc7ed410584f204120bcc229037504ee18a8bac8273001418d4137800a338a099c005197d049e0028246821300141204107800a0afa07ec005057103ce00282ba81df0e6c19c40eb81aa03aa00ec01d1dc90386002824281b7001411f406f85b601ba05ec29d191d02de174807081330b6c591409587c23b2a03dc4491a2101d628c819680e3001418b400180022f22021c627000100d60028e08802f10fc225884a802322e40b688cc80171f5c32387d8800b010c5cd8043023a1dbc0058071082a001400b8cf900860bbc03a8095025e0044049807b0e1631fc3d185e11d4600d2049c4890f3501ee71b8798806b111c49588f1006a248a03ac52f0935005e021811d000a01c400b8e4b0edd005e03880d50086047400582b701b6005c03d80750f2a349c62887ef0ffe024c402407b802e002c03884150086047403d87730ffe20144008489058e02da03dc017001601c420a8043000a0adc3c582ef013223d4499892d00f624da04cc00b01b610542f080bd091224a44778099125502f600582b317e21e7422383db1c5a0b242d388f0802f01c406a800b082a010c08e8005056e0acc14d845d0b2e03c400b80ad8f2a00e43b7401781aa1174078802301b6111c05687730ffe201424482c70bc2005a056c0db05de3f8c0938bf10f2202f43cd8271091202b206dc64d03d502b618986d50db631fc3898cb5189624ca04acc4f090611dc03b8d270016165c7f1865b037a076463085fa802f0f6c65a8e2d0e1e169421086e71ab9001600582b700e2010c08b800510f22dac43d81df02da005c50b888d0c96188c0058017142e2234325887b058a105415b887902da077c15980950072116c6698d97178a21fc1398b78812b222c4468889091221e40b6888317960f6c7b1832f09f6221c442804d87ce2d9200bc00b10f60b1415b887903be0acc14d82fb112218e400b888d1d461db436e8591062621dc139803702fa21fa00bc00b10f60b1415b887902da077c14d85971b3a21fc62587650ed21db466386b10dba0a4c1898271049621dc0e680f30a32222a002c00b008601c408e8005002e194415b804d0c961e343c581df1da9013600580710086047400b8a170f3d005e3b7800b0566005c09c878d0f3e002c15b878b053600443d185a7009a11944ad404d81aa0a6c76585a70792256c07a810900f21e62008cd270f29001600582b7082a0acc0268a1700221fbc3f880050ee61ffc04a880102da0b142448b6316da0bcc2fb86170fea2d9c5b482730b52150429f8dc88023002c0268a17082a0adc69381ab002222e445688b5116e22bc03dc2730b52122426783db0469004600582b3082a013450b8d27035602b45f6829b037e05b407784490c96004449488ef1212133c13980e08023192c2248d2705361224008807b0fa609cc18986d90db61c643898b25094a283c1a98037143501ee244864b0892133c65a8f63065e1c3c38884fb0e321cdc5928d1911d601ec47640118912192c2248d2701b60a6c48588e904e61924189889b0dae1b6436d8d83006e313438c8713143602ec5928e170022102a077c0d50016) (ReplayFast.packedGroup 6 0x1f4c4978abf00e2237a147c28f008208fc176831d05b20b2c70f42d9851e010411f82ed063a0964165838d07c2123422484a50e1e1c6479d8071107e3fc413c81ef059a2eba165c0d518a23bd2147c23f05da0c7440087f505da01c455f87f284e31ffc6ab8e891f7d08fe3c281150edd06a61968259008208fc43f888d0b522afc0d4887c847f096421a811504e106a6002823f0f3612440d4427180821fd4246835f0b52001411f81a98f36161c0b184c90352036a12ec9f70f35079e30980df0c41012e447804b11e5074655f8840835302ec66840dd83d623a2018c03104ba18dc49c404180823eac06e406f82261faa020c06f008218ea085c8a5112e2afc44a406f808238840d4810b008201bc74b86611d120c7c1c482c1065a2b0c08c8fed04d6011c0f38bf480df0cb456280530c6e0b4462587690ed61ac439b871300de046456582bd07123fb4755406f80a62b1431b87e510a20edc1f08e35108a01bc1748071175e09ac561406f907a21d403781d107b221240338c49108d06a6085804106460c72085c0411c42010408582cb04ee0cb402982d103520ba47f68d7305b106a618b800503922b0a085c0dd05da3b6c0208e21059609dc562825908923d743a086bb04e2042c09d81a884e30b2c13b825906fe0de20d4c7f106ce1f9209dc2eb1d55037619680418f1206a47c8804080b3045444583e10d4901063d081a901ba010409d80590cc23f441388140809709ac02542718c5a06d202cc25d000a069c02c83151fda089c138826b041a2faa02cc9a704e200140da805905a204541d5887d04d62fd209dc04101ba06a474b8317064209740d38fed0276105c3cd827104a710fc24682c10bbe06d42d58d770ec21dac38982fb044b0b043ff8e2d1316098c3fc8b930ff504ee1388059022a0eac43e82a504d604ea02cc7eb100a270c3f9404181ba06a41298005051e189c02c8fff063e0bf459d8dd301aa294c3a381e71f5a05240208224851f0a3c3308140851f00343c6828f062a0502147c3a30f21094e06e81a91d2e094c12ec6410061094e0d48e9701ba0c5c160878d001a094c3fa88f50fa6146403a83e10ed21cdc2b084c90291094e3c6800d02560a3a06ec1a9063a195c1758e8504ba001406f8d7f0282094c2b680dc84a7094c32082998fa63e9446f425d94ca06a2129c641119506a612981a904be0b942ed42538352094c12e82e50529097612f81a884a706a47d581a904ba094c173804505310ade13f8dcc85330b8c173848d0532045443d82b711210a6622482e305ce0b0406b88050532336c3cd86f7085602ec26a80ed08b61fe212ec25d04a63aac170889110fa169c13f8de885c304543f9827f07250ade76583d7079e0f74442888700fe220a14cc7f10fe609fc15b425d9b4606a63c4879104ba06a4313804504b23a247da887d111a2afc44741a98f3e09740d487a104ee16a42ef829905820ba417587eb1122112455f848d1a222be43b0887d09aa1e6c1eb88830186104c442429984ee16a4755831705320b847bc838685c30e143c7429987ca1fca0d4c2770352200c0c888cf03ce2cca0d4c25d04ee0a6417081a91ae62cea0d4c2ed10f610e432c81a885c301c455f88bd059a0dd214cc5a90fd61fc41f287f3059a01c457082ed07721e6a12ec789086a097414c8f79008a112408a80ff10061fd440282e104ee0d7c6258af90ece1e6c38c8da70c290a6612c8449022a03fc3ff87f509a209dc1af8eef1d560bac402425d886a03fc12e82fd00e20a6413f827711a5097607f825d0cb23a241aa82530c7a2eec13f822684bb096408a80ff04b910ee3ff8b730fe110e6447848d11161fac43f84d107c23f9221ac115100101fe03f8c4884bb1ffc12e87f488630f74441442b8b4e161c79b8d428053079c014440b841a0a945fb43818bbe102a128ca3907022afc12840258042009407cc8f1109e3e6449b4025889237cc012842b0fa623ac47a8fe709160f5407c8e0a885711247cc8933123a3f9c70b83a90e161aec6e840259be61124086884710a6122c7f380251c151076427884d108e210441b84491c2e33b4622441982263e64448440d921a2afc474440b854a1112201c5a709a2171c77787410e9631fc38986311c2e221c1d2888487ff283c781414f9686223449b814f01a616ac652813c87fb010c614404b8bc2012a0dec767037903362248853107a20546888f410ece135442386bf108a3b8438d8849019a077a0c4c4c3079a0622025c5ab00950916122825087f30e2c12d83f7822621fc4488f9910f90fce15285891a621f8a130cf750b12098403542bf808a0afc2248df307ee0fcc6f488f2857f24d45a182bf126d0fde2d4844907e637a449c8e01111d0fce472887d1de2235a1f7cabf126d0fa655f880087cb37a440142b3906e211416b82b2878b067402f8507033d096e4298837107e096c42041ad90a620dc41f8841138606b4429436782560b34082425b8b56096a1aac36706a90ee657c8804876f1f94100884c81f30d2407c43b191ea0e8c46843ab8fd6080444543a9869222fc16a88f487470d24677439790a629b441f4393900a20047df8a5d0fe50e3608c884e86ff123416585a906fe2b121c3c29b091a0e1c46988e111ca262422482d11c16028c5fa4387870e23c46f98de8870f))) (q (ReplayFast.packedGroup 6 0x736635803f041a07341368bea839b123441b827101ee07343cd42f785d600141af80df0cae16b46f781290f120504145c64105160bda128c251147220dc6fa884086bf04a41758005018a1e3c2cf823282530bac00280df007a04a432b82471afe11743378e8513ce03a4078843718c63c7427385bf06d504a61aa81288217042c45143559e3a00f2094c03d0f4e04a2191c4951f810c762258e3280eb01d46bb87d285d70bac59e42fb9f3222520b7c85311ea24cc0b788a685f3234c80288de85e307a455542eb94d200f20d6c3f703590ba63e983db11d10b86429884d10a2211c717884885b72134420900510890746426884703a220f216cc1b902261c2c44582cb90ae21ea147c8490226221a138c83f109a101c422422b91ae3d5446c4215842a23cc1b987d311d212342c48e10842b09bc2d48abf1262223c7a6890e82f32abc0bc822b042a2a62129c8910c6e222a112c6271cfd00f601e86270449090e645892e847f114443b888b14b221ea110cc8b117906a613f8bb4823336ec029c581154500f601e82b50d96014a04cc8f51f4a239203fcfa510fd01be2d384491b92118c68840538ede01fc01e87e9056a014c75c8e67062e0ba44458317058206d444685a708920f8409e8e0b0ece121c24584890e3222143cd8119106e105422b815b160a1714709888280a7014c01e87e90f39014e3cf823f007a0ad470480530b4e11243b783e1047e00f415a806f062e0b047f68db10352298c23481ef0a32094c38f87670ed2118c2458d530f361c6439b855f023213cc04c8847179a21241f1839e8133035457082210132225c62888e88443225462888d6813309bc6cd824104422e7a037c449056a01bc3cd8099117e370c7ae40998b4e11241f08519013209c446984151c3d01be26885a707c212241298feb1b91014e11f803d056a382411f803d0fd21dbc4dd806f126e090c3cd805311ea2b84472826f1571090e11f803d137623d449b84490ede1fa449983e10be21c3c38c8f5d114e0b2c029423f80fe00f43f4888b047e1dbc03f8243111a01fc01e818b07c20ad4147831710ee0b045318883023236e441b428f85aa2a5a138c4d114f209fc17c42538b4e11242448e5b0351090e11f876f00fe22340c5807f065a21fc0f785a708920f8416d80990352377c234871f08c6122c4418d53099221dc44289d5110d08fe01e82b5048606d2112ce7f007907460e88c8a80ff00f459c8435022a089401e823f056a399c0d985a7089203fc3f4832d03161ffc16b8db10ed21dac39b871313161fec00685db1b721fe41ed84cf0be23c0c3cd8415044d00363ff8519001a2a5c0cb826300fe1fe211bc43b07aa1fea112c115047e00f43f482b5046e0c5c07f803d086a100440d80d3065a201462585e11b8e11243b582270e2610543cd8489044a17c211bc03d047e03fc15a8236847f00f4111c6531cfd087e632873083a329fc3b541a987c2088a01ec03d0f41054e3e9888b138624ca037c93303de2342020c6591d1100f601e8041000a0f12024c11508610106020803d1f0601247d5806e812b3b047ba4049809201bc02081990bba0254246804502a60354628821f03a20b040d488f1121a16ac2238c70835311240d48dcd04de0dca0e8cd37062e03d414d81d0843f2384469898911ae112416883dd1c1507460d48a5511e106a62c48d311ee609bc3ae88e90e260b620ccc8f507de2392037c03d00823e0c037804903320b8c09d82a5044d066612f806e82770a5402281b50316089c2d385891ee61d4c63f8dae809300f432c8e89007a19647e4803d1e7201040378f95065900f601e8049027606a459f8198835300f402482e900e204ec01e804903520e2408c877483530ba44d3413b809200f4178803d0276010401e804905d20c741658153812a046456181d1109d02563fa83e90fe5012601e81a900920b8c2d7826701ae0cb2024c1a9012a00f4020832d0092105c3cd815300620454038825310fd054e01887f504a601c2024c32d0062054c0248153091a06d408a85dd10fe06142d58e2d1276220a0d4c0950cc600f46c881a8812b0cb401e82eb063a28c4038806f80de04541138365111901be1af87f4807b010404a821f1f5600c40378049065a00f408a887a807b12346dc8115112200f4441406f80621fac40287ff00de1fc424687310fca1dac6dc8713196a1fe210fc0951ac60cb46d1809483e713240b1409584e20a3c018823f0082123404a821f11ea22fc3e98119191621043b58cc30e2607ca10fc3490f1a087c4998d7702321dac42687131986242c16cc3dd1c69087e1f08349091a07bc10f82d900a617742d58d770a3238b408c87610ed2211400b87370b3229d47a342d983de0f8424680530bba16ac6bb85191c5a04643b087650ed22b0c422801718e61cdc66e8a750b023d1a10fc349198612343d185dd0b5638b43ca4095891a09c41478031047e198c10f88f5117e1f4c04a88f0843f087c4978abf1d12237a10fc041091a087c7f883e103de2eec1c682791d96214a10fc3e1091a035418f8e89069231447f681ef17760b6449b85df121a16ac10f42d9891a37cc13788e511ae17747164271851e010440287f50ffe1fc424685dd0b560b6c71687f904e213840b14271900a198c1388800851f08fc176831d051e) (q (ReplayFast.packedGroup 6 0x1c3c62686e7091e3d6448e415b8036054c20a879b091200f473f86531be60ad418b82c10c4e16d43d3844902b629a40b58161045e22120b5c9171d7e242a0b0c4890892057c3858c7f1d8d057e65a8e171209056e00d8153082a1e6c244803d1cfe194c6f986270b6a1e9c49988f5122206fc13b8f1d114d054e012878e829f088c00d41298892169c45e88d711be14641ed8dd880df0f6c7054031807a0ad4534402580362ce4018801b056a00947048a3900360ad40128e09006201ac224814f0252006c15a80251c1200c403781530502112400d82b51c12399c0898bcb154221ea0a9c837179a3c0a037c14f0252006c012803100de112401e801b056a382418b8e670582044c11f8d4f1eaa1dac7fd888480df112401e82b51c1220dc042870b1c2e06944234025829e04a4303803101f2006c15a803d14d200f403781290c0e00c4012406f829e04a4018806b02a606140374153807a006c018814f0252054c3038f55083a044c20c887e82a701ac2248e4710be100a037c1530502044c5e5806f1105054e4208bcd108a09bc037410d8892169c3038847021a21d42458dd8829f089400d4147998238243f14129803604a44dd87a28253006c11187e300631e7403a803d0062006c73f82b5062e3fb4172865d0f4e189c3cf8ef50251024e0498e2c825311247578aa104de09fc44b4075803639fc32987a2806300f400d8e7f0cba1e9c15a83170582189c0188075025224bc4d9888b1a9e3c0c3b28a0f189a360c75680bb08ae3aec3cd4129807a006c15a80751cce00c473f865d0f4e0c5c160862701a6360c01b8ead0176115c3cd8489025224344668cb5026b320412141298b1632c4526829307aa0e9448240d381a6243446688a301bf0f6c12185190ed21cdc17840d388923abc2f08f0302d63442050c3db152d01d6018801b1cfe19743138075125e222c70087d280eb006c01e8e7f0ca60ad418b80310cba1e9c16086271dea084c03a84491d5e1784781815b1a2101be1ed806e80eb084c47888a304d6053a018c03d003639fc32e87a70ca6189c15a8933126e244401883db1cce23440368d831d5a02ec22b8cb10f3501b64888933126e133c45384eb03d206a2018c93311ea224449b891101a637cc224826f037e32ec22f848b0e82247437e83a5124d006e03a806d06320bac002806d11c624c403a888f01be24e4018801b007a3cfc48784471e0e3e4449a406d85d6037c01880750036001401e848d00da3814472887d11be20fc2ef82d71e7e235c65a8e2d0e16169c63f88e114de088203acfab003501b617580df006201d414d801b01421f8c2d7803d00da2df4246806b0252112c08982d9026a3d544424129891a20f464587650ed631cc3898cdd196a1604637884480db006c5be82eb01be01d405087e3003616bc14d848d006201ac72380dd107a097c64583150eca097403640dd8ee2044c13e887b03d22fd2050c2eb01be01d4018866302521f8c14d803d063e07341608113012a223203ac01b1f2200f406f801b0062054c2ef8f3f091a198c18f82c105c60254466888d125e2714486401b8036037c1758005053600f40188075127223cc49888e3071617841688a550b56349c2328e2d121d01d617580df007a006c01880050536123403a88e511a6237c2ee82d118960be43b2876b11ae31cc3898d270bda028441f88d9063a3d542a8889504ea2fd203ac48d05d6037c01e801b00620a6c06e814711ea1f4c420838108961e6c09a8fe711d60ea445f80750eca1dac639871319ba32d42c0841111d1051e01e801b1fce037c01e803101ba2afc07c85df091a0d240a381531f320b6c7aa8d3505c1054e06f87a2828f037c1a4820d01ba00c40a38f99189620e441e8767025609ac7e1414781be05bc46840dd891a0bac06f803d003600c40028ff91a4e0ea40a38fe30f1a1e2404c82991f4a07a428c80dc828f177c2468199081a02544789005125d006e06f82eb000a0a6c018801b1272223c479816111c5006e17580df0062001414d803d091a06b400d88d311ca21f446f82d10bbe31e417c876511ae31cc1f88deb11b1006e17580df006200f400d83151e3a164a00dc03d1e3a0bac06f803d0062051c2ef81c902a612343c4801b02be11ac07b889110fe16ac74e8e2d110e29cc441415f8bbe00f424682eb01be00c414d81cb11ea070417488e90d46111c71a8e2d0f3604d4386870f0b4a10844758c730dce168c0af41c180720fc46ed88eb038223b20e5c20d04d62f9a0a3c18511ea0b3c448401b891a00f41d481cb03d22fd41d88b37003614640a381eb145200e447441cb91a221ec4e188be839300f417580df0062054c24680050cc606643d3831f0bba085448682c1200a23c206fc1c91ac6072406f8da30631072606f82eb000a096417681cb007a23cc471893503920b347f388ce84b3037c18c82eb01be00141308259048e233c47188f306aa0e82130c26101be0d5418c42618f12037c1758005007a223c479893111c609ac1678bf503d2233c1238935042a1e9c18c40e39b6a038a0e6c48d109a213c2248f75026a1d7442387131eaa32d442240df8866037a094c1290226223443b827f04c104a6426884f084e20e206fc12905d6001406f835f0cae16b40e58def05820bdc6b3828b039909762c0858d04b9) (ReplayFast.packedGroup 6 0x11fc423401f807a006c09f802d11c612340168031007a006c09f883f008e23947ff85dd003e234c7d58e04803f00b4018883f0896007c00d803d022616ac43e80e711b60b443b083c9078e08aa023c02d006220fc00d8fb51c0900b6018803d003604fc023804b12721784029805501ce3f341778c87124a189c467802d0a4e182448d4055807a006c09f831880a700f400d813f008e012c49c85e1006221441c588f30c4e09142d582d101ce3f446448925119e1afc0de404b807a006c09f804700623ed418c4047803e006c7c180310096011c0298fab003600f4018813f009601140238053033203e404a8fe70751014e51c883705020fca023c03d003604fc0258045006203fc3f18a39011616240238e6705363dcc0428752808f162407f848d0226011a025c03d003604fc0188fb51e720942018c355003d009e47888e911d611246f98ebc804b243410c8918803f00f400d80310cc204fc00f80251fa20c6400d80310cc2007c7e88025007a04fc12389db00f631ac02a825b048a0fda012c03d003604fc0188661003e091c74b8ff90536276c2c987891ffe0094316804a804b23d40128af2803f014c00f803d003600c4330813f00de039c18f82e51fda01ec0a484db004e01d448d88f31272243c49285e1169501d601e801b027e00c4330801f00a601bc18f82e500ea01ee05a8839112e0bec4534075803600c4330806f063e0b947f68053028218b404c406f803e00f400d813f0632007c635848d003600c4330803d00de16bc029801f027e097402389ab04fa01d2023c83d106e214c02382df054a177c70780f70ea616f43638c7f032636bc30684230386040a03ac01b0062198403785af04ba014c00f8785007a006c09f82bb003619845dd848d1d2e3ee414d82c10fc6044c50585dd01ee20f44e9875280df007c723806f00aa31aa037c03d003604fc00f82b100a7006c7da801f18d6006c7da84330f12007c029807f10f5015613e826b1081014e089883d1f4a210200fc03d003600c4330813f1f2206843c481410292014c4f2805501ce007c316867a80ab026446840538036136c01e81a113b215b4564879707a21e52018c05316fa00f40298fe7007a006c09f805300aa01143c4803107f21e9c15f4055803619640f3405380de3eac01e801b027e015402983190fc628e43b8809518d501be01e801b027e0154022805307160ea40cc85e100de042c0188b49175e2f9c0a2807b168501be022838b03320ea459d810b006201bc07c88e080df0e5c22482b70572234a02ac053007a006c09f8fb50cb210cc3c4806f0536050402a81290c7a0c62037cedd0035014e01e801b027e1e9c03a804500a6097c16081a100dd014e03a805308ae00f43d3801b027e03943c48031057d014e03a83a9007a006c09f80450f4e1e6c029833b047501d603a829b007a006c09f8fb51e7219643c4803102820154094863d026a238a094c031025104d631e88f30322223c36086bd166504a649a888d168623c42ef80f70421039624f80e701aa03946b64075807a0c5c160801b0642189c76e8f410f4e04fc037c06f0bc21e7c750876b0e2601d447188d70432236203ac5e100ea02544524075889209fc15b8d1109aa243a037c93911ca24dc488891d091a337c528821880a70cac02988e311ae23842db88d880a7014c0378347121a0f4448c406f887e0adc2c5890f15ae246a029c911123a26fc56b40318062234c13f88f0806309ac13b88e0804b239413588f48037006c112801b056a00c4704802500de014c446406f82a6203400d405380a6009457b405380ea054c018802500360ad401e8f3f082a399c497890d0f3623341ed81350be100c60a9801b101a01d40a98031004a006c01e884f11e224bc2258c4b0ed61c4c70b8f59123100c6012801b056a00f420a8317101a1e6c16087a711e224bc24485e1200a2432012c01b00a633042da802100de04a4012803d00360ad40298e09089200c44458d4f0ed61c4c70b8f59110900c60948025006200f400d82b500a6382422485b502262134042870b1c2e05ba094c03100a6006c15a814680df053c00d40258062006c15a80531c1200946354031807a006c15a80531c12330422485b50f4e0c5c73382c1006210543cd84890252169c037890b119605ac6aa83a5124101be2d384890892056c037888282b706940b0412989122244499891111a232d4385870d0e1e1bbc62686e70796123c49383a5123900c600d82b5007a0c5c16080531cce16d43d38cc1004a2394094848b006223620a7c2b51cb504662cd810880a7053c2da802102b6054c00d8185023221343e980531b8904660c2803d00360ad40a9815b029e057c18b82c11fda3a546f984491b621dac3898e1703123d6408c41899eb2043208cc11911d5061601e801b056a054c0ad814f02be0c5c1608fed0892214c47a893304f2061448e8e1707aa1c2c38786bb0e32122c10d8aa91ad613244538eed1221061601e8f590035057e6f984490fc6061416b811302be069c7ac81d0830b1f8c035844910fe20dc08cc2790231057e03584490226057c245816f9eb2211a0afc5e11c1638b40c4415b82a611242da801b056a00f473f87a7082a0c5c31386530f360b046f9848902b63fb40b78f5902d63bcc0af416f891224cc4888cb50e1a)))) (q (q (ReplayFast.packedGroup 6 0x161c37b8f5f0176135400e402d8036179401380111176177401280150f3622ac08383810df20a9441d80bb1d2e360c01687b2804b004400d8025115600c417380708063004400d8027116e00543cd88bb00623edc718817d116500c6008801b0bca041c45b8879006a399c02540258022009c00d88b7002a1e6c1c08a6b10760f6c79f88ae803b360c3d940118bca006c0dd80110bca0102008c0270f36179400d8011020e007451c85870fc60c5c2ef82a70b4e0b046368f72803b00742f2801b020e3a5a00ec0110bca01ac27c801b020e1f8c73382a71d36011416587528023005401385e50036035c79f81071cce3e4478e85e50036041c18b82c10f3600742c388a3119a00440ee82a716c10076246801d112223441538238803b0a9c2ee843f01023dcc05d87530eba03b463f8713085218346a185f1004a145467f8060802b179400d81bb0036082c1968015000a17940188f9106360072018c015000a009c3cd81b51f220a542c38e5b1a860a9c06c8764802b0cb4018824b004e1e6c21f848d008e089c0da8db90b1a0abc0408f7301761d7464287130df60a542f88f6b002a0d3444181150ff1011e018824b1f22011a018c32d0bca00c4020c2e7007900c6013879b087e179411381b50b1a0abc01880810ea602ec63f8c850cc60a547438d42806316341578f89006100d600d8fc6804f009c00d8053000a382466d8fc6804f014c01a8053008204e40138cdb147200142468e5b0fc6350c3b282a718e601747c340538082009c2f2801b0496014c08388ab117222ec04a82d505ae22a474a8878805b22ac45c802d1175014e2f2801b020e382402080550bca006c083824b004e015c788805300bb13cc0c740538bca1f8c51c82a70036041c24680530ea631fc74540578bca0a9c1258b7d027501562f2801b020e063c02080270bca006c083824b06420c5c2b782c10292228c44a8095114d014e7c385e9126e16244724047852a089c2ed81b5055e00b2020c0270bca006c0838ee4805f06e4422402d8b1209fc698402794e2006c0138f911f8d009e01386610036179408389c0804f29c412482550492123400d8027008e00b443c888b10fa224443d84f9055e14640f18f870eba1d6c3898737196a157c44183e11e7e1faa016c047004e092422a801b005a22dc46f88cb12660abc01785811ee61d4c36381c4805f16bc2e982651196237c00d88b701ae3ab445082670242077418a8ae4805b011c06b8027049211542d78405091a006c02584f9005e160401682af1e32014c3ae8713196a244479f8d2d008100b647288bd043e00b2017c027008e012c27c824908aa16bc24685e500361754264802f055e014c46881e31d3e244479f8411100a14440318eeb1239014e2468f870ea61d7463f87130e6232d44618f3f031500be47288bd0e6214643b48737005d012e246801b115222ec39881150ed61fbc3898f3f1fbd011e013824908aa123400d80470b02012c43c888b10fa224441b887b1e32112c28c875d0eb61c4c39b831d037200bc19b83cd09920ccc3938886809739dc03584f918d20abc02286c4808f009c12484550b5e123400d85d50992011c43c888b10fa224443d84f9055e14647c38f0d005d011e035801b004e39dc12484f918d20abc3f18045891a3e1c3a98c7f0e620b22020c2271e321d4c13181b5022a04043fe403d803606da018cf73126500b646f88e5115613e46a540278bca006c0838e66803f0bb40db401b803e001401e801b027e00c47da80b7006a066c18b8e7b16760ea40138935127211246a787670ed61afc389802d121e3d0470a891a805b23cc6938d7510a23dec4524027806200f400d8fb5003e00d405b83a9000a0c5c59d819b1cf6123402080451e8200b402385dd004e35dc3b3876b0e321c4c01281f11881011e018803d00363ed400f819b006a001418b80b71676123402080451e8200b473d88f5126e2474488827907a2086c26484d502c6229a016c853109e00b47654045806200f400d8fb5003e00d405b8005062e2cec73d8d75008e01143c882bd0f11011e0208031007a006c7da801f006a02dc1d48005033639ec4298841109e20e42ee85a704ee0332020c031007a006c00f813f0336015a018c01f000a006c74b803d003604fc3d08031007f1e1408987748063006c01f8f39006200f4246801f000a1e9c66d80711e821e6c160843f008224dc446890d004a24646a283290e1e0f4405d86e71c3603a42108d1e808310fc2468587008217742d3842b1a863a343b08765189a10241a683828083244456b891c807f007c0238041006200f400d8a390fc617742d38449091a001418b82c105fa00fc6a187610ed61a3402587891e82014c41b81f11b89014e0898fa91b9e00b2025cd430ed61c4c3b386bf0d121c642ee8449003e006c01e82771a1a348457c85810f36012c06780e102960412025c44905663d0c208805c8083006c020801e808f00f400d848d003e00143d3804100e239ec17e82c1008a011c44688f1121a04f42d584470ed6386c38983c9004a3e6c4914047808a177400f803d00e20b0400d804105fa001473d87a7091a11242d387611e3a1e2402388e9004e0f247cd88ec808f350c3b3871904ee348457c85810c2a1e6a022c01f003601043d14031807a006c09f8044805b) (q (ReplayFast.packedGroup 6 0x47407a83570edd011e3ea827b089200b403687a30f3a1784163805d1a223f5c0ff84c90f2a317c3c4402d8f3a011c24b807100da1e3c5cd829d04f611246b187910586083408d811d0eea1dbc06a8e4b08ae1e340f683130db200b412683cd0f2a077c3cc404780de1684038844900da01cc46f87df0b16045c3d68d630fa60b0c106804717f60bd43e340738f1e0a7408e8b9b1ac601d4039879a80eb0b0c3c840738b16358c13d844900da046c039831315ce170c36b8779099e313406a87d119963aea039c11b03da1e343b78e4b0ee901c63cf806f8c9e16543c7806d01920302036c3110c9618e4322864d0c4e00343c787a30f3a1e843cf806d0086046c5cd811d09462c543ba85950ede1e4422e80c901fa14140758ba480db0a6c154806b9bba1e2a031c5ad1d65015e02b8aae80bb18d414e827b1a2e3a8a02bc179041101560cf8054801b00343c8805700ba006c3c5895d041a27445688e2b00ca17e41cd823301923f04062405d80ae016600d810680af006c3c5878f0546010c4e0801b0f1606040c780590a260e6c286878f0cc2167c02b821c80b31e3c00d878b00b20a8c02e801b0f1601840c7405d80361e2c0218b1717ee2e2c10b8173048101663c7801b0f160a8c02c805d15ea05fc1468043085e01862f9822c80bb01643c7801b0f160a8c148868680b31e3c00d878b05462dbc56a821716ed015e0628323019101560c7878a80a70b0400d878b1082214c41f8c4b04de206410682a30eca20dc663897b1fd9007e00d89bb003d0136214844e8097111c70a4049861a010a023c269041a0a742c58f6d04ae2b9a022c5e30c9e3f52020c2810b121c8201ac0050b2e06aa018c20d161500be0708d0b01761324071402d8daa1b6c3638713094a11942318296804f123476140258b521c1a008c011002d008608e876e803b00745eb8bdd0a822f7a00ec01d0a9a15145f0401d83b62f6200bc5430a96154461e40118a8e155c61d400d801a00446608015002e3e440104017802200547f0813f198200347c882950c6606d200ac0111982003400a88dd00210056010897904a6044c19c400d9f5600446608017112206cc0088cc1002e3eac3f180111982005c09f8933001a007406b8f111b063cfc7de879b0176244400a893707b6133c6a288d1123a05b40f1832f009a249a00bcfab002e009401380171f560034008802d1472278c72e402d9d5a2df422e88cc804f00440068fab003a178400b85a7004e04fc01680151cb900b67888f3f0f3612245be8771119638b44614027802e3eac012cb7d0315005e00e816d1f56004400b8025065a28e409f865d1ece01aa012cfab001a00447c88db9052a243409f8f11088e090c497879b0ed60f6c2448dca802f0b542f0801d1f5600340088d4f0eca331c012879b002e36e47888415044e3adc23280f71d9601243f5401785aa353c3b48737003a3eac0068011065a04fc035851903c6005c0cb8067004e12840f9871e804f0b546a7876b0e2611247658fdd005d009616a8d4f0ed61c4c2d384490bc200747d5800d002212242f883c3004a0cb409f806b002e38b40338e0d005d009616a8d4f0ed61c4c2f88fab001a36e4024876f001a36e42da8011027e3bd200ecfab001a0044660801b003a22a405c88bb10f217847e381151f2236e43f788b9115e04fc78885a7012622da00ecfab001a006c17183a7003a3ab47e3401d80363eac105401783c614640b68c8b05aa33a2006cfab0019005673381fb1b21003600b832d1f220a542ed801d002a003411382a3040500360088cc1002e06d41968f91052a176c00a84150f36009432f82651cce062c3b88c8b00b21da43f582370e6e0032012c0150641005e00e80150022330400d813f1cce009403587e31c8e07d43b88027147219747c6879b002e12240168d0f08b20b64198402d9c8e3b3463540278fc61784035844909a23a846888769050e1ac439b8837107a2fe443a810d039e065c0338073108a31241474025802a399c008813f003a33047c88f3f004a229c45088a3113619fc4498eaf1d010096008813f1e7e13ac6608025125e24dc48680df1199009679f8011027e330401288911116220c43d877101410096008813f1e7e283c00e8cc1004a24cc468891103ea05b433983db124e009c48e848b09f63d8a013c3e7172d0096008813f1e7e283c224801d0ee23c0c7af8ec70b021da43b587370e26009408488de804b17842248f3f002207d470b802511ae230c4828a970a3212641e6855d120e13cc0938205076500962d3819707b638b428c85f1090e22f4673879a803b00540088cc100361ecc45d887905ae3f1c08a8f910fde22e479f813f1cce22bc45b80a1115100560088cc112ba005400e832d027e009418f82c10fc617840358e4714721344224827f1a21009600d81fb1f8d00764ae829b1982006c196813f13c601ac3f18e4701ba1dc441e883717f202a200ac01112ba330400d8f91002a3cfc09f801d063e07ec45d8879117222bc78488b6803b00446608f91002a04fc79f895d05820b8c00e806d11a10076069888b13660ffc49740158036082c4ae81fb0bb6388c14a40118f42006c008878b0bca041c15380428023009479c8015004a0044013879b087e006c45d802d000a382443c803505ae3cfc74b88af1172) (ReplayFast.packedGroup 6 0xff20a4c0311d3102fe01880be80b300c402c414780622f92069c03101a500f6018803c80d700c4035414580620602000c0310001000e0188002828300c40d140138062004a040c031010102460188090827f00c47ad413d80623ad209dc031060104e60188b10826b00c4609413180623002096c031183d04a60188b82824b00c45df41238062306a090c0310c01047e0188bc6822f00c458641138062281a086c03115f9042e0188bbc80a700c4029410980623082083c031178504160188c02820700c4572410180622f0207fc031148503f60188a2681f300c45c240f78062287207ac031175903ce0188a3281db00c454540eb8062309a073c03116b103960188c0681c700c452440d980622f22067c00d03ca00ba065c03102ed005e00b879c805f016c01780c78be60322017c031018e00bc4e0879d0c8e1e7a02ac03103620e6402a40c78062140c02a408980421e4a017c02f00b5020e01889c080db00c44e0806c80f700c40ae405d8062071a021c0310085016e0188054802b005402d4057806219ac04489c0809300c40248eb4808f00c4024401f9ade012a00ec50b00a90056018801500a9006e01881b0802b00c40d8801500ba036200ac015003a006c32e8040803b005400f801d0f39007e00f8056808b0424065401d802a198c2f98057008e0e6400d8031003a01140638177024e08740674045873a0e6c64c830308521cfa00ec0150cc617cc0238399003600c400e8411002e05da00ec0470732006c0188109019605dc1e6801c802b006c33080470cb20df418180150f3d00d630b8b5a800b011401a80051f06010402a4045800a3f8c02a80831f06142c022859700f5038601885fc802b04fc00a40df9132239c09588c081bb2ec45da83511449036e2cb800c80d30e64034406f8b0201ba028c7f700a223e206bc5810191025620a800c80c3048c0ff81e91181011e01880470361016e018832080b302fc0c380611405015e02b805901ae198432c80950be606c406c805b06fa00543cf405b80b2006c04a85f300b50366181801a81af016404a85f30082006a04ac01b00ae06c41818109012a015c11640598036016402a40d382ae034c0c1819515b1034e5cc817b164103461cc8228819f0f541f083db079a23643f988d71966236a066c7330e761bbc38983ad08c232d2022c49700890326084800c818b036c00640c1853e3c1205fc9c9140502d605a8a2a817b074c00640b9940a061c51240b7830e2c7205ac187141102a60c38b1a81430a8c14f88d481330f541e68912812b0174635409391f6231c0f6892080b307ec02c401d923e248c42480bf11b5005e1ed83cd120d004600e80110a9e005a045c11b1079021614f82a7120100d60b880348107093c3c5401b80361e2a040c2070f1501fe0b8847080f708c43c5407583421e2a039c17115dd01c60b88fa280df39f43c5406d8a0e1e2a034c1710a21016e0b8851280a706743c5404182e2143201ec6030f1500be284878a804f016c3c5401580de1e8c319805d00361e2c00a8027005e00f47f6810700a60e2c13c82a702da2dda017c5a7108223cc02088d2804f01bc01787a3000a0c5c03480b700ba005422486330b4e0b042f0860b0ece1afc01388f3020a01b40c840278bc23fb4034805d002a1e4431982c10b4e1124013848d0c161d9c35f87190eca31cc002801b0f16034413c8c411a1604147bd85850b0612fc153801b0f1617b427a84f913d61094192834b0e0901a605b805d002a03fc31985a700361e2c17f8087108221443bb85dd091a047c347883d16ea1d943b48c73054e01a470785ed0f3616042c2858309ea104438e88450a460d0c09684cb098d01be02e802f0f4618cc2248289002a01bc41f85a71082214441b85dd091a0b7401380710b02161c3cd8411108a0b6c1e488491f3608f2038c63300ba0054420883718f21d94639801b0f160a9c7b9406f811620da020c5dd008100be48e891b00de006c3c585a70bba010408988d9110a017400a862908a23f9c47588c501a20ae45ba802f11390106157804080df0174423402f805e1d9a036c0d1005f1a2438c8279005d017678e805d0f110196107800c80c305d4500405d8062015400d805d0a1a00c419085f300c204243c7406180c20c8202ec05d06420c5c18a808300a9018e79a813080bb006c09f810680af006c3c581fb020d011e00d806480630014006402d8a0a1e2a006c00d0f2600b4018800d01e500b601887a1008e1e3c016806d001a0aac06281170f0a01c402b87a3012a01ba02bcd630f2207dc20586550f3d011e02b878e8063046c08b8785005a00c432d878f00da011c0318fa70eea1e343c88f95041a28643c4404780621e3c036800d053a1dd402e87a28063045c3c7802d00da00343cf8785023a1dbc07380310f461e6408e876f04f6112403885e11d4634443b584c90e263b7c3cb85031606015429d80fd00ee1b7a018c65119f23e9c3c680310f2100b601687a1173600b4036800d05421e3c0238d6301e61e4420580bd041a185c17a8bf3168204943c64047801a01b43c7802d0cce011c079840a808f046c3ba8b9b0f1e01c43d18791012a011a038c2c3058e1e8c6b18790805b00b45cd40479f221e7a016c78f008e00b4036800d0faa1e8c14e806f8f3e01767c8879114aa))) (q (q (ReplayFast.packedGroup 6 0x18cc026405788b61e52010c021008501165e8835117ad000e00d805b00060e6c07d403d86de1e52001c003001f006c06780fa8007006c0078003002a016c03480590e721e540ab803d0196015c1a78173022d003e022805b008600d43ca83f51eee36fc0078e6b010501163b7804500b6034400d405782520d3c07c403981fa00e40834045813a027a00ac05b002a017201cc3510249005600a8063002a024c01c878900f60e6c013800d019e015c2e680448073024c3ce8789002a00e40ff8110807302ac080879d0222046c04b40158f12024c3ce8015015600e43ca80ef13ce134c045810903ea07fc1e98027024d00563c4801501261dbc05080ed00be023c02a8100802b026c00a40a18ede08043ce409f8202027c07e409d8146027407f409b814a017602e8788812715bc04d80930f11026e08181070f12055407a40938ade024c2b7813902b20432049c789029a0544082408b8202041c1a68124806b03ac01a400f86da003c3ca408987ea1e52042c3cd005102061a28794800b02140408004810b011c01540818222046c6938774802b00540444057802a015a028c01500a101fe00a80a080fb00540494077802a021203ac01500fd01be00a8c0c80b30054335404d802a1f6a01ec0bf00b2044c0b980f68067103c0b28788805f05141cd805a805700543d5401d86da1e5200bc37b1b321e52002c015002e044400285b500661e5401787891ac600ac01e88f3054200742468bed117e164408e86db0fea1c4c2dd8e3711d900f600a8017022200142da8033005e1e243ca84d5089a0a0c01582c31a1a1d2c3a687130dba012c08e80c1007a246c03a8802807b00543ca8111000a113400b85b5006600bc3c484d51a1a1d3436e874b0e260b0c141802b0542007424683130b2238dc04d85bb118d00be017800c806b051c2b9800e8063022c0a9402f8056005c0b1801509ba02f406280c3101500ae00a80170f6a005c08880050b6a0572010c0150f69005e00a802f0c9e00c447f8d6311ce16a4037800b0f2a11340a784cf019a0054037802f0c9e00c40a788ff0f2a133c0158d63002e054c3fb81ef0016207401087490e6e01842b14021802a002c0a7879511ce16a422684cf0101005e00a8021006200bc32788ff0f2a1134037814f099e00d400b8029007a342201ac015004200bc327803111fe358c473879500de053c267800b00f20134685803510850136018806f019e002c3a5871300ee1e5201ac0d5083e043c2408617009a0f02010c015006200ac0a98d6317da00bc32788ff11ce1e54226806f029e133c005878901be13ac01081e91a1a00d43fb87490e961cdc3898add00522ad403bc04b024d00ae00a802f0c9e00c447f8d6311ce16a43ca844d00de053c267800b00fa00a41a080770f123434015874910861ba4725815b0fed01de00a8031005e193c47f8d6311ce16a43ca844d00de053c267800b00ee033637487490103035c2e04077802a01bc03e80310f2a00a41a08017005e193c47f814f02d200f60118166806300c4002802f00de04ec17982f50c2e1e743ca800b00ee1c3c38c803c80ef0f6c08e804b0be21dcc3ee88c9156a033448f403d8f2a133c226800b164a23bc2448795117e07b40308f62806300543ca806f001600140188081007a03941ed8497005e193c2f1810b058a0c1c03b81970ac6145427985b1026e0ebc271810480ef0f6c39a811b060a17242168457021e3cd403b883c82171e54037800b000a00c4040803d01ca00bc32784e30269039624b82c105e60bd407288bf03da042c1428415075d042e1ed831302361b6442084570b91039613980250e9a046c36e8313001a07b420a883c807b020400285e30f2a0a7c00684150b3604dc01e84f3002a0c2c256848b1ec50206037879c8063001403780e50f2900be2f1811f0062178c354806f0f2a00bc04080e5899e1e72040c5b509c61e54226800b02960a7c0408335186a35c4592874b0e26012c48b87b1196900be03785b509c6002c3ca814f099e00bc3ca8335024e30d4194879a80df19440188651027e04ac19a879500de042c3cd80431f4e04fc3288329024e23ac13980e4825719442f1811f82660032037c795023e01bc3cd411f827e1e5a037c6510222192c14f8ad700de0032088c0150f25042e021812c819b192c26781ed019a2b72014c01511f5008600a878901be00a200ec52d05ea075a002c01502be17943cf8021003a003400287890f6a191464986551ac61e44095878c803b1e7400e82f51fd2008200ec78d0f3e007400b802102be1e5408582a10016111c71987170dba07b408f851b058a046c6b084c111da3f8c6d587888217002c00e801702be1e542238e330e221cdc0f685150abe0186279805a803b00842dd8d63002a057c3cf82a1001600842d681110bca2fb400e810b00c20014006401d956a0072085c10b0c2e0362030c01500c1057e3cf87a10c9e00c2030c0610f1104ae09580e682bb00540fe415b89a60f7c1ad40eb8ade15c40754157820203f41a7812482a70054460414f802a23f2075c12d01c60d3c0754063802a018a093c01511f1025e1ea877c808b049c30c8044808f005479e40318bc600343cf8a170b2e04cc566400b802a011c005803103ca0032018c015012d003e018800e803b00c400e414b8062) (ReplayFast.packedGroup 6 0x3514014402f865200a200dc48b0051005e08d8110802b09cc08840078222047400b81110052001c00a87a1006600bc1948039001a10543cd4007807602842408007083e00e2003c017022202043d08007003600d43c44007807602bc28a8081007e015c01b80068077011c03c878480731f54088403788ba02040568065006d00d601d803f012a00d200cc3090221004e264803c800f00a4009848b000a1e7c00c89510f421c4401c87370992001a011c02909160ddc011403d8116011401e403580ae00da012c273004a02da00cc49300261e7c4a8870d18e600642ef80d70bcd005e2f28003802e016a000c001000600d201cc003010500de00180a28067000c02840318002000c04c4025804a0002015c02b0001009e0138000805b156c00040239d3a000200dc1ff0001006627b8000802f000c6338000802b0f4c000401387aa0002005c4cf000100261ed8000800f1584000c003016a000c088800700020024002800b0032005c3cf87a11e4a1234442803f001f112401180ad006e012c1e887890e1e0a0c26a86e7195e08d2004c009001701240884009800e000408880170f420a8400482f50c2e006c00189b5002a00dc00980308013000c0888007002e1e841508001003626d40ea81410f190006004803300c602ac04f80070222000400b800b00290006004803300c61e2400081108013003c08880090082049418781308013000c007800902220c34185800717aa005c005400f82220c9c007804300720c44016805a8087003c193811106160c2406e400f800a003c09e8110801f003c02d404180060022017cbd10616048a003c0070053000c3cb400782222e6c0028111000e025c03c802900961c2c08d8c7f0eea035420f810f09020b041de87a30a2a0102014c079022200a43ea40078f3204443ea83c7091600140178067003e02ac056809f009e010c252841b089232e43cf86f1000e1bac1c74043800a007c1e3848b0e161c3437786eb19721bd419f832700fd00be1e3837709160014014804b0e1a1bac0178061072100be027801a8023111c002809d009e0042014c0ab014d0046025870f0dce1c34375870b0dde0f442458377003e362c1c880670a2a13cc04d86f30021007e00f8ad2800f017c0174001800a0004150800d0f4200a40a4879f05062eec5a78143000d000600280e30002050c073404180b21e7201ac53d1cb100be044879c805b00d43ce402b8a7a01f2014c02d0f39009e29e806e803319543ce40178ca21e72007c56f0f39000e02680550005002e15087a08007006c001800b0082009a005c00b0006009c00787a100561e7427c8019005e2f640388017005100be013800b000a00ac3ce8019005e003c3d084f9000601ac038807516cd00be00787a100ba0ab401d80b08053006400787a102022f6c15680288017000c013802b005e002c3ce801900ee0402005c00b01a500be0018027005e0106005805a805f0f6c3ce401983f2078c0a94003804e00bc0018073004e00ac03b80910f19000e001804302ea0062015c02b028a01ea015c05b0082001403d802f00a601b4015856700e60762020c07b0082016a03fc057015a01fa029c05300f7009c00d405380a6016a035c3db002e0212029c00b008100a60a9851b0051013608e8110808b011403d806b00650116059805a803b0d6420d835c8033011400e40079436006400380328033013451b8a3d003200ca026ca3d01e628940d7801b01260c2c0ec81528033289402d854b0f3a15bc0264007944a02e42b680bd000e02344fc83b5010e14da003c05301723b8c51a8a050032023c51280f3012627e41858007142102f602a80b980a6289451b80b90f3a154451d8071140a02f41be8027073608041ef8b4d146902f65128a3701721e742a88a3b0ab228fc063850a80a7289407989f5031a014a05cc56b009b001451f4045809a0112043c0b9010e176205cc3e10f3902de02b80f08043134c26a80210f3902d6726801a81670e54004406380c61e7204bc0970f39004600885770f39017e02f879c810701440414059800a183c7c080588163005406c40af810201a41df408981120072055c0890f3902a605680571ad9029e056809a814b00dc07440a3867a01fa050c0810775021e04383fa813f02cc3b7409d815e1dba04dc0b10edd01a6034876e811302243b7403b80761dba013c0270edd025e1f6876e8127029c3b7407980f21dba047c0b9000501de00780768083003c0204071801e01c2016c00f0059022e1b8879481070da43ca407f86d61e5203dc3610f2901ae1b1879480d30fac3ca406389be1e5202fc4db0f2900ee01d879480bb0ab4001405980421e8201bc0370edd014619e81190019002e2b7800a809b28841a68353143d01165cb8b95069e288a021c36d0f2a010c0268045145901361a683531455010e1b680430f2900ae1b68795000601340158051069e28bc0c38a0c80a302dc5e9404d86da1e54001804d00a20d4c054804480a302d4001404d869a0d442ec404397ae28bc1a78bd280572c7c0c38bd680431e7c06d865b01c200b4005c083000b016c00580050042010c01680c90b2e01fa002c005009a01643cf800b0042192c09f805104521dbc08a802b19f2054c03a81e114cd0016026879f0c96001202cc02100d6002a026c79f025e)) (q (ReplayFast.packedGroup 3 0x160018005006e1c4439b870f0e32111c00d8009009a1e7c007800b006a004428a8027005a13cc090401187821e442148d96800300240268001000a004403382d3003e00ac08080191765004602680110f310056001800d0026025444440138006001401b870f0dce002401780330176004c3c480211af60072009c03301760134052400d8006001402680290062003401c8023142e1e7c0018415111217c438787190036013405680571b2e21fc0128015043610dc0094039809a02a2011c8910046221a014c069000d0096012811080230044014400f8052003c088401f803e00a201bc04b005100d659281108067) (ReplayFast.packedGroup 1 0x2e1dd4023800d002a000c06a804d0002001c03c8013008a107c08784770902120c0028e390f35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24091 : (runProg 6 (evenMask 217) (s24091,get4 s24091 0) p24091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h81 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u29 := (R (R u81 (R (R Z4146 u14 14) u78 78) 81) u93 93)
  have u48 := (R (R u81 (R (R Z4170 u14 14) u78 78) 81) u112 112)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s24091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4765 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1220,(R (R Z6780 u82 82) u85 85),Z1220,Z1220⟩,⟨Z2102,(R Z7734 u92 92),Z2102,Z2102⟩,Z3208⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z5063 u14 14) u78 78),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1429,Z7008,Z1429,Z1429⟩,(R u109 Z2326 109),Z3375⟩,⟨⟨(R u16 Z732 16),(R (R Z5155 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1628 16),(R (R Z7447 u82 82) u92 92),(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z2759,Z3722⟩,⟨⟨Z1103,Z5581,Z1103,Z1103⟩,⟨Z1950,(R Z7597 u85 85),Z1950,Z1950⟩,Z2946,(R u81 Z4114 81)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1314,(R Z6812 u85 85),Z1314,Z1314⟩,⟨(R u43 Z2222 43),Z7782,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3261⟩,⟨⟨Z372,(R (R Z5084 u14 14) u78 78),Z372,Z372⟩,⟨(R u29 Z1523 29),(R Z7200 u82 82),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u48 (R u16 Z2450 16) 48),Z3501⟩,⟨⟨Z894,(R (R Z5174 u14 14) u78 78),Z894,Z894⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z7475 u82 82),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,Z2804,Z3789⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z5783,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨Z1991,(R (R Z7634 u88 88) u89 89),Z1991,Z1991⟩,(R (R Z2996 u114 114) u121 121),(R u81 (R (R Z4182 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z4909 u14 14) u78 78),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u92 92),Z6849,(R (R (R Z1355 u82 82) u89 89) u92 92),(R (R (R Z1355 u82 82) u89 89) u92 92)⟩,(R u43 Z2244 43),(R u48 Z3278 48)⟩,⟨⟨(R Z480 u14 14),(R (R Z5105 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1572,Z7264,Z1572,Z1572⟩,(R u49 Z2588 49),Z3578⟩,⟨⟨Z994,Z5207,Z994,Z994⟩,⟨(R u43 Z1789 43),(R (R Z7513 u83 83) u89 89),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2843,Z3858⟩,⟨⟨Z1163,(R Z5978 u85 85),Z1163,Z1163⟩,⟨Z2048,(R Z7654 u88 88),Z2048,Z2048⟩,Z3073,(R u81 Z4370 81)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4957,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u92 92),(R Z6942 u82 82),(R (R (R Z1408 u83 83) u89 89) u92 92),(R (R (R Z1408 u83 83) u89 89) u92 92)⟩,(R u45 Z2299 45),Z3308⟩,⟨⟨(R u16 Z582 16),(R (R Z5124 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1597,(R (R (R Z7423 u82 82) u88 88) u89 89),Z1597,Z1597⟩,Z2674,Z3632⟩,⟨⟨(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),Z5374,(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92)⟩,⟨Z1875,(R (R Z7569 u85 85) u88 88),Z1875,Z1875⟩,Z2865,Z3880⟩,⟨⟨Z1204,(R Z6434 u85 85),Z1204,Z1204⟩,⟨(R u48 Z2069 48),(R Z7682 u88 88),(R u48 Z2069 48),(R u48 Z2069 48)⟩,(R u45 (R u29 Z3121 29) 45),(R u81 Z4718 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4785,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1224,(R Z6786 u82 82),Z1224,Z1224⟩,⟨Z2176,(R Z7744 u92 92),Z2176,Z2176⟩,(R Z3232 u47 47)⟩,⟨⟨Z356,(R (R Z5067 u14 14) u78 78),Z356,Z356⟩,⟨Z1434,(R Z7106 u85 85),Z1434,Z1434⟩,(R u48 (R u45 Z2330 45) 48),Z3434⟩,⟨⟨(R Z772 u80 80),(R (R Z5159 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1637 16),(R (R Z7452 u82 82) u92 92),(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z2780,Z3756⟩,⟨⟨Z1107,Z5597,Z1107,Z1107⟩,⟨Z1961,(R Z7602 u85 85),Z1961,Z1961⟩,Z2959,(R u81 (R (R Z4126 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z160,Z4868,Z160,Z160⟩,⟨Z1318,(R Z6821 u88 88),Z1318,Z1318⟩,⟨(R u107 Z2228 107),Z7790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3265⟩,⟨⟨Z386,(R (R Z5088 u14 14) u78 78),Z386,Z386⟩,⟨Z1530,(R (R Z7227 u88 88) u89 89),Z1530,Z1530⟩,(R u49 Z2491 49),Z3517⟩,⟨⟨(R Z907 u17 17),(R (R Z5179 u14 14) u78 78),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1742,(R (R (R Z7489 u83 83) u85 85) u88 88),Z1742,Z1742⟩,Z2810,Z3810⟩,⟨⟨Z1149,Z5787,Z1149,Z1149⟩,⟨Z1996,(R (R Z7641 u88 88) u89 89),Z1996,Z1996⟩,(R u43 Z3009 43),(R u81 Z4206 81)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4914 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z6855,Z1360,Z1360⟩,(R u48 (R u43 Z2248 43) 48),Z3282⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R (R Z5109 u14 14) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1579,(R (R Z7405 u82 82) u83 83),Z1579,Z1579⟩,Z2628,Z3591⟩,⟨⟨Z998,Z5249,Z998,Z998⟩,⟨Z1837,(R (R Z7523 u83 83) u92 92),Z1837,Z1837⟩,Z2848,Z3862⟩,⟨⟨Z1167,(R (R Z6298 u82 82) u85 85),Z1167,Z1167⟩,⟨(R u48 Z2054 48),(R Z7659 u88 88),(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z3078,(R u81 Z4410 81)⟩⟩,⟨⟨⟨Z307,Z5012,Z307,Z307⟩,⟨Z1414,(R (R Z6960 u85 85) u89 89),Z1414,Z1414⟩,(R u45 Z2309 45),(R Z3315 u112 112)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5129 u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1606,(R (R Z7428 u82 82) u88 88),Z1606,Z1606⟩,(R (R Z2678 u114 114) u115 115),Z3656⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z5381,(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨Z1884,(R (R Z7575 u85 85) u88 88),Z1884,Z1884⟩,Z2869,Z3884⟩,⟨⟨Z1208,(R Z6458 u88 88),Z1208,Z1208⟩,⟨Z2081,(R (R Z7695 u89 89) u92 92),Z2081,Z2081⟩,Z3180,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1278 u17 17),(R (R Z6796 u83 83) u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2202,(R Z7768 u92 92),Z2202,Z2202⟩,(R Z3237 u47 47)⟩,⟨⟨Z363,(R (R Z5072 u14 14) u78 78),Z363,Z363⟩,⟨(R u29 Z1477 29),Z7142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2335 45),Z3488⟩,⟨⟨Z776,(R (R Z5164 u14 14) u78 78),Z776,Z776⟩,⟨(R u16 Z1645 16),(R Z7456 u82 82),(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R Z2784 u117 117),Z3761⟩,⟨⟨Z1111,Z5753,Z1111,Z1111⟩,⟨Z1967,(R Z7611 u85 85),Z1967,Z1967⟩,Z2970,(R u81 (R (R Z4142 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z165,Z4898,Z165,Z165⟩,⟨Z1322,(R Z6833 u89 89),Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z7813,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3269⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5094 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1556,(R Z7239 u89 89),Z1556,Z1556⟩,(R u49 Z2525 49),Z3540⟩,⟨⟨(R Z958 u17 17),(R (R Z5188 u14 14) u78 78),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1756,(R (R (R Z7501 u83 83) u88 88) u89 89),Z1756,Z1756⟩,Z2833,Z3825⟩,⟨⟨Z1153,Z5798,Z1153,Z1153⟩,⟨(R Z2020 u47 47),(R (R Z7645 u88 88) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u107 Z3044 107),(R u81 Z4246 81)⟩⟩,⟨⟨⟨Z263,(R (R Z4919 u14 14) u78 78),Z263,Z263⟩,⟨Z1365,Z6871,Z1365,Z1365⟩,(R u43 Z2252 43),Z3292⟩,⟨⟨(R u43 Z522 43),(R (R Z5114 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1585 29),(R (R (R Z7412 u82 82) u85 85) u89 89),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2646,Z3606⟩,⟨⟨Z1002,Z5328,Z1002,Z1002⟩,⟨Z1853,(R Z7531 u83 83),Z1853,Z1853⟩,Z2856,Z3868⟩,⟨⟨Z1173,(R (R Z6402 u85 85) u88 88),Z1173,Z1173⟩,⟨(R u48 Z2060 48),(R Z7667 u88 88),(R u48 Z2060 48),(R u48 Z2060 48)⟩,(R Z3100 u92 92),(R u81 Z4478 81)⟩⟩,⟨⟨⟨Z319,Z5019,Z319,Z319⟩,⟨Z1418,(R Z6967 u85 85),Z1418,Z1418⟩,(R u109 Z2314 109),Z3328⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5135 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1616,(R (R Z7433 u82 82) u88 88),Z1616,Z1616⟩,(R u49 Z2700 49),Z3682⟩,⟨⟨Z1095,Z5490,Z1095,Z1095⟩,⟨Z1888,(R (R Z7580 u85 85) u89 89),Z1888,Z1888⟩,Z2878,(R u81 Z4002 81)⟩,⟨⟨Z1212,Z6598,Z1212,Z1212⟩,⟨Z2088,(R Z7701 u89 89),Z2088,Z2088⟩,Z3184,(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4822,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,(R (R Z6806 u85 85) u88 88),Z1310,Z1310⟩,⟨(R u43 Z2210 43),Z7775,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3252⟩,⟨⟨(R u16 Z367 16),(R (R Z5078 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1490 29),(R (R Z7191 u82 82) u89 89),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u109 Z2363 109),Z3495⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (R Z5169 u14 14) u78 78),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z7464 u82 82),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,Z2796,Z3765⟩,⟨⟨Z1117,Z5759,Z1117,Z1117⟩,⟨Z1985,(R Z7619 u85 85),Z1985,Z1985⟩,Z2988,(R u81 (R (R Z4162 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z185,(R (R Z4905 u14 14) u78 78),Z185,Z185⟩,⟨Z1326,(R Z6843 u92 92),Z1326,Z1326⟩,⟨(R u107 Z2240 107),Z7834,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u48 Z3274 48)⟩,⟨⟨(R u1 Z423 1),(R (R Z5099 u14 14) u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z7255 u92 92),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u49 Z2531 49),Z3553⟩,⟨⟨Z990,(R (R Z5192 u14 14) u78 78),Z990,Z990⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R Z7506 u83 83) u88 88),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,(R Z2838 u115 115),Z3830⟩,⟨⟨Z1159,Z5869,Z1159,Z1159⟩,⟨Z2043,(R (R Z7650 u88 88) u92 92),Z2043,Z2043⟩,Z3063,(R u81 Z4274 81)⟩⟩,⟨⟨⟨(R Z273 u14 14),Z4929,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1382,(R (R Z6935 u82 82) u89 89),Z1382,Z1382⟩,(R u107 Z2276 107),Z3299⟩,⟨⟨(R u107 Z557 107),(R (R Z5119 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1589,(R (R Z7417 u82 82) u85 85),Z1589,Z1589⟩,Z2651,Z3616⟩,⟨⟨Z1007,Z5338,Z1007,Z1007⟩,⟨Z1860,(R Z7538 u83 83),Z1860,Z1860⟩,Z2860,Z3876⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u88 88),(R Z6418 u85 85),(R (R (R Z1197 u83 83) u85 85) u88 88),(R (R (R Z1197 u83 83) u85 85) u88 88)⟩,⟨Z2065,(R Z7674 u88 88),Z2065,Z2065⟩,(R Z3104 u92 92),(R u81 Z4578 81)⟩⟩,⟨⟨⟨Z335,(R (R Z5058 u14 14) u78 78),Z335,Z335⟩,⟨Z1423,(R Z6973 u88 88),Z1423,Z1423⟩,(R u109 Z2322 109),Z3357⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5149 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1620 u93 93),(R (R Z7442 u82 82) u89 89),(R Z1620 u93 93),(R Z1620 u93 93)⟩,Z2749,Z3710⟩,⟨⟨Z1099,Z5547,Z1099,Z1099⟩,⟨(R u45 Z1899 45),(R (R Z7589 u85 85) u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2890 u88 88),(R u81 Z4074 81)⟩,⟨⟨Z1216,(R Z6738 u92 92),Z1216,Z1216⟩,⟨(R Z2097 u112 112),(R Z7708 u89 89),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3202,(R (R Z4759 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4766 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1221,(R (R Z6781 u82 82) u88 88),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7736 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3209⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z5064 u14 14) u78 78),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1431,(R Z7086 u83 83),Z1431,Z1431⟩,(R u109 Z2327 109),Z3378⟩,⟨⟨(R Z750 u47 47),(R (R Z5156 u14 14) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1630,(R (R Z7448 u82 82) u92 92),Z1630,Z1630⟩,Z2774,Z3733⟩,⟨⟨Z1104,Z5582,Z1104,Z1104⟩,⟨Z1955,(R Z7598 u85 85),Z1955,Z1955⟩,Z2947,(R u81 Z4118 81)⟩⟩,⟨⟨⟨Z141,Z4865,Z141,Z141⟩,⟨Z1315,(R Z6813 u85 85),Z1315,Z1315⟩,⟨(R u43 Z2224 43),Z7783,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3262⟩,⟨⟨(R u16 Z373 16),(R (R Z5085 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1524 29),(R Z7201 u82 82),(R u29 Z1524 29),(R u29 Z1524 29)⟩,(R u48 (R u16 Z2455 16) 48),Z3503⟩,⟨⟨(R Z904 u17 17),(R (R Z5175 u14 14) u78 78),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7484 u82 82),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2805,Z3794⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5784,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z1992,(R (R Z7635 u88 88) u89 89),Z1992,Z1992⟩,(R Z2998 u114 114),(R u81 (R (R Z4186 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z4911 u14 14) u78 78),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1356 u89 89) u92 92),Z6850,(R (R Z1356 u89 89) u92 92),(R (R Z1356 u89 89) u92 92)⟩,(R u43 Z2245 43),Z3279⟩,⟨⟨Z501,(R (R Z5106 u14 14) u78 78),Z501,Z501⟩,⟨(R u29 Z1573 29),(R (R (R Z7399 u82 82) u83 83) u88 88),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2590 49),Z3579⟩,⟨⟨Z995,Z5221,Z995,Z995⟩,⟨(R u43 Z1792 43),(R (R Z7514 u83 83) u89 89),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2844,Z3859⟩,⟨⟨Z1164,(R Z6050 u85 85),Z1164,Z1164⟩,⟨Z2049,(R Z7655 u88 88),Z2049,Z2049⟩,Z3074,(R u81 Z4374 81)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4958,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1409 u89 89) u92 92),(R Z6944 u82 82),(R (R Z1409 u89 89) u92 92),(R (R Z1409 u89 89) u92 92)⟩,(R u45 Z2300 45),(R Z3311 u112 112)⟩,⟨⟨Z589,(R (R Z5125 u14 14) u78 78),Z589,Z589⟩,⟨Z1603,(R (R (R Z7424 u82 82) u88 88) u92 92),Z1603,Z1603⟩,(R (R Z2675 u114 114) u115 115),Z3639⟩,⟨⟨(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),Z5375,(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92)⟩,⟨Z1876,(R (R Z7570 u85 85) u88 88),Z1876,Z1876⟩,Z2866,Z3881⟩,⟨⟨Z1205,(R Z6438 u85 85),Z1205,Z1205⟩,⟨Z2076,(R Z7683 u88 88),Z2076,Z2076⟩,(R u109 Z3134 109),(R u81 Z4726 81)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4787,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1227,(R Z6787 u82 82),Z1227,Z1227⟩,⟨Z2177,(R Z7746 u92 92),Z2177,Z2177⟩,(R Z3234 u47 47)⟩,⟨⟨Z359,(R (R Z5069 u14 14) u78 78),Z359,Z359⟩,⟨(R u29 Z1467 29),(R Z7109 u88 88),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u48 (R u45 Z2331 45) 48),Z3460⟩,⟨⟨(R Z773 u80 80),(R (R Z5161 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1639 16),(R Z7453 u82 82),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R (R Z2781 u114 114) u117 117),Z3758⟩,⟨⟨Z1108,Z5663,Z1108,Z1108⟩,⟨Z1962,(R Z7604 u85 85),Z1962,Z1962⟩,Z2962,(R u81 (R (R Z4130 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z161,Z4872,Z161,Z161⟩,⟨Z1319,(R Z6822 u88 88),Z1319,Z1319⟩,⟨(R u107 Z2229 107),Z7793,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3266⟩,⟨⟨Z392,(R (R Z5089 u14 14) u78 78),Z392,Z392⟩,⟨Z1532,(R (R Z7228 u88 88) u92 92),Z1532,Z1532⟩,(R u49 Z2495 49),Z3519⟩,⟨⟨Z941,(R (R Z5180 u14 14) u78 78),Z941,Z941⟩,⟨Z1743,(R (R (R Z7490 u83 83) u85 85) u89 89),Z1743,Z1743⟩,Z2821,Z3813⟩,⟨⟨Z1150,Z5788,Z1150,Z1150⟩,⟨Z2006,(R (R Z7642 u88 88) u89 89),Z2006,Z2006⟩,(R u43 Z3018 43),(R u81 Z4214 81)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4915 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1362,Z6857,Z1362,Z1362⟩,(R u48 (R u43 Z2249 43) 48),(R u48 Z3283 48)⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R Z5111 u14 14) u78 78),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1581,(R (R Z7406 u82 82) u83 83),Z1581,Z1581⟩,Z2636,Z3593⟩,⟨⟨Z999,Z5250,Z999,Z999⟩,⟨Z1843,(R (R Z7525 u83 83) u92 92),Z1843,Z1843⟩,Z2850,Z3863⟩,⟨⟨Z1169,(R Z6314 u82 82),Z1169,Z1169⟩,⟨Z2055,(R Z7663 u88 88),Z2055,Z2055⟩,Z3080,(R u81 Z4414 81)⟩⟩,⟨⟨⟨Z308,Z5013,Z308,Z308⟩,⟨Z1415,(R (R Z6961 u85 85) u92 92),Z1415,Z1415⟩,(R u45 Z2310 45),(R Z3316 u112 112)⟩,⟨⟨(R Z613 u80 80),(R (R Z5130 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1607,(R (R Z7429 u82 82) u88 88),Z1607,Z1607⟩,(R Z2680 u114 114),Z3672⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u92 92),Z5413,(R (R (R Z1041 u82 82) u88 88) u92 92),(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨Z1885,(R (R Z7576 u85 85) u88 88),Z1885,Z1885⟩,Z2871,Z3885⟩,⟨⟨Z1209,(R Z6533 u92 92),Z1209,Z1209⟩,⟨Z2082,(R (R Z7696 u89 89) u92 92),Z2082,Z2082⟩,Z3181,(R (R Z4751 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R Z6797 u83 83),Z1307,Z1307⟩,⟨Z2203,Z7771,Z2203,Z2203⟩,Z3239⟩,⟨⟨(R u16 Z364 16),(R (R Z5074 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1487 29),Z7144,(R u29 Z1487 29),(R u29 Z1487 29)⟩,(R u45 Z2337 45),Z3489⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (R Z5165 u14 14) u78 78),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1647,(R Z7457 u82 82),Z1647,Z1647⟩,(R (R Z2785 u114 114) u117 117),Z3762⟩,⟨⟨Z1112,Z5755,Z1112,Z1112⟩,⟨Z1979,(R Z7612 u85 85),Z1979,Z1979⟩,Z2971,(R u81 (R (R Z4150 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z166,Z4900,Z166,Z166⟩,⟨Z1323,(R Z6839 u92 92),Z1323,Z1323⟩,⟨(R u107 Z2234 107),Z7816,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u48 Z3270 48)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5095 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1558,(R Z7246 u89 89),Z1558,Z1558⟩,(R u49 Z2526 49),Z3545⟩,⟨⟨(R Z959 u17 17),(R (R Z5189 u14 14) u78 78),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1768,(R (R (R Z7502 u83 83) u88 88) u92 92),Z1768,Z1768⟩,(R (R Z2834 u115 115) u117 117),Z3826⟩,⟨⟨Z1154,Z5811,Z1154,Z1154⟩,⟨(R Z2021 u47 47),(R (R Z7646 u88 88) u92 92),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R (R Z3047 u115 115) u121 121),(R u81 Z4254 81)⟩⟩,⟨⟨⟨Z266,(R (R Z4920 u14 14) u78 78),Z266,Z266⟩,⟨Z1368,Z6872,Z1368,Z1368⟩,(R u107 Z2270 107),Z3294⟩,⟨⟨(R u43 Z531 43),(R (R Z5115 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1586 29),(R (R (R Z7413 u82 82) u85 85) u92 92),(R u29 Z1586 29),(R u29 Z1586 29)⟩,Z2647,Z3613⟩,⟨⟨Z1003,Z5330,Z1003,Z1003⟩,⟨Z1856,(R Z7533 u83 83),Z1856,Z1856⟩,Z2857,Z3873⟩,⟨⟨Z1194,(R (R Z6406 u85 85) u89 89),Z1194,Z1194⟩,⟨Z2061,(R Z7668 u88 88),Z2061,Z2061⟩,(R Z3101 u92 92),(R u81 Z4498 81)⟩⟩,⟨⟨⟨Z320,Z5020,Z320,Z320⟩,⟨Z1420,(R Z6970 u85 85),Z1420,Z1420⟩,(R u109 Z2315 109),Z3337⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5136 u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1617,(R (R (R Z7434 u82 82) u89 89) u92 92),Z1617,Z1617⟩,Z2734,Z3684⟩,⟨⟨Z1096,Z5542,Z1096,Z1096⟩,⟨Z1889,(R (R Z7584 u85 85) u89 89),Z1889,Z1889⟩,Z2880,(R u81 Z4026 81)⟩,⟨⟨Z1213,Z6600,Z1213,Z1213⟩,⟨Z2091,(R Z7702 u89 89),Z2091,Z2091⟩,Z3195,(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1311,(R (R Z6808 u85 85) u92 92),Z1311,Z1311⟩,⟨(R u43 Z2212 43),Z7776,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3255⟩,⟨⟨Z369,(R (R Z5079 u14 14) u78 78),Z369,Z369⟩,⟨Z1519,(R (R Z7192 u82 82) u92 92),Z1519,Z1519⟩,(R u109 (R u107 Z2419 107) 109),Z3496⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z5170 u14 14) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z7468 u82 82),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,Z2797,Z3767⟩,⟨⟨Z1119,Z5760,Z1119,Z1119⟩,⟨Z1988,(R Z7628 u85 85),Z1988,Z1988⟩,Z2991,(R u81 (R (R Z4166 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z186,(R (R Z4906 u14 14) u78 78),Z186,Z186⟩,⟨Z1327,(R Z6844 u92 92),Z1327,Z1327⟩,⟨(R u107 Z2241 107),Z7837,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3275⟩,⟨⟨Z459,(R (R Z5101 u14 14) u78 78),Z459,Z459⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7256 u92 92),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u49 Z2532 49),Z3572⟩,⟨⟨Z991,Z5194,Z991,Z991⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R Z7507 u83 83) u88 88),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,(R (R Z2839 u115 115) u117 117),Z3831⟩,⟨⟨Z1160,Z5870,Z1160,Z1160⟩,⟨Z2044,(R (R Z7651 u88 88) u92 92),Z2044,Z2044⟩,Z3065,(R u81 Z4302 81)⟩⟩,⟨⟨⟨Z289,Z4930,Z289,Z289⟩,⟨Z1383,(R (R Z6936 u82 82) u92 92),Z1383,Z1383⟩,(R u107 Z2277 107),Z3301⟩,⟨⟨Z565,(R (R Z5120 u14 14) u78 78),Z565,Z565⟩,⟨Z1590,(R (R Z7419 u82 82) u85 85),Z1590,Z1590⟩,Z2671,Z3618⟩,⟨⟨Z1008,Z5339,Z1008,Z1008⟩,⟨Z1862,(R Z7541 u83 83),Z1862,Z1862⟩,Z2861,Z3877⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z6422 u85 85),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u48 Z2066 48),(R Z7675 u88 88),(R u48 Z2066 48),(R u48 Z2066 48)⟩,Z3105,(R u81 Z4586 81)⟩⟩,⟨⟨⟨Z336,(R (R Z5059 u14 14) u78 78),Z336,Z336⟩,⟨Z1426,(R Z6974 u88 88),Z1426,Z1426⟩,(R u109 Z2323 109),Z3359⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5150 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1622 u93 93),(R (R Z7443 u82 82) u89 89),(R Z1622 u93 93),(R Z1622 u93 93)⟩,Z2750,Z3713⟩,⟨⟨Z1100,Z5548,Z1100,Z1100⟩,⟨(R u109 Z1918 109),(R (R Z7591 u85 85) u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2891 u88 88),(R u81 Z4082 81)⟩,⟨⟨Z1217,Z6742,Z1217,Z1217⟩,⟨(R Z2099 u112 112),(R Z7710 u89 89),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z3205,(R (R Z4760 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4767 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1222,(R (R Z6783 u82 82) u92 92),Z1222,Z1222⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7739 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3210⟩,⟨⟨(R Z350 u69 69),(R (R Z5065 u14 14) u78 78),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1432,(R Z7098 u85 85),Z1432,Z1432⟩,(R u109 Z2328 109),Z3382⟩,⟨⟨Z764,(R (R Z5157 u14 14) u78 78),Z764,Z764⟩,⟨(R u16 Z1631 16),(R (R Z7449 u82 82) u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z2775,Z3737⟩,⟨⟨Z1105,Z5583,Z1105,Z1105⟩,⟨Z1956,(R Z7599 u85 85),Z1956,Z1956⟩,Z2957,(R u81 (R (R Z4122 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z156,Z4866,Z156,Z156⟩,⟨Z1316,(R (R Z6819 u88 88) u92 92),Z1316,Z1316⟩,⟨(R (R u43 Z2225 43) u47 47),Z7784,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3263⟩,⟨⟨Z380,(R (R Z5086 u14 14) u78 78),Z380,Z380⟩,⟨(R u29 Z1526 29),(R Z7221 u85 85),(R u29 Z1526 29),(R u29 Z1526 29)⟩,(R u48 (R Z2456 u47 47) 48),Z3506⟩,⟨⟨(R Z905 u17 17),(R (R Z5176 u14 14) u78 78),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7485 u82 82),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2806,Z3795⟩,⟨⟨(R (R Z1147 u82 82) u88 88),Z5785,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z1993,(R (R Z7637 u88 88) u89 89),Z1993,Z1993⟩,Z2999,(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4912 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u92 92),Z6851,(R (R (R Z1357 u82 82) u89 89) u92 92),(R (R (R Z1357 u82 82) u89 89) u92 92)⟩,(R u43 Z2246 43),(R u48 Z3280 48)⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R (R Z5107 u14 14) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨(R u29 Z1574 29),(R (R (R Z7401 u82 82) u83 83) u92 92),(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u49 Z2591 49),Z3585⟩,⟨⟨Z996,Z5223,Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z7521 u83 83) u89 89),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2846,Z3860⟩,⟨⟨Z1165,(R Z6118 u85 85),Z1165,Z1165⟩,⟨Z2050,(R Z7656 u88 88),Z2050,Z2050⟩,Z3075,(R u81 Z4382 81)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4963,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u92 92),(R Z6945 u82 82),(R (R (R Z1410 u83 83) u89 89) u92 92),(R (R (R Z1410 u83 83) u89 89) u92 92)⟩,(R u45 Z2301 45),(R Z3313 u112 112)⟩,⟨⟨Z593,(R (R Z5126 u14 14) u78 78),Z593,Z593⟩,⟨Z1604,(R (R Z7425 u82 82) u88 88),Z1604,Z1604⟩,(R (R Z2676 u114 114) u115 115),Z3641⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u88 88),Z5378,(R (R (R Z1038 u82 82) u83 83) u88 88),(R (R (R Z1038 u82 82) u83 83) u88 88)⟩,⟨Z1879,(R (R Z7572 u85 85) u88 88),Z1879,Z1879⟩,Z2867,Z3882⟩,⟨⟨Z1206,(R Z6442 u85 85),Z1206,Z1206⟩,⟨Z2078,(R (R Z7688 u89 89) u92 92),Z2078,Z2078⟩,Z3158,(R (R Z4733 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R Z6788 u82 82),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R Z7760 u92 92),Z2178,Z2178⟩,(R Z3235 u47 47)⟩,⟨⟨(R u16 Z361 16),(R (R Z5070 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1468 29),Z7137,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u48 (R u45 Z2332 45) 48),Z3465⟩,⟨⟨(R Z774 u80 80),(R (R Z5162 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1641 16),(R Z7454 u82 82),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R (R Z2782 u114 114) u117 117),Z3759⟩,⟨⟨Z1109,Z5671,Z1109,Z1109⟩,⟨Z1964,(R Z7608 u85 85),Z1964,Z1964⟩,Z2965,(R u81 (R (R Z4134 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z162,Z4875,Z162,Z162⟩,⟨Z1320,(R Z6823 u88 88),Z1320,Z1320⟩,⟨(R u107 Z2230 107),Z7795,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u48 Z3267 48)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5090 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1534,(R Z7229 u88 88),Z1534,Z1534⟩,(R u49 Z2496 49),Z3531⟩,⟨⟨Z954,(R (R Z5182 u14 14) u78 78),Z954,Z954⟩,⟨Z1754,(R (R Z7492 u83 83) u85 85),Z1754,Z1754⟩,Z2822,Z3817⟩,⟨⟨Z1151,Z5789,Z1151,Z1151⟩,⟨(R Z2017 u47 47),(R (R Z7643 u88 88) u92 92),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u107 Z3031 107),(R u81 Z4238 81)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4917 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,Z6863,Z1363,Z1363⟩,(R u43 Z2250 43),(R u48 Z3284 48)⟩,⟨⟨Z512,(R (R Z5112 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1583 29),(R (R Z7410 u82 82) u83 83),(R u29 Z1583 29),(R u29 Z1583 29)⟩,Z2639,Z3595⟩,⟨⟨Z1000,Z5251,Z1000,Z1000⟩,⟨Z1849,(R (R Z7526 u83 83) u92 92),Z1849,Z1849⟩,Z2852,Z3864⟩,⟨⟨Z1170,(R (R Z6350 u83 83) u85 85),Z1170,Z1170⟩,⟨(R u48 Z2057 48),(R Z7665 u88 88),(R u48 Z2057 48),(R u48 Z2057 48)⟩,Z3089,(R u81 Z4418 81)⟩⟩,⟨⟨⟨Z309,Z5015,Z309,Z309⟩,⟨Z1416,(R Z6962 u85 85),Z1416,Z1416⟩,(R u45 Z2311 45),Z3322⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5131 u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1608,(R (R Z7430 u82 82) u88 88),Z1608,Z1608⟩,(R u49 Z2688 49),Z3677⟩,⟨⟨(R u29 Z1044 29),Z5417,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1886,(R (R Z7577 u85 85) u88 88),Z1886,Z1886⟩,Z2872,Z3886⟩,⟨⟨Z1210,(R Z6534 u92 92),Z1210,Z1210⟩,⟨Z2085,(R Z7697 u89 89),Z2085,Z2085⟩,Z3182,(R (R Z4752 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1308,(R Z6800 u83 83),Z1308,Z1308⟩,⟨Z2204,Z7772,Z2204,Z2204⟩,Z3241⟩,⟨⟨Z365,(R (R Z5075 u14 14) u78 78),Z365,Z365⟩,⟨(R u29 Z1488 29),(R (R Z7189 u82 82) u85 85),(R u29 Z1488 29),(R u29 Z1488 29)⟩,(R u109 Z2360 109),Z3491⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (R Z5166 u14 14) u78 78),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1655,(R Z7459 u82 82),Z1655,Z1655⟩,Z2787,Z3763⟩,⟨⟨Z1113,Z5757,Z1113,Z1113⟩,⟨Z1981,(R Z7613 u85 85),Z1981,Z1981⟩,Z2984,(R u81 (R (R Z4154 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z167,Z4901,Z167,Z167⟩,⟨Z1324,(R Z6841 u92 92),Z1324,Z1324⟩,⟨(R u107 Z2238 107),Z7826,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3271⟩,⟨⟨(R u1 Z414 1),(R (R Z5096 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1560,(R Z7247 u89 89),Z1560,Z1560⟩,(R u49 Z2528 49),Z3546⟩,⟨⟨(R Z960 u17 17),(R (R Z5190 u14 14) u78 78),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1778 u97 97) u114 114),(R (R Z7503 u83 83) u88 88),(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,(R (R Z2835 u115 115) u117 117),Z3828⟩,⟨⟨Z1155,Z5819,Z1155,Z1155⟩,⟨Z2032,(R (R Z7647 u88 88) u92 92),Z2032,Z2032⟩,Z3052,(R u81 Z4262 81)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4923,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1369,(R (R Z6933 u82 82) u85 85),Z1369,Z1369⟩,(R u107 Z2271 107),Z3295⟩,⟨⟨(R u107 Z545 107),(R (R Z5117 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1587 29),(R (R Z7414 u82 82) u85 85),(R u29 Z1587 29),(R u29 Z1587 29)⟩,Z2648,Z3614⟩,⟨⟨Z1004,Z5333,Z1004,Z1004⟩,⟨Z1858,(R Z7534 u83 83),Z1858,Z1858⟩,Z2858,Z3874⟩,⟨⟨(R (R (R Z1195 u83 83) u85 85) u88 88),(R (R Z6410 u85 85) u92 92),(R (R (R Z1195 u83 83) u85 85) u88 88),(R (R (R Z1195 u83 83) u85 85) u88 88)⟩,⟨(R u48 Z2063 48),(R Z7672 u88 88),(R u48 Z2063 48),(R u48 Z2063 48)⟩,(R Z3102 u92 92),(R u81 Z4510 81)⟩⟩,⟨⟨⟨Z323,Z5033,Z323,Z323⟩,⟨Z1421,(R (R Z6971 u88 88) u89 89),Z1421,Z1421⟩,(R u109 Z2316 109),Z3352⟩,⟨⟨Z618,(R (R Z5137 u14 14) u78 78),Z618,Z618⟩,⟨Z1618,(R (R Z7435 u82 82) u89 89),Z1618,Z1618⟩,Z2743,Z3686⟩,⟨⟨Z1097,Z5543,Z1097,Z1097⟩,⟨Z1890,(R (R Z7587 u85 85) u89 89),Z1890,Z1890⟩,(R Z2888 u88 88),(R u81 (R (R Z4050 u14 14) u78 78) 81)⟩,⟨⟨Z1214,(R Z6721 u92 92),Z1214,Z1214⟩,⟨Z2094,(R Z7703 u89 89),Z2094,Z2094⟩,Z3197,(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1312,(R Z6809 u85 85),Z1312,Z1312⟩,⟨(R u43 Z2213 43),Z7777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3258⟩,⟨⟨(R u16 Z370 16),(R (R Z5080 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1520 29),(R Z7193 u82 82),(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u109 (R u107 Z2420 107) 109),Z3498⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (R Z5171 u14 14) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z7469 u82 82),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,Z2801,Z3769⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z5764,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z1989,(R Z7632 u85 85),Z1989,Z1989⟩,(R (R Z2993 u114 114) u121 121),(R u81 (R (R Z4174 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z187,(R (R Z4907 u14 14) u78 78),Z187,Z187⟩,⟨Z1352,(R Z6845 u92 92),Z1352,Z1352⟩,⟨Z2242,Z7843,Z2242,Z2242⟩,(R u48 Z3276 48)⟩,⟨⟨Z474,(R (R Z5102 u14 14) u78 78),Z474,Z474⟩,⟨(R (R Z1569 u78 78) u93 93),Z7259,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u49 Z2576 49),Z3574⟩,⟨⟨Z992,Z5198,Z992,Z992⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R Z7511 u83 83) u88 88),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,Z2840,Z3847⟩,⟨⟨Z1161,Z5871,Z1161,Z1161⟩,⟨Z2046,(R Z7652 u88 88),Z2046,Z2046⟩,Z3067,(R u81 Z4310 81)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z4933,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1385,(R Z6937 u82 82),Z1385,Z1385⟩,(R u107 Z2278 107),Z3303⟩,⟨⟨(R u16 Z577 16),(R (R Z5121 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1591,(R (R Z7421 u82 82) u85 85),Z1591,Z1591⟩,Z2672,Z3619⟩,⟨⟨Z1009,Z5362,Z1009,Z1009⟩,⟨Z1863,(R (R (R Z7567 u85 85) u88 88) u89 89),Z1863,Z1863⟩,Z2862,Z3878⟩,⟨⟨Z1202,(R Z6426 u85 85),Z1202,Z1202⟩,⟨(R u48 Z2067 48),(R Z7678 u88 88),(R u48 Z2067 48),(R u48 Z2067 48)⟩,(R u45 Z3108 45),(R u81 Z4626 81)⟩⟩,⟨⟨⟨Z346,(R (R Z5060 u14 14) u78 78),Z346,Z346⟩,⟨Z1427,(R Z6978 u88 88),Z1427,Z1427⟩,(R u109 Z2324 109),Z3372⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93),(R (R Z5153 u14 14) u78 78),(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93),(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93)⟩,⟨(R Z1624 u93 93),(R (R Z7444 u82 82) u92 92),(R Z1624 u93 93),(R Z1624 u93 93)⟩,Z2754,Z3716⟩,⟨⟨Z1101,Z5549,Z1101,Z1101⟩,⟨Z1943,(R (R Z7593 u85 85) u92 92),Z1943,Z1943⟩,(R Z2892 u88 88),(R u81 Z4090 81)⟩,⟨⟨Z1218,Z6758,Z1218,Z1218⟩,⟨(R Z2100 u112 112),(R Z7732 u89 89),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z3206,(R (R Z4761 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4768,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1223,(R Z6784 u82 82),Z1223,Z1223⟩,⟨Z2169,(R Z7740 u92 92),Z2169,Z2169⟩,Z3211⟩,⟨⟨Z353,(R (R Z5066 u14 14) u78 78),Z353,Z353⟩,⟨Z1433,(R Z7099 u85 85),Z1433,Z1433⟩,Z2329,Z3417⟩,⟨⟨Z767,(R (R Z5158 u14 14) u78 78),Z767,Z767⟩,⟨(R u16 Z1633 16),(R (R Z7451 u82 82) u92 92),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2776,Z3739⟩,⟨⟨Z1106,Z5584,Z1106,Z1106⟩,⟨Z1959,(R Z7601 u85 85),Z1959,Z1959⟩,Z2958,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z4867,Z159,Z159⟩,⟨Z1317,(R Z6820 u88 88),Z1317,Z1317⟩,⟨(R u107 Z2226 107),Z7786,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3264⟩,⟨⟨Z383,(R (R Z5087 u14 14) u78 78),Z383,Z383⟩,⟨(R u29 Z1528 29),(R Z7226 u85 85),(R u29 Z1528 29),(R u29 Z1528 29)⟩,(R u49 Z2490 49),Z3512⟩,⟨⟨(R Z906 u17 17),(R (R Z5177 u14 14) u78 78),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1731,(R Z7488 u82 82),Z1731,Z1731⟩,Z2807,Z3800⟩,⟨⟨Z1148,Z5786,Z1148,Z1148⟩,⟨Z1995,(R (R Z7639 u88 88) u89 89),Z1995,Z1995⟩,(R u43 Z3005 43),(R u81 Z4190 81)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4913 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1359 u82 82) u92 92),Z6853,(R (R Z1359 u82 82) u92 92),(R (R Z1359 u82 82) u92 92)⟩,(R u48 (R u43 Z2247 43) 48),(R u48 Z3281 48)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R (R Z5108 u14 14) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨(R u29 Z1576 29),(R (R Z7402 u82 82) u83 83),(R u29 Z1576 29),(R u29 Z1576 29)⟩,Z2600,Z3589⟩,⟨⟨Z997,Z5248,Z997,Z997⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R Z7522 u83 83) u92 92),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,Z2847,Z3861⟩,⟨⟨Z1166,(R Z6182 u85 85),Z1166,Z1166⟩,⟨(R u48 Z2051 48),(R Z7657 u88 88),(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z3077,(R u81 Z4406 81)⟩⟩,⟨⟨⟨Z300,Z4967,Z300,Z300⟩,⟨(R (R Z1411 u83 83) u92 92),(R (R Z6959 u85 85) u88 88),(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,(R u45 Z2308 45),(R Z3314 u112 112)⟩,⟨⟨Z606,(R (R Z5128 u14 14) u78 78),Z606,Z606⟩,⟨Z1605,(R (R Z7426 u82 82) u88 88),Z1605,Z1605⟩,(R (R Z2677 u114 114) u115 115),Z3654⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z5380,(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1882,(R (R Z7574 u85 85) u88 88),Z1882,Z1882⟩,Z2868,Z3883⟩,⟨⟨Z1207,(R Z6446 u85 85),Z1207,Z1207⟩,⟨Z2079,(R (R Z7689 u89 89) u92 92),Z2079,Z2079⟩,Z3179,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4790,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1267 29),(R (R Z6794 u83 83) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2201,(R Z7767 u92 92),Z2201,Z2201⟩,(R Z3236 u47 47)⟩,⟨⟨(R u16 Z362 16),(R (R Z5071 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1471 29),Z7139,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2334 45),Z3471⟩,⟨⟨(R Z775 u80 80),(R (R Z5163 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1642 16),(R Z7455 u82 82),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R (R Z2783 u114 114) u117 117),Z3760⟩,⟨⟨Z1110,Z5686,Z1110,Z1110⟩,⟨Z1965,(R Z7609 u85 85),Z1965,Z1965⟩,Z2968,(R u81 (R (R Z4138 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z164,Z4879,Z164,Z164⟩,⟨Z1321,(R Z6824 u88 88),Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z7796,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3268⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5093 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1537,(R (R Z7238 u89 89) u92 92),Z1537,Z1537⟩,(R u49 (R Z2505 u17 17) 49),Z3536⟩,⟨⟨(R Z957 u17 17),(R (R Z5187 u14 14) u78 78),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1755,(R (R Z7500 u83 83) u85 85),Z1755,Z1755⟩,Z2823,Z3823⟩,⟨⟨Z1152,Z5792,Z1152,Z1152⟩,⟨(R Z2018 u47 47),(R (R Z7644 u88 88) u92 92),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u107 Z3035 107),(R u81 Z4242 81)⟩⟩,⟨⟨⟨Z247,(R (R Z4918 u14 14) u78 78),Z247,Z247⟩,⟨Z1364,Z6870,Z1364,Z1364⟩,(R u43 Z2251 43),Z3291⟩,⟨⟨(R u43 Z519 43),(R (R Z5113 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1584 29),(R (R (R Z7411 u82 82) u85 85) u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,Z2645,Z3596⟩,⟨⟨Z1001,Z5276,Z1001,Z1001⟩,⟨Z1850,(R (R Z7530 u83 83) u92 92),Z1850,Z1850⟩,Z2853,Z3866⟩,⟨⟨Z1172,(R Z6366 u83 83),Z1172,Z1172⟩,⟨(R u48 Z2058 48),(R Z7666 u88 88),(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z3092,(R u81 Z4430 81)⟩⟩,⟨⟨⟨Z310,Z5018,Z310,Z310⟩,⟨Z1417,(R Z6963 u85 85),Z1417,Z1417⟩,(R (R u45 Z2312 45) u47 47),Z3325⟩,⟨⟨(R Z615 u92 92),(R (R Z5132 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1615,(R (R Z7432 u82 82) u88 88),Z1615,Z1615⟩,(R u49 Z2694 49),Z3680⟩,⟨⟨(R Z1065 u17 17),Z5478,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1887,(R (R Z7579 u85 85) u89 89),Z1887,Z1887⟩,Z2877,(R u81 (R (R Z3978 u14 14) u78 78) 81)⟩,⟨⟨Z1211,Z6597,Z1211,Z1211⟩,⟨Z2087,(R Z7699 u89 89),Z2087,Z2087⟩,Z3183,(R (R Z4753 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1309,(R Z6801 u83 83),Z1309,Z1309⟩,⟨Z2205,Z7773,Z2205,Z2205⟩,Z3246⟩,⟨⟨Z366,(R (R Z5076 u14 14) u78 78),Z366,Z366⟩,⟨(R u29 Z1489 29),(R (R Z7190 u82 82) u88 88),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u109 Z2361 109),Z3493⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (R Z5168 u14 14) u78 78),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z7460 u82 82),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,Z2795,Z3764⟩,⟨⟨Z1114,Z5758,Z1114,Z1114⟩,⟨Z1982,(R Z7618 u85 85),Z1982,Z1982⟩,Z2985,(R u81 (R (R Z4158 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨Z184,(R (R Z4904 u14 14) u78 78),Z184,Z184⟩,⟨Z1325,(R Z6842 u92 92),Z1325,Z1325⟩,⟨(R u107 Z2239 107),Z7833,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u48 Z3272 48)⟩,⟨⟨(R u1 Z420 1),(R (R Z5098 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1563,(R Z7248 u92 92),Z1563,Z1563⟩,(R u49 Z2529 49),Z3547⟩,⟨⟨Z989,(R (R Z5191 u14 14) u78 78),Z989,Z989⟩,⟨(R (R Z1779 u66 66) u97 97),(R (R Z7504 u83 83) u88 88),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,(R (R Z2836 u115 115) u117 117),Z3829⟩,⟨⟨Z1158,Z5834,Z1158,Z1158⟩,⟨Z2041,(R (R Z7648 u88 88) u92 92),Z2041,Z2041⟩,Z3056,(R u81 Z4266 81)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4927,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1381,(R (R Z6934 u82 82) u88 88),Z1381,Z1381⟩,(R u107 Z2272 107),Z3297⟩,⟨⟨(R u107 Z548 107),(R (R Z5118 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1588 29),(R (R Z7415 u82 82) u85 85),(R u29 Z1588 29),(R u29 Z1588 29)⟩,Z2650,Z3615⟩,⟨⟨Z1005,Z5336,Z1005,Z1005⟩,⟨Z1859,(R Z7536 u83 83),Z1859,Z1859⟩,Z2859,Z3875⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u88 88),(R Z6414 u85 85),(R (R (R Z1196 u83 83) u85 85) u88 88),(R (R (R Z1196 u83 83) u85 85) u88 88)⟩,⟨(R u48 Z2064 48),(R Z7673 u88 88),(R u48 Z2064 48),(R u48 Z2064 48)⟩,(R Z3103 u92 92),(R u81 Z4574 81)⟩⟩,⟨⟨⟨Z334,(R (R Z5057 u14 14) u78 78),Z334,Z334⟩,⟨Z1422,(R (R Z6972 u88 88) u92 92),Z1422,Z1422⟩,(R u109 Z2317 109),Z3353⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5148 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1619 u93 93),(R (R Z7440 u82 82) u89 89),(R Z1619 u93 93),(R Z1619 u93 93)⟩,Z2748,Z3708⟩,⟨⟨Z1098,Z5545,Z1098,Z1098⟩,⟨(R u45 Z1892 45),(R (R Z7588 u85 85) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2889 u88 88),(R (R Z4051 u14 14) u78 78)⟩,⟨⟨Z1215,Z6725,Z1215,Z1215⟩,⟨(R Z2096 u112 112),(R Z7704 u89 89),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z3199,(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1313,(R Z6811 u85 85),Z1313,Z1313⟩,⟨(R u43 Z2214 43),Z7781,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3260⟩,⟨⟨(R u16 Z371 16),(R (R Z5081 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1521 29),(R Z7198 u82 82),(R u29 Z1521 29),(R u29 Z1521 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3500⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z5172 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z7474 u82 82),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,Z2803,Z3773⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z5776,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨Z1990,(R (R (R Z7633 u88 88) u89 89) u92 92),Z1990,Z1990⟩,(R (R Z2994 u114 114) u121 121),(R u81 (R (R Z4178 u14 14) u78 78) 81)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z4908 u14 14) u78 78),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u92 92),(R Z6847 u92 92),(R (R (R Z1354 u82 82) u89 89) u92 92),(R (R (R Z1354 u82 82) u89 89) u92 92)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7847,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3277⟩,⟨⟨Z475,(R (R Z5103 u14 14) u78 78),Z475,Z475⟩,⟨(R (R Z1570 u78 78) u93 93),Z7263,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u49 Z2579 49),Z3575⟩,⟨⟨Z993,Z5206,Z993,Z993⟩,⟨Z1784,(R (R (R Z7512 u83 83) u89 89) u92 92),Z1784,Z1784⟩,Z2841,Z3854⟩,⟨⟨Z1162,Z5872,Z1162,Z1162⟩,⟨Z2047,(R Z7653 u88 88),Z2047,Z2047⟩,Z3068,(R u81 Z4330 81)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4940,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R (R (R Z1407 u83 83) u89 89) u92 92),(R Z6938 u82 82),(R (R (R Z1407 u83 83) u89 89) u92 92),(R (R (R Z1407 u83 83) u89 89) u92 92)⟩,(R u45 Z2298 45),Z3305⟩,⟨⟨Z579,(R (R Z5123 u14 14) u78 78),Z579,Z579⟩,⟨Z1592,(R (R Z7422 u82 82) u85 85),Z1592,Z1592⟩,Z2673,Z3620⟩,⟨⟨Z1014,Z5373,Z1014,Z1014⟩,⟨Z1873,(R (R (R Z7568 u85 85) u88 88) u92 92),Z1873,Z1873⟩,Z2864,Z3879⟩,⟨⟨Z1203,(R Z6430 u85 85),Z1203,Z1203⟩,⟨Z2068,(R Z7679 u88 88),Z2068,Z2068⟩,(R u45 (R u29 Z3115 29) 45),(R u81 Z4678 81)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z5061 u14 14) u78 78),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1428,(R Z6981 u88 88),Z1428,Z1428⟩,(R u109 Z2325 109),Z3373⟩,⟨⟨Z724,(R (R Z5154 u14 14) u78 78),Z724,Z724⟩,⟨Z1625,(R (R Z7445 u82 82) u92 92),Z1625,Z1625⟩,Z2757,Z3719⟩,⟨⟨Z1102,Z5550,Z1102,Z1102⟩,⟨Z1944,(R (R Z7596 u85 85) u92 92),Z1944,Z1944⟩,(R u49 Z2902 49),(R u81 Z4106 81)⟩,⟨⟨Z1219,(R (R Z6779 u82 82) u83 83),Z1219,Z1219⟩,⟨(R Z2101 u112 112),(R Z7733 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z3207,(R (R Z4764 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24091 ok24091)
