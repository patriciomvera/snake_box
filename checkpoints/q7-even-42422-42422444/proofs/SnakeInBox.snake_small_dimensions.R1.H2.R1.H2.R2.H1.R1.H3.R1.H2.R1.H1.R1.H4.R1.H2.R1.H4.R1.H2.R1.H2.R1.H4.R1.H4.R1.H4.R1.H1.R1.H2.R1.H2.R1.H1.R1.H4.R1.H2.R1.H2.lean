import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s27008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126456052113510) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 954875283268862028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 7674728331454972461094) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 614411) (lf 1026906483658915868) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 1026937275487649876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308436063486509076) (lf 7969903241739952013320) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114775790)) (node (node (lf 1812111379) (lf 125356540756068) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1008923970718318664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451407) (lf 7674539170375017906196) (lf 69825364451407) (lf 69825364451407)) (lf 3522881)) (node (node (lf 8043618172539944263818) (lf 1026915279751938092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 8855446079352376918102) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7453205266386399789082) (lf 135805189808295) (lf 135805189808295)) (lf 3260783))) (node (node (node (lf 1204363) (lf 1053967666459263076) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 981902378591273046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731143) (lf 7969669054559328321544) (lf 7449731143) (lf 7449731143)) (node (lf 958563) (lf 7969903260431649685546) (lf 958563) (lf 958563))) (node (node (lf 7527046286980976582794) (lf 8412697168098940895260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 918836583665827898) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 7969660049559096819724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449)) (node (node (lf 117110136283283) (lf 126455112319048) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532085) (lf 1035953265466703944) (lf 1532085) (lf 1532085)) (node (lf 15101264032) (lf 7305703368091958116372) (lf 15101264032) (lf 15101264032)) (lf 3391821)) (node (node (lf 10805813397) (lf 8855401020266358947884) (lf 10805813397) (lf 10805813397)) (node (lf 98531217785703672605851654) (lf 8634112177562782056544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 6125057710773940551712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 8412490002516081475612) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1080987067951743072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901283135817486237712) (lf 7231862342004387381256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135255098540210) (lf 7305793463174249873470) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 98967590600748) (lf 1433739) (lf 1433739)) (node (lf 7583703087) (lf 8412670162993851039802) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348809) (lf 6493974566855176880140) (lf 53332287348809) (lf 53332287348809)) (lf 3195163)) (node (node (lf 118209782210711) (lf 1026938374059753558) (lf 118209782210711) (lf 118209782210711)) (node (lf 1144019321196298414) (lf 8265123241897275113548) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772442787) (lf 7010483406417541988374) (lf 15772442787) (lf 15772442787)) (lf 3490135)) (node (node (lf 10671579287) (lf 8855491092258906521644) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 720657312494387220) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194605) (lf 7453340377673756033056) (lf 7584194605) (lf 7584194605)) (lf 98966516621340))) (node (node (node (lf 1122439) (lf 100066027700252) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1026922981836488762) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 7674638242969750470664) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 7674755370644922777670) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 112162267005004) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002650) (lf 7969849200743446724620) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162411)) (node (node (lf 729121) (lf 1080962878159061036) (lf 729121) (lf 729121)) (node (lf 15235326147) (lf 8486529211176512684116) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7453340372176197894166) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 1008894837821505680) (lf 1008908583192756282) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314784459) (lf 882809988421550142) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 936836689732173856) (lf 132507192090855) (lf 132507192090855)) (lf 12080734280)))) (node (node (node (node (lf 286731) (lf 1053944576715079738) (lf 286731) (lf 286731)) (node (lf 1315106069726666786) (lf 1035940076561678412) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 114362968260748) (lf 7010429355525432049672) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856716849) (lf 7969903258232626429990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 7822338307344378200092) (lf 1663115) (lf 1663115)) (node (lf 11611234445) (lf 1080981570527821910) (lf 11611234445) (lf 11611234445)) (node (lf 119311307415701) (lf 5534689831825006821388) (lf 119311307415701) (lf 119311307415701)) (lf 140204243271870)) (node (node (lf 12013707411) (lf 102265856262202) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1144031961552699464) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 7305631310497920057364) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227975)) (node (node (lf 18143888236565) (lf 7822338316140471222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 9372026971011221946454) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023721) (lf 7453223280784909303834) (lf 15504023721) (lf 15504023721)) (lf 3375473))) (node (node (node (lf 1597587) (lf 1144040758518464614) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1053959972629332054) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 7453178234893030866952) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 7453340386469849055280) (lf 1007715) (lf 1007715))) (node (node (lf 385035) (lf 8486511165991677591580) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1008908577555415098) (lf 11879702695) (lf 11879702695)) (node (lf 135804250415303) (lf 6272568601973985820684) (lf 135804250415303) (lf 135804250415303)) (lf 3293453)) (node (node (lf 810733704834072708) (lf 954875282463555660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482909) (lf 1053968763756265544) (lf 1482909) (lf 1482909)) (node (lf 6913040483) (lf 7969849205141493235732) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 2214846491) (lf 8855419034664868462636) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 9372026976508780085344) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 6272640670563140157472) (lf 131407411765419) (lf 131407411765419)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 837768497206870044) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 1080989266974998628) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595533) (lf 7231871349203642138632) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 8781532989073698357310) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 918828893258481708) (lf 1695879) (lf 1695879)) (node (lf 797232803100295312) (lf 8412697184591615311930) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510288981) (lf 7453205258689818394636) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 963870386419851398) (lf 1035951070872649824) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516145) (lf 8634103159368411021388) (lf 516145) (lf 516145)) (node (lf 13134604257418382426180) (lf 7674566193072293806102) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473755)) (node (node (lf 6509830175) (lf 117659959459926) (lf 6509830175) (lf 6509830175)) (node (lf 12101460473106039078920) (lf 720660610626617370) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 8781505950983259668512) (lf 1957999) (lf 1957999)) (lf 12080971915))) (node (node (node (lf 1122313) (lf 1035927980323160092) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 112162400469064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 7674701293364533772296) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 936859779476357194) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 123157383282784) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1026932871938015304) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698561690) (lf 7674755338759085572108) (lf 14698561690) (lf 14698561690)) (lf 3309867)) (node (node (lf 50031738740763) (lf 1144014372453990444) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 8634112170965712289876) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012120989734) (lf 8781505945485701529622) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424613)) (node (node (lf 2617548835) (lf 1080966177230815290) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478226456714) (lf 891820486613844036) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735783) (lf 7010528450110397169700) (lf 140203907735783) (lf 140203907735783)) (lf 123157383012448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 963886880570130516) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510795824) (lf 7453340383171314171946) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 8855355975473992138780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1053965470321688672) (lf 1433647) (lf 1433647)) (node (lf 118761551593620) (lf 6124985642184786214924) (lf 118761551593620) (lf 118761551593620)) (lf 3252619)) (node (node (lf 14161207443) (lf 1053944578661236794) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1053962166686400584) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018337) (lf 6493992585651732906004) (lf 53332690018337) (lf 53332690018337)) (lf 3424585)) (node (node (lf 1279039888305635348) (lf 8855355984270085161004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 954875284410613892) (lf 8486529214475047567450) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175112361) (lf 7453277323980437848090) (lf 16175112361) (lf 16175112361)) (lf 3482023))) (node (node (node (lf 872488965) (lf 100066833694748) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269638) (lf 1026940573888315482) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1712209) (lf 7305631303900850290696) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7453367408067613327408) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 8486529180390187106332) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1080966172667084858) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 7674521151578461880332) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 1144026466813460556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341883) (lf 1144042956669141064) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 8855491124144743727206) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 129207784521898) (lf 8781415878990712094752) (lf 129207784521898) (lf 129207784521898)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 981883685282988060) (lf 13221601413) (lf 13221601413)) (node (lf 11879653543) (lf 1144040761269928038) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353681) (lf 6494019600652427411464) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 7969903271426765963326) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581133446) (lf 1008900885806055468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026295952) (lf 9371927876426256826426) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384981) (lf 7453232280287582666764) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 270359) (lf 1144040760464621670) (lf 270359) (lf 270359)) (node (lf 175926021586976) (lf 8855491109851092566092) (lf 175926021586976) (lf 175926021586976)) (node (lf 13134604257418382180388) (lf 6493992586751244533782) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244383)) (node (node (lf 6509830173) (lf 126456052482150) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 855771898385514528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 7453376406470775062560) (lf 69826572574823) (lf 69826572574823)) (lf 128654135877738))) (node (node (node (lf 756683911430455428) (lf 8043618171436002656284) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695816810634) (lf 123157516910664) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569923) (lf 7453367386077380771848) (lf 14698569923) (lf 14698569923)) (lf 208915397509228)) (node (node (lf 10805715081) (lf 131953476305008) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 963886874261880904) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 7010438369321756573716) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 8412553061706957799468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 9371999948313946046548) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577847527) (lf 7674737329858134196246) (lf 16577847527) (lf 16577847527)) (lf 3408231)) (node (node (lf 11476967587) (lf 117659824472136) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 5460866824533992112136) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 7453340379872779288612) (lf 140203773485263) (lf 140203773485263)) (lf 128654941151338)))) (node (node (node (node (lf 1335429) (lf 1035940073810214988) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 1035944474608189524) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 7231799291609604079624) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 7453376411968333201450) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552868493) (lf 8486457122796149047324) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1053967669344944228) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 7231790286609372577804) (lf 65427317907527) (lf 65427317907527)) (lf 3482023)) (node (node (lf 1220629) (lf 117659019165768) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 1035951066443415624) (lf 12550758555) (lf 12550758555)) (node (lf 1585320401457315872) (lf 7305676346494193844244) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211)) (node (node (lf 88521223397517) (lf 8634031084182186917932) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839556) (lf 9371999951612480929882) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925227) (lf 7674755346455666966554) (lf 1925227) (lf 1925227)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 1026913084487008284) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 1144034164200161370) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192777) (lf 720650713478463496) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 7674755358550294872112) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 8634112140179386712092) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8412634134196832010298) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 7305604284502109274124) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 5838725143) (lf 1053958872312397908) (lf 5838725143) (lf 5838725143)) (node (lf 140200551866527) (lf 8486457149184428113996) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 7674755343157132083220) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 6375858207) (lf 8855464070661142249516) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 909801899774525448) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 792721501656055840) (lf 7315742797) (lf 7315742797)) (lf 3441023))) (node (node (node (lf 73735) (lf 1053941279321047068) (lf 73735) (lf 73735)) (node (lf 11342749833) (lf 102266795786298) (lf 11342749833) (lf 11342749833)) (node (lf 1080987069898653840) (lf 7674611221371986198536) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783959) (lf 972881979425620030) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 1080958479844114476) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8855464078357723643962) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 7674611223571009454092) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 270357) (lf 954862088592457772) (lf 270357) (lf 270357)) (node (lf 5033746499) (lf 8855419056655101018196) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 7453250300183650320406) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 123705863938193) (lf 102266661568570) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 936836691678330912) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 7674755349754201849888) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 918828891312324652))) (node (node (node (lf 92368641532038) (lf 954848888547246108) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941055131685) (lf 139650191573064) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 7674737322161552801800) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902529118)) (node (node (lf 14027071633) (lf 116560447733844) (lf 14027071633) (lf 14027071633)) (node (lf 855784546461073558) (lf 1053958868151468104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001951) (lf 7010456383720266088468) (lf 53332690001951) (lf 53332690001951)) (lf 3309887)) (node (node (lf 120409073901723) (lf 954857684640268332) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 8855419057754612645974) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 6493974574551758274586) (lf 15503777959) (lf 15503777959)) (lf 3391851)) (node (node (lf 12013854883) (lf 126455917625416) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386436) (lf 6272523563778688778248) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762366017742) (lf 7453277330577507614758) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116560447463508))))) (node (node (node (node (node (lf 286725) (lf 131953610252400) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 963882482523619404) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 5534689829625983565832) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372022478413690945710) (lf 7453376409769309945894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155211) (lf 1035913683047874588) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1080980471016194132) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 909801897828368392) (lf 119311307530437) (lf 119311307530437)) (lf 140204243271870)) (node (node (lf 1812127763) (lf 126456052383846) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1026938369496236104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451359) (lf 6493974571253223391252) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 1035922479140896812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 8855464093750886432854) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 1335435) (lf 1080989264223535204) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1008923976355545174) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449862223) (lf 675614717204676616) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 909820589526040618) (lf 974947) (lf 974947))) (node (node (lf 7527046286980775231620) (lf 8634058096983858167836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 954865381221662778) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 666609716973174796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326217)) (node (node (lf 117108525670533) (lf 128654135607368) (lf 117108525670533) (lf 117108525670533)) (node (lf 1532077) (lf 1053967664244621384) (lf 1532077) (lf 1532077)) (node (lf 15101198496) (lf 7453277320681902964756) (lf 15101198496) (lf 15101198496)) (lf 3440973)) (node (node (lf 10805813389) (lf 9371909854331165917228) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821735768226848774) (lf 8855473106447699329120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609002) (lf 6493992592248802672672) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 8633850931400998748188) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1144037462735044704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461298487312) (lf 7305649318299359805448) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958565) (lf 7453367415764194721854) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 100067102228524) (lf 1695883) (lf 1695883)) (node (lf 3288702993) (lf 8486457139288823463994) (lf 3288702993) (lf 3288702993)) (node (lf 6510288983) (lf 7010483400919983849484) (lf 6510288983) (lf 6510288983)) (lf 3244315)) (node (node (lf 819742003734659206) (lf 1035945573314510934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019321196298398) (lf 8412697194487219961932) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8634112179769926238370) (lf 7231844335302459260950) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)) (node (node (lf 12819095707) (lf 102266796671034) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 891794098334777364) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 7674701306558673305632) (lf 7315693645) (lf 7315693645)) (lf 85766739034123))) (node (node (node (lf 1237127) (lf 918834390011314204) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 1035930181091246138) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430150867) (lf 7231979435594699227144) (lf 14430150867) (lf 14430150867)) (node (lf 2023641) (lf 909835982688829510) (lf 2023641) (lf 2023641))) (node (node (lf 3288604689) (lf 116560313516116) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 963882476215304264) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388194831515674) (lf 8781505939988143390732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195179)) (node (node (lf 729097) (lf 837769597792239660) (lf 729097) (lf 729097)) (node (lf 13624729795) (lf 8634103163766457532500) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7674701301061115166742) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795)) (node (node (lf 123156108132496) (lf 1026922981702271034) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314768067) (lf 936853183950094398) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 8781587015776552484896) (lf 140203907735787) (lf 140203907735787)) (lf 116560313245780)))) (node (node (node (node (lf 548875) (lf 112155286896647) (lf 548875) (lf 548875)) (node (lf 1315106069256880132) (lf 1053954475071193164) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713499443340) (lf 7231790284410349322248) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722499121) (lf 7010555475006696325162) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155085) (lf 8265060165114212745244) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 1144031965311123542) (lf 11879686285) (lf 11879686285)) (node (lf 118761551708356) (lf 5682263784414951669772) (lf 118761551708356) (lf 118761551708356)) (lf 3187075)) (node (node (lf 14161191059) (lf 954865386858905658) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1008926169741606984) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658223678075989245982) (lf 7453205263087864905748) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293511)) (node (node (lf 18143888236557) (lf 8043699245025388494892) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974503) (lf 7453232287984164061210) (lf 1974503) (lf 1974503)) (lf 3408241))) (node (node (node (lf 1597603) (lf 1080992562758418538) (lf 1597603) (lf 1597603)) (node (lf 1324083581831888902) (lf 1080981570393604182) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13893198023) (lf 6493974564656153624584) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 7969849220534656024624) (lf 1007699) (lf 1007699))) (node (node (lf 385031) (lf 8634085118581622439964) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 1026922976333332538) (lf 12819243183) (lf 12819243183)) (node (lf 119311441649815) (lf 6493929530858903093260) (lf 119311441649815) (lf 119311441649815)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 963882481718313036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1417373) (lf 1080990361923141704) (lf 1417373) (lf 1417373)) (node (lf 7181475939) (lf 855765299369590804) (lf 7181475939) (lf 7181475939)) (lf 3211601)) (node (node (lf 2214846487) (lf 9371927868729675431980) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 8855473108646722584676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857656139978) (lf 7453232291282698944544) (lf 130857656139978) (lf 130857656139978)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 98966516072476) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1144039661758300260) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353741) (lf 7305658325498614562824) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800663) (lf 7674737351848366751806) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 954857690277511212) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328744) (lf 8486484160886587736122) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5973385289) (lf 7674566187574735667212) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 1080987067146436704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516129) (lf 8855464088253328293964) (lf 516129) (lf 516129)) (node (lf 13134604257418382426148) (lf 7969714098252183502870) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490139)) (node (node (lf 270365) (lf 119858982715482) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 720660611029270554) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7305793446681575456800) (lf 62129856929895) (lf 62129856929895)) (lf 12215189639))) (node (node (node (lf 4899086345) (lf 1080963976596946972) (lf 4899086345) (lf 4899086345)) (node (lf 129204361715875) (lf 116560447045704) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698602707) (lf 7969849198544423469064) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 972891875030270032) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 125356406538340) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 1035940071326974024) (lf 12148056213) (lf 12148056213)) (node (lf 14698496154) (lf 7969903243938975268876) (lf 14698496154) (lf 14698496154)) (lf 3522861)) (node (node (lf 50031738707987) (lf 837764093523214380) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 8855473099850629562452) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7305793441184017317910) (lf 16040911075) (lf 16040911075)) (lf 3457381)) (node (node (lf 2885984291) (lf 1144016572014116922) (lf 2885984291) (lf 2885984291)) (node (lf 8634058123378647646346) (lf 936856482484977732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735759) (lf 7453250307880231714852) (lf 140203907735759) (lf 140203907735759)) (lf 125356406268004)))) (node (node (node (node (lf 1106053) (lf 128652189450312) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 981901279079645268) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465223) (lf 5682272789415183171592) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792527724592) (lf 8781505956480817807402) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 81000834017446539126980612) (lf 7896161312436369653788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1080987068085960800) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 6272559594774731063308) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 12013756563) (lf 1144016571208810554) (lf 12013756563) (lf 12013756563)) (node (lf 12819325099) (lf 1080983764853276744) (lf 12819325099) (lf 12819325099)) (node (lf 53332689952801) (lf 7453223277486374420500) (lf 53332689952801) (lf 53332689952801)) (lf 3457353)) (node (node (lf 1279039888305635340) (lf 8265096202707324796972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026932878448541828) (lf 8855464095949909688410) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876137) (lf 7453340374375221149722) (lf 1876137) (lf 1876137)) (lf 3506545))) (node (node (node (lf 1409359877) (lf 92369446305820) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1035947773143072858) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395977) (lf 7453205256490795139080) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 7674728336952530599984) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 8634103132980131954716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1144016568389795898) (lf 16040452267) (lf 16040452267)) (node (lf 1108004270019068102) (lf 6272586616372495335436) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260687)) (node (node (lf 954862087519248516) (lf 981901278274338900) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732696719070832476190) (lf 1144046255204073544) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772459235) (lf 7674728321559367811092) (lf 15772459235) (lf 15772459235)) (lf 3391829)) (node (node (lf 6375596059) (lf 9371954890327439704108) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 9372026982006338224234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071985919098699946) (lf 7010555469509138186272) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1008905283047260188) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 1080992565509881962) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670284) (lf 7231889363602151653384) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023639) (lf 909831584642318398) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 1026915284315570220) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 8855446063959214129210) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272279) (lf 7010528436916257636364) (lf 15101272279) (lf 15101272279)) (lf 3227941)) (node (node (lf 188425) (lf 1080992564704575594) (lf 188425) (lf 188425)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 7453223278585886048278) (lf 15369789637) (lf 15369789637)) (lf 3277151)) (node (node (lf 6509830161) (lf 128655075737706) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 891800695001890848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897071) (lf 7674737335355692335136) (lf 62129856897071) (lf 62129856897071)) (lf 139649252048903))) (node (node (node (lf 79174032212100) (lf 8264979100320919928860) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 125356540198984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698569875) (lf 7674728314962298044424) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 11879456905) (lf 139650057699454) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 981901273039798344) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 7453160227091591118868) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 120407194837147) (lf 8855274919476792344620) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 9372026969911710318676) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911047) (lf 7969885235038023893014) (lf 16040911047) (lf 16040911047)) (lf 3424615)) (node (node (lf 12013838499) (lf 119858847760456) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 5682227753418909384712) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 8781505953182282924068) (lf 140203773485231) (lf 140203773485231)) (lf 128654941184106)))) (node (node (node (node (lf 1597573) (lf 1080976070084001868) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 1053958873117704276) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 7674737340853250474026) (lf 16174948529) (lf 16174948529))) (node (node (lf 112710479093893) (lf 8855392004271011168284) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1080989267109216356) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 7305577262904345001996) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 5704491029) (lf 119858042454088) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 1053965465221333064) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 7453250299084138692628) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244363)) (node (node (lf 10805813403) (lf 8855392013067104190508) (lf 10805813403) (lf 10805813403)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 7969903251635556663322) (lf 61030211084363) (lf 61030211084363)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 810742501396021276) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 1026943872423198816) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750363153) (lf 8781370829800298774536) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 7969903263730184568880) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 9371981903129110954012) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 8855355991966666555450) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 7453178237092054122508) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 10256777031044682629126) (lf 1080980470076670036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551833775) (lf 8634031101774372962380) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 7969903248337021779988) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 10805829787) (lf 9371972904725949218860) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 666609718516678668) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 8781442900588476366880) (lf 7315742765) (lf 7315742765)) (lf 3473791))) (node (node (node (lf 188423) (lf 1080962877085319196) (lf 188423) (lf 188423)) (node (lf 11879653513) (lf 954865387798429754) (lf 11879653513) (lf 11879653513)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 8781623061066245931070) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 12215287976) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9371972912422530613306) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905947) (lf 7010555458514021908492) (lf 52232909905947) (lf 52232909905947)) (lf 3260711)) (node (node (lf 172041) (lf 981883686356729900) (lf 172041) (lf 172041)) (node (lf 13356277955) (lf 8412724220483030745172) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 7010555464011580047382) (lf 125909249589412) (lf 125909249589412)) (lf 3408225)) (node (node (lf 88521290514576) (lf 954865387664212026) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206509478091) (lf 972865488294707232) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 7969903254934091546656) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 102266662084666))) (node (node (node (lf 106507) (lf 963856087936204828) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 954875283403079756) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623812) (lf 7969885227341442498568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 117659959361622) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161190) (lf 1080980466318344264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701855) (lf 7231817312605183361044) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 120409073868947) (lf 963864884029227052) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 9371927891819419615318) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 7010483408616565243930) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 15235080355) (lf 128654940913736) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386380) (lf 6493884492663606050824) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9372026984762366017710) (lf 7231979452087373643814) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 117659959091286))))) (node (node (node (node (node (lf 548869) (lf 139650191646846) (lf 548869) (lf 548869)) (node (lf 55528357404677) (lf 1008918478797406284) (lf 55528357404677) (lf 55528357404677)) (node (lf 114362968260804) (lf 5682263782215928414216) (lf 114362968260804) (lf 114362968260804)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 1053928081825792028) (lf 1269899) (lf 1269899)) (node (lf 11879686315) (lf 1144030865799495764) (lf 11879686315) (lf 11879686315)) (node (lf 119311307530389) (lf 8781559980984648679432) (lf 119311307530389) (lf 119311307530389)) (lf 17114775742)) (node (node (lf 10134659219) (lf 131953610522736) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1053959967663112264) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 7010483405318030360596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227973)) (node (node (lf 8043618172539877081226) (lf 1053936877918814252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 9371972927815693402198) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175128805) (lf 7969714100451206758426) (lf 16175128805) (lf 16175128805)) (lf 3309935))) (node (node (node (lf 1597579) (lf 1053968765970890854) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1026938374865059926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027448523) (lf 8781325793804024987656) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 7231979457584931782704) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 8855419025868775440412) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 963872580610621498) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 8781316788803793485836) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 117110136348821) (lf 131952670539848) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532061) (lf 1080989262411497544) (lf 1532061) (lf 1532061)) (node (lf 123709555343520) (lf 7231979442191768993812) (lf 123709555343520) (lf 123709555343520)) (lf 3457357)) (node (node (lf 720662262378037388) (lf 8265123224305089069100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 9371981940512506298464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 7453223284083444187168) (lf 131407411962059) (lf 131407411962059)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 8855211860285916020764) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447494) (lf 1035953270701211748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 101553901350691461298454544) (lf 7453223270889304653832) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958549) (lf 7674728344649111994430) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 837764099965665324) (lf 1302663) (lf 1302663)) (node (lf 7583703085) (lf 8855392020763685584954) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 7231844329804901122060) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 963857191810515078) (lf 1144031964371599446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1144019321196232862) (lf 8412724216084984234060) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 7305631311597431685142) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 12819095703) (lf 12215287880) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 936830094608564244) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693613) (lf 7969849211738563002400) (lf 7315693613) (lf 7315693613)) (lf 85771235688476))) (node (node (node (lf 1368199) (lf 963870386285101084) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1053944579600760890) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7305766411889671651336) (lf 14698586323) (lf 14698586323)) (node (lf 2015448) (lf 936857580453101638) (lf 2015448) (lf 2015448))) (node (node (lf 5436088337) (lf 117659825143894) (lf 5436088337) (lf 5436088337)) (node (lf 12148170917) (lf 981896874993221704) (lf 12148170917) (lf 12148170917)) (node (lf 120410684874907) (lf 7453376395475658784780) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 1269787) (lf 100067101442092) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 8855464092651374805076) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7969849206241004863510) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375461)) (node (node (lf 123156108116112) (lf 1035930180957028410) (lf 123156108116112) (lf 123156108116112)) (node (lf 8043708269824413548682) (lf 972881980969123902) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090831) (lf 1071944679627145248) (lf 132507192090831) (lf 132507192090831)) (lf 116560313278548)))) (node (node (node (node (lf 286739) (lf 112155286896651) (lf 286739) (lf 286739)) (node (lf 1315106069726666756) (lf 1080976072835465292) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 114362968211596) (lf 7305577260705321746440) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792662171728) (lf 7453277332776530870314) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 42334217805837) (lf 8412634117704157593628) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 1080983769551077466) (lf 11611185293) (lf 11611185293)) (node (lf 118761551708308) (lf 5903624713299868942348) (lf 118761551708308) (lf 118761551708308)) (lf 3195139)) (node (node (lf 10403111059) (lf 1008908582387449914) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1026940568519524424) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 7674566191972782178324) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 15944730714125) (lf 8412634126500250615852) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 8486511200076538052698) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892521) (lf 7305676349792728727578) (lf 1892521) (lf 1892521)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 774711505353801756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1144031965176905814) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 7010483398720960593928) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 8781505959779352690736) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 8855446047466539712540) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1035930175722291258) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415255) (lf 7231799293808627335180) (lf 135804250415255) (lf 135804250415255)) (lf 3162383)) (node (node (lf 954862087519248530) (lf 1026932876501614668) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102266662387868) (lf 1144040757645852744) (lf 102266662387868) (lf 102266662387868)) (node (lf 6778806339) (lf 8781505944386189901844) (lf 6778806339) (lf 6778806339)) (lf 3244369)) (node (node (lf 6375612447) (lf 8412724198492798189612) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 8855491123045232099428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139946) (lf 7010528447911373914144) (lf 130857656139946) (lf 130857656139946)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 918833290499686428) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 1053968768722354278) (lf 11342766245) (lf 11342766245)) (node (lf 123709085556881) (lf 7453232278088559411208) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 7969885257028256448574) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 963864889532268588) (lf 1695903) (lf 1695903)) (node (lf 8855234388183685070992) (lf 8634058113476532584506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510288969) (lf 7010501415318493364236) (lf 6510288969) (lf 6510288969)) (lf 3490077)) (node (node (lf 188437) (lf 1144037461929738336) (lf 188437) (lf 188437)) (node (lf 4228259873) (lf 8634112166567665778764) (lf 4228259873) (lf 4228259873)) (node (lf 13134604253569890156580) (lf 720658410059857942) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539291)) (node (node (lf 6509830173) (lf 123157517598816) (lf 6509830173) (lf 6509830173)) (node (lf 58829979623499) (lf 792721503199559712) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 7674728328156437577760) (lf 69826572574827) (lf 69826572574827)) (lf 125355600994404))) (node (node (node (lf 9740205138888510980100) (lf 1144014371380248604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 117659958689864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 8781505937789120135176) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 11879456909) (lf 126455918166118) (lf 11879456909) (lf 11879456909)) (node (lf 99517749035156) (lf 1053954470104891464) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410617757850) (lf 909804096851623948) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 7527109346167288709164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 9371981933915436531796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 7453367393773962166294) (lf 15504007367) (lf 15504007367)) (lf 3506533)) (node (node (lf 2886000675) (lf 112162266251336) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 936856482887630916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 7010555471708161441828) (lf 140203907735727) (lf 140203907735727)) (lf 125356406300772)))) (node (node (node (node (lf 1138821) (lf 131948912115719) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 1008922876843917396) (lf 99517145063557) (lf 99517145063557)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 7453367404769078444074) (lf 16175194321) (lf 16175194321))) (node (node (lf 112709673787525) (lf 8043735265026314502172) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 1144037462869262432) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 6493920523659648335884) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 14161240211) (lf 112161460944968) (lf 14161240211) (lf 14161240211)) (node (lf 12819325083) (lf 1144034160575987784) (lf 12819325083) (lf 12819325083)) (node (lf 53332287299617) (lf 7453232284685629177876) (lf 53332287299617) (lf 53332287299617)) (lf 3490121)) (node (node (lf 1279039888305586188) (lf 8412670155297269645356) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276495052932) (lf 9371972930014716657754) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974441) (lf 7969849208440028119066) (lf 1974441) (lf 1974441)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 954855490448949276) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196643) (lf 1053962171652587610) (lf 96218610196643) (lf 96218610196643)) (node (lf 62127843418185) (lf 7674566185375712411656) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7453376415266868084784) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 8855464061865049227292) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7822338323837052616762) (lf 12819226791) (lf 12819226791)) (node (lf 1108004270019068054) (lf 7010456379322219577356) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293455)) (node (node (lf 1237015) (lf 1008922876038611028) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 8265096220299510841420) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 7674737328758622568468) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 4228112407) (lf 8486529189186280128556) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 855758703843328008) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194667) (lf 7453277327278972731424) (lf 7584194667) (lf 7584194667)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1026919681556774940) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 1144042960293183594) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080978823360118928) (lf 7305676339897124077576) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023607) (lf 7969930293024530235454) (lf 2023607) (lf 2023607))) (node (node (lf 1140957193) (lf 1035922483570327596) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8486529196882861523002) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 7305676342096147333132) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 5972877321) (lf 100067639132204) (lf 5972877321) (lf 5972877321)) (node (lf 4765294659) (lf 8855401042256591503444) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 7453232285785140805654) (lf 15369789605) (lf 15369789605)) (lf 3318163)) (node (node (lf 794657) (lf 131953610621040) (lf 794657) (lf 794657)) (node (lf 99740291233317385855918090) (lf 891800695404544032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 891800693458386976) (lf 69826438324327) (lf 69826438324327)) (lf 139649252048907))) (node (node (node (lf 756683911430455428) (lf 9371783744745506291740) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 126456051843144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 882780300064096264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69826975227999)) (node (node (lf 14026940553) (lf 102266796572730) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 1008922871206674504) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034719) (lf 7674521155976508391444) (lf 53332690034719) (lf 53332690034719)) (lf 3522875)) (node (node (lf 120407060603027) (lf 9371783753541599313964) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 8412697199984778100822) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 7674755344256643710998) (lf 16040911015) (lf 16040911015)) (lf 3457383)) (node (node (lf 15235063971) (lf 123157382692936) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 5903588682303826657288) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7674755351953225105444) (lf 140203773452495) (lf 140203773452495)) (lf 131953476034672)))) (node (node (node (node (lf 1204359) (lf 1035947770391609434) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1080980470881976404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731147) (lf 7453160220494521352200) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 8781541985277836836906) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6346382602072256233604) (lf 9371900838335818137628) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1144039661892517988) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 7453151215494289850380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 123156577386568) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911211163) (lf 1080987063388209224) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 7674611227969055965204) (lf 123709622460577) (lf 123709622460577)) (lf 3260747)) (node (node (lf 10537361557) (lf 9371900847131911159852) (lf 10537361557) (lf 10537361557)) (node (lf 56630687899719) (lf 8855464099248444571744) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 909811793433018394) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 774704902646890524) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1035951071677956192) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192721) (lf 6272631650169745866760) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 909823888060923952) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 9371999917527620468764) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 9371864826031473524794) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 7674539165976971395084) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 100615985488019) (lf 1144030864859971668) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551833759) (lf 8855392030659290234956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 909808494898135060) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 10805829783) (lf 8634112148975479734316) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964745) (lf 666609718919331852) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194661) (lf 7231979448788838760480) (lf 7584194661) (lf 7584194661)) (lf 3506559))) (node (node (node (lf 319495) (lf 1144013271868620828) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 963872587053187130) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 891820484667686980) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 102266662355002) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 8855491099955487916090) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 729109) (lf 1026919682630516780) (lf 729109) (lf 729109)) (node (lf 13624713411) (lf 8486511196778003169364) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7453277321781414592534) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 1008894837821505680) (lf 963872586918969402) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410282221763) (lf 87968782729248) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 909815091967901728) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 12080185351))) (node (node (node (lf 221195) (lf 981870486714122268) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1026932877441138764) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 891787499318853640) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 14093884496544902398014)) (node (node (lf 7674638256168252833928) (lf 119858982617178) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220161174) (lf 1144030862041055304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909938767) (lf 7305604288900155785236) (lf 52232909938767) (lf 52232909938767)) (lf 3408193)) (node (node (lf 6862900449933387776138) (lf 981879282807144492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021381) (lf 8412724221582542372950) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 7231844337501482516506) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)) (node (node (lf 12013887651) (lf 131953475846216) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 7231754255613330292744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8855513644349823500462) (lf 7453340380972290916390) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 123157517230176))))) (node (node (node (node (node (lf 155659) (lf 102263910105146) (lf 155659) (lf 155659)) (node (lf 1315075282931302404) (lf 1026932877306921036) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946225) (lf 7674755353052736733222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400971) (lf 1080949679992668188) (lf 1400971) (lf 1400971)) (node (lf 11611234469) (lf 1026938374999277654) (lf 11611234469) (lf 11611234469)) (node (lf 117112149942421) (lf 936823495592640520) (lf 117112149942421) (lf 117112149942421)) (lf 17114710206)) (node (node (lf 10403094675) (lf 139650191917182) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 1080981565829988424) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 7231844334202947633172) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162439)) (node (node (lf 1286173) (lf 1080958476085690412) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 9371981935014948159574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 720660609083113498) (lf 1892581) (lf 1892581)) (lf 3342703))) (node (node (node (lf 1335443) (lf 1080990363735162982) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1035945574119817302) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448519) (lf 5903651732698609958920) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 8412724189696705167388) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 981886979388538938) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 6051207673089068548108) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 117110136283269) (lf 139649252048968) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482925) (lf 1144039658134208584) (lf 1482925) (lf 1482925)) (node (lf 1859683) (lf 7453340371076686266388) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 1302559) (lf 8412697176895033917484) (lf 1302559) (lf 1302559)) (node (lf 118211393151171) (lf 8855491120846208843872) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407411962027) (lf 8781388857392947822624) (lf 131407411962027) (lf 131407411962027)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 100067639001116) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1053967669210726500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 7674584199774221926408) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 7969876249829001691198) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 94569274867756) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 9371900854828492554298) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332425) (lf 7305631306099873546252) (lf 53332287332425) (lf 53332287332425)) (lf 3326235)) (node (node (lf 963870385950048390) (lf 1026940573083009114) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1144019320927797406) (lf 8486529206778466173004) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 55531981545509) (lf 7453205264187376533526) (lf 55531981545509) (lf 55531981545509)) (lf 3440987)) (node (node (lf 1318945) (lf 116560447832148) (lf 1318945) (lf 1318945)) (node (lf 12101460469257547055112) (lf 936831194120192022) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315497005) (lf 855771896439357472) (lf 7315497005) (lf 7315497005)) (lf 12080971911))) (node (node (node (lf 1630343) (lf 1026920781068402716) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1144016572148334650) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7453340364479616499720) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 8781623065464292442182) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 119858848399450) (lf 5436219409) (lf 5436219409)) (node (lf 12148170901) (lf 1008918473160097864) (lf 12148170901) (lf 12148170901)) (node (lf 14698561738) (lf 7674737324360576057356) (lf 14698561738) (lf 14698561738)) (lf 3260715)) (node (node (lf 50031738724379) (lf 1026920782142144556) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 9371972926716181774420) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 855766398881218582) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391845)) (node (node (lf 1335331) (lf 1053944579466543162) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 1071961172771455038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 7453232293481722200100) (lf 132507192090799) (lf 132507192090799)) (lf 117659824873558)))) (node (node (node (node (lf 548899) (lf 112159514787912) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1144026467618766924) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171696) (lf 7231979454286396899370) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 80999653353768227677749252) (lf 8633995046589074866204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1026943872557416544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112082825364) (lf 6051198665889813790732) (lf 117112082825364) (lf 117112082825364)) (lf 3227907)) (node (node (lf 12013723795) (lf 1026922980896964666) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1035947767908483144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018385) (lf 720657310548230164) (lf 53332690018385) (lf 53332690018385)) (lf 3408201)) (node (node (lf 18143888187405) (lf 8633995055385167888428) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839618) (lf 8855446081551400173658) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974501) (lf 7453250302382673575962) (lf 1974501) (lf 1974501)) (lf 3457393))) (node (node (node (lf 1089541) (lf 98967322066972) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 1008926175378800730) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16040714439) (lf 7231844327605877866504) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7305793455477668479024) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 9371954881531346681884) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1053944574500208698) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 7453160222693544607756) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 954862087049461892) (lf 1053954474265886796) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 1080992560946430024) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7305793440084505690132) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 2080595991) (lf 8486511174787770613804) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 9372026978707803340900) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857655943338) (lf 7453250305681208459296) (lf 130857655943338) (lf 130857655943338)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 954862087518715932) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1080990366486626406) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178579089) (lf 7674593206973476683784) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 7674755366246876266558) (lf 2089207) (lf 2089207))) (node (node (lf 1695919) (lf 981879288041783340) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 8855419042361449857082) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509781) (lf 7453223273088327909388) (lf 123709622509781) (lf 123709622509781)) (lf 3522845)) (node (node (lf 2214780937) (lf 1080989266169692260) (lf 2214780937) (lf 2214780937)) (node (lf 401441) (lf 8855473095452583051340) (lf 401441) (lf 401441)) (node (lf 107598678076771388835266596) (lf 6272631657866327261206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211615)) (node (node (lf 53328528777233) (lf 125356540854372) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979639883) (lf 855771897982861344) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 8781532972581023940640) (lf 62129856929839) (lf 62129856929839)) (lf 126455112622182))) (node (node (node (lf 92918464454789) (lf 837755297430192156) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 119858981978184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (lf 1007725)) (node (node (lf 14026940557) (lf 128654941421674) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1080976068271767624) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 5903633724897170210836) (lf 120410617757850) (lf 120410617757850)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 7822257251347178405932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 8855491114249139077204) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7674728322658879438870) (lf 15504007335) (lf 15504007335)) (lf 3359079)) (node (node (lf 11208532131) (lf 116560312827976) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 114357061795920) (lf 1679437) (lf 1679437)) (node (lf 140203773485287) (lf 7453277329477995986980) (lf 140203773485287) (lf 140203773485287)) (lf 126455917895782)))) (node (node (node (node (lf 1204357) (lf 131948912115723) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1026937275353432148) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7674728333653995716650) (lf 16175194289) (lf 16175194289))) (node (node (lf 112710479126669) (lf 8412670146501176623132) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 1035953270835429476) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 7010429357724455305228) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 116559507521608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 1026943867054456904) (lf 12550824091) (lf 12550824091)) (node (lf 1585320401457315920) (lf 6494019607249497178132) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162443)) (node (node (lf 88521223397525) (lf 8486457131592242069548) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 9371981937213971415130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956832239784) (lf 8781541976481743814682) (lf 131956832239784) (lf 131956832239784)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 1008898685977493532) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707747) (lf 1080983769416859738) (lf 100616656707747) (lf 100616656707747)) (node (lf 62128917192781) (lf 7969714090555602108424) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7674737344151785357360) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 9371972895929856196636) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8043699252721969889338) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 7231817308207136849932) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326223)) (node (node (lf 5838659603) (lf 1026937274548125780) (lf 5838659603) (lf 5838659603)) (node (lf 140200551866543) (lf 8412670172889455689804) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 8781541973183208931348) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 6375596055) (lf 8634103141776224976940) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 909801899371872264) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 7969786161343779700768) (lf 7315742821) (lf 7315742821)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 1035926880811532316) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 1144046258828066928) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898670224) (lf 7453250292487068925960) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114783975) (lf 936853182406590526) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 1053936882079842348) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8634103149472806371386) (lf 12282405043) (lf 12282405043)) (node (lf 123159866687700) (lf 7453250294686092181516) (lf 123159866687700) (lf 123159866687700)) (lf 3211559)) (node (node (lf 729111) (lf 98967589814316) (lf 729111) (lf 729111)) (node (lf 5033730115) (lf 8486484175180238897236) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 6494019608349008805910) (lf 125909316706469) (lf 125909316706469)) (lf 3342687)) (node (node (lf 123705863954589) (lf 139650192015486) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 936836691275677728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 8781541979780278698016) (lf 69826438324303) (lf 69826438324303)) (lf 94567328710700))) (node (node (node (lf 92368171745412) (lf 918820090991411228) (lf 92368171745412) (lf 92368171745412)) (node (lf 1417261) (lf 131953610063944) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 7453376393276635529224) (lf 1744981) (lf 1744981)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 12215189576) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1026937269984591944) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 5903651739295679725588) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 120409073885339) (lf 918828887084433452) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 8486484176279750525014) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 7969903249436533407766) (lf 16577781959) (lf 16577781959)) (lf 3359083)) (node (node (lf 11476983971) (lf 125356405981256) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 6051162634893771505672) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7453250308979743342630) (lf 140203773452463) (lf 140203773452463)) (lf 12214919240)))) (node (node (node (node (lf 1597575) (lf 1035951068926492768) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 1144030865665278036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989319) (lf 7674521149379438624776) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 7674755355251759988778) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 8855401011470265925660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1144040761404145766) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 7674512144379207122956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 117108525670547) (lf 125355600674888) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 1144037459110920264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101264080) (lf 8781415872393642328084) (lf 15101264080) (lf 15101264080)) (lf 3342667)) (node (node (lf 88521223348365) (lf 8412679162496524402732) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 9371972933313251541088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 8781559990880253329434) (lf 58830516477995) (lf 58830516477995)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 1053965470187470944) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553310987325458780586000) (lf 6493992579054663139336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 8781587024572645507120) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 9372026939125384740892) (lf 1302667) (lf 1302667)) (node (lf 3288719405) (lf 8043735281518988918842) (lf 3288719405) (lf 3288719405)) (node (lf 5973401685) (lf 6125039685380314759180) (lf 5973401685) (lf 5973401685)) (lf 3293463)) (node (node (lf 118209782145171) (lf 1008923975550238806) (lf 118209782145171) (lf 118209782145171)) (node (lf 860289795624386718) (lf 8265105227498765598796) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 7453178242589612261398) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 12819112095) (lf 8855473077860397006892) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 855760903269236748) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194637) (lf 7305766425083811184672) (lf 7584194637) (lf 7584194637)) (lf 9060286475))) (node (node (node (lf 581639) (lf 837769596718497820) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 981886985562701882) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 936856480941473860) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 12080971848) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 9371999934020294885434) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 7453340366678639755276) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326247)) (node (node (lf 270345) (lf 1053941280394788908) (lf 270345) (lf 270345)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 7231979443291280621590) (lf 65428391780423) (lf 65428391780423)) (lf 3473761)) (node (node (lf 123156108132508) (lf 981886985428484154) (lf 123156108132508) (lf 123156108132508)) (node (lf 129206375243971) (lf 855777395541000234) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 8781559994178788212768) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 12080701512))) (node (node (node (lf 352267) (lf 1008892084880998428) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1080976072969683020) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 7674755336560062316552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204310388927)) (node (node (lf 1204243) (lf 123157517500512) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 981902372551442504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451415) (lf 7453178241490100633620) (lf 69825364451415) (lf 69825364451415)) (lf 3473729)) (node (node (lf 8043492070650799079562) (lf 1008900880974020652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 8486511197877514797142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 7305631313796454940698) (lf 135805726941383) (lf 135805726941383)) (lf 3162479)) (node (node (lf 15235113123) (lf 139650057355336) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531337228) (lf 7453115184498247565320) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9372026984762365821102) (lf 7305793449980110340134) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 125356540485732))))))
set_option maxRecDepth 524288 in
private def p27008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c136426f810e09ba138c08704e139fe0438e7e84e7021c13943ad80ce0eb20a1c0630285052603181488297018c0a5407980c201e204ec0830139028604180a0828f018c0a3414580c605120bfc08502fd05f6042817c830702140c143af80ce0eba1d8c06707610eae03383aa9d4f0d8c7534f7781ea3a527bac04b1d3539ce0328e729ed7067c7b54f7385723c52771c0eb00c63b8a7b8c1bd1dd3018c7744f6f9c1a1b6603e8309054207b436c4edb8a7e00b236cc2690dca1e7436c805d1db53db60d18f6b81d6076a7b4c0eb01060a3404e4f6780c606f40a14f4b9e96062c0c48c9c9e9733240c68d0a8df31be479546e984ce1ba43aa86a91e96023a667c27b04f2333a7afc07f03620c247af816c9ecb0d3c6e04f6183da01f414a805d1ec2337c13d82670dca1e7436c8eda9ec307b414a805d1db61b643ce86e5029a099c69382771e2d3b6614b86f91a7e07b403f805d01d23b6c36c879d0dca099c13b8151029a3b646c04f2b869a360276cced919fd1be60f6807f052e0c2413486e50f3a1b6402e82971db51afe00e80290759140603e8f6089fb13f435d813b0a021afc37c833289fb13fc27e8f2b06653d8e28e84568767019c1d94f6182e23d7e36282689ebb11ac27646e78bc61a1a362c6e70d893d6e1a48df88df31d5437c4f598692383238fc349069636d236ec6fb0e3d1a4e00886930db93d5e0148017072901d602480749eab06f406846e38dc609a2740c0871d011ace0258e8a8467017411940b38d6602ca7a9c0fb084e0342039c06300e53d46068801500e53d3e30484409e9b1c1c34d4f4b830e076a7a4c3591e653bce77980b29e8f0a6c76d4f4581f63d027a1cb97073a2c5238cc7a30e313d0604382a701a10fa604483e88d5b016405986ad0f421a6c036800304593cfe33b850a87db02241f64f3d80ca0aa40684f3b8b962cc2049c03101253cde208805906b23cda79cc0591e6f0eec1d046b18d6202ca79ac72908813b8677080b28d631ac434f806c8d6f1adc0594f338b3a0f5a348c0590d213b7635680b2845b3b741164f2b9e5602ca798c33111e93cbe30d82d09e5b144c2224ef39de608c2795c6b30def1e0c37b4f298c360b32775c27705911a3600880b31dd61a32793c7550dd13c960e282fa8e0b1e74382470d8df61c32791c61705a11abe35780b29e43118427884e09e3f0aac1a2426580fe0992373c7830dcd3c7637487550d511a5634a872e8d271d5434947458f521d1235ac6b501651d063a087630f791cce3d487329e3708e417d467d8c9613dc33e4f19808a03a474c4f1781d63b6278ac42901a13c4e02380768dab03a436a46e381663bac37146e18f421b82788c0491d613c3e0f6856104653c363ce86d88d3f1e7434f46bb80b602cc35d813a8de71ed43794f0b81f23a0e28e81e28ddf1b8c37782c68d4b1e8c35246ed8dda0b1a3cbc6330ce23a0c3cb4f098cfa1ece3388e830f653c1e73c87649dcb18cc77287649dff01fc02e81ed1dfe099c36b8ef58f461b8a779cef50db122ee02e8efe8dab020c022809c8d2f173445d469581661a5c35b468b8daa1b7434586950d361c2c77947098d6202ca348c0b30d5a1ac434586910d361c24779cef300d93c1605983a10d623c0e3ce87089e031b743aa870a9dff07b41164efd833e076a77dc35909360e9277cc0471d353a560248e948ddf1e8c3774ef78112109406846bb8d763bd63ce86b08de31a543784ef3800a0e8276cc083033e3b62778c7830d893b9e77386d49ddf1e8436a407180c201c2360c7a30d811c1e3d087069ddb02cc3608eeb8f461aba770cee10d69060604281809dd304140a146bd8d7a1e0c36d4ee78f421a6a772c7b50f2d089e04382269dc701140394ee184563b7e34a86dc8ef31edc3d487789dbb1b7405986950d69089e1588270843f087c00c82269db707b411546ed81661bb43d086ac9db3013404e407780c201da76bc065056a07bc120478f8c1e1a6634c878e8687006c015821c830b02140c243418686032c1a04ed589a21992769c1f903f61902768c16703213b3e2ca82c89d9b19341ce849c9d9719543324ec983e600b2763c7330f521d6a762c6670cf91b2e36587358f3e1cd2761c64f0d051d0e3da87429d831274398873d8f6a1cf275fc6411d7b009c01485429d770ac41364eb9855e09ba75bc3e1080911663d987b50f11114e22980bd08b13ad632284bd08ba11ea759c01700520e42143c1f1050e09b2758c06104b201da757c2e9021204a2748c3631d21077605e80cd03b915de1d6856d0aee1902756c0c3019200b2755c5bd1d53190c2a881f58ce21da43cf87aa83e707cc0fa86409d4f019c21583aa9d4b018407c80729d4703c4750c1bd03b53a7e0858474888710442214e9d81e206f40ee4e9b81e23a66030807283cb041409541df83ca02e40ef4e978c9e199212ac0cb03c101d603080f304aa01d274ac06104b201d2749c0f7059d3a46044842b07c93a3e2138e8d80ce0d6c1d64e8b80c203d40394e89884e0eaa743c21b042600b2742c6710e863a0e3da87a49d030acc1384e7f83ee09b23b3c7a90ecd39f631f86370382070c17e4e7b8cd60f342714e798f6a1eca73bc46708d200b273ac5c1058a184a739c1f7055e091a738c66b09e2118426f4e6f898210cc736c39d0789) (q (ReplayFast.packedGroup 6 0xc425384ab1c46190470c81b3083e1ad43b18edf0d3608ac03681e9077237ac70a80530aaa122478ec35f07291a966c7807d052a01743528daf01c606a40ac816102a2346c7108d59020a07140a284ab1c46386420f86b51dbe08ac0f48f111bd51a9678e8cd701e23cd43528d589e7f005c74c4f35829a3cce77c8d1a999f333c1864f0f85ea0bc43204efb8a6616c2105c37304151aa678083a2869b036414a81ed1e1e0d3c3548cbb1b0201cc0df8f6b19fe3bec1a68d889d5f09f47574ced8c0a165a06cc0d91bed333e37987a4988b00ac1c946ef8ec61adc34d870d0ddd07ce0f982208ddf01b4002839e8dd31d8c79a46a9869e1aa2372cf65067d1aa606c829300e6311406f8ddb199e311406c86e901f2037c0f682931ed233b413d803104ce1bbc3728f270d3e1aa40368435012533b602e807f1e8e33b4672cf0d1e651ba66678c4501b201cc7bd81bf01be07b402e829300fe1ba40b1815319d632bc08281451e8e12ac6768edf1e7e33927bdc0d903da311403981bf0dd2333c6ee46e981be0a4c03f827b00621ba26eec15b1939333e62280df01b20a4c0398ccf1bb701fc0ad8d0b00ba058c0a98ddb1a8e07140828145095637747a38dd103663b7c79646c59dde08aa0b6c16d0d8a09a2667cccf00e53dbe0f982249edb1a7c0364ccf837e3db2622c0d903da0a4c6228ccf1e1e3322667c1ed0526333c7878bfe999f03c474a8cce9ed307b41498f0f19d1333e0f68293199e0c02622cc451e3230ca7b2c2b90d01311603981bf1e3a3dac6224f6181a63a627afc1c51dd13d6e38086708ddf0a4c3778266988b303c77d834d18891ca6394843e9eb3068c04e4f5384ee3d260d186d49e7f06cc796c41f0d693c760758e03808a3a6206cc0d91c053abe01d81eb011e3c741334e03869e36aa06cc0731e5a0362267c04900e103666688f3f1bce036468a84cf02b63132267c0491d3503666688ef9189a00c479f8de701b209ec0df8f49016a02dc07c8e0702a635540828f71028a0bd42678187011e1a9c34f806d02c60eec70484ab1c05133e08280531d5e077c0f28463099e07cc320848b06c200b27a4c03103b6078c0c3808f0d4e1a7c036816302a638246aa851d020a051470384ab0776380a79fc27b052600ec3da4f398da6081a1afc36106be1902799c1b3082a1c22796c073037e3cb41a68de69e5b3bec7b58d149e5719643404efb852609e401f87b583d6099c10386d30dc901ce3da80731df53bfe3d986789dbb0c2476e4ea3831a1ea237cc7ab0ec2145a039c0730df11a963528e951bd51a9606c8295007607a413f822b0dae1a9404781871d4501ce3da829500e607b477f8cbb1e1f09ec180c30104cd3bfe0f6829506023bfa784cf0d1e8d3bfe1348267061209ec66f40738f6a3bec03986f99eb238421a6c04f03463da2039c7b500e60d3437c8c6702be3702714c1450cc20bea1a6c1ed052a0d346338f470dae3bd413382771e2e1c7e0ad8d26869b07b414a8f470dae3bd41348267061209dc6148f1702b633fa039c073069a1c7c714434d80e61ed477f8daf069a384277fceff1e56364a3d4c1010f513bfe0f682951e8e1b5c77a826906123d92039c7b500e63bee7148f6f1b213bce18481ed1dbb09a4180c6e51e1a08aa17cc2f90c720c02039c0730692384276ccf01074101ce02280e900e61ed476c8d611ec2364a3dacf5b1bf913f60dc84fc845b017411647b180ba3bca3d7c6671e1115de03385768f5b011c74c468b80be1a2a3d4c29d1ebd1e9e20a8f2c8f47020479947a181023d223cfc4231e7d1e7602f8f0e8f23106c77d478780ce3d4a3c2c4131e71024e03d80928f070a6c77f406d80b201b22d1c6690b45168633485a089bf19ac26f454d8c8615322a7c6430a9d05b603e816c84570174115426780fe099a0b7c07d02dd05c603e81708743017c1d0408f80f6023a1e9c08107a50e7e02f839e874b017c1d243a380be0e8a117c05d045d08c602e82308277016c09d43d181020f421eac08107a9024603d809089031914240447f8c8a11fa23ec64508f909a603f826887af02041eb46798cce19e2186c66d0619138e33584e289c319ac27043118cda0c42187c66d061d11ee322847a8cf7199c33d45518c8615422a4c6430a91152e321854a8ee71e7c3b947118f3e1c423b4c79f0ed11dfe3d487a68e431ea439046c98f521b22008c79d00211b4e3ce86d28d731e7435c47638f423b7238bc7a10efd1c0e3d087168e031c0c38046f58e061bd2375c7030dd51b3e38186ce8ec31d8c3b0474b8ec61d2a39cc7630e711c9e3b187268e2b1d8c38a46cd8ec61b323bec7910ef91dd63c887748e4b1e4439247138f221c4a3b5c7910ed51dde3da87768edf1ed43b746fb8df61e1a3abc6fb0ead1cbe37d872e8eab1d543c247538f061d4a368c7a30da119c63d886708f571ebc33847a78f4e19c23d2c7a50ce11e6e3d686708f331eac33846338f3618ca347c7990c65004634780109e8f01747a34f7981d201140384f218cd63c8233ec6670cf93b563298ed49d73021c75c4ebb810e3aea757c0531d5d0a1e04382869d13019c74443e581120f92051c0830145027e041809e847f019411f43e781120f9a1f5c08907d5091e032824684870194121424180ca0902122c065048909d6043827484db) (ReplayFast.packedGroup 6 0x74c155816102a22ffc6408c1d010604140e28eb1028605143c38c8519060bc417a8493094e31dc7a386410ac21b5c36d86df0a4e1e0c77a87530df609a428285090bb20c2c26d86750b821e5a081cf6102a9011614d87a900ea034c74c80451be2069c06b8f7a813f00e40aa8073013e3ce40818c3282db1b64727410381ca31fa04fcf7301a6380c3d440398072027c77c8c28813f05b401cc08f053601cc04f8c2919fe01d401c409f82aa034c0478073013e068c0d081bd189a040a0d1c51d020606fc0f141038536379c03a8ea5008a337a04fc15501a6023c0398103013e06f406d834d03b618640d18bfe8c3306f40698cdd03b50d36039808f0536379c03a8cdf011e379c771810382aa040c07281511ae9040e0aa80d302060d343d68c32869b040c0b6c15501a6023c7be86188207040c6a3814d1a15040e0aa80a501a6023c14d81ed00e6027c06d8ce5055605b40df81db020638320b6cc1d19e632bc03a834d1aa5040e0ed8187020605b4182833f0cb60bfc340863f0c7a0b84171814d181e32740308f7501060114068802d085e0db2672cce50db23582672c29b029a349a30ccef91bcd06860d08d3b029a35da0d0c15d02ae33ca0aac1a102aa18640af8d808c3305540d0808f0c32023c0d0815502be1b646e047b58a823b6a30cc29b02be376a2bfc57f082a107c730457f9cd2104c73145018af615fc320430182b6057c68541558342023c03980f7060218646cc815503c614740b18d9a82ab03dc06681bf037a364c69f8d9d02aa14046cd8d9f1ec518660ad8cff01ee18647be8d928c330a6c02e807f1e8e3b7c6ce841503721ad2280c29b00ba01fc0da87b4860301cc07b81a1011e0a6c0f6850119ca344c15581bf03b6078c706851d02a634547b882f50d02186416782770601344e039808f0342339469e81bd0db2344a69ec0f703c6147436c81631ca134560b18d7699cb01cc04781a10a0203dc7be8ce49a27054c6b04ce58536017403f86d91c9e394c6728f46989b0aac0ed8e0d06560c94749833f0c323b72280c0f70536140415581bf03b6061c6268ddd1d5e0cac164815b04ae344a633c15b1a71313638f82ab01063d542078df90366056c69e471f82a6056c679450185363bcc38f41a1811e0a6c02e807f034214046148c3303521ea46f3816102a2320460e8105038a051464184ab18ee107c3dac6b51dbe3d1a3d4cc3302b2303a280c07301e6023c3d685011b02056467f450180ea03cc14d8e031e96069c7578d1302b236920d3cc9d02b233220d0c08f00e603dc3da87a91df230a40d381a089fb0aac16741a7853607b402e807f034e06fc0de8c67183a320c184810309fa14023d4c0f703da31346148c0f1a2a061c3d481bf03c614740ae8c809a2b03dc6918de6989b0a6c03a8d1519fe36246d581871d5e313465d4dab829a057469f8d9b0a3a3a7268ac0751b56345415581bf1c1a0cac1928e93067e18646fac65b0d01345668a8c4d808a3a923dac07301ee023c0f6805d0f6a3be46148c7f189a06826f3c29b1ed51ed6039808f013e1ed46148c83036610546fc4cd181ee076a3dac073011e0a6c03a8cd119fe00e66c4803f0f6a00e413b8f49197533460398075011e03dc6d58cd11a2a3376155832b19b9334666880729b5701d407b8cd11a46345614d8cde99a303dc7014c4d834e06fc6338cd11905027e07b829b18fe34e403a8df5007e1ed401c827719d23dd4022809e811f023c6268d1502be36aa6aac36706ca190268ac08f189a054c6aa807302b634540de80f70341362e386839e99a31054371408f80e603cc0478d8b1b56035c7018cd09b1701cc6c58f391a29362e047807300ea379c0f580f31b160a2c66880db1d46381c6fe81bf03c614740ae8e08811f01cc07987ad011d3e06194812a8dc701fc14e83090dc53ce607987ac811f01cc03a8de71a2a00fc6c581eb0516334413e818d011e3ce4353409f880a027a76ec2f50d013a860d18ea09a4f07b476e8d269eff109c1d64f61808e3d827bec1bf03413dee66480391b493dce7b980d701ca33a27b9ccc901b637626f8cd0b01ae327266fcef31a4e337c01c8df08f53319c3d48c0e9ed707b476e8c668bd717ac3404f69885e0eb2797c0fb1e5d3d5603181c501a13d4e351872f08893cb62f886809b3f108c20a8d9f0c3236620d0c1a103b538f630285d89c77005c0384e3586560b22706c325068937e614d81ed00fe01747704def84b601c26dac0631ea9364616480f71abb032c0ed4d23837e076a66ec25b0591317e29c85b08d4b0d541cf403980721a922f2c5e501a11ace2498144869b00fc7a987b4851703cc70140d985163c5a039c07301b237e46c88e0d00ba0a6c03e834d18be057c0b1815302b636d471d8d5d1a4606fc7b5810519ba051406a8f471c7a12ac76f81b31e5a38d21a6cdf9069a034c706829b1e321aca1a6cdf91c1a0a6c78c8cdd069a37bc6da434d9bf20a6c1a68e9a9ecb04140a54f358346076a758c1c500c63dca71cc04900ed38c62ae83ac9bdf062c1a68eaf1d6237ba359ccdd01b638e43598e31007a3a640248def0d4b09f43da434d808e01246918def031a3aba06cc07301b2017414a834d1b1e01f43528c5701be057c0b1815302b636bc7108d591a3606fc7b58f71020a335c17a82f1028a))) (q (q (ReplayFast.packedGroup 6 0x1af409d4d539aa61d627e4c06500c60b5c17f4fc783c63f1603180611f8a307c0a88c349f8b057c0a98d488447088c7e1c32704413f0639e87589f7f096c03c4fbd852a08b2345c68b04653eee31d863f04013ee613a832304dd3ede0f48fb5854608ca7d9c43f1edb3db43964fb1809601da7d7c7050e353eb675683ac9f5715e47084fa986ba0f92080c101031a05ba7d3c65b0d053e96769823e9f4713740b84fa180b606dc35a4f9f88da3e761b586409f370a6c1194f9980aa0e4a7cbc3d900e53e561c680530ab53e4e0ce81329f2310b42d2836b07cd3e3e3cd877d0b413e360aa84089f1705941874f8990aa046c50b4f8780c6051401080d09f0b0194120802301a13d260468f489f0717a47bec6570d013dee2318f738cc219027b8c3791ed714ac2a44f6788d6139c67f84b68c4b06fc6c942d38b6a13cc169862d0c4a16843bc867885a713cc2da82d309bd3d8e2de84c719770de465d44798c5a11e42a74f6187c2102a7aec5c7011a0ffe3cd872507fd137e27984de9e9b172c29785a09e97057c0b1851a9e930654365847e9e7301440514c5f8112021c62f4f338ed21e32658c4350c1932b67998cb107e232b2799c3f307ea35ba794cd990a313bf626b86649de7134c6744ee39cf219ea76dc089010e3bec0418025002a3b6a319c6331dbb1ce423d4edb872a102a6f6c7550d69336e13e827919b53336666827b1bd93ac6044808509d53abe2648ea388be11f23f2c089010a3a8a3e0c7c102361f92752c45d097e11f2751c46509d93a862b586409d3b1e6c728c6990c1935ee3c7879a9a531e6c3b58548999f1df42d14cc38f6619ea415c79b0d321842411c66d199d208641085bd0b6e20aa410c8210b6a208a65accc319693386694818d19c1330e7288d05031a330a65accb51af53a0e22b84089cd313cc2704e63811202147ae4cbd831e062465e4e61983a11ea729c5e30c3933e63b3877f0c52152a65accf9031e32d2728c1890316325a727c2af03ee0902124c2a903de09241204e23926e24a41bb89169c43199c2dd85d50efe1edc6fb4ccf8b76098466741fd83fa07fc3204e1f8e8a1d6c28c4e1580fe0a4c35a4e1183de09341204e0d883a0d642b083a49c13348c1f64e078102106c3b14e03854206e43844dfd83d2081a284c50f0a1137de324867a9be303dc6f7c1bf01a137ae21783b09bcf186c21384549bbf07c41364ddd837e366a6edc0291b1239dc09544cf81e2133a6e8c5bd1a8d1ea623587a89b8314ac2a74daf80ae3c726d5c3f307e232626d2c42f0d01367e07c80eb193d15ee1b386810af60eb26cec053025d366e155833e9b331d843d54d93810e0ac40684d8f80ae00b26c4c53b0cbe19026c0c29303d609e41334d77819e02f4120801900e133fe2158cfe8e93070c18e82b1067d188e18e8eba85a71d2c3de87490efa17342d086230cf10b2e16980bb0595358613085cd1c25356622a85229aa739e433c4d478a52152a69fc76f0ec9349e22e8d268cfb13dc33e8d3d8a3234ee3b087bc9a4f12ec33e847d0e6a1ee2691c46b09d104ce083817c825b04cc00b812c9a371b243ad4d1589a23322689c6430f35342e26a8cc899ff0d8c1d64cf399be122a1ccc7690ef50e3e1c7801b073133ae3cd86990c2533a6329866499cb123466fc6370cc933762798518999311942464cbb8e661d9c2a4862d08f53216232848e9907198425b4c818cc20bf263bc4630919319e16b82ec989b0f842764c33870e156a614c47d183b1ce43d54c0f8a6616aa5dcc3e109cd2ede3ad85168f5305dc274478788be1d1c39a847c8f070ac41a2471f8246123a36cc5370a6a00b235cc46509cd1aa631b84e68d4f1864291468f88a2148a33ac4d50a3d18660ec81d701a1138e327868089b717f41a6c2b90667193c342430186de1012145c1d10325082e21685fc83a7117c27141a780ba1c2c7818edf0e12002411941a3810603ac06841a1802e08720cfc56502db1dd4347415d86120cca0aac3e907da0d74206411d87423d3403641038a7216aa06dc4290bf903660868f6681af0704086817c814b095c794409f8c2e0b3a047c11305b205f203ac0f3009637ba039c46b09cd01ae08381bb032e05f201fc17d03020454273403980e600e46fb803f18ae01ac0af8dae80d700fc62b8d8f00fa058c0a9815b1c42356468d81bd020a3dc40a284930cc212ac2538e231c3206cc20f806b19ae00c404780d500e9023e07b83bb1d06387a03ac05d00da1a6c3838763073e0a841a983551c2238541788055091219042a9839480d703dc77e403f81e600fc6d781590f5a346a01fc06b1c3e00fc06d828b19ad01ae77c80f31a3605740a68e21014a356201fc0751bd607a402e8d8f1c3e00fc799404580fa017415081b11dc100fe03a8deb00fa040401f8f751c2a0a2c66b818d07ee024435386b90da60044105811c807301cc047815501a6029c01c806b01ba038406a80451b02376466480830602054c36c8d471b8204141558eb11eaa07146ef8427028a374424985610d523d1a022c045013e03640b1815319d632bc052c51d037a078a04fc71f1d423772022cd9919d2319c0b6819f1a4500e60aa80d3007201146148d8101ae380c65d40458072055405380a501a6023c14d81ed00e6027c0228103176e2ee46198de701ae) (ReplayFast.packedGroup 6 0x28a423586531a460c5c32085270a9142267d983cb2112428e2db864521061e643b4858b214617547a689f8a147165447950898c8a0f2c525895d0b761e6c3be90b5214d3e3e0e8828b04f60d422c2c5c91f1d0ff61918585216e0ff41e58a1b142e2136321908887fb0ff43228325109a216485c885487fb161419183fc8e47172427143fd9f060f2c8518a0b12be2d245238a4d06f6023429483fd215a1c8a851c3cb215619147c190a3216642f63348a450a5e1e6c327877d0d0217242d050a3940e422632790890d0116162c28a1b064642dc2c290a2a177013c05150a38796287c393ca170c86420c2ea858b1431161619287270c8a0f2c7d9884d10ba21642dc90a30b0a42ec42b50a390b221342dc90b310a91c9e19190a30e4d3e761b48f9c8e4f19141e58fb31416257c2e3808d0f561c9c1fe837513f542ee3cd877d21693b3e05e8ecea167191485950ab8b6e42aa85cc5b721670dec85950a38646428c85bc21d20660f9a10ec02b00360872819c0cf017a40cc2c882c8a16b14bc2ea85a0a16714ac33490b18f3242b63b48fe2a14f162c52250a38646429c33483cb215a14ac85386690c8a1e643b490a3215f0dec7f150a3941e162c85150ad8c8a0f2c503895d011a1eac39383fd06ea27da5a4cb490b8a170c4c74b49936e171c5a450ab8b7616e44c64ecf819e3b3c81950a98c8a257c5238a0b0b8e0dec04687ab0e4e0ff210ec36b06ba156c2c8821ca14f16e42db8a06a14b1ce424050a3940e2824850c5d52105427e1b58542a13b0f9c819c4252065426e239817b09d1426621283e6a12f0cd484ac65b0d09307660e8480a1270dec7e7509189ee3ca2847c36308560f9a846ce551c9a0ed4723508b83a22d6a844c5c92105421e334852b0b6e42160fa854aa10719a429585b71f1d420620084250916119c23283eca0ff1964320507d884a115a83dc6510b0541e6212851ea0ef13c479450758c9613fc3d7507387da10942065015811200b4094901496eb13dc5ba507180360d74837471f87121c7a3bdc77b0ed23daa837c48f020e04a25dbc1c306891d163a28bb6a0db00a400d812ea0cf007c833506b88da00b2834c7770f11419e06483eca0cb0dac1f6506388621832259c6530965418623f905f8e721db282ec42d05664172805c5c92015417613a802b07d9416e0e0810d02fd41667cf83eca0af1ce423f50558a5216f469447878f0e137a829c4391b31414625c8ce8a09f3a1426f504d8c92174433c504b96de17445b450498b9a175459550478b9a17545d150458b9a17545b544df88be137a821ce9f0c8141062378640a07f193c2f5503d89fe2dfa81dc10505fd301e6038c38a07311bc09f8c82a06f015c1ca50358e861d620aac44b02a940ce216861c9eb73d6c1a84b6d8b962db2818c39d0ac540be1bc8eb4a007400c597502d8756160a815c4b90cc940a63be87bb0cf5409e10c855aa04b17446fb502383760342810c38b0819407e0e88d98a03b07440c8501b83ee0abc13a50199a060d2468245ff856617fa7f6c66d0cd2279a7d9c6670cd229527d1ce03148e16d45244e038b7a16dc5294cdb81c23eca2bdc4a90af51b8e0d886e2998f19246634ccd99b63332284c05d1c050a7620a850882bb0a740ae47ad81ea1eb2169c5cd05a53dc60d98fa29e9b16dc7b84dfd806a37f26f3c0fb1bcd37c61558df0814b03ec05247a781ca1e9a3d1c41d0f451e8620c87a08f3f06e43cf479d853e1e723c8c05f0f2107c602b81f087a310441e84e7f837a05126e0c5b71b8103562da8f4c812703540494e1b8ade3fb2143c2b1050d385e1578e7e98b3386c70b83b918b1405e1f483e708ca40561ae848ea027158408e501182ee13aa807c1771ff5403616f82faa0170cbc7d35009848a0adc154861c9eb303ac7ac50078b7a1522802c63f05fd1a2e21682b30b5217f208ec11d0d153cee0f4822a8263014c0984d959b2a3cec2df85bd16913cee6ca8bad0b862d426cac5b50b7216dc5a54ce199c23652596d0031e762cb2801c5d10b9a2ca2800c37b06f224527ffc5bd0aa23ccc3074ffd83d20a841154889966a073444441e5808e07920f8c257050615640f882209ff711942744ff98a7a00b27fbc35b1d110f461ab83f107a13fd62b98f689d7307dc75c4ff381e201e27f8c3451bea0cfa7f7c53f07be16aa71ac0f71c6a076a2fdc1ef048d17e62fc80cf0bf53fb631a863b04a23b4c15482409fd71b4436b4fe980a202727f3c04b1d313f960798fbe9fc7170c2a44fb58ac23ed27f0c3b5190d3f7e22f847a9fbb1ccc7edc75b0a353f660f48fbc9b33366428d428786260a1a132c2651e4e38527ebc4750c813f56062801d03360c540be4de18c76123a61acc2f186a0ed46184dcb876a307a663c5d10ac532e631f8639096d31fe0f6822c91770a6c45d4c0198fe0fd46004c279b960eec6e64c079bc20eec6ea4c058a5215225facbf51afe06346634bf5831e062465c449d8c62189c24e4bf397e6301c5f8818b18092fce5f98bf5031a309a5f9c18f03122fca7e9cfd30ff904760078003023934be1dd83bf1a5d303660683b518153f4e21c88029fa316f47944fcf88ba11ea7e4c6551f913f361978302982b055c60a4c0382a2300a7e5cc15029a301a677c12b065204ba35ec15f02b6054c677413b8466)) (q (ReplayFast.packedGroup 6 0x426084810b0c8143ce17182faa1e306fc1a241a583c60692371c1ed0dc543be1989024a1db018c062834505f143ae23984e8a1d311c41f350e786f221a2872c45f09c135be6b78c19077635aa871c35b075d168629585a0893f192c24f50318cce19a45b847418b9640c2270c4e10f4919e632587410cf143861bd837915c9437e2e59086a1bb113422380d09a1719a46854ff98cba19047e6c53b1ff1127e39e8e7908c213fc24f8ec5026a3f3286bc381091d015e231848f00ae0e4c01582208e831d0424f4d89841e0854016446d88da3622843c5c50c861dfc3d290870f161ddc307827921ad1dee3bd90d684cb0a4c13250db86f60de45774ae786f62b9a771cee30f112b9e1bc8ae68a0b02cc3a98504a08f1ccc752501da08e40745d450d98e2a1db263bc4d118ed34f669e8ec49ce313c40ea8e1f8986387c7384727886e36622ddc7270b6a16ec2db89b89aa7354c28c4b7989e613dc5bc5029a052435e29585a290d319a443450d586f23f7a869c439190d43461bc8b508e8f0de43a34ccf8f3614ac6674efd8c9e3bf2867c3d909d543362168f9d07d91d1e3a38f58a1571db438a83c8969342ac5a450cb9aaa0eca861c643210d42fe1bd8fdf20be1542451c37b114542f621a83f895e313342618af0a16f132c25f8b008dff1a6437f50b5899627d23c9c7930a2d42a632b8682a14711b483f482b858a20aa850c46d0c8142061a587ae9af70b146bd44e18e861382839c1d51e512eb621b8bac8e8f1d1c39a8fdea0e313dc82647938ec21e4a837c43708662bea833c32f0665413e2198c86a0670b1430750218ede1e2280ec5cb174940561ba8eb49f3317243404f5988be1382790c01900560e425bac66916e939a622f8e689dbb026c8104e85858a33aa741c083011202d40618e829cf7051417c47459e4213c43a243e987d2399621684e29cbf14bc2e585a29caf133426189f08a2b145451c84f11459145627b84f3144114462888e570a2a371a288c5110a1e370a72ccdc51caa144c72c4da3887239d268ad0730815342e3d287431cf533261ae83e685a70f3416949b5936a16e42dd85b51321321e26690b6975b10cc4c34b9988c613442454b758cce19ac5cc4b518cd6428a1fdc08d07f5270616281cb1b4526ee1ce8cc6936b26d45a885c7138126de1ae83ea936b16fc2e0898e8967118c25947278e4e17042de89b68e4f2eb42e289c087fb013404e43399cbe39941dc8c8682ab0554393421d83a214620aac15508ca0ce426a8d0b0a3e122c840821d07f90ce60aa846509d2059480783390b1e0c8c18a833310b228fc4af8a471f6629540e885c50c861eac366901d0232332468a84b9212228a210ec425043a0f9a19cc1550672135428f842521023d641f3846506ba122a19cc3390e4f1c9c0aa486589e62dd2393d067064a43341f6802b0052006c1b490148673055423284e90672193c861433982aa403c23284e920e20ce486683e68673055480784650646163c19c85b70b761c9c4dd89ad03a2162c4d6898119fe26d4259899f09ee0e740ef8dd48673162c0aa84650b1e19a41e58cff096621941b783390c8621a60fa8f6a8673292c51d8a4506722892432c15508ca33fc259900f09d2163c33483cb20de123c2458019009a12e484f840d146a10c44e78643139a3a1480f886489671344259486590d2219419cc4f7067114f632f853d0c813b3e02680ed01393a1685b8a429bef13fc5be47278b6e16ec42043fd86ba3e6219bc46500ae014c247415582aa286c39383232066162c0aa83fd0e4e0c8c7678a170b6e190c1e58a191bee0cdc2e490bc9bef190c1e590a1143d1de62ea90b50ef237da51ac2df0caa190210ec323043922f616f831e867342d43bc90a882ab0ce40aa909713a522ce2e2877e9147137c7b5484386f23d3426fcedd0ed90ce619c872721950ce60aa8323217d0cde1f6835d20ce0224343833706720344227861d01da10320aac72709be3d64191815489bf1c9c8658727209e28d41e58323117a0c9433386451156228c42188b309be171474248bd864a22f2856c37b06f22bb223dc4c706f211ea827ca350e4e0c8c819904f1eb20552827c3cb064a42b43348645114e22dc450904f10813d662128f58a1970c8c81950a98baa192433c50a388be398251ac727064640cc51a4f5988960fa251ad0a30e4e0c8c51a41559d9e05541f44a358c8a0f2c51a8fb314aa291c4af90a90b8a1e943a184df219628fa0aac5231d9e0fb47ac8154a09f16ec82750cb9d9e434285cc0eb0139428e39390cf064619a432283cb21721e643d287350e8640cc86583cb0cd2428a868c3ed02aa112c2918f5980363d62867c3e9219b0c8c76750cb830e28c4525845f09be28ec225851f09723e2423e50b9a17240ce10e903307d942a67d990a8a14b42943b650c989ee19e2863c1790672431627490c18c6e1a12393d0c10e4e425c4e350c18b1e4302861c3150d0943063938323212e274c85fc6451f060f2c32786810b9242e485ed083217942e62db85bb12b9422629785d520611c9e2c790890796287c3938a1aa16f07546cc50b38cbe0bfa844c58f2111364607b8d909cc3191473050ad8c8a217484185d50b16215a844c3232111429e2258522a11319147d9908912be291c2e287990ed21cd44fd83791d6a) (ReplayFast.packedGroup 6 0x18242098bbb049a323c01a806d0d361a8435187170de21cbc1638f4f088a09dc2e382790692324c64b81f70c463ae4645859900fa17642ed86b10abe13ec3d7519d84a609646488c8f226e0ed464c8f75233101d664c807523370d3c64a5199869e3232750c2a5082e0eac1d68493095615746518ca10cee06e42ee829d0ea61e026a8c56106aa10841d245718ae23a825a1c5eb01a12b363348acc957322345a18b37225a2ae26a5c8b716ce2b6c3658b94995724f4198890a986f0cc45604a6186622982531c33114c525a625484a50c81258e4b18968982b305461b81531a9530560b18c14994f329c13e82791955329e653827b1aa125662588640907720ec08d8958959b19ac3368acc9a87057c0a98d42a10736ac6994d39a10634e41fa8c9ea1070fdc1f88c9c9edb0a5c358444181c23db4220472b87e211042ce872b0e320f4a220c3f108813f2e17e81c3022d35e60ea81cb106d3446089817c9567199c3368ab298071af46018fca9a1716e46854cfd83a23b42677c20318cd078605f80b503c1330621b851a89db465c31d84ec9967072c61fc7ab0d9a064261ec45f023611f2404c2610112020c0438085011a335c65983cd02ce20221c3c387224d2fee0a282fc97ef1f94010801519dd2fd613e827b1a2120a63219082904f059c6bf4825998206346bc481f97ea33f240ecc3d103a2fdc13c8bfa903b09ec13e8c3e9033030405f833e85a7209c40f8825105220741698818917b021c04283351179465e04480870b6131462448394987b2fe461e827f18a137861c38de11865465623884e69df7021c0448efaa04f0e3481351938a6e08446194fdb89723a5a7b1cf631fb508be0f4822e8807100c077842508a93b967728548a323091c12e518f8a5234a2434c5b710d146360a18027048d3e9629c85ef0b59160e2c18fa505df0bbc3204fa5856a3e928c5c33d02894626084802c9ef70bec17f81c5220a3dec0a2518783fa09ba8c2ced32309311600c8c44a30b0ad4177823ea30701340515181870e122a715ce2b005945fe2f784e2a2fb016402d805f18353ebe1ab83d31f5e0dfa8bdc05509153b067e7845d1d81178629c85e0820f041c08584e8a1ef18dc87b50138842404a8bcc6850bf145de21383b09fc70ddc7f14d7d8a3e03e42904cc58c8a1dfa65bccb7031a06246624cb7996e063c6be4cfd99fa326a8baccfb0316341a67ecd09031633f2610c59d102505860a8815f02c230828b9c025072545c60848128a2df07f4136516d83860c7401f516b8aea09028b4c1fd1d75459e2e085bd1301459605c80cd08a933262128cc8a2c705f48afc01722bd300e0ac81c70d7a300a8b0c07f00fa32ca8afc0290725396607a80789153075445445118a2239628aec2a905a1070608681c09e7f05240a380b91e7d456e215836307654566005800f045922be0ea81cb115d455e21185dea2ab18341e885a0a2a704140a34245856e09128a8c1c5029141e683c84e6a29f13c428c45fb856e17ea220c4110881453608d8480a29710d41bb860d1e663f8a0b6c16d0ac50f6e206845707b6102a8a4c7750f75451e1f184e69e0f40947838dd0a28b1dfc3b84ccf8c86333a8a1c66d203d45060dd817c9e9f039c7a746b180b21ac289fced3048544f604382af01a109c620c8359073d07fe138826d03fe16aa2ffc5a90bfd3f162f185ac8e1f1ccc38747e98fd2032406280b70f8e078c2ca87f508ae3f143ef513b865e1a1289cc0df00d93f1621c8fc4a26f10840f48ed8a26b11ac25b47fd80ca018c31e863505fd1fa63fe8fc90fd11a4e0f486931ff905760d8815c8b4316dc2d0505d8b5241727b5c5b71ed52b463338ad095bf199c56f5133820a39fa6edc02b1bb53f463218fd0813f0ab404f4f018ac2383478082309db3158476c8fb49167190c45951318cda307267cc64319f144be02a8eb3025544b60e586caa257193c1a6c34d0d010e4602a83909e2b03e478a5129858a0d42365c45f023611f43658ed0a24f020c044840a89db021404484eca24b33fc7bf8404a08304fc17f4e2ba1da41026dbcdb71c560d3c6e251238efe0cc437e8350a24318f431a82fca23f0d1417e511d88ca11a40c250a180aa04ba762c6612141382e218852295bf19b43348ade95a319ac3368ad08bc317842d646278c4e3b126f4c5c708663662669cccd1c16334c13f8de8a21f022488749638662258a88dc331061d43ae0ba90ea9ee711ac7b95115819e445288cc2a7055a16b288bc2a704d907060e08144a22b02f41645113838204340a15111838606120d0c0270341443e1ae802ca21b033c136457f883615fa158c2b104e9099e2ce826686d30da41f2510b85fe0bec0e281449c6f0ad412046038572180a719c2d71ee538a671482f898c3318471983b91c6d442623984e709d20f9c0ba8eaca20f05cc2744a5986622962882c2ff220704443205101817602e41a24c1d8c8a3072820c661208143fe2d885e704d943f616d82dd005943b617090fc9367019406390ec935726ac30e44ad895a129c32049ab817602f430149a3936626ac27889a2a1fb0b8c01650fb856e090287cc1d50866146a766c66108de0b8c320446188c213fc76650f78c7e0bea52ec33114b943d621a8e6c9b6f0d241a58db695e3132457841418282320a879c65521e5)))) (q (q (ReplayFast.packedGroup 6 0xecc6528c9d084e327c65184ef0d1235dc26e86770b2a2e6a137c57d0b02190211fc3d7060a46d2056c111021e009c1238ea1029219742b7864080230a440568ca5004e004411f8575048d08fe0568ca5002215d40088291004e09041288c95052e325c1798c8902a60f42058c0351c22323a056c299192a00441488027015a094411f40ad854a325c00882f3015732240a991c680eb0eec03a8bf081530c8c75c831e80233244150829b192e324c1898c91052a32547508021052200448d88bf10542325c00e8df1191a0a6c64982a3194a009c13a833f0f060b8c3128111237d004664882a1192e0a447508011068a0a6c64982a10626325a008c2a3194a10b464e842f19360d64651801d0d2a327c14d8c93052a32541508c97016202b405580a9052203fc01386730be209bc13a8283060a0c746478c8b03d213747b886c30d8e00443ab80350a0e2fc428991c88d2b0a8c6528ea108523d12312c67f0b4e190214fc4930a1e144c6508c8d09560abc64d8bf1077609c20fdc42d0b4a38220fcd1d1194607e40fd8969194207dc0158019075a3294649829f00fe038405e842b193a16cc2ce85030c4a2fc2281c50f082e01641e18f2b00e62cb45988b11088a140c34a51d180560eba284c07f01c23d1c78685091945029615380a49f7f03ec7df51cf855e47360b18bf0a3970a7c8e581b9035a325c64682ab077603848e6901304a232428e6cea11c69472e1dd80e10842017c14f807f0ec61a6c8e591cd0ac232441248c8f006a01b28e6c07f053e108407083bb0d21472e07083bb0aba1a42133c29f04cd3fd67fa8ca49d433a8464691cb192e07140a88c88a3973a848d651a589563222070c0e101ca46928e4c2af19191a961da86a4a38f0ea45f851c580363a622eec5dd17e1470e20f8c9b0846106c8e0cca5193a0d8c7fa40a5850602928dfc14f19113a8615781bd1d4146ce06680b908ad037e07180df234b32341578bf087a30f445f8518d99323a3c64d43d1855e0f446464f518af20902750cc8902a62fc26dac15f19190b3614182cc9aa310bc1d946e181ee36d2345c2b704a60944126857517e2325464780351aa2326c1dd91a10d361b84383868b019a3db48cc468b992a0adc2fe85991b02324c739868b193a09c48d28c891c2b0bcc38b4d51806a15d4218842f1d1a354464c8599077e468434d86e10e063604649868b193a34e4208835707a535de30482511929354615b842f0bf91aee00c82408bbb0abc8cc43d1849e466a1d4c2af231a3232157c3a919360abc1e844fb855a3c8a1d4c0f10752324412991b3003601c21d4c3a907a3325c1e88ff2855f13ec65285dd19223fcc12c825b191e32541578429008a327a2eec0f10bba189612980708bbb094c00c82b5048215e42ba8c9b09f632921d4c3a9055d13d66aa83ac88870eb41ad8c9887a3096c1a48c94855f03c403081bf055e326c27d8ca505723d42157c06101e218946498e95191e3fcc12d8c95053607a40df822b0dae3bd46c082af194a167464e858d19fd0ea61d48c9104a615e46bb43a98856109c207806101e206fc1578ca50752354464a43a9854603c474a8c8f03d2017464e80811946327c07386091eea32646d5822b0dae1b7c78687190e5e1c241e884f508850abe15c8ff5085e0094068405b994a182420b80e70aba0a4406784930752322402d81b5000e32441578c931c2a1d542ee813b8cee328a003c1b500b6001c38486bb1e1a00341194007800e002409d43a987523a827dec07f03da3ef28dec423194546ee74c8bf0a37332248dbc2f3192d440e08791029f3707ac7cd4ee79dce01b20a5c4930936052a06cc1b7036606b46448c8b01b232328dac59904e946ce2bc8d77075946c603080f301a13d1614a829b192a3d1464951ad869632326c7c35f1b1d46367f2919a80eb467464683b500e901160f48295085a32748cc919d008a1c2c76f822a9edb467464a80e7006a01b434d8eef1eda324414a8f3a9edb467464a80e7006a01b4351872f0d421bc434d8707081e46b42ae91af194a10b46518c9d010209c4249849b191246340e082f31916325c0d88f6ca35f325407382990abe182472782c704f2324a8d6c40f01ce3cdc64e842d194a1824311c6230889052e0a58c88a357466c64651a983de092c12051a7883e328a8d1c1b7194513ee6a884fb1929354612d8ff289f703c47f38c9906aa3544745807109f6327a6a8c0f11fce32648d18049191e3544648825300f135466a885610e163b7c7db51a381e2124c8d28c8923463f9c1aa8c98a34703c40de8145002e3a2c0388c9f09f6096c64a404586b2106413883a1008a32942b08c9104a63fca022c4932346469464481bd0089469624d8ca2808b03c40a281c11f0e005c64582ad05720acc15b8e8b192a325c6498c91193e039c0f68044a347124c0668ca3093632240a280171d354686070806ca33f07bc111519d87760ed45f88f75193113ee8ce84fb17e1188e1dd84210f0a0e8c31184f9194531fe03f8c7e9fb33d3c5f88e9501e246627a7c0e7054633261dd90128f5f1004664422d852a08b47ec81ed191e0a1c64947a782a6322238bc349192d188e1aa8c99000a002c14c80e70826017c35b872f1946039c30482990f4e32347ba86b117e1157e64a84fb8532039c1dd90131922) (q (ReplayFast.packedGroup 6 0x327a036c07d00d902b689c807d800608aa00ec42b1946137464e4011802203fc014810d021e0444645807d003a02b409d8ca5055a0ae415982b7192a325c6498c9101be0c2402e816f02ba326c6518187193a3dc420d8eec82bb007409d8ca5056e32441598c931e8e007409d8ca5056e324402e810d19160ae464b82b319260c240f682ad192a037c05680cf00fa004407f80290dae3c3477a86c10e1209a40b884190b3205720b7c13b194a044408785708277007409d8c95054e0aa46498c9102de1b5c0d4855d117506a60b786d7003a04ec64a82a919220a9c64981a90f3a326a0d4c01d019e1afa0b7c10d1916007409d8c950556325c1538c9306120aa464881ed015a033c00880ff00523bd4360826902e216642ce815d89b20fb464e413b803a04ec64882b50e2d04ee06f8ca3084602b40868c8b00fa004409d8c9b0ac21ec209dc01d019e044408780290aed038e35686b10aba00dc22140ad821a029e0ae8c8a803b0434645815d0042007475080e301a206a46468d9f027632943708c95082e034c0538c97015a32440868c8b00fa05bc11641a9827632948de81a882df05bc64d80e3005238c20d4c10d191606a4071816f193600a471880ad19220434645807d0022008400e8ea101c6034406987b082df04ec6528021003a3a8407180d101a602b4648810d191601f40088561084205bc64681a90f6105be06982af1b3e46748098bf08277008400e8ea101c6034406980a7192e02b4648805d021a322c03e8111021e0044014816f0466166411d8c9d03ba04ec0e786410b4e0d1c649813f03da3d1c36b8f0d1dea1c64384826902d206c209dcea1014e04ec64b41dd9d42043c08880a7192e08cc11d8c9d0aba14040ee8c9a8477169409d8640846705bc07180a7192e044408785710c050776010801d1d42038c06880d3015a32440868c8b00221064651807d03661ec20b7c021003a3a8407180d101a6029c64b80ad192201740868c8b00fa0444087801101fe00a401386730cfe190465181b302de327420d84dd01661ad435b8ef10ea63b7c36e8f710a160c1424981b104ea3d1c64941b18b3214e41eb8d5106b2326a0b7c5a503f504ee33f82f5068d038e0568c9101c604ec649840f021a322c65181b31bf1038e75080e1193e038c5f880dd191a3c2c8e78ca081c7038464f82af191a038c7df8c9482770434645813b02bb06cc651413b881e02b4648805d021a322c03e8011002e02cc35a87090d6e3bc476f8f030dba04ec652815d0856109464d8c9f0ac205bc0078fb482df02f43c291ba82bb0434645807d0022103c0568c9100ba02cc77886b70dba04ec07f8027193a057413a83051ee2328a0aecc9d081e01f4008805d0d6e1b742cc8c0f02ba1374651415d881e00a400b83d707aa0d5c1f78393193104ee20780ff004e10bc2168c9b1946327426e8f7106b208fa053c0ad192201740868c8b00fa004407f80270362029c09d816f1de20774207842f085a1adc64d8ca3193a1b7426e8f7106b20c240ae83d683bb029c088810f0ae2029c09d810d191601f400881b1015a324402e8029021e04440e786b70dba05bc77880ff004e328c0ee8c9d09ba3dc41848c931f72169c2cc864107ae0d6464d84b11aa1077664581dd03f713a41f641dd80ba16642d486e31925073e651841f0836326c64e81879aa207ec4ac416f814e04ec0868c8b036202b4648805d00fa04440878011005202cc651841f193614047b4413b803a008475080d301c203442148c9e814f043464581b1015a324400880ff003a00840138ea1194a04ec06980e101a2327c21384251936328c64e85610cee137405387810e3a455c3d0815d8b323ee464940a781c2327c6518425193a13740538ef10ea605bc28381870a1a073c0ee8c8c827732940868c8b036202b4648805d00fa004409d91bd0d6a02cc3848edf0ea63c0c0ae84930476326c2b083a5001e08ca11dc493021a322c0d880290956328c6508677053a3dfc64f415d821a322c03e8011036202b4648805d237a1ad43aa8edf0052328c0ae8561075e326a0aec677015a3244008802722ae16647dc88bb192504ee65280ad1922017408680290aba08ec32e865f02ba04ec20b8421193e3a2464d413b8b3215746528c8b036201f400886b50eaa04ec2ef415d821a322c0568c91021e00440138fb902ba324a11dc55d194a043464581b1015a3244088810f0022009c32085391f72324c8de8c7e82bb06c4197805d00fa097c18488bb063e299436d8f0d0dee1c242eb815c815b3a8405682f3192e092411d83490696325471a8c8c84930a4464d80ad05e6325c09f82f7021a322c088801d00423a8412480d301c2034464f8425085232742778ca519461a2426e86771e862dea124c02704820a4464d810d191602b41798c97036201f40088297193e104c1a4834b192a3234124824f233a323c5f880350d610a5e0868c8b015a0bcc64b82911936009c1208297194a00740108ea11e2a46b214bc05f036201f4008801d00423a8421080b30d6e3bc43a986dd052e327c15080d11b3e03ec8d542a1993e10840d880ff17762ef42128c9d19460d6426e867702de1e7c1eb8507092a166c80f429784a62fc4128855e8523043464580ad05e6325c087811105ee190409f8029004e15f41208d5122b6) (ReplayFast.packedGroup 6 0x1a6c89c8005028a124c6c54035806a0ad464b80b18692027a052c1870bc21eba01ac0651d4200d464f8ef7193a02c40528c9a816300d464f80651d42109c06880250af23dfa052cca3006a327c1d48bf1014a0ef465083a917e23a847858db4814b10640408035193e027c06f83a917e206c4652829901b21a44358855d016100d604f82bd07522fc40528c9b01c215742ba8ca50abe0a6430480ff01be0ea45f88185005e001401b80350f0a3264647870b0ab207bc378822104ee0b1a07fc60908260ea45f883bb01be1a6c35187070e5e188a070c0a51936027c15e83a917e23a847088c8f006a061435086f1235e0384120814b1f0903860528c9b013e0af47088c8f07522fc401a81850d421bc48d78ca501be1a2c30280ff01c2324a07fc29303f10386032809f057a0ea45f88ea1227a466c7b68c8c814b027c06f83a917e200447508fab191e328c01a8415014a3294304827101fd02962bc8ea1085e05ba04fc3a917e2325405280e1193e027c64882a90af2069a04fc0e1193e32540528067013e3a840d48c8f03ce324c45d86d71dea07c40e78c9d0112034415682ab194a325c20b8508839f06a464781e71926325404f88bb0dae3bd40f881cf01c2327c05280671d420f2c2088509192e0aac06887cf0ada15cc2d98ca50b3a1f420f8c1ed039e325405280cf085610bc64e8ca51dd6099a0f3c1cf01c2327c64a80a500ce0ea45f88ea11e8209940f8842b0c0a326464e8037077e11020d4c0e1193e32540528067013e3a840d441cf81c2327c64a80a500ce027c750825704a2323c64881a983521a6c7778f9b1f6e324c652842f1e8106a61d48bf1006a004475091a1078603fe0a981e71941038664a80a507522fc430d8427035103760b18ca0814b038430d80a5192209448ae40a581c2186c07f8c9b07522fc406e8c9d030e32641dc8c9b01fe038430d80dd193a061c64c83550362029465241878802115206ecc9b01c206c4652861b01fe0ea45f88359030e037464681cf014b108476c913703da323c0528c92839f0ea45f883bd08ae14746504187810203840d88ca50546326c210861b01fe027c1d48bf1023a0ef422b8ca10a3a328c64681ad0f61038607f8c9b07522fc47508c9f01c20eec0e78c93010e3cf46488187045d073e12f824f193a326c1d48bf1193e0eec07f8ea1050632441288e1b039e3cf42d98c2119490a0e04f83a917e23cdc3858edf1175093e64d8c9f08260ea45f883bb01c203fc04f8ea101123cf4648824f045e0a14649422f813e0ea45f882a7059e0a0c1178c8e850b0a6c08e4265854e0b32127c0ff1d42022479e8c91193e326c0c3c617194a0a8c1d48bf101c2332207fc09f193603fc88a809f01fe033c1d48bf109f63cbc6528c9f050a099464940ff87522fc412b8251191e324401a80ff194a3edc36f8eef0e1a1a6c0c28c9f084a328c64e87911c1a061c64441858776468207fc3a917e206c464f80e1077608ba04fc3a917e203fc648824f04ae323c01a81851936158465281b1013e327c13b83bb23421a743688dfc830b15740c28c9f1bce3a3c67f840a830b0ea45f8824f04ae323c01a80ff19221574148840f085610bc6518c9d194a0a8c14b8c9906b60ebc03981850786328425587a6830b020407083a917e2004475091a10d621a6c0db81b303721c1c6448c8b192e12c4257829f0956061418d848d19b619041f78553071d0a5e21883bf1a7211041ab91a10b961a6c38183d285230ea45f8824f04ae323c01a80ff192215747508e8d19320efc8d0869b1dde3ff464b82ab02dd079e0f38c88849f03fc648855d09f632942b08c9b19fe093c64f8de71d1e102a127c24f054e0a1416442718786143c7a991a0849f038427d8ca501fe32442b08c9b0aba33fc64e841d01020a8c1d48bf1192607b42ce824f19320d6c74683af222a328c13b85af04ce140c7938ca11f424692127c59d0862107401b83bf1a720d5c7d7872b0a8a33b20b7c06701a200941d640ff84a20aa40b7855d04a2393c6498ea1049e32941548f8501fe326c1d48bf104cb472c651424f84a20aa479140ff85520ea45f881a701fd08be11780351dcd0926769824083f309e416341e78956051203ac0f300f101b60088ea10289011664d8c9100da323c0228ca51e9e1772036c29500be038420780bd1fb232942168c9d1946020403a81e70d6a1d8c76f869b00da3a545f841e7835a06dc6468c89055e061c5f882710e161c3476f86a300d9011614a82bd085a327465180750102038420780cf1d4201145f880351eda1ac40cfc1ad1919052e652842d193a328c03a83590102079c02f80e1081e00447508bbb177a08a40f781f7191e324c149827901b21ad438482651e4e3c0c6c0839f0742167c0a58499092e126c0cf8c89060e46da06cc0d9036e06e48dc41a7834e10bc12881f91ea1069e11f8ea1034d08fe07b8db484770a5434f8f0d015908ce1ad80df088a18247fa422d877a0f048c641dd8a66156a0e7c2b70aea3e120d8c1b10862073c6cf91aa839f32540e78ca1069e473c64641cf8c2a10a422b8c950a3a46620d8c615085203ec7df8bf10353115c0b18ca10a3a36d20d3c2511f09061e0088ea10d6505be7978c9e82bb0614645413b835a381a087c561021b069c8ac83a48023004405540ff884e))) (q (q (ReplayFast.packedGroup 6 0x1b3c0c881651ff50c1e16486710b6e170c4c28bb912ed0c167688d1b229d0bde31b84850cc90bd67d882cd83be300a164c64313020b1e2c988c6855f0f2c35c42a98d7244ac10542a58c8a19b48338f5a854311ac5dc429f8ee6331a14ec439086e25da14dc8cd0b2a268214cc01d0c76313214bc4bb21250a463da85b0850b10441f983d48507436c57d8377167909c626084f10df109a62db90e6848b15d412242678cae09962fa8680849f139c0c1423f98e60fcc638422d995a35b20fcc1f9045a24b211dc05520da0e5201ec08b194e353c13f8d56807700c401d803d188108ce00c8027025508c605d8d5c845f27dc4f6837b13dd08b671181f906ea247a115c0551e3907e68008e2283e3215c08d8a1880a3014478e41ed8cae1a120f3c6e50d09073e0e282b5067d06e66d08cbf04fa36a20dac42507c906c61308036835f042c83541ad9bb20fd466541ab9aaa0eba0d4c4f31aa5069e015826d04e60acc7f7419f8a8200720c3c027002e088209cc4c3027213e4251417f886e18320b8c5b7199d05be2f1868282c3179c2f2415d8712123a0a7c76d0e2a0f1a0a5c321068904761909100821f0b1489486ff0c1d043608d8c2881ff00a400d812881c7046c42940e1943a046c42d40df9426046c42840dd8af233fa06cc4f11c3d02c60588cf502b6307a058c14d02a63042057c4f1171102b65bb84f7171902ae5c78b791735029e01483e4814b02946a68153187102960af81511845027e31b863f05f901f61ce856880db032c120405b9d96259202cc5bd0a5218347998548800b0194002404582c2305201bc5b51cbd00d62e5860c803b0f842d84011880a102c007c0ef0139003632290e4801718f431a82fa80130ae46f740078bf2180421685b080030004055400583de363a000c00707522fc411f806d0002326c2558ca107522fc400483c3000a327a004c06d0002326c65184ab19420ea45f88c950016324400380d304761cb40028c9f082a143c21f8445046636ac30491c0800b325400380f92331000600280010d363bbc3838c950016324414a806d0926328c20f839f001e08aa002c0010d3632540058c91052a01b424983a917e20eec64f807d0012328a000cc9500163244036849319460a541d48bf1000e107c00081ad191a367c8ce8185015a00146c586de8003001c06983a917e20164086807d193e0eec37780010309002e64a8ea1002238540a14009883e1c1c00380d307522fc402c83a3074a0eec0058d9f033e1d8a003c0111d42001c65181b7191205140228c9b07522fc400484ab01b9002607f8007800e327c053809f006a324414a83a917e2037c0068c99006e0efc05286b10d360024362400d81b2324c0438007193e029c0228c9b00ce027c01a8c91052a0ea45f880df00b23a841ad800d0e12020464e842b1b26034464b82b3003a016c753401d808a326c0408c9d08563a32006c0d91926021c0038c9f008a326c033809f1d4200341d68d9301a20eac64b82b300b500367868045193610ac64e8081001a0ebc2ae80ae801b0ea45f88059013e037c053803519220a540228c9b0856327404086af0d8203646498ea10162325c07086730f060c1418e822b1916003400e817081c3124c04f803519220a5406f83a917e201640538045193610ac64e80810d6e1bec3ab8007193e10bc65286090dda09dc65180cf01b2324c14e85db1942166425284a9230d0366053809f006a324406f8df8814b00dc1df91a0800f06c40228c9b084e019c01a8c911d4203640528d931926001c784871a800f011464d842701c215741d68353000e32746528ea100ce03640528d93192600443d184d9194606b40d98c8d1916066c0bf40e1800e327465280451936109c750806701b202946c98c930b3a00d464881ed014e027c14a801111761b5c36f8ef50e321bec13485d9060a181422a83ef07aa13640b4815c81b3001c64e8081015e027c01a8c91052a037c0038c9d01020ea45f880a7008a326c21380e31d4215748bb822d194212ac644814f1e163232057c0a7013e00d4648829501be1ec2052cc970372328a003c045193633fc2ae80a5192e011464d8ea7014e027c06f803519220a542498007191212ac65083a9239902960228c9b06c6109c053806707522fc404f80351922037c7508d9319263a2467f855d014a22ec7de8c991dde00dc34d91390782328425580fe814f470c651404580223a8402280af014d011606c8045193e0ea45f8809f01be00d4648829500fa06c4652811d0772326411886df0df603847808c9d084a1ebc0c385991c7903860088ea1092604e407040ffa346322206cc0111d42029e05586b3014d01f62b0807c814f469c0228c9f013e00d4648829501be043c03ec1b1194901161cd809f006a324414a83a917e2037c7508f4f008a0eec2098ca5014e324c04382b301a2018c64480d90f7e016438486b11e1a01f206cc1b50296325a053c03519220ea45f8809f1e9e32941cd804501b2325c15c80ff029632247aa8085014d052e15c8ea1035e06ac6458c8d010a3f5406840ff806a32440f6807f08260ea45f8809f052a037c02c8ee081b300d464881ed00fe104c1d48bf1013e0a5406f805901b23b82070c1451911036620983a917e20eec04f803519220a540088ea1036a322411586df1dde) (ReplayFast.packedGroup 6 0x3b5442a89f7142e131c308465186460cac06e8ef30bfe194c08a81df1b0d04560c1818120b6045401480cd075a12da313c64310d1188e7638cdc8bff188c3138ef3064e0c8c32889e120a227642ff875b0e6630f476a89da8bff074410e851b0bfe10e44f446518c4e188c779832719d23b5425c858b0b1a161c18188f10cd623ac32186330c0623a2319c9f513de074436546278b1a188c77980dd064e0c8c67484b90b16161c475830311e2190c4ef8a2f13e6189621c91428c470c9c195858d105d0d6e32c835b1b4a0eb2308cf59206a0872137c183022a00a413740e381c62852137c6610226060482d80cd0282070c13783ac8c0f00548b946038872407a2ffc4f31f0627aa2fac1bf03cd17763a6874b0dea1ef42ee45e581060a3a2f0c63d0c7604fc08b459b8b36217a2efc11b13b51776313911a8b370cc443643ff9a46196434284b50b35063e662875b0c8a0dd421984c7183a146c0c783fe8bb3344475f817c8baf074479445d58c8a238a2bdc5bd1419157e78c8fb11cb21032181c8f10b7a23aa06ec5d508d60cac1918d2301ae139c641855f01ba0be2137c26f0605157e2ea832b0646348c06b84b50cc22edc0e182b51a220bfa25ac46b1e56348c2af84b509ce10b406b857b19051756191859f06460c9c1958ed519d2270c1a089d7108e0cc426989cd03a2211c4e3812d03be046c68245d383aa072c43944b588d6348c32c80d70969167e69186590d0a166e0e181e68b13094480d828e8b030cac193902722e115f60ea81cb115515c60ea887e8ad33e44273455f88d6348c32c868520fe070c688455d8a1e3d9a29ecd232282148a287c0d71a45142e5308a9c8a13178c7954503964e13345cf41138226060a280c439086a2d0227dc5c120650f0e07c83c286c719241b144f98c9643221eec3dd2329111601384448827104c35241cf85e6073a270c42d0bfd137603d9160898300946ed44b18c8a18ca257c2e32209128e2db9028893316dc45144978cd2421a24ac5c11055124e328902c888b005c88444438cd2437a220c5c3217d10fe2db877a885f0b8429e436586b60d94247442b95fe2c5427b8b0a884f3a9c7fb840880a7014c76443f58c6e40121ebc6350c7a06aa1d4c66d1eb50b0616085d30c1d0e8e86c8e6e80b3109c4fd805907ea0c947f683a3148e190c51f877f0f160ea452984391cea0f5a213c3f50746291c2e283d6881f146c3af86991ce90fd61d189fb148e190c1d48fa314a6016451f885903a20fd421c851b203e1d7c7f686990646103a1fac3f520a228a2211c4391f323a7220ecfe306ee42aa20dc5d10611103e73a895e87eb016451f84c113f505fe2df817e87e7191461443ed89aa12321ebc32b12bd0e961bc83a5205d0f560b384e087a30d243c7405987e612e41ea83d114aa3ecc26a84d314360fb41d48a5313f60fd4523837900b20f5a1faca2908ba192c0868859064a0cac4f3895f06620b141fa85d10b0e29321fac67b08b21842086c64502190fb61e88a5507e6134c514864b09aa286c1d48a530b82257c19189e706620cac42c81cb02363a94398873b1cf21c041f643f38cca19544e943ed8cf6181c1a843d7949a163447743d588620f5433a8a1a87ab10c428f83d509a628a21eac4310a46071c25c86450752294c1e88a551f6611741ea8859023611f439d87350e020f5c4af832313ce1e64198860b06a10f5e2e0879887ab0cac4af83a914a610c429182c50b820f4452a81c70c8a3ecc192912313cd0f461e883a914a61fc43f984d5066644ac27184d313f6286c2e48a2907da0f541eb8a0b21ba0cf44e943d78b7e4054728873687ab0fb41e884d31452135450d89fb066612e429183d504ce0f5c5268a0b202a0dd439b87131cd90f561f683d109a628a426a8a1b08ba1914271912b09720ea43f887f30bfa1a9c42c812d02362f141ea8c2887db0f4426a8a1b0c8a134c5148333065e27ec89583a914a61fc43f98431086a148c50581c707ae1a9c42c811b1d4a1cec39a870122520d444af860b06463fb43cc43d7817a39940df8f3508110f567d1858911dd0f46199851f0a4235f43f887f309c60f0e21480088757190c29485c303ea3f8a1d4c59511dd0e9682f85488747164c47743a188ce03fc86b439f8a52158a19bc465066e07ca1cdcd7d08aa147a1b1c52f0baa1592081c5ef02050d5e32d82fb23160bfa1a9c6430c8a2bda1a3c3e109ce11cc0958055009a3d8218fc529209a452466343138b6216ac159860086133b8c30640598ba20162164caf1216e2bd42628b528477122411d429d80aa314201ec03d194e32a202dc95700b625e414e89650caa0b5c2c785951d960c8419489810b1612e44b5883d130608ac164863b060e035c0e584e90d9625f2183c2fd05fe0ad412442c98a5212e432a897902320424320845b08fa1cdc3b590af12ee20f425c8979039604ac365804d12fa1034235844b09ad0b1e15a8246853b0b1c329898700b625e4164896505ae0c84779832912d625fc41e82330cda075426486cb12fa11ac2738f731f3e231c2c685930a86459c1f0829d203d0b1e4c3805b023225ec4bc84bf08ba0c844b5866d118e25e4164859322ce30a202dc2c709aa016a163c2c71302049441e811912fe073402d84b909a212144bd832112d619b4182897d060e)) (q (ReplayFast.packedGroup 6 0xc9c4f6422f8e560d4c28a822f15f61cbc3b18978845f08bc1b5822f0f022c4a1b5c37b0a2a1e0436f8b0e845f0dac1a9822f16190dae555836b15450da631b8f2d06d11d060e281e68e5b14548c7436b86f61d54558422f964a1cac3bd89810a2a0cac4408167023632ca031c3530a2a018c7488e6507ca0dac3a2874115de2ba42de822f0ec625da117cae915de0c9c117872c8e8b193c32085ef20f63b0c2c691848e831cac73283e506d61d043a28afb0e5e25e41a985150b5a17246bd47458e560d4c28a8745161a2c3c870918e8e5f0c9c39747458f021d12396c3270e591d163958353164a1d143bd89808e8b0c9c4fb47418b52138a031c7450e9a1d043a38aef12ee17041a980628e8f1d343a085150e8e1cac1a987570f022bec4bc80638a2a1dfc03147818e560dec7ed8b508eaf1d5c4c0477b8a2a1d8e3bf878b0e4613ea3abc5af0b922c9439583530a2a35ea3a0c3270e811d5628a86df15591d3629c85ef0b65018e3c580630b5d147e28f8f2a8e8b1d14199474b865227ba3a3cb0d15e62c4c58790e10dbd1d163279169064e040c3a0c9ed0e5f27dc4f7837b13fa1cb628a86df13f11cae2df85c316491ca604a84088cdf0e347ca848e8a2b199c3378515064227fa38ec3e1003a45b4275466f8cde0cca38bc0130da2451c016470f8c7618d427385a50d011c36327846509c60ccc7fd86b90b4a0c6c320470b8c9e1902384c7030c811c1e32784d50df51c0e00987b48df7004c758851f0d0119be28a8335138a0c8428a45d38026083c6c4853f0dad145633689d9156619bc48483270b2a25ac55885151546174c55484e31de60ccc2e48aa5065e13ec087878b02b2411a2e9c66d0a2a2a8c4848ab31d2e16542c98669155e19ac553850d0df60a8426b45158cda2764484832712d616545588ab31d2e12e43348aaf0cd62a9c232832909aa174c554840f1772145237dc66d1556143423b8aa10a2a114c1c7837b17d9168e327910703cd0c3632b81ed0d020cbc2e4830d0c5e168a1bfc37f040e374237bc58d0b0e07e237acc2f02b205446058c190de304140a246efa206051211fc23f17f91bb61dc8e008b9f14bc3a0443f82a23092064c45d07e5031e1dc8dd2818b098421f40b786f214a4817905f200d019e2fe868080cb18fc24740638b9213ea02fc5b50c1e172c2e7805e80c3170c29490b0803f13141ce8c7b02a635ca009c0131f921954031806507ea1ff451a89b305fe0b543ef8e970fd23bcc26a87c70b2a164c2c687ef0fea1f9c3f587db0fc6117432686430b7a14a433683791dc9004e3fb8061100a032406380670f9616542c9858d0c02200c00f88011de617443fd84c5073a004c26a8e6680c33a5c3e585950b2616343fb8801003e3bcc26a87fb073a004a00fc7f70192031405b84571fa63f1a009c7f70ffe019c0318061003e004c1ca87f906f231bc0a98d6a8dcb350c60c86e382a230ba01ac5b500691b8631d8bb88dbf190c82a46b182ce1d12352c5ab0b620acc8b745158a2a2a8421b8ab08a2b10cc21c8aba87334544199424b8b7e32c2111cf0f190506367b583990b4106260c4818d031634320c4c0010312332a0a5c0852045039628a86a5145d01c63588cb48093092c0248071017646a40f785870445020628980e480ff02fc0a5407b80fe01ec0408cd686ab39dc247405f86aa017a210cec51c55017e02f84211e091b6e1a5834f1ab51b5e32086d188e611c4016422d995a08b465783f71ae904c608581308a3f1a1429083c30a3d1b1e2df837721791b165ce8b8309ee2eba361c39d103d1afe44381d116391ade73985ac8d6b054c0a68c088d6733c40ad8c168d630d2c1978349104a4062208d01d174d04ee70b822705f5039620880e502761ca218dc1c306363442357caeb16720de45a346ad91a6232c1bc88c68d4b290c27f8a228d4737dc5cf46a189e613c4584469d80c2011c8c442f385e60b1a34dc69b1a2e347c3048d1c8d372fd40004695838a050a348cd11022603141ee90fc8d1701fc03d8cd48cff0dec85290ae8cf710247f484048ceb12f475a870f078919462df87a48bff14a47f140e3a30218ec61940df8bc61a0206ec323064e0cac76a80df1de603742ff80e313d2290451b8a1d0c67074426486ca83e307c485a8a1481c7184467484b90396038c4f089df13b6276421c8fdd1879038e0e5863301c619442c988e70d96238a071c6430b7a1eac30186cd01c5194651886cb142d18ce31989f28c2319ac33689de81c728bc0718ed08bff0c9c06f832b0bfe0c8c424885b0cda20bc42b859310963b5442a884f0c860de482a40df864e0cac06f8595105d037e193832301be165446e40df81ba0c9c06f81670b2a239a06fc5ff1de6037419583270646037c30841158bc6138a06fc1df0ca6045432881d501be361476a81f1899a13244f740df8ca6045432881d503be12e4268812d19ee07c406f84f30cea212c427885d08be138c2f180590b1e210c7c4467583aa077c0968cf701be177c08d8633143e138c2f180590cea163c50b46758b922f2c5e483ab105221a450083cb0c2a0c02328c9e110a628bc0ef81cb0ca212e426886cb142919464fa8d851daa132c50a46119de6037419583270ca218440e588528c23163c76a861103a22144425884f098e1d1a308ca3b1462) (ReplayFast.packedGroup 6 0x105419986e9065e06cc7c7831082e30c9c4fe405f9d2e12e4081804100c6063400683530a2a088c8b3877f0f561cfc3c5873904be05c41628e851af60a94218843d0b92074428981c91d863cac43d87c3065e3f3c1b78eb7110a208c02f849c82e30d4c0068063031a040c0208e970446459c12f84b9045e145441e81d1203e0a9430488c70b1a260c36f837306fa05c212fc51512fe35ec2e48f2b09ad08be8b38b17110226040e882c50549088e020800d064e0ffc4f88353001a018c08180411d2e12e413b832713ee16f418785150f561ce47e7836f0a2a212c80f84311d6e1014271912b11be0f642c685fc8083097c00680630082088c19489f0844711ac1508f971e56168c89583330bfa15cc2b582228083040c1a9818d00c60cac8b3800d045e3a5c25c845d0a2a30a4730804106e61c8c0b8c36f06a614548b3879b0ed61e943bb877f0f160fbc26c8e9d1af610c475b86ad130a16340b891551306098c38d86d30e0a0dfa117c32b22ce145458b8981058a3a143d286710f5610c437987770dd61ce41178b0305423e5c795912b164617f4130830c845f0cac4c084bb1f9e0dbc75b840d1646022c13082808207018c006864f09c61bec2e484d3045e040c583825f110e072c08d8ea50e6e1cec3be86cf0322059427583cb07c21684597425f865227f20ccc3e109d5040e006818d00c608bc3278685065e1bec26984b906a614542de8103033221ec08687a50de60e6a0ccc5bd0c9e1bec25c8199064e117428a810d1095066622e85bd0c9e1bec25c84e30b9214546148d7b023620f2081c00d00c608bc32786fb09a60d4c19489f108ba16f432786fb0972138c89585150b923ac43bf8e9d1cc21e2c218836f0206148c0eb8198845f004c3278685065e1bec26984b909c617248958eb10a2a2c94581825f08ba0434440832b1302043c0e3852321ba0cf4539417fa11e12da06ac03f09d5018e0c6800d06a6145406a806315f62bbc141872b02fe2c743cc87690e6a0a5c583859f099244c473089fd023233bc23c417f95de0c0425c84d3160e117484987370ed6126460282bc80c703542de818d001a0d4c28a84e30b920b043bf878b00c62b840bf8af480c73f6c06a84e30b920d4c2de85151af60dac03185bd0a2a1e643b4837b045e39821b5c5150b7a35ec3cc8735212625dc28a85bd0f321cd4849836a8583138c2e485bd0a2a0c0425c84d305821dfc3c589ef064e13ec4bc42c186660cbc2de85150f4a1bcc1cd8e6106f60b04571439b88b618c47c584e8858314543cc873508ba424c614811b058227b206ac00d06a62bdc28a8ae90e562c943bf878b09c6172406a817f162d0356574872b0a2a0c0425c84d31606117408680d513ed0c3e4bf832713e9066675b85fd07b2433c2038199007d0c0637d839b0c6e41e2160c32910ed097e2da916716460f843878bb909d6007431b832b22da1a120c6c30f031908be31690ae831b2aac558835303190206101811918cd0036040816b04be0b0400689d913e6212c31989f4801b097c160800d0102165418783cd12360d4c117858b06022c64319888286030b5c3278515064e138c2f1861502d24334180918e879b165448d88330c6629c2187c59512110b06009864f001a020422585eb09c644ac19990a7051e178c19e81a31f190a3e32783330bea429a12fc08103a70ca40c9c59511bd05be31c863d05b605bc75d8fc482d317142db89848103020457d89ef15ee16f41a9832712f214543bf8d7b0dfa1724761832f2252072c0b44081801a0d4c0c9825f010227f48b3877b12ad02061a9825f13e60d4c12f89fd06a6097c4fb83ef06a60a3c0b385bd08be14543cd87a50f560f5434c87430de61b340e984e3066617241978e9d0c1e0c4414987dd0102046c768428f8656212a12fc32704be2c34589897d058a16f428a832910fa35ec2e48ec3065e072c1d4425f84be0a3c4c385c514ee3b2c25c845f0a2a1e6c1f9876b0232319c10190c31a8e0af6597917f16550a3e2de85150f361e943b587430de60a3c0b381d30796138c19985c9065e3a7418784310c5e0c042a4428f8a2a16f419487631079097e28a8b251302459c3b1422f910218cc58b419395562ac40c6c9d90b7a1454193876312d5039e3cd8699058235ec79d8feb040d003600680e70b2a2452073c00d01ce05ae2ca891682d30ca443c40e7801a0d4c073811502d20dec328416986f6170c0b5872d0b162ca2073cf83161a2c8408a8b230a5e138c1e685b90a2a161206ac3291101018e57180dd12ed00360318d95031a2b945508aed15c22ba41a9800d0dee21a2006c51515de1eac366879b0d321df43b58ae9101a202c57585cb0dbe0b042218dd101aa00dc74e860f06e60df44bb8203079e097c13182bd01ce0a3c0b4808b001a0204195819310ed06360318353031a08bc57990e10ca321a4588422f831a08bc1e6884c86d341bc57a422f831a018c6ca8af9215a117c28a8fdb1cc106360318d95031a0d4c57b8b23161a0f3422f8b250a2a194468586f30eee059c06a8881045e2c820c6caaf15562a8c553816b86f60f34391818c82d305a40b5868c845f0c34130832b1301040e00986571efa099c34285c90572418c353406380c60da4081806306d218ec117835315d22bbc2de85150b5617246bd897706d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1112397c00d164d1a4e23390d684e319ac138405d80ba1a4a2e7c5c3229514b632685ce86e30dc429685488e5b072c0ea88a68e57013468a471f8d720f9c06681331ff50c6e31f831b09d10e5e02a839689df0334277471b8c820d7c24383908e0b18fc2348467052e0bb237dc50b0b8a258a37bc37914f501fe060807e8de718fc86b82db03a6057415f46eb8a4617d62fa86848dd3226c752889e8dcf051c8a9846909191b6632b86fa8a5f219429746d78c7618f431a8117038a1a12368ca63153d1afe3368669122102b605684f320791aee1bd8f5c8ad318d42b446ad870a00b218dc31b0d0909960e88de882e709940b981e68d4f11bc12f46a38cda19a456e468f9fbe28da346c3751695194619083408b4307bc12045578aae16822b4c63b0ad21a02318c1090255044608882fc860f18f4183462f80e63e4479545ed867617b47d344f98f6613e230cc6670cd22eca2f5c5350a6e074a005c6350c7a18ec1838105028a032c0e2800a8bb30f6429145b99c9e43ec2d645b7827e0c1a005c5370482002a2d1c1cb115116862418640889f0e341614449889e1124068459f9d7a04222c2c65b067a1a122bbc66d1cc115c675e8ecc8abb19b489d8f5a844300ac00d8220889719b42254249813e0922297c6a31715147e01583e48a2707fc2d744ef990a13068b18ffa89331194320428f80360a3a0e9c1270931025620484e7012a0dfa054c2df201a074c05444bb8d1e0342028c40500a21022251d17b0919014e029848e893b199c8484499824200b2086c45d021911c62df8726889719a456b43f5895e442a1e6c33109ee34f21b4c2a50c810c461b48ae0861b10ac27984ff160107f613084a282d705ac8b38b248327296453c416983fa09ca08ac6431a5100de6aa8576801b003401b864f061a0fd408a846503d2064c19b88df1d960b5c2688c670b1604840a28306822b003401b83f5079a0c44186819311be3b2c19484b909a204540b486430a2a247448d89191af241da1fac30d11ed0c4648f830d8b2a00da0c9c037064e064a0f4c33303863fea0d1c30d05d9039e8bc8682806f00dc74b4043824e048423183108083319c10a820f02ca123201bc037212e0c844e24037801a13542688037097214541fa864300821afc5838b1d13fa24942c6832702d63ca427880e716250106006803708e2190c32785150b7a112c0e8901f1e521dfc37e875b09c60ccc0d18d7b0932010c46f80410b1a039e38682a8808716f428a86430efe1e643b48771001a0b5c1fb832712f6260c294864d0dbe37442b2804303d2039a24cc1e703863fec53684f114dd112e2de86430a2a2aa40e58a7113ea0c9c225897e88e3190c28a886f110e15c42de886110960c9c225883c87eb003426a84d1006e0fd428a8aab164a220458b8a7303a227dc48f82d7064e26048b382c508962f3412b825118ce04841ab444b858a0ea48058d7a88874594291443d8a4645940f344218c824334241840487eb003401b83f484ab02ec12a43f78aea15ac7bd43f589aa077a1f8c1bd02910f6605e80cd03b50f5638185b2879f08b40a9823f847e30041f883f717fd09968888684839319641324037864a0ca44fe8fdb06520f344fa81d50656255c3f0800d039227642de86430c9e145439389ed1daa237c4f8858d13f20f3c232871f07aa016413085cb006e41a427d43d5989a0f840ba87030d490f3e4fa851513e613c47e842a98552138a087c64f09c644ac08781e6879b00341e1c4d51d2d089e74082270d110d560e284b6821f03342fe404193e227cc020884a801b043c0c9800c8027004c1aa414b8026052a1cdc0130dad0dfe00986d086fb004c21040538026014a1b9c01307850a460098290835f004c0d7436b80263f32188c0131ff105860098160861f004c77b430d8026363a004c01300110c060098b428587004c36c42c18026443a15fc01321f90af600990dc854b004c876429780263622147c01309810a06009861884bf004c74340d180260342016c013005905960098e76808307448a7400d801a010419089ee8083043c4fe8041021e0a0412f884b0a2a0d4c2de87ab0e72072c08d8c3f02ca27d42648eaf021a27cc22d84e885030034140832113f90a06020835304be043c77985150b7a1eac39c884b02363a944f842778026193c269851e84bf043c4fb42238a7e428a0e9c1c105f9068e2e486090d120cbc1a8416b8b8a16f44c3410f86420032020c325001b00340b58040801b074c020800d021e088c0e98041001a0d4c12f81a30b2a09dc2c58919050216dc49142818a2a12ec22e8c290232248c490852b0c9a1e5c46f82d505da080c86142778b2a24720d1c0130c9e17ac342912b1f0609dc274826308e211cc22590a7051e39fc0df8595034610341fa86bb072909de0e1817d08e61762131c4e921d213aa12fc04100be0032117c37b10ed088e0208595123d074e0e9804083930ca44fb418d8cb61bea0b8d08f09dd043e7c181038cb21572031c6a90d01017e2f186810e1e1b9c31b865b1f8a1d24274404180822bec57b85bd0c9e138c34285c9065e017c43c81cb13de0c9c087897880bf1d2c020c06307de06341a985150206010402f8817102a2c9458e86bf110e05c44c385c50efe1e9433886fd1d2e1bcc36784b91b320a9479482c3057e) (q (ReplayFast.packedGroup 6 0x1de45b9420d96c22d9c2e88b64841318fc3e840038412000c106478796662c4c58e878715f5262e10b81dc88f31e6c60e8e610ed611e24c3c53f1093069c42449858626033c428484d817602f430045a78bf21c0c2d380c1109921ee29f887a93070ab4167497f84b214c2130c64304c125f652e8a8a92cb16542c6885090d32dcc5b68b70902f199c77f40ad815a205a357c55110d237441bd86ae8d7714544b2886114e610dc35d8a6886db0f8c1b6497b8c86189c5b4905516dd25e65bf905516f9233628588cd12da064c368847f8c860de4602876d0ed21ce423f862b0f311df66e4834f1c5906c62dd8adf0f321e6c3b9877d0e8a2c845918aab130206c45924977a1863aa443f881106f214a45b4497597ca0d4c5da83c117c11d8e321879921863aa43b490ad0ec525b6542833114b525ae37d88ef0da122e6710898084c319145ef826116c514ae0c790c31021063e32187990ed221fc6a3852b11722e843b1818f169922ee322877717c509f62fc87b100b637cc709827d19c51bde0c9850b0da222ec37b48758c6a21ea046c6670cda2efc43a8abd011a25d23f1c5b10fc616aa4afc1dd05821a924acc1df0c861cb45e749578cce19b4533493383be199c4578bd09247032c05c8608922318ec8cb816491df14a443f40d98e5a14bc5c28b9501b22e7a46bcdc902a235a2466c5bd0b8629fa37bc5290a9217fc37b48bb8ed6344a0b1c1631aca054c63548ad915a058e0ab8163182d22b672a8c6b07763932455c81d02a600f2454cea90a15229e6b181511b85228e09b80ab1ace05446e3488f8176091a3f9c7f318d521661a0819305b30b640af8151182d0b666a0815318590afe16c82bf034e216243fc643210921f61d68f6919fe033c289487ba1fe16aa43bc663008921ce06580b9059d21be1a0818b0b3614c236dcc6b07723932304c2cf232108162ba85ac8373385c12e4137826e054436d41379b6637243048dc280bb077c368850b0326258c01e8151040a190c0dc805d0756414c09b8b3e90db2a4c5468e71151116ce1d8910d0b6521a62a88d4706f62d3a432c3e30d71217e32c8f2c8c6717042de8971132a269c4d68633108121764228973133626c431989a890b318f442482be90af19ac3368ac890a719ac3368ace90a309b43f543558c7218fc1aa441b8c92106a427d19706f9213629f87e11d5a1802424c3df0b6120f6321864516c920ae5b28ea3172520963368ada9047208c2e085bf0b7a2632411c8231372171c5a548238b8617144c840ad815a2e5c2788b86902f02b45d24815983a2d7a409c5c10b8a22d45ce8ad916ca18cc5c9481196462ca45978f0716610f4e1e98038901f022404183cf101d20361e78b3690172b9c57a468d8d1a2d9233fc9bd133219fc4c7480986ee0de44c44411973a0de45af40c5973a104456989b1018a2e9a371c7dd0dc5201e49a84f312652016741870281df03bc2054437886e29da401cee9096d2006244912e8fe739541df8e468adb15b44b446a7a0fe428c35345318a621fcc1dc83bf1c9514c67228c63077639020c5c81f17e60ee465b80010a62062c67d47ff9f520c4a3fecd2f1a660ee469a47fb883e105463c47f9877e0eec71747f7981a30423facd39210634c2298cd0707723422005c53100151fce63283b518d11fc68b283d48fdf15d412e45b39d4e16ca3edcea71bd6303a21bca69086e29c23dfcd6f0fb61efa0d9c1b3036e304a371cc350dc605443dfcdcb18351ec63df87b086bb0f3c53442b3871e0e541ae8fef0a7e16c4159832104d90f5622a8429061e030c1ea45b39bd616ca3f5c0070b591fa663a8fe118f91f9e37b8a7c8fc70acc13647e18b5a16bc04487028faf015431847c780aa0e523e2c8d311ae20b43e388ca8857204c40788070fae1f144048810806700cc21546ed8052006c09546cb92da262c41f86cb13111a866218c47076a3102215c6ed189d0c36186842b0d422c7a376cc49076a312a019c033077e0eec6ff40338dda3812018c033006200023efcc5b076a31723dfcb2d0f7d1f760a987db1add1b8e3718d6e8fb70efc1dc8d70839b10e430940af963a2ccc4438b07164a073427b86431e5102ae05780aa8fa318f41b647cf9bd6138a3e5d1510d091f1e08d87c284c32b0413089948f870de48528f4c8f7f412459946978b961a5a055cb81175213fc05540af96f202bc055479397462e041ce8b1c8c271e4c30942698c8609a23decb0515f22cc46938b1a853b015414e802902551ed656f905315211ece322879b0ed60de42a4862d1cc11ec68018b308f4710d43d147af886a0dd433a47a7823619fe294867e8f470dd41ce867487cf161432d90970d02035421683e704c61e86014817c8f3f22d40b38b928f3b0f7415247978b821e462e88d7a86930d24307444d9e2e027422685248f1f0adc341406580ca0bb23c2c2dd05b6156c1c1838b00591e064498899073a21e23bdc0b501820b3a3a3c1cb0e8d1dde59b843716b50b0e091811f05851d8e5b48b3b0bfe2be22cfc59f02551d5e44288ab21f2223a3aac4390069117e22f8b908e9710e45a245eb801a2bf21c3cc33070e17ac6f0474997620b144de474783aa22b23a2ca9b152e2a642968a8686b70d6c871431b8c720c6a3a1c5bd18091cfe32c8da48e6b19a402c44458052) (ReplayFast.packedGroup 6 0x77c1a081371a5605646e34137815621a42e089a2811b12e42cd81930a161b4437d8d471daa1db44be81df0e2a0e741e386bd2226052440f80b9013901be01a8217041e080c1908341064e0ca4229882300de2b7c139858d0bf204dc046838f0a562a6c5398a8f0e9210e453e83751c8902361908329064e00d410b806f05d6083c10a82e50b1a0234303839302ca0d7c331848c826f25ac285408da176114c2478c850026119c23484630306030c0f0842b07660964437406f864e00d410b8823065242ec2298215041e0bac101832106821634022805d09de023421b87990ed201a44bf8a730d5e29aa034c87d06ce14fc2d9405d9222123a022c39322be0b0429f8984806b0174741804505da18f43c2806f008a0bb402e8e830de616342fc86390c7e0c84193816915be0b7416d8341065216ec09b82610cca12e424b80690daa096c12982bb061e0dbc0258f750d220b0465a84090f321dfc21887110f160f244428887006a220a187c40d081646cc07a830e892f0114176863900ba3a0c379806f0b1a0c8419382dd05b62b7c09b89230682050c3594137a05604da037c04505da0b6c31e805d1d060c9c1948321057e01bc2c683a7930621442d69119037101be36a804b00de0f6a15bc7b31135053e2de85c51089031683e840a814b1dfc1f9878b0b3a18343bc4045814a0adc02e83270652164c37684d722a6077c3e382cf0089029615b858d05ce01741908341064e0ca41c381270242077c8a980c50b76053c05282d8829f1b543d68e99059e102405c80bd0702121c09981fa814b142c321819312fa131436885f922a6077c0228489090a198c32083d70dc610fc8d981331ff6029405586770b9622bc3da40c5a2a6077c74183410e0603140a7893312b20e9c36a87ad04b60b3c204836f09120f2c1f085111b6e29c443684c512f10e9e0ef83a6829f454c0c9897d0a161b4437d84c5073a0e9c03482cf06de053c60243a7808a09742448371a232028215bc58d05ce0174193832906423b542c9865304561bb411982b70a861904318846b0e550ade16786ed224a08cc0bf82b6859f1b543d6840c856f248c401417f9d0618ec0d78851009a02ec1ed41378326142c4b686fb0f65031673988050fc20adc3f540a19d9e0b3c07d840c80bb0c9c19483210b261634050805d05da18fc31c82db05ba199406284d710462b7c1a084530dee10dc3bf875b0cca077c0bf8137049f248c0a18c02826f077c25c83410daa3f9465a813682ff035c0bf824e826f077c2fc834110d61d5c34b877c818b17e42298341091e31dc79c90e3074e077c0a384e7049e300c7f288a30b36064c4be86c30da101762c680a1064e164c19081190ac6017446680c514ee1ef402d8a730f62125a062c329064216342c9811900ba23341c785630a3d028e29883b1075e033c05e802b0c1101762b1858d014217e419083410652077c8a9805d01461ec446b40a380ba0ca4193856322a6077c2c680a10bf2164c22983210682028c66f848b0a220dbc87180c5115a096c09b40a380ba0ca42b1915303be163405085f908a60c841a0880106e200ac38f83af014614c21b8c4850652200402e81270ac6454c0ef812105ce163405085f90b26114c19083410cc619044c8909f0a621ae4051c25b1145017619080a115be0c9c2c988230b1a142c36886430f321da4602836f19e60c9c2c988230642064c2c6850b0da2028456f83290c861e643b48c0506de049c2b1897d073a258c45987710c9a14a42b3822906e225ac1d584c50146454c0ef82e708a6121433181690c820f5c371868b04b6017453f456385ce02842c6859306523b5467489b30dda08cc2a1896881430c9c2c683210652259405082ed0c7e18e431e82db05ba199442880cb019e05f427487ff091e135a21bc643117620f2050c43701420ca4193859306a61aec53540a18b2610dc1c7832106520c9c2c689650142147e22983410a3e00a41d784d70592423228fc4d7059204ac02387f2886f0b9c1908329064e164c2c689650142114c1a081df22a6147c21b88a68a3f049c229851f0056150462283af0a62094c74c8201017602e405e884d03fe04cc7fd83e48a3f04840938255232e16cc42881d30176033c4328e990ffe14c212ac7030b4e021c3f040a18b36064c4be86d1073a147c176863d05b60b742d988510176032c12a80a102fa207a28fc19312fa1b441ce850b0a52190c32689631046114c08c88cd024e04840ef915312ae22cc3cc87710ed2158c60285c906de1f8404387030b563a9c3718e99017602e405e885102663fec28f4965864e1634190865306ce26cc176863f0c7a0b6c16e89650196050c25b49b38652164c190858d1daa13bc0ef8653064e08cc4d989b783ca011c095810b096d2056208881493670e3c22983410a62248c774885889df166c4b6811b11990e9e4db84ef202d0d9e67f887d06ce0e9c18941f7819e02f43f582cf03ee09724ccc14d1abd26466aa8ead21951ad61bf84e887730d2c1dc443f8772057c21f43b99b9e375c1dc8c3a8d671ad4359498f9ad2054c6364983909a260c30482b704b926363d6852490d302ac0568f070a5d1f4629485631a7e152a3a4cac116ce2d8c6b089948b3b21a4822904a8ac339247208e0f1c8638946fd859d0ac21d223bccb6f16d6))) (q (q (ReplayFast.packedGroup 6 0x3a0d3d1270765064e0c98c0902be34120c9c15b02b230b209bc879045e2202003c595000d03ee2e285bd136103ce079815902a233c2079cd05029a3502051c8130c662172046c065091e083c10a8910806b150412a400786420d0401a858d011a064c0038593007a17e43d880a31a5a3bcc07940a39de617e43d8832706520c841758055014a028c1c787c7089a069c13e40a38782028a052c4d5053900f62c98327064200f405286650c6e18e424680fa814b00f42c98327064213541c780a501f70bb410a81f4814b0c9c19483210c7e18e431e82db037100f617580a4800f0c84046858d006a0c9c2c9800705d6083c7798193068200f42fc87b11a5a03ce051814d1e7e35a201ec20304b2064c1a086b302d614540a480cb10a207845394007811a0c9c2c9816b0642064c2c6803506820ca4003803d0cca18e432382ed00b617e41a081930f622f9c28a8a731af62ac459981fd165d00f62fc87b11de613540518f3f007a08d2051cc6d131e056c8a98d2c800f0c9c190858d006a0ca405186650c720bb41db86650c6a18e41d381f70626001c2d680fb1c2e09ac2928e9304b9028e01a8ef3064202340c9858d06820c9c19484d501461b5479f803d05da18f416d8851019608c40478cb510c100f636a805b0466011c77c8e99017603cc1368ccd007a05446d640a3806a1354779808d0b1a0c9c194832101460bb431e82db074d028e0c983410466454c4918133026e0d9c05141378466216411884e90c762142051d1530dda064c1a082d91e2e0f6420683e506b902362c6803506420d04193808d0406083c10b80a3026e2b7c2dd82731de60e94130897703610a9e8bb85d9076107fe84f84e6826f028c04682e5042a085c107858d006a0c841a0832700d207d477983a5026e09641de830f0db504de1908341011a0c9c107858d00d2085c10a82e5014607d401a8ef3074a25fc7bb832106820234193820f0b1a01a410b821505ca028c0fa8329006a0bac77983a512fe147425c800f026e0d9a0f0c52710fd04de1d280690682444c0a481e110e6219c09b878106f2318c0ad8d2483eb3c740fa838e81470234175803509aa3392046c035064e0ca42c9808d01460bb431f82db05ba0fb41c781ff0daa012c74582c1081107fe19083270b1a164c01a8ef301460bb431f83ed074a0d040fdc2dd028e1aca0dcc6a510a2100403740a3806a163404685930652028c0b4c6ed0f8d028e1908ef321c60d0426a83c10dce028c0b140a58b260c9c19080a508560e3a052c32706520c8426a83c10cca18d429082310fd63a4c0dc40a38da2007c4be408d806a3bcc2c9858d06420d04193832903fe17e405182ed00ca18fc31c82dd074a19940b484b9028e029436a825304b610dc74d851d22820f6400d840d09d20ec40fd8561011a2ae41ba82a6886f0bb416e814700ca0e941a0843710ce0a9c08d8cf102a2341221bc2ed05ba051c03283a506820a9c1bc89991a490a9e2fc859d046b35a40a68d2c814b028c17682dd006a3bcc0a38321064e16342c98065074a0d0435940a3806a08d419083270b1a164c01a8ef3086e0e940ff8341014645dc052851d12ea0ef415381b0877b390463183bd1c8d0a9e2fc830f06f2167472d40a5806a148419383210682163401a8ef30652164c21b83a5014610c4173811903fe16ec56f84b904661bb413985431246098433186410212116c23a80d5079602920ffc0351de6164c2c6832106820c9c19481ff05da019431f863d05b60e9442880bb019644640ed808f054e1b5465a84e910d6219c18f837186e236f218fc379063e227444a84ff11250c7e1bc831e86e30d3c712431f913222743c0831e854f260c35b825c83ff00d42c9858d06420c9c19482e7086e07fc11ac7ad046907fe77983a50682028c1b884970b5e385c0ff82a704b9125e4c184290a820c4a1b8c3411de60e940518007084a03ec31a85410cca248c28e8f6505b103ee2d683711c2e115407d825c86e316b470b837104b90e9628586d112da1bec4be85290749001e2d28007130510de26a8cf2846b3be4291400789c2001c11a82008857261c3e343c189120ede77c898c87671c14247436782c6147416c430f87820edc63241e18316147467041379b7e0d3c713408d86ee1f9a037c2310a45017605082cf04b900d61908327065200d410182eb041e085c10a806f1d060174139858d011a04dc0f0834104c217e42dd8adf153629cc3a48a8f098e1cb482941e18b762b7c4bb408d8d26004c0b28ed5075e0dbc24684b9011a0d044ac85bb15be1e6c3ba81e10e8a29ca0f0c34112b22b7c3cd876b0a9e37042948bb10afa1ed4408405d80de00d41728215042e083c175832706520c842c6805d03c23c740fac3950c6a21220f0c20303c214541a9816b14e61e6c3b58a771ba229d20f0c203026e01a41a0897f2366003c1ed8f610176213407d80f901ea2b440c088510316149c0f0887f10cd07860a7877d116222dc2e888b4826f064c28586d112da1bec6a3837911521db4333862b0e7211ec54a405d86420c9c01a820f00de163403482e5042a085c175820306820ca4488805d091a0dbc0468ed51772077c09b830f1266085c4ac81f503c10c3e31a88510176032c74a814910ed07860ef82170c82149c12c85490e5a34140ad8c2c826f) (ReplayFast.packedGroup 6 0x217c74b84b903be0e3c0068453049e080c85d825705ca03f411183ad040d093e1cd81df05da0b6c16e824e835f196410b8533131606bc29243c19daa000a1cdcef300050e5e32186452116225a1c9c0fd040d0e465b28b5b0eee225c5f5901e86db1ecc4bd434b885a1a02132c36d0059081e0c580c70882081c125c439086a222a11fc2350cd618a433685cf156d08d632187b31af63a744c48bad132505be411835d0f1605bc5ce8b4b116a09944dc416f8c1a35ec017c4391359000e001802f07ce05ba0dac71f1f3a1ae20b7c02f000605bc2ca8e970c9e0f5426b871f0d720b9c7ce416f805e164c2ca8e970c9e0f5426b8c8503d21302017c00302de077c01782d70cb606d42c985951d2e1f3c28f845304a6039c00684d7091208dc17986e2836b00bc16b800318ce085c126851e805f05bc77e81b522a605bc0ef81270b26165474b864f0f9e114c0068489005e3a643714207869e0d2c63084fd0a6106d60b78efd02de077c3278399005e06d40f5c259180506d63278595064e0bb416d824700ca3f9c12e81b389fa0cca0b7c0030b260f0c327816f05ae147c11b824d00520bb20b7c64f0b2a0f520acc7f50d362ae433f87c3131100a637684ee800700a477e800305ae18e4193816f07a901ae0ac814d1a9100a6001831b005100be05c81e68053000c173800305b618f431c863f064e158c17286a50b5a01942f88fa880070c9c01481b5046a08fc08c918304661bb41cb85951d2e193c3e784d70ad23ac403584e30c62190434e83330b9200bc10a845b1d760f542c283f50de2094426b858509d60f2c28684b9001a208c26c8673000610c428e81b303d60a0c6a186f483d72d2c5b288b50d1a26e40e58f48836718343c586990366190c3908cbb0d8e1e6c3368ab483671ccc390847d132a2cdc1fd889680071f7440e87e903661a843fd85070ea21b4c0018207101207ac629423f80520bb410782150c9e15a4758839a846b085c4c5912f05d906d601481b50242049c3278234836b164c0148465228e0bb46428215072500a619380290232460c11f82330dda3a7c0da8391072e100432d85630c82149c74b87cf0b0a1bc417f8229049a094c12884b9001a208c1e084b90cb6092c32183cf08621a042e4860d01021e2a1e7c7bf079e05443ee881d0d95092e25c8ab910ae10d434085c904963a743c686450c3e1dcc2b28b60879f1b8c1e783d907c9100611f80290dda0c9c11981b50c9e3a5c26b83d58bea10f21e0c3b3050615243b686cd0e7212043748ac516b2072c76843b3885622d20fec66b0cda18ac42b8ab703fa2afa11fc0290242049c2c9823f0cb611641e0835701be008c04380b5017e26440ed86f104a6003430383d50dc508fe014812702423a5c32784850c821c0c0fac819066500a619382ed0406085c10a90bb0802196c06f854107663b2c3e78259049a12e40fa800d06ae0fd40148527047e19ac336885710e22b2c55b87a7157d08fe26b8823047d1106452889b1122110445a442b95b22d948968b92847f12e443f8ab9047e062c450889708562d4211fc3d90a3a0f943fa815b047d0ece20082ed042e09341ab802122be0eca200c2ed04b210042ca8e970c9e135c2c8859b8bea300a200c2ed04b20f0c0ef83991805045e1768215041e0c9c3828117080105c632c846b03ce1a1425b81c302e10b1e36b81e6800332dc8ba8000848f091c163878e8b2305240de844287230e444c5456384da3aec2f986888ac345a482e86828a8306040e186848a573454026800f013a101405e906483ef0b5c10b8c67131614cc38d865b00aa164477d8329225e08041c281d30ffe02f474c81f686bf0d7c7eb41af80aa14cc77d8f211d6606bc4af45258cb20bb431f83ff0d4a217c7d44521a2020bea1f6c12702420fb228fc65b06ae144675e83f48a173dcc84f807289f701fc1bf83e289df150c82144e1842a083c16b8661109e0bfc17d853f027e01fc14b42c18726457c160887a86db0dfc1b6442b86ea0de4446426b85ae0ca417f8f25085508066338121024e1c0c16b8329064211948a381d3046e080413583e305f2035c7fd44c78c760f8c89084c581ae13a225fc025072a449a24bc703109200b20f2ce171d76445c0f282f887c72edc2744291805a0f8c148448d824e04841e041b58bc606d406f861d0c6a445c7e241b581be06d443a4487817e01fc8cb8145224110ae16b82fb18ce0c8478f842a88b3196c19d8f1a889b083c1bf9147052d10de333866d0c562af40fe8ac688570bfc0f2c1e504b91006381802d1f3a16ac2d885f304d90fb61f68543005a1904243912683471c1400986411d7a068a1f6c3811f3a00421e0c65b077b1c0c3208f7b046e059211ac7e504690ede16b834707c20bb410786e10fc50e9e2de85c5137d0a7623e889916ae2b0c67e8b5c81031d9c399877f0c5219b442b854b01020a721d2c96f132e43bc4ce436786fe2ee2105c14f0b7a17140b389a881ab42542c28df50676082c06a435d90461dfa189c3130b7a17144b9431392e2170456c430f973a17044d6406b826601ac221429d8cd618ac23e8abe84fb17044b342618e1e2ee438e90c08323072c0c842358e061262063cc35184e0efc063422f88b213ea0fec37b20c242ba086c4bf0219078624481688373199c3d941b1809a)) (q (ReplayFast.packedGroup 6 0x45c31f863d05b60b9c17286a501120f842b086f3022616b426b85c90be617d4199833f1246148c36a843102de06d40f586431d3a1ecc54141eb90ae0ecc74e8645150106d60da85bd029e17141d3881f073a26820dac27d0765045e00385950006164c08b8015224e3a0c1e18394822f001c3278e970b2a000c0da84d7022e04840938485100a190208bc0071d2e135c1cc864f00061c1408b8bb90a8106d6003864f0006164c1e1826103d60bac11582331d3e06d4320840b0b4a138a0f5c0070c9e17d41cc81eb05d9060615e84088283001c33082d70006319c13582370a16167c37680550e5501a611986610256041417e834500d20502038c0070cc20b5c6338071041e0854427863b04aa17840c08201827a3f2a0ffc23707d900461be802d092e427c1b0801083fb0cbc89441f786be156a0f2c5e106f906d636a8ecf009a0974447809c83470a841ee846b0a8641fa0b8c4cd0c49000e1948002809301242908e98826f1964199835503cd029e32a824d2215011621a874a80070c84001403589ce427c3204003806a000c00382d70caa029c0228137020608e40acc46b07c6143c64040a78006001c32a8593006a0b5c0b880a7036a056410a859e82b300d400180070caa0b5c0b880a7036a16542c9826b046e08e476586ed09ae150c3208159013e44cc22186ee82e3000c01a817105d6068c00386550b2a0c9c1358239098e01aa0d1c00708ca1f948a38121052e08020b8c0350006029e00382d70caa319c1078215049a029c26282fe827f1cbc0c588b6826f001c16b8f7308d6319c107821703fe01c60038e6318ce0854107866105ae13842e98239027e13ec64040458006001c330803505ae1f940228121024e01c40da4045800e011403740fd873a1f42053c37f00fe43da038c7e5000e113410040358006001c01a866100e2029c081823301fa164c376854307d616547798453064e208c8c18119071e2b4416b8ecb1c6612e4256825308b60fcc2ce880d12f6190c3b1854702e1040e00382eb04d503f605382eb014e01c401a8003000e1bb41198ef30b2a0c9c2c9918302321984568826b03ca08e4035887d1d96149c25c825301fa16bc1f280cd068a040c321864512b20e5c61b8d4a8207114c4118119071e0d743d5879b0f161ce43b5810303460a0c103805b026e39d20d1c7ab0e72077c229838f0e5a20ac55c80c70e4e2c5a07ec52708a60e3c2e48f9102e2190c07e835282e3114c411838f06ba1eac3cd875b0e721dac081817105063a7411f8137862204dc61e90e082e3114c1c7872d10562ae407e8cc1162d040e60e85490721029e0388593071e000c00380350cc22b4419382d718ce080c10a85951de6029c76589b503be114c25c824d04b21d8c17f82fb0e5a12ac1978d4b018e20441a988b9164101c676a803480df0b5c633820f042e08540d140358006001c01a806f00e200a632a859305ae08cc01440718006001c32a806f05ae048488582370452049c01a83270b2a164c5a48ad11d962644129848909aa114c0ef80710e5a190c2be88af0efe1dc41b185a280e317e4063830d0f623792037c0350006001c16b8c67041e085c10a85950caa3b2c12682ff05f6440403f81c503460d14067845500de135a01ac10305d6000c0038327020601c416b80350032006c0f285951d96195426b826b047205c48b286f1223d05c60b885af0bb20f920b8c5d90c0100d60018007020601c416b83270b2a3b2c32a826b047201ac01a810509ae0bf40acd0f108860d12081c003000e0b5c6338215014f195412682ff05f60a1c0e28345019e0ae43f080a70b5d01c62ca8070811b13fc40b40718006011409380070242121c381800705ae0c9c035865507e901ae11b823910a10116003832703ee319c1078215011a0b040224003864e16540018659073601c44da85931d2e3b54006838f08a612e403582d702062b340ac859f04661bb4023854312d2081a0acc07100063a5c2c98ed500d6040c1f48acd073612e4229838f001a26d40ac8c6680d7000c76a859300e219640b8806b05d6167c11981ad808e07f20b8c65902e2063e3a0833280d70e6c0018e970972114c76a8593071e003403889b5159a0fa40358159840642ec0c780fd83be2ae439683b3086a06b46e6406b80061964038839b044e164c76a82ed05b607f478c825b07d22b3474b84b908a60e3c00689b501fa01ac3fa81591572172411f40fd959a0ecc141836c80d7077c229806b0c86191407e406b85da0b7422987ab0e723a5c25c833304461a540354223887214041258435187a2cd20fec659035f248c0f3407180e2000c25a807105ae000c1cd81f71daa077c74b84b910be088c1d681af071e00342298c67040642ec12b825907fe09bc1c9407180060f0432c8e970972217c03886ed075a093c89a81af8dda0eb408c8003035e08d431481fc849f3d7c1994235800606bc1c7800d0736114c4118659136e081e0ef80c70e5a168c1d587b3111101c600183ff00e205be335866d14bd01c61cd81df00060f040d7845300e2190c322883d01fb0e5c3bb8bd680e3000c32c839b078206bc2a0885f1d2e12e40ef800d01fa3c6412d825905da18fc31e86a50ac20f942d6801b0b9217cc74c80b9067e208c038816f046a0ada07ec0030cb20e6c1e081af0a82) (ReplayFast.packedGroup 6 0x14a44dd404b8096321209bc629086d01be2a2806e824f12642104117810a12ea089c65f07ed025605a8094807b00f47b741038cda1b7a07dceb10e2d036e126858881b31e8484c40d58b8615ea037c37b06ee17aa035c06f00d502be7b9846b015d033634080db0a4502be17884b6814f18ec161848e814718ec183407188ca01c424c40a1837a0be204ed01b05620bea049c9ff14a228b45078e6f148502468b2817c81171a3c50e40818cda244a038cd1109d101be2e185c5119101ae46985c7125901a604180b50349018629981f680bb429c131404d8ac609ca024cefb04be0772020c023004a150a01ec00303e500e615e833b0d0900d62d7802f8be617c406840298b8216f4469401186f60182001c58d06520c84001400781f60c3a001c003005e004401a80290ca6093408140038b260044017800705ae00d40b483270052194c0818e1704721bb411985951de6000c0ac82cf028233a405091250fd605fc25c8069009a102c20683db07961694218910101462b440b4811900720d4c02d8e850f0d00e60518ad103be04f401c883d190e205201cc0a315a20274396820d1a960fcc2e8845e806b3b540144011805e001c16b8327005216547798593000601c4633820f042a15c47418010805f00bc17580291d2e3b540178233006a0c9c16b845904da000c2c986ed03c204640068595224a0b3c02e80a10072013401e403985ae068c206843104523a5c7798ed50146077c25c833309c60bcc2e48c8308b60104429883d10ba20746438038808318343c5878d0d921ccc0408773053a187c3108564807b40e409540398822350a01ac02f05d60c9c0148ed5005e08cc32985950b2600d40d6859e806b00a474b8ed5005e08cc32982470b2607842ca8035008e06ba01ac00300521654779811701760172017c0290b2a3bcc2c98003064e00bc16b8c6707fe09bc10782151d060794008402f8b2a043c0178215064e00a432985951de6000c4c382a10a823a0c14b82bf08de0b1c83f402f8b2a043c193802900060bb44c3885f075a04da014c321065200bc01c8035008200a401e40418caa0b5c1938593000604840ff910a806b00a401c86550b2a00bc0018e8300de00f2014c02f00720c9c32a82d7027616542c980031d9612e415384d5008217e40248119005202941198103006a0944129824d0b3e116c026840d081610c428e83cb00d61ec402d881d02be369c6d882791b7501ae2dd806b15be024c3d9859d10522dba035c5f915be16ec1f9859d01222d9c61b81cf0ef9012632a82d70b26319c1268511014d01062c980390b2a3b2c26a82d7005e147c06a824d0052319a01cc02f000e1654087402f805e00e4089803d89ae3b2a017c0030072044c32a859505ae3a0c0178121024e0ef2017c1130b2a000c01c8e83064e261c1d7802f0caa0b5c2c98c67034e01043828203041e085414b836f097219041b382010092149c12b824d15a20bec8808783068a033c15c84570b5e0f2c01e816b015e0c3443f81df0e5a26041628db8807b00f42a6876d0ec21d94568806b0156088c10e889f117e127c452406b95a23aaa01ec1df0e5a03646034039805e000c0898327130e19542ca82d70b263b2c1d7803d097213541db808b059e040c11c806b04a2149c01c805b019a2b44459878b029e2c4c4438afb225a2ac20a7ce750862103478b8522819b2aac5868881225a2bda01cc039023207ac899852308620274066837909021cdc39d876b0d9e1524189814f04160642066cb73158a0cc406641eb82320bf419790f10a4610c404e80cd06f2120439b87131a860f22066c64316e6266c5ac8b550b8a41d204ecad1012716f43218ceb0f661e941628e79074900e6568803902320ecc04e91330de2073c29180cd0862180409e8093041904f61dc877c813b2b4417e90f1068a0334291860108620244049c645012633ac06482c5133d024e18985c1225a269a048c20d087d022e0178113064e000c2ca85931d9613541db8ad1007a449c25c8655130e0ebc16b8c67040608541268259052e0bfc1fa82fb01ae04f4293910103b60274045816b06a621fc0b58b2513022c843c8813e8117062c01c814f0a961db439c808b11364354452408b863e3aaa01cc8b7112e22c442088b50c8a1e5a018c5c11af500be74b81eb09ae07ac089859505ae000c741848d0226165400181eb1d063a5c25c8593001a1f3c16b8459064e261c32a859918ce069c3828203042a095c1268259052e377c1b7864105fe080429380d7189a138c2e485f10b4a0344069802f03be00c410b8fff0e8d00c601c854d0ece1e2c3b687150d9a190c1f7820710a6022c218800f07920f14018879306b210641e982350dba1aac04980910b8a407a045c409011608d6429822310fe0c4c0a7820b0515088e07d887e840f16f4162860d0872190c4d289af0cd6463a017c1df0e5a081c01782179856056c681402f858a00bc4d3899f108225c435889ac840f2b645d5879f17060e746bf402f858a00ba0f5c00302260b5c22c83c31db6161415e8593001a1f3c32a8595064e07ac633822b059e0284206816f1e2e0d3c06341eb8006164c107821504ae0964159840d217206d6063834f02df31843fc87de82270c9c0894117813a0f6a089c003130e001c74b84b90b2600343e7864f0b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x19942c684d5016f190c05b866701c216f43bf878b0f6e16f40f2805913f2289c10e8a1881c3038402c40b794ae27fc52880b7143d03865158a1d149e092c4fe40af8b2a1954001902b16ea190c2a28fa300b203948398a431482288c2e6864b102d02b632a863b0c7e0fd2039c58d0b2a00440018073148602b451e40739cae190c03985bd015e0356333877f0f6e1e2c0f2813a815f27fc21c8735190d01ce52b8a2b0c8615147d18206805f07047fd40118caa1654001854500223a5c25c858d001a00bc7798ed5015e01cc06a85bd0c8603841bc8a1303462852070c7430dbe1db4335862b0e7228bc23d8a1281ab28741bc8a3716a2053c191832b13d244b442d407380e6293a057c58d00dd025e06a8a1d01c20a0c0ff4073943228cc2de90d080df19541508073066618bc67f80ae805f00442c68e970f9e05640ba83c3005e069404b8545001a19cc001810300de0de4500836f0072103407480eb01da06d2081c1a90dbe19ac5104097834a00440ba802f0b0a0f0c0ac858d0f9e15140068e97000637d484b85c9012e14a408185cf0361025e05d8261012e0f840c04103820606a44ee41b186f228020d2c54500220034001858d02ea0f0c50c837902b216f474b84b9212e289c4f2845d0aed05d60ac85bd0022151400680030c8605d40d281b1144628bc326839d0cd61e6c3ba8723073d06c674b84b90caa10e4211866b03aa1844207832312b506a62de839d013506960ba80111d2e135c0ac85bd0b1a1f3c32a817f0a8a003425c85950006190c0f4808b08a606941b78377190a014450286f103be10e42118bc702a22f620d2c5bd180a1db438a8761034a281487a8a2282eb05642de8545002200342c68e970caa16540018643147a05d40458a33034719ac21141758a8a003451e84390b7a12e432184531412108c1bb862917da107411d815b1789022e74b84d708ca16343e7865502fe000c0458c4d04760e241c081c103460a9417f817504a60b320acc545002200342c68e97097219542ca8003149e28ac0ac83c3035e287209cc39d0c9a14a460287650eda1cf43b7871502720e7c2b38e6d0546105c2ed843b1bd90566001859500223a5c25c8545001a19542c687cf149e2904515864302b206a451b81d50cd641da0d4c00314820e740a78a3703aa0c8c19589e903be1504413885a82b3000c2ca80111d2e1514006865502fe16343e78a4f09ae28ac1ce81e902b20dbc1bb8c8500a2283401a8eb703623d820acc4d708ca000c2a2800d0136170c5068c4d0382053c0ac832b1f2634440ef8c0304a60bfa04dc4b90c8615148c78c0517d21db411d87151786056c1e3408b8e1a01466428123023e1c0c13240118b2a014477980030b1a3b5404d808b01f627fc4fc8515002227b42e886490b7a190c11181f113ea1d0c0ea836f1d3a06a42188eb713e503ee2de8379099603ec3a1876d0e2a1d8411c8223148508e626581a58872069207dc20f14a1022e52089fd149e295c33383790996004450681d5054228dc311808a8137190c4f78a1f143a199c2de90d31429024e3338214811b199c36f40518caa1654001817f012619942c684b9049e01442de8255011a08e44f8408d8cce00442e885bd0c86043404680fb0e860dbc1bc89ed13e6026c42540fb8b7a088a04dcf61013603ea12ac9ff016f02dc516405194ae28ac22e89fd073a0de432486670a5211dc2a28011141a12c4760867505aa13fc2188a3707c20142127c4b914a2293c333821713f108e611183790e85083e33382168277081c51340ad849e27d2049c6550b2a000c04986650b1a13544f78a19143e287409d8a10812716342ca80030472024c056825500061654056820f049e290a107c0030b2a02b412b820f099a075451b8a2b229e3f0423042578c8628e43358a570b7a434a127ca2302762902056ca51147a02b433389f9099a07547e88a4e8473000c50c8a15143a284411c8a1e812716342ca800302d2093c049825593e227f44fa823913fd024e12a83ab0bfe0ddc333876d0e2a024a12ac64301aa283c5028a031cae081a127c64314a228f450486670b861e6c39289f90b8610cc1bb82af07f100463218010849719347a68d3f21110236325808c847f43dc11f4247a28a14b211fc2f9038213a211cc6430b7a07ca0d7c379035d08de1bb83a30bfd08d637f912884471d943b38e790f16079210ec45d097a210a107c439041d085e2de87b2835f0e743268fcf0e6e1dd40d78680827716f409d87750ee61eec3c681e4806b3d841f08eb701320a248d9803483d707ac3aa42158c9217443cd83d11985083e2de8643041b199c2e88e9c84173a9c213840a83cb17440f242078c9613dc33390812121080623c86290c56137c2a741ff8a52190c2a4918f0eda18ac82b41f38cce174427c41eba04214b20f2c3492049073e001832c82bb057401e41bd9f02319a054c65b066a02a2082d0b3020a442a0d7c5c9073d06b64928379127500e62c2865b0071069e16b8021017e01fc5fd41a59e960f220d1c165005a1c241c08fef07be37ac1044191810e17920bfc02705c208dc885417d8cba000c235858281f743ac07d416b9d6e201a0b4c3e10d71057e0b38e6882b316f42e2832312c1053e2de85c512c105063338824827b0374196402f8b0a196c01786808277) (ReplayFast.packedGroup 6 0x247426581b8810f07540558515124a249c46388b3010d02ae0428643099a02ac05bc1ad040224ea055c4cd03aa10e4207809788723d8c465402b8022001c02d82d70a8a00ac2cb811309c500ae1948d79010a077c16586430056252c41b88d1129a247416289c10cce38e46158ceb077e3aa2015c643065202146bc802b0a2a249449388c70efe021e16286fd06a20cc4190890880573b5404284cd1af2190c67c90c30eb643e40158519008210e4055812312a5016e003801100b6021c05b8096810f3b540088545010e003405b858b00222394476864d0e4603f205bc5c51181016e00880070a8a0c0c02d809783e2190c471808911bd016e0038ed5002223a472b801111e2151418188e919f21d6c0ea851b0872237a015c1d50a35001e32a80110a8a080c00386650972162c04b82d70642319c19481e101361344376823300b617b412082fb05fe00ac27185e30a85016e02d8119016e24d44a4847f123902de05b805b8a8a171402d806b0f8a20b446588c5068e44b446740b78dda3c4c08c8643016e145402d86710d9e35e4493883312120654198827f075102de0ef8d79016e02063338080816f190c82787b3190e24a42189125018d026e16b86550cca135c036c06d02420bdc769910a812f001c00888df010e025c76a88e304d2142402c4097800e021c04b80110caa162c47688c111be23a4332832511ca1f3c46e823711c2157c336839d0b8a0754321855d0136321c13c83bf01be089c62a40878022195446f88e90cca12e404388f2812f004432a88df11d2199425c808711e6425c1964087918217143218667040e021c76a88e4800f001c194801111d223c40ea88df118210e473a87950e0244a419783250666237419888f2800f001c74b84b90022080c32a8545001a165c05b82d70642319c78981e1051e025c26b8233014212d42b681c9067a0cec75d8fa520b202bc06880ef08a502de47488f103aa10e420788c0811b08cc036c06d1c6e40ec885406d85fa0bec03686f0800f00443218545000e0c84474830311e220bc479866711be133430140078022080c32a8545011a23a400382d718ce04647898665097207842cb828f012e135c2b680a1023a0ff405b840d015e04dc4058c1d15e9023600882030caa190c2a2808d05ae319c08c8f130cca12e40f08597051e025c26b856d014204741fe80b7081a02bc09b8d79124a11c448a40b7818a114a057c1df1af2031a050c65505fa0bec2b784ac812f074c17b842e811b190c2a2830311e220bc46e817111bd02261bc8200810f1ecc47140858b7a171446c40838caa009c12084ae80e7195412482f880d319540348241014203a2034c02705c201ca020c931093a24aa015c4a71e1d009607f8364802319542ca80110186030405f8083004a008400a8023000600ac77986650b1a3eb426a80690bfa010419180db1fe203a2020c545002200ac2c680030b2a008c0128021002a3eb432a866509aa01a402080b51d323bcc3bd822504ba021475880e708ea0bba042c011002a00ac2ca80030046163401280211f5a195433284d500d23bcc05b40698a8a00540128395004204bc05a80c1017e030c7798f871d32021c76d87f10276203c0a687be80571634008802b0b2a030c06085fd09c6165400880210006005405a8069065604a42a2802b1042030c0448083004a008c7d68457015e0e543e084070fea206c04689ec80d316340158011017e19542ca80c301820094010801500460214001809700d204bc7d68067015d025e00880c10b2a030c01585fd09c600ac2ca8011004a008400a802300063ac47418fad027a0b4c0578096827b00440108003002a04a40608595018600ac2fe8545004608943bd80b50112020c01280871f5a115c05783950f82101c3fa869b0fb102be01580110fca12cc057402b802202242ca80c301820084043800300560c8c62f832b0b5e16c4300863d02b204f41ab4159849a09440c8402b8b1a00442ca877b017e02d40f18655018603040448083004a005404280030a8a05640e780690cca2fdc11d840b10fa3a6422b802b036a00320acc0c30182022404388bd02b104ee05a80151d32030401080871db61fc409d880e82b318042d7414f85c6410209dc7fd0fed048e1f08bb909d618dc31d863f03821c7417e41038dde3af40a240fb9a1e056c61c402b8c02144c1f2802b0a7e2142074d0f31cf5012e091804a81cb135476540739cfe0bf2008c0030c8615142ca8655002201cc77980e51daa003470180fb01d201643348423142903ee50e80e984d20162072c01100e6163477985950006190c70180e501d2023428a89ff042a27e2046c64301f6287c8188a19011a08343cc8529076a0a7a074ce031482287430c84c90f6627f2072ced500e503863c587b703c901ce00886550b2a000c2a280731d2e02a425c858d001a03841e18fed01ca03a410b8a1081d3000c00880731d2e12e42c68545001a03841e180a91fda165432a80e501d216f4321824700b103a610b8a1881cb28ac50e81af149d0386039858d0a8a003400880a90caa000c32180e10b7a3fb42118a3d00b2091c51140e180061654008807301523a5c25c8a2b14821a8c07280e109e228da072c595002201cc2c68e970552135a070c6430a8a3e8c8394073802219542ca800300e6)) (q (ReplayFast.packedGroup 6 0x438c2024051845201f2025c6450e4600c2017c4f70a2e34ec82640278caa01c4017804b11d223c446085c111be009c76a85d5212e0222013c04b005e001c47588df0b0e23044748e9700e2135c01388f11d2e12e4154843911ce038c27888e4804f161c74b8533004e03ba025c02f00e21954003858d0b2603fc51d8a49001a012c76a80b7084619ac0288a310f5201bc225405183be1cb40968f891781012e0178593001a001c0388a4914761634512804b148a07ac02c404b805e3a5c26b80070b2601c407f80530b1a1f3c512865502fe292451d800d087212e403081e900a205a411d845322be0514058804b0e2d01864ae8a31058a13c40e640538b1a1f3c74b80070b2628940388a491476003421c84b903be1cb4082905304e22f545ec839d08a6022c5c8402f800e024c475802f1daa161c47485d511be230403888f111e610e42e0820d11d900be04988c100e223c4474802f0baa395c2e0808711e5007629980270caa442c0158e4f0b7201840ee801d1e4100be003809311d6161c038802f0126001c4758053012e029a071c5c1058a184a053c65500e2024c017800711d6029c077800711d6038c31f82e10916128c35640e391d2395c47888df0872001c47588f30056126407188e708a613cc73540a7889e029a077c6550196156c01583430c7e044a04bc8e91cae23c446f84391182170447986670342047c6f08453088a239c2798bef0df1014e32a853300a6032c33240538a66009c32a81dd0686025c0568052812f07bc2dc40278caa009c2dc84ae8127164c2c68071005e001c51d80ff064a03f2038c0070b2a163c475402f8126161c01780930b2623a2017c0ef11e620bc4788667118217040178ed50baa237c0f88602805f03bc41781d101de23c401781df0592135c5ed8096805f1954081802f08ca01c40518a348207395c41781df03a2040a038c655005e119403841138cde0a92081c8f30cce239c2798bdd1e5103be2c98093800e23ac51d858d000e03fc39681df020603bc76a80b7025a3e245e081130a06132450c809316c9044e42a8a490c0627da077c2df000e1cb40ef8655035604140898655000e03ba089c66717aa1454528839d170904165e98a45144a0e744fb4103800e03f407fc95d0b822922077d02b01dd03f652589f7149229144f184390662106a077cf290d8a414c3978b2103e62c0a073c5391c2e081206fc91f031620e206dc655095a0bf206ac38307160a92065c655018b0e34241838506d102de3228a16810b0a3c0e9405788c6057402b40738cbe0412011c33109e6057c0b385dc802339f488e4007800e008400a80230022151403980851f8606f2042ced500460b5c06080210caa069c885916b09c501ce00380110f91001e00386550cca135425c8ef300221514039858b00b6238c46f88ed11ca02141bc845d073a1934055c7370e621c4c39e83c702a61282042d02f11c901ce32a80070cca135477980110a8a165c05582d7010237d419384b90c860214194832100e602da040c6550ad615d41fa4073810201ca05bc93b119620d40e582c5121619b401883a90b920cbc8548caa8157001c32a86650a8a00442cb84d5097202dc478830311c6237c1bc820f11e637d419185ef0d7e02aa05bc0070caa19942a280110b2e135425c808511c6237c05b8df5212e17bc35f87b2816f237c04281b911e501ce3d98833021a246202dc32700b5001e03980070caa199406e84d681573984316811480e701cc1938006812f03544794073800e1954008854500e600344748323012e3b542c587cf0656077c4748e97097215140068d7911ca23b446e882f073a08dc470855f1862056c0a983051a12351447381e90de1025e3218545060623c4044c4230cda2372039c007012e0222038c0a300e2032c1f18072812f0c8c0088ed50caa162c479809711d2199425c88e511ba07541e640978c92192c4a14089802223cc00888e90a8a0c0c32a902b0022190c76a8087840e239202dc2d7065202341768041830e00ae8858ed70b420bf40658144800f001c02d8041005501ae190850e8083195433284b90b1600442a2804111a224744a485c50a52351c3b2876d0ede1ce4035893506f2120408d8329106d01ae2c5894905ae195476a893f0c9a0e742b38229221604840c382ec8083195433284b90b160044020806b0b8a231c46588d506f214a42a683290eda20b439c914c80d70754035851511de2482035d0c30c8601ac27185e3011224e2035c64319f2430c3ad851b0a3210c403582011d52199c49e406b8a8a0dbc1bc81f9127a05ac49c40418caa199425c80110c8615141948ed503be35e4020800d0a2a249c4638833123213dc2e285d680833b542c586550c0a0b5c008854500821714035829b11aa0e740d5809b0abe34240ad8c3080830b5c00880411daa195433284b90b16151467c90c30eb643e428d84310666138c19e85e3020624bc051812680833b5432a86650972162c3028011010e0ddc1b7864319f201043ad851b08620ed41df840d080a3de48ad8c30810f15443b586430f36430c33387d30faa251409c8950805700ac02d82d7000e00442a280871d2e003419084b909ae165c050832f012e252c49a890d06f219b47554097810a190c0ea80b7012e08d46d14087802202140438935129a) (ReplayFast.packedGroup 6 0xdaa014c3210006467c2b7857501ce013c0be8d148047002c00980070006162c0028ef30cc20b5c1908c670652010c39681df0cca3c4c48f822b0ada028401480c7056a15d48d98ff08027004c2c7800b06520c840028013064e000c015866105ae3bcc76a866503be3c4c37684b90046014417f812b095a12ac2878d7900aa14cc2958453018e245c4198909225a246a011c00b000a1984009802b06523b54376823300063c4c3328ef306420b5c04382411c6e02ec06780db1902115c1d685530a1e077c6bc80c7004500ae16b800305da084c10d802d06f9004e00286611daa19940098029800a198400582d705fe12e40038003126e0c8419480288027001433080131daa199425c80070016000c49b800505ae0c8419482331c6e3204014c06b1072243c896894680270014330800b05ae000c003832906420bb4193805704423bcc33281df1c7240dc00982ff01ae129c255803d009e037a009c0070016000c16b82ed1c720ca40028ef303be19843328321233e3b5c0278c8101ae12ac06f40058026162c0028587002500460fc86e4800b002c19480050016004c16b80811ef90016003800b0026197c16b8005023201cc0088327000624dc1908665028215bc07384b90c8216ec22d83f28023004c00582d700e608f40424005800e002c00180130cbe0b5c19082ed064e05040c3910b0ade467c0028641009e004401489368023197c78883370022001c07285790e5a077c07d852f027d004e00583290072002c01580030caa004c16b808c8047008c48e402b8caa00e400582d700060bb42aa802b07ea3b5c01a40138006039404d865505ae0bb4109821b0026155c3324041809e345201cc027001500be0018596804f0b5c001865500b601b416b800305da0c9c020401d8c6a028a005c02f003a037400e832b001601842c780e5003a009c47288ed11e2237c471839d00d2161403e8089010e03a419d804b0b0a00e4206840501323994068407d804e23b4472839d0c9a002c07288e30b1e23c432a866509720dbc2a98fcf0cea1cdc21a877509c644ac47085c90106035403e8229221501a601388e500160394471845d11da237c1ce864d105e1754030858f11e204b432a86650972007447986670ba2024c1b783750112238419180970432155404e809f065e38dc66183f50b6a0a940348058813f0c8c17e82f905c61e74120828d030608c4105881e813b239409a81c10cf213fc35a88e6812f156c0ee85270c7a028c1eb85f902da02740e08e1d1b2e34dc18585de812711741ce864d01563f3a005c0610b1e007406e86550cca0074030800b011214dc04980cb1e41024e00e80610016464c26b408b89b6138a000c001103e0ed40c48d83031232f468040879c6e43ec76140239066242448b89270046246a034c7db07be0822022c08b0671002e005802f8b0e0182005c02711da23c4005806911d207c446f843909ae239474b802f11e5002e01388ed11e2237c47484390caa018400e80871daa239472b802f11e63a5c022848f00161602016c63b0a6a198415285b70059022e3f483bb077e3972044c5370422156a043c63b204e0592034c0dd003901860458027803a0374013405399ba3b1c75140518cc2053a013c595004d011632d85530189009e2c98026806b04443204027804e001c5248a2501ca163450b80b7148a00d450380450f461cba022c0071492281c2df8088806b00741958007004e28940728a170b1a291432a8665097229240968f89006a292c39785850f9e00e41ce80871a6a0324305852319a2348201ac0070caa199425c8a2501ca285c22e8f8908fa1cc473c8a45016e2924044904d09fe28c40918fa2804f00741958593006a077c0038a3b1492289439684c3004e19cc2c684530e5e29143e78045073a374a01ac593003a001c51d8a250e5a130c0138a3b0e5a292400684390a361d743888a2503be3a5c26b858d07420ebc52281eb073a39b41b78051006a0162028ca25146213c46ea4027800e28945258a3b09ee292428c87591cf241c42c68a44803b009c028809300c23bcc1e1858f11ca161c47188f111be23b41ce801d00971ebc470401d80a2009c00e80390096148c895819b219e0a02025c06100a2009c04988c10b1e23c41e188e311ce19ac0254051804e3bcc00e809300c2009c47988c10b1e161c16588f111be23b42e0806911ca13fc4738051086210d402988e080a3174432483090c1a0cbc3c6823f0ee60142029c0530a4501a62e8822f2099014e32a8edd00ee161c029858f11e223b42e885c111be075c162860f02de1e2406a85531cf219043779025065e027a00ec0271de60184013809300d2161c1e1832d05be007405440698126018401388f311823bcc072858f0cce161c2ea88e311e2170466286fd00d223b4705820c80d3071c11881fd00d1024e030808a8053253c4a0883900520432045c00711d501862c9806080df1724218849480a7456c8bb805280c3009c779806f00c2001c05b85950b1a292450b808b14960c94003895d13c619b4025408b800e03fc52480898cce1dfc0708a4480df16540308007016e1954332858d149228947c4812d01fe12e4037872f14961f3c50b845d07e6021e003866d17860e7484b8ad480df199c3cd87a501921a6473c81e516c10186072802680a7))) (q (q (ReplayFast.packedGroup 6 0x1540288ef300b31f2c052859a80ab0b5c1158daf18cd00fe7ab803e80a311dc2c780351eae0c8401fc00500b600e201bc61709c500d62c58033000a163c01a8ef30c9e000c4808903007e23ea01ac003001e10c40578032801f003c30a84e280530ca40ef4025806a218a007c0050642000c2c584e30c2e0ccc00780330c9e00a40f38025006e3b5403c87cf036900de32780330b16003c271861700060ccc01481e7004a0714028903f1d2e01e426b81b5006e0b9c058405180063bcc03c87cf0dc5003e2c7864f06660c8400281e7004a071400783c3214e0e3a007c58b06b6163c74b864f00a23d5c26b805b1972003a028ce9700063ec424480b0809701642484045805e409201fc4bd035d009e2c580268077001448240338b1e0032017c5290b7a17443db87b90f761d9c3b986990e86331c1da860c804700144e64019919e3a8c46540159c723c4c633400f9b5e0bb2004c00500123ac432b800f1efa07b41b986eb0642163446d400f9d6200241338f7d0bee003c8bf81ed0a460af41318015062a006200ac0091efa003c75886570bee148c15e826722fe00fc131400f801207b47c18585218e003c2c68022801f00240128523001e163472c400f801207b40e184e908e616143838f7d001e00541948d9d0fde236a00ac0090db207b48bf8f7d0e0e431c0e184e909d600942918f830806003c2c3800d038a12e42fb812d002a08cc001832704ea22ac3e2400f838a009460140099d62002429180330c9e0ccc895802f08a20c040e1800e805f00242918033011600bc758912b0666011406880f5007609dc32786ef180501160e1819922c900ee0048523006618d43878044806710942148062805f00242918107006600ec02f826100960144376812d02560154024802e80a302447fd404b8066012c2328060809700ec387803306361c2a01dc0090a4600ec8538447011501161a6806680770024291864f0d0210a413180090d0a0d3434081c3022e17f2019c0330c6e067427440338d0a00cc0e18177000a079a019c685064a00cc0028028806713ac3408009069a148c214800f019a0f846ac400f80be0172004ceb10012003c0cb84e909d618dc1a58068801f0024007864f0e0e009403081e6801f0c6c00481070b0a063432d90970266147429e8ffb025a000c0464009800a002402f864f207e0ccc01281e7001e0c541314009866602040288eb10ce614340df8009017a034c0ec80f901e203ac014831b2136050c327870704ee138c3e7808b001a45f42cc82610e1e0c8c1c7864102de1efc022832100660c742d484ea806706dc26c803309ca137401d804b0ff610543fe8ce718b209ec41d404b89ba141c3a787530d8202cc1498d8d0096040468c403b836e107c24d85070a0a1d441498f0318b2104c1dd8c52806701ec2bf85070ea21d3c3a9869f0e3202cc14a82930066012c62c85fb050a00ec70c818518ad00260df8eb109c6002415c842d067e40440ed405181ee06cc02883231bb9014607b86850d0e18dc15684e7085a0142040c08109d6139c0dd86370d0a0c540f3408189c610b489580510172193c0f383210b26236a028ceb102960024862403f800a43ac19281728033036401f401585d604c2007c00f06460c842ca858f043d003e2c78321010201440aa8015001e05e4275400f8b1613ac18b83230102165404184490d5213ac19286150c360c5415d8005048644fc00c8465001e3c7420540838b2a0c8c19284090cf603b430e80830bd2021484b9008810b0c8c0408325010a19ea041c4090646020402883250cf603b430e80830aea02162738fbb012901461f084ed0532067c2d7805102f2179c0b084490e51005600a87e5097d020e204867b01da26aa040c08107c20c840aa4081863213aa03fc9050006275203ec00511f101ce00289d70006241a038c11b138d01b64e489d709fe272a035c00511ed01a61a6828080c30c84096405b80aa3e048504059825a04a4085848a80af18f431c84890fad00de25484a5006d01460bd8290809f00144e2404b97f233541dd8cd880870ca41938d90808300140e380171e2603ca00bc07900ee02e400b8142807b05240a380b91c7500c612284e2805b0c9c2c5858706520c8401683ff00623bcc01cc02b059900c632785410392003478c8e5900ee01e47d8840d0032005c00d80bb017200a407883e504da050c761874d0b9215cc5668001006a22344488643006100b6194802d0c9e0c8474b802b09ae17d46018e590a4500d63fa814d045900c6018883e805b0c8403283c305ea00ae327818e805302ec05c833e804b06fc19940239b360aac05c82d080433cc4483401d8c86191449b401387620ebc05e91c4801700941d740079bd61a02002c00b000a161c003400585ae000c00280071df6030c06080bf016a00847c28e2900fe163c045400b800e161c0028071000e3bec06180c1017e02d42fe800b11da0b4447880131de623a40f1845711be10e400e85cb00b1007671f834f1bc5004e0028071001602d406180bf01823e140038efb0bfa3e1c07480ad003a28d47f8400b8b26001e00280070fda000c3e640058026161c011800b0026001c001858b000a3bcc16b846d0cc20ca4193872d03be061c76a86651c72247c81b856d0142031c2298029216601ac25685390082) (ReplayFast.packedGroup 5 0x561908013800a00040018020801713a400540118006010a006c02105b1002e0038005000623f2004c0010ca1001e002800d108e236c2ca85930396013c03f89cf0b7a190c003802302e210e426689c3081e0c8c4aa4007800a003446d804f0b26273c2ca807f0b7a16344e880070012135477986e71392002c00f40098012003600288db0b2a16342c9804f00fe27444e785bd0c86003474b84b9064a270c3368011042e271a008c64f0786108c011400d8a5216f400289d704460114017904d200e0cc41b783791386271c8078b9900d9002600288db108e16542c685930396013c03f89d1139e16f42948643000e003474b89d70446401c1b78008800f271c003847e801b12e44e884d109aa272400981df00460e745ea905280131244023804a800f01c44234001800a00541758327000e193c19085f5000600547898ef30f960f0c00480010032165c008800d0c7a14e429d8329045614aa006c0070002000c2cb826707860074035803b1d2e193c00a8f13002e3bcc25c8009065208cc37687d7009a00347d2849300362b3403787c48033001c00a864f06423bcc1e1800900320b9c08481f68033161c0008533021d00560038ef30c9e1f2c0008003064217d400a802d05da165c31e801918050056003864f064217d477987cb1e22300a006c57309c5001e74b8005000e161c00680150002000c01d8321087212e4001890111ea190c2de9143065220c2003c0010006165c194800680370b2c0b7803b058a230a003c00500563a5c003863d0032077c60182e900ae156a00cc003001f3ec4788855a800f000c74b80010c9e0c9c165800f09ae001c00c82ed070e3c4c244845300aa01aa00cc0010c9e1564109821b0aaa190423384691d5a0124045400f8006000419380050056005474b84b90c9e1344007913500360bb4789801880371554353832103e900660ef803b00d635e460184390232146c3ad875f0e661a6473a8018802f000c01840158006001447f400f8c9e1cfc27a4001804e3c440078431004e162c00a80371ca6000c00b8f791fe600cc7d88f1300ee01e419482ed003602e405e855f011e0eb484e800100490056001801480570c840154011871e0042013c3290b1e3a5c3278051064200fc013805900a20c8474b8037006a122401c4035801e10c4729858f00a20dbc01a8003126e189c49c403f8b1e01441908e9709a6134401f40518642003c21880330c9e014400280370bea06d202ac1df036901462c58e970c9e001c39f84ab075a134c2688050806b3a5c2c5864f08ee00d4003873f09560eb426980518dda0b3201ac4770b1e3a5c32780350642)) (q (ReplayFast.packedGroup 3 0x5400191530026004200bc015001a000400188ff002e05440ab88fb0cfa241a00bc015001a000c00b80410052350200bc015001a058c35982d903be049426b400d802a00140008651000a0034779800305d6004e009803d07e2064a009c6b3099e03ca008c14722a60b74176400d800a0c840008341001e3bcc00684d50dce004c0b1400d800a0c8400080030042003c002832100020d04779801106520032008c1fb05d90036001800f000a0c8400083411de6454c0068231000608cc0008341064e004478b826d19a6230a007c003000a000419083411c723c4c7f98fb100ea0bb42af80650c7a003c01081f906e1) (ReplayFast.packedGroup 1 0x1c002800106420d040048ed5002a0034001807d11fe132400883291af2077c6e2800f185a0b640ad9113094e014c0054011800201ca004c009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27008 : (runProg 6 (evenMask 217) (s27008,get4 s27008 0) p27008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h111 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s27008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4350 u27 27),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5363 u26 26),Z859,Z859⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,⟨Z2876,Z7607,Z2876,Z2876⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4996 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5467 u27 27),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u46 46),Z6870,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5096 u20 20) u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),(R Z5673 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2415,Z7063,Z2415,Z2415⟩,Z3619⟩,⟨⟨Z649,(R Z5252 u100 100),Z649,Z649⟩,⟨Z1743,Z5799,Z1743,Z1743⟩,⟨Z2659,Z7301,Z2659,Z2659⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,(R Z5382 u26 26),Z913,Z913⟩,⟨(R u7 Z1996 7),Z6760,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2935 57),Z7674,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z297,Z5030,Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5521 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z6897,Z2213,Z2213⟩,Z3357⟩,⟨⟨Z476,(R (R Z5133 u20 20) u100 100),Z476,Z476⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5693 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7121,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3672⟩,⟨⟨(R u94 Z690 94),Z5282,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1788,Z5843,Z1788,Z1788⟩,⟨Z2740,Z7398,Z2740,Z2740⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,(R Z5400 u26 26),Z966,Z966⟩,⟨Z2053,Z6798,Z2053,Z2053⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7769,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5057 u20 20) u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u32 Z1191 32),Z5545,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2247,Z6935,Z2247,Z2247⟩,Z3443⟩,⟨⟨Z538,(R Z5159 u20 20),Z538,Z538⟩,⟨(R Z1601 u96 96),Z5725,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2551 121),Z7193,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3722⟩,⟨⟨(R u71 Z742 71),Z5307,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6111,Z1833,Z1833⟩,⟨(R u62 Z2787 62),Z7455,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4060 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4954 u27 27) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5425 u27 27),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6834,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z7818,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5077 u20 20) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u46 46),Z7005,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3517⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5205 u26 26),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u65 Z1695 65),Z5774,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7259,Z2632,Z2632⟩,Z3762⟩,⟨⟨(R Z808 u96 96),(R Z5333 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1905,Z6569,Z1905,Z1905⟩,⟨Z2852,(R Z7480 u111 111),Z2852,Z2852⟩,(R (R Z4268 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4408,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5368 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6739,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2888,Z7619,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5002,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1110 94),(R Z5478 u27 27),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2177,Z6884,Z2177,Z2177⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z5103 u20 20) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5679 u100 100),Z1461,Z1461⟩,⟨Z2426,Z7075,Z2426,Z2426⟩,Z3645⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨Z1756,Z5815,Z1756,Z1756⟩,⟨(R u116 Z2696 116),Z7314,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5386 u26 26),Z917,Z917⟩,⟨(R u71 Z2013 71),Z6773,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),Z7699,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z309 7),Z5037,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5525 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2223,Z6905,Z2223,Z2223⟩,Z3378⟩,⟨⟨(R Z487 u76 76),(R Z5138 u20 20),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5698 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2509 57),Z7141,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),Z5289,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,Z5851,Z1805,Z1805⟩,⟨Z2761,Z7411,Z2761,Z2761⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4938 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5405 u26 26),Z997,Z997⟩,⟨Z2059,Z6810,Z2059,Z2059⟩,⟨(R u57 Z3029 57),Z7775,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5062 u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u96 96),Z5560,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u12 Z2255 12),Z6940,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3452⟩,⟨⟨(R Z544 u76 76),(R Z5173 u20 20),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5739,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2581 u52 52),Z7197,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3738⟩,⟨⟨(R u32 Z768 32),(R (R Z5318 u26 26) u27 27),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1844 u52 52),Z6233,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,Z7460,Z2825,Z2825⟩,(R (R Z4128 u20 20) u26 26)⟩⟩,⟨⟨⟨Z141,(R Z4961 u27 27),Z141,Z141⟩,⟨Z1049,(R (R Z5443 u27 27) u100 100),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6851,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7834 u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5081 u20 20) u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5657 u100 100),Z1322,Z1322⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7022,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3524⟩,⟨⟨Z615,(R Z5221 u27 27),Z615,Z615⟩,⟨(R u65 Z1703 65),Z5779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2638 u52 52),Z7264,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5337 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1921,Z6603,Z1921,Z1921⟩,⟨Z2856,Z7503,Z2856,Z2856⟩,(R Z4286 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4484 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5373 u26 26),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2902 u64 64),Z7654,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z269,Z5009,Z269,Z269⟩,⟨Z1129,(R Z5490 u27 27),Z1129,Z1129⟩,⟨(R (R Z2188 u110 110) u122 122),Z6888,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3322⟩,⟨⟨(R u65 Z428 65),(R Z5111 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5683 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2461,Z7084,Z2461,Z2461⟩,Z3654⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5265,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),Z5823,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2705 116),Z7347,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4906 u20 20) u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5391 u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2030,Z6786,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7706,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),Z5042,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5529 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,Z6912,Z2235,Z2235⟩,Z3385⟩,⟨⟨Z491,(R Z5147 u20 20),Z491,Z491⟩,⟨(R u32 Z1557 32),(R Z5704 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),Z5863,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7433,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4944 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1003 116),(R Z5411 u26 26),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2076,Z6818,Z2076,Z2076⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7783,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5066 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u96 96),Z5565,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u124 Z2271 124),Z6965,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3489⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5186 u20 20),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5747,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2586 u52 52),Z7204,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3753⟩,⟨⟨(R u32 Z774 32),(R (R Z5322 u26 26) u27 27),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1893,Z6315,Z1893,Z1893⟩,⟨Z2830,Z7468,Z2830,Z2830⟩,(R Z4176 u20 20)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4971,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1073,(R (R Z5447 u27 27) u100 100),Z1073,Z1073⟩,⟨(R u121 Z2126 121),Z6857,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5085 u20 20) u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,(R Z5663 u100 100),Z1379,Z1379⟩,⟨Z2402,Z7044,Z2402,Z2402⟩,Z3550⟩,⟨⟨Z625,Z5229,Z625,Z625⟩,⟨Z1715,Z5785,Z1715,Z1715⟩,⟨(R u116 Z2644 116),Z7273,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),(R (R Z5354 u26 26) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6713,Z1925,Z1925⟩,⟨Z2865,Z7533,Z2865,Z2865⟩,(R Z4298 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z5377 u26 26),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7667,Z2914,Z2914⟩⟩,⟨⟨Z289,Z5016,Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z5495 u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z6893,Z2206,Z2206⟩,Z3335⟩,⟨⟨Z440,(R (R Z5129 u20 20) u100 100),Z440,Z440⟩,⟨(R u94 Z1481 94),(R Z5688 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7111,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z680,Z5273,Z680,Z680⟩,⟨(R Z1764 u100 100),Z5834,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2719,Z7383,Z2719,Z2719⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4915 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R Z5396 u26 26),Z948,Z948⟩,⟨Z2047,(R Z6790 u111 111),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5047,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5536,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6925,Z2242,Z2242⟩,Z3415⟩,⟨⟨(R u12 Z500 12),(R Z5153 u20 20),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1595,Z5712,Z1595,Z1595⟩,⟨(R u121 Z2544 121),Z7158,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R u7 Z725 7),Z5300,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6007,Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z7441 u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4948 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1012 116),(R (R Z5419 u27 27) u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2082 u100 100),Z6824,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3056 121),(R Z7791 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5070 u20 20),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6977,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5198 u26 26),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u1 Z1672 1),Z5765,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z7232,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3758⟩,⟨⟨Z799,(R (R Z5328 u26 26) u100 100),Z799,Z799⟩,⟨Z1899,Z6331,Z1899,Z1899⟩,⟨Z2848,Z7474,Z2848,Z2848⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4992 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1077,(R (R Z5453 u27 27) u100 100),Z1077,Z1077⟩,⟨Z2145,Z6864,Z2145,Z2145⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5092 u20 20) u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1388 u92 92),(R Z5668 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2408,Z7059,Z2408,Z2408⟩,Z3611⟩,⟨⟨Z641,(R Z5248 u100 100),Z641,Z641⟩,⟨Z1726,Z5793,Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z7296,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3803⟩,⟨⟨(R u65 Z851 65),(R (R Z5358 u26 26) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u46 46),Z6719,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2872,Z7582,Z2872,Z2872⟩,(R Z4330 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4358 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5364 u26 26),Z864,Z864⟩,⟨Z1954,Z6731,Z1954,Z1954⟩,⟨Z2877,Z7612,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4997 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5470 u27 27),Z1103,Z1103⟩,⟨Z2164,(R Z6871 u111 111),Z2164,Z2164⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5097 u20 20) u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5674 u100 100),Z1393,Z1393⟩,⟨Z2417,Z7071,Z2417,Z2417⟩,Z3620⟩,⟨⟨Z650,(R Z5253 u100 100),Z650,Z650⟩,⟨Z1744,Z5804,Z1744,Z1744⟩,⟨Z2665,Z7302,Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,(R Z5383 u26 26),Z914,Z914⟩,⟨(R u7 Z1997 7),(R Z6761 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7675 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z298,Z5032,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5522 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,(R Z6898 u111 111),Z2214,Z2214⟩,Z3359⟩,⟨⟨Z484,(R (R Z5134 u20 20) u100 100),Z484,Z484⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5694 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7122,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3674⟩,⟨⟨(R u94 Z692 94),Z5284,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1790,Z5844,Z1790,Z1790⟩,⟨Z2741,Z7400,Z2741,Z2741⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4933,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5402 u26 26),Z967,Z967⟩,⟨Z2054,Z6799,Z2054,Z2054⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7770,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5058 u20 20) u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u32 Z1196 32),Z5546,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u12 Z2249 12),Z6937,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3445⟩,⟨⟨(R Z540 u76 76),(R Z5160 u20 20),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1602 u96 96),Z5726,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2556,Z7194,Z2556,Z2556⟩,Z3733⟩,⟨⟨(R u71 Z745 71),(R (R Z5313 u26 26) u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z6143,Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z7456,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4955 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z5426 u27 27),Z1041,Z1041⟩,⟨(R u121 Z2112 121),Z6848,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7820 u111 111),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5078 u20 20) u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5654 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u46 46),Z7008,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3519⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5208 u27 27),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u65 Z1698 65),Z5775,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z7260,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5334 u26 26),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1914,Z6581,Z1914,Z1914⟩,⟨Z2853,Z7482,Z2853,Z2853⟩,(R Z4274 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4469 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5369 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6740,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2894,Z7634,Z2894,Z2894⟩⟩,⟨⟨Z247,Z5005,Z247,Z247⟩,⟨(R u94 Z1116 94),(R Z5480 u27 27),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6885,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R Z5105 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5680 u100 100),Z1464,Z1464⟩,⟨Z2427,Z7076,Z2427,Z2427⟩,Z3649⟩,⟨⟨Z654,Z5260,Z654,Z654⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7326,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5387 u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2016 71),Z6782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),Z7701,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z312 7),Z5038,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5526 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2224,Z6906,Z2224,Z2224⟩,Z3380⟩,⟨⟨(R Z488 u76 76),(R Z5139 u20 20),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5699 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2512 57),(R Z7142 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩,⟨⟨(R u7 Z710 7),Z5291,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),Z5854,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7417,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4940 u26 26) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R Z5407 u26 26),Z999,Z999⟩,⟨Z2070,Z6811,Z2070,Z2070⟩,⟨(R u57 Z3030 57),Z7777,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5063 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u96 96),Z5561,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u12 Z2257 12),Z6941,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3454⟩,⟨⟨Z545,(R Z5175 u20 20),Z545,Z545⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5740,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2582 u52 52),Z7198,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3739⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5319 u26 26) u27 27),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1871,Z6235,Z1871,Z1871⟩,⟨Z2826,Z7461,Z2826,Z2826⟩,(R (R Z4130 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4963 u27 27),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1062,(R (R Z5444 u27 27) u100 100),Z1062,Z1062⟩,⟨(R u121 Z2121 121),Z6852,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7843 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5082 u20 20) u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1331 94),(R Z5658 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7023,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3534⟩,⟨⟨Z618,(R Z5223 u100 100),Z618,Z618⟩,⟨(R u65 Z1704 65),Z5780,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7265,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5339 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1922,Z6609,Z1922,Z1922⟩,⟨Z2859,Z7506,Z2859,Z2859⟩,(R Z4290 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4500 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R Z5374 u26 26),Z899,Z899⟩,⟨(R u7 Z1984 7),Z6748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7659,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z270,Z5012,Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5491 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,Z3325⟩,⟨⟨(R u65 Z430 65),(R Z5114 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1475 94),(R Z5684 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2463,Z7089,Z2463,Z2463⟩,Z3656⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5270,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1761 u100 100),Z5825,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7364,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4909 u20 20) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u27 27),(R Z5392 u26 26),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2041,Z6787,Z2041,Z2041⟩,⟨(R u57 Z2948 57),Z7707,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),Z5043,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5531 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u111 111),Z6920,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3386⟩,⟨⟨(R Z492 u76 76),(R Z5149 u20 20),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1579 u27 27),(R Z5706 u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2538 121),Z7147,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),Z5297,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z5870,Z1817,Z1817⟩,⟨(R Z2771 u125 125),Z7435,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4945 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1006 116),(R Z5412 u26 26),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2077 u100 100),Z6821,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7784 u111 111),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z334,(R Z5067 u20 20),Z334,Z334⟩,⟨(R Z1234 u96 96),Z5569,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u124 Z2274 124),Z6973,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3491⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5187 u20 20),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z7209,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3754⟩,⟨⟨(R u12 Z776 12),(R (R Z5323 u26 26) u27 27),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1894,Z6321,Z1894,Z1894⟩,⟨Z2832,Z7469,Z2832,Z2832⟩,(R Z4185 u20 20)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4972,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1074,(R (R Z5448 u27 27) u100 100),Z1074,Z1074⟩,⟨(R u121 Z2128 121),Z6858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨(R u71 Z366 71),(R (R Z5087 u20 20) u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R Z5664 u100 100),Z1384,Z1384⟩,⟨Z2404,Z7047,Z2404,Z2404⟩,Z3589⟩,⟨⟨Z629,Z5232,Z629,Z629⟩,⟨Z1720,Z5787,Z1720,Z1720⟩,⟨(R u116 Z2645 116),Z7274,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R (R Z5355 u26 26) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6715,Z1928,Z1928⟩,⟨Z2866,Z7538,Z2866,Z2866⟩,(R Z4300 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4544,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,(R Z5378 u26 26),Z910,Z910⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2923 116),Z7668,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z291,Z5018,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5496 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6894,Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u12 Z453 12),(R (R Z5130 u20 20) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1485,(R Z5689 u100 100),Z1485,Z1485⟩,⟨(R (R Z2480 u46 46) u64 64),Z7112,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u94 Z681 94),Z5274,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨Z2722,Z7384,Z2722,Z2722⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4921 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,(R Z5397 u26 26),Z952,Z952⟩,⟨Z2048,Z6792,Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z7719,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5050,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z5539,Z1177,Z1177⟩,⟨Z2243,Z6926,Z2243,Z2243⟩,Z3425⟩,⟨⟨(R Z519 u27 27),(R Z5154 u20 20),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1597,Z5713,Z1597,Z1597⟩,⟨(R u121 Z2547 121),Z7159,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),Z5302,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z6029,Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z7443,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4949 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1015 116),(R Z5421 u27 27),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,⟨(R u121 Z3057 121),Z7793,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5576,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2308,Z6983,Z2308,Z2308⟩,Z3503⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5200 u26 26),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u65 Z1689 65),Z5768,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7239,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3759⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5330 u26 26),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1900,Z6333,Z1900,Z1900⟩,⟨Z2849,Z7475,Z2849,Z2849⟩,(R Z4258 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4993 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5454 u27 27),Z1079,Z1079⟩,⟨(R Z2157 u46 46),Z6865,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5093 u20 20) u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1389 u92 92),(R Z5669 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2411,Z7060,Z2411,Z2411⟩,Z3613⟩,⟨⟨Z644,(R Z5249 u100 100),Z644,Z644⟩,⟨Z1729,Z5795,Z1729,Z1729⟩,⟨Z2651,Z7298,Z2651,Z2651⟩,Z3805⟩,⟨⟨(R u65 Z853 65),(R (R Z5359 u26 26) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u46 46),Z6720,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2873,Z7597,Z2873,Z2873⟩,(R Z4334 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4366 u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R Z5366 u26 26),Z883,Z883⟩,⟨(R (R Z1971 u110 110) u118 118),Z6732,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2878,Z7613,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4998 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5472 u27 27),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2166,Z6873,Z2166,Z2166⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5099 u20 20) u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5676 u100 100),Z1447,Z1447⟩,⟨Z2423,Z7073,Z2423,Z2423⟩,Z3635⟩,⟨⟨Z651,(R Z5254 u100 100),Z651,Z651⟩,⟨Z1746,Z5806,Z1746,Z1746⟩,⟨(R u116 Z2693 116),Z7303,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5384 u26 26),Z915,Z915⟩,⟨(R u71 Z2007 71),Z6763,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z7697,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z5033,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5523 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,Z6900,Z2217,Z2217⟩,Z3373⟩,⟨⟨Z485,(R (R Z5135 u20 20) u100 100),Z485,Z485⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5695 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7137,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3675⟩,⟨⟨(R Z700 u110 110),Z5285,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1791,Z5846,Z1791,Z1791⟩,⟨Z2757,Z7405,Z2757,Z2757⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4934,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,(R Z5403 u26 26),Z968,Z968⟩,⟨Z2055,Z6800,Z2055,Z2055⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7771,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5059 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1197 32),Z5548,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u12 Z2251 12),Z6938,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3446⟩,⟨⟨(R Z541 u76 76),(R Z5164 u20 20),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1603 u96 96),Z5732,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z7195,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),Z6151,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2790 62),Z7457,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4957 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5427 u27 27),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z6849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z7824 u111 111),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5079 u20 20) u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1319 94),(R Z5655 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2339,Z7016,Z2339,Z2339⟩,Z3521⟩,⟨⟨Z599,(R (R Z5210 u27 27) u100 100),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5776,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z7261,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3775⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5335 u26 26),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1919,Z6585,Z1919,Z1919⟩,⟨Z2854,(R Z7487 u111 111),Z2854,Z2854⟩,(R Z4276 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4471 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5370 u26 26),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6741,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7637,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z267,Z5006,Z267,Z267⟩,⟨(R u94 Z1119 94),(R Z5485 u27 27),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6886,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z5108 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5681 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,Z7077,Z2454,Z2454⟩,Z3651⟩,⟨⟨Z657,Z5262,Z657,Z657⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7336,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4904 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5389 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),Z6784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7704,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z5039,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5527 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2225,Z6909,Z2225,Z2225⟩,Z3382⟩,⟨⟨(R Z489 u76 76),(R Z5142 u20 20),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5701 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u57 Z2515 57),Z7144,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),Z5292,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),Z5857,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7425,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4941 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1000 116),(R Z5408 u26 26),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2071,Z6812,Z2071,Z2071⟩,⟨(R u57 Z3032 57),Z7778,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5064 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1231,Z5562,Z1231,Z1231⟩,⟨(R u12 Z2260 12),Z6950,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3456⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5177 u20 20),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u32 Z1614 32),Z5743,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2584 u52 52),(R Z7199 u111 111),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3741⟩,⟨⟨(R u12 Z771 12),(R (R Z5320 u26 26) u27 27),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1879,Z6305,Z1879,Z1879⟩,⟨Z2827,Z7463,Z2827,Z2827⟩,(R Z4168 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4965 u27 27),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R (R Z5445 u27 27) u100 100),Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z6855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5083 u20 20) u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5659 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7024 u111 111),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z620,Z5224,Z620,Z620⟩,⟨Z1706,Z5782,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7266,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3782⟩,⟨⟨(R u1 Z823 1),(R (R Z5352 u26 26) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z6611,Z1923,Z1923⟩,⟨Z2860,Z7513,Z2860,Z2860⟩,(R Z4292 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4501 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R Z5375 u26 26),Z904,Z904⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),Z7661,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z286,Z5013,Z286,Z286⟩,⟨(R u7 Z1135 7),(R Z5493 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6890,Z2194,Z2194⟩,Z3326⟩,⟨⟨(R u65 Z431 65),(R (R Z5127 u20 20) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1476 94),(R Z5686 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2472,Z7101,Z2472,Z2472⟩,Z3658⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5271,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),Z5827,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7366,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4911 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,(R Z5393 u26 26),Z944,Z944⟩,⟨Z2042,Z6788,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7712,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z5044,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2238 u111 111),Z6923,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3388⟩,⟨⟨Z493,(R Z5150 u20 20),Z493,Z493⟩,⟨Z1592,Z5710,Z1592,Z1592⟩,⟨(R u121 Z2541 121),Z7153,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u7 Z722 7),Z5298,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z5993,Z1819,Z1819⟩,⟨(R u62 Z2774 62),Z7438,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4946 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z5414 u26 26),Z1008,Z1008⟩,⟨(R Z2079 u100 100),Z6822,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7787,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5068 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5572,Z1235,Z1235⟩,⟨(R u124 Z2280 124),Z6975,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3498⟩,⟨⟨(R u12 Z555 12),(R (R Z5193 u26 26) u27 27),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1663 1),Z5758,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),Z7221,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3756⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R (R Z5324 u26 26) u27 27),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1895,Z6323,Z1895,Z1895⟩,⟨Z2836,(R Z7471 u111 111),Z2836,Z2836⟩,(R Z4187 u20 20)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4978,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1075,(R (R Z5449 u27 27) u100 100),Z1075,Z1075⟩,⟨Z2131,(R Z6860 u111 111),Z2131,Z2131⟩,Z3228⟩,⟨⟨(R u71 Z367 71),(R (R Z5088 u20 20) u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R Z5665 u100 100),Z1386,Z1386⟩,⟨Z2405,Z7048,Z2405,Z2405⟩,Z3596⟩,⟨⟨Z632,Z5234,Z632,Z632⟩,⟨Z1723,Z5790,Z1723,Z1723⟩,⟨(R u116 Z2646 116),Z7278,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3789⟩,⟨⟨(R u65 Z847 65),(R (R Z5356 u26 26) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z6716,Z1931,Z1931⟩,⟨Z2868,Z7552,Z2868,Z2868⟩,(R Z4302 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R Z5379 u26 26),Z911,Z911⟩,⟨(R u7 Z1993 7),Z6758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7672,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z294,Z5020,Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5498 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z6895,Z2210,Z2210⟩,Z3352⟩,⟨⟨(R Z465 u26 26),(R (R Z5131 u20 20) u100 100),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1487,(R Z5690 u100 100),Z1487,Z1487⟩,⟨Z2498,Z7113,Z2498,Z2498⟩,Z3666⟩,⟨⟨(R u94 Z684 94),Z5276,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1773,Z5840,Z1773,Z1773⟩,⟨Z2735,(R Z7385 u111 111),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4925 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5398 u26 26),Z958,Z958⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨(R u121 Z2962 121),(R Z7720 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5053,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5541,Z1182,Z1182⟩,⟨Z2244,Z6927,Z2244,Z2244⟩,Z3427⟩,⟨⟨Z531,(R Z5156 u20 20),Z531,Z531⟩,⟨Z1598,Z5714,Z1598,Z1598⟩,⟨(R u121 Z2548 121),(R Z7160 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u71 Z736 71),Z5303,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1827,Z6031,Z1827,Z1827⟩,⟨(R u62 Z2783 62),Z7453,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4951 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5422 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z7800 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5074 u20 20) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5581,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5202 u26 26),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u65 Z1692 65),Z5769,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7242,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R Z806 u76 76),(R Z5331 u26 26),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1902,(R Z6337 u111 111),Z1902,Z1902⟩,⟨Z2850,(R Z7476 u111 111),Z2850,Z2850⟩,(R (R Z4265 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4994 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5458 u27 27),Z1082,Z1082⟩,⟨(R Z2159 u46 46),(R Z6866 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z386,(R (R Z5094 u20 20) u27 27),Z386,Z386⟩,⟨(R Z1390 u92 92),(R Z5671 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2412,Z7061,Z2412,Z2412⟩,Z3615⟩,⟨⟨Z646,(R Z5250 u100 100),Z646,Z646⟩,⟨Z1732,Z5796,Z1732,Z1732⟩,⟨Z2655,Z7299,Z2655,Z2655⟩,Z3806⟩,⟨⟨(R u65 Z854 65),(R (R Z5360 u26 26) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),Z6723,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2874,Z7599,Z2874,Z2874⟩,(R Z4342 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4376 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5367 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1973 u118 118),Z6733,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2882,Z7618,Z2882,Z2882⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4999 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1107 94),(R Z5475 u27 27),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2171,(R Z6875 u111 111),Z2171,Z2171⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5101 u20 20) u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R Z5677 u100 100),Z1458,Z1458⟩,⟨Z2425,Z7074,Z2425,Z2425⟩,Z3642⟩,⟨⟨Z652,(R Z5255 u100 100),Z652,Z652⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z7304 u111 111),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R Z5385 u26 26),Z916,Z916⟩,⟨(R u71 Z2010 71),Z6764,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z7698,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z5036,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5524 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,Z6903,Z2219,Z2219⟩,Z3375⟩,⟨⟨Z486,(R (R Z5137 u20 20) u100 100),Z486,Z486⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5697 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2507,Z7139,Z2507,Z2507⟩,Z3677⟩,⟨⟨Z705,Z5286,Z705,Z705⟩,⟨Z1802,Z5847,Z1802,Z1802⟩,⟨Z2758,Z7410,Z2758,Z2758⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4937 u26 26) u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5404 u26 26),Z969,Z969⟩,⟨Z2058,Z6801,Z2058,Z2058⟩,⟨Z3018,Z7772,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5061 u20 20) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z5550,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2253,Z6939,Z2253,Z2253⟩,Z3449⟩,⟨⟨(R Z543 u76 76),(R Z5166 u20 20),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1604 u96 96),Z5738,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2570,Z7196,Z2570,Z2570⟩,Z3737⟩,⟨⟨Z758,(R (R Z5317 u26 26) u27 27),Z758,Z758⟩,⟨(R Z1842 u52 52),Z6215,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2792 62),(R Z7458 u111 111),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4126 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4960 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5430 u27 27),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7829,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5080 u20 20) u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1320 94),(R Z5656 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7017,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3522⟩,⟨⟨Z609,(R Z5216 u27 27),Z609,Z609⟩,⟨(R u65 Z1701 65),Z5778,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),(R Z7262 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3776⟩,⟨⟨Z811,(R Z5336 u26 26),Z811,Z811⟩,⟨Z1920,Z6597,Z1920,Z1920⟩,⟨Z2855,Z7495,Z2855,Z2855⟩,(R Z4278 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4472 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z5372 u26 26),Z892,Z892⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R (R Z2900 u52 52) u64 64),Z7652,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z268,Z5008,Z268,Z268⟩,⟨(R Z1125 u118 118),(R Z5488 u27 27),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6887,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3321⟩,⟨⟨(R u65 Z427 65),(R Z5109 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5682 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2459,(R Z7079 u111 111),Z2459,Z2459⟩,Z3653⟩,⟨⟨Z663,Z5264,Z663,Z663⟩,⟨(R Z1759 u100 100),Z5820,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7337,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3829⟩⟩,⟨⟨⟨Z35,(R (R Z4905 u20 20) u26 26),Z35,Z35⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5390 u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u71 Z2022 71),Z6785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7705,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),Z5041,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5528 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,Z6911,Z2230,Z2230⟩,Z3384⟩,⟨⟨(R Z490 u76 76),(R Z5144 u20 20),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,(R Z5702 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z7145,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),Z5293,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),Z5861,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7428,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4942 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R Z5409 u26 26),Z1002,Z1002⟩,⟨Z2072,Z6813,Z2072,Z2072⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7782,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5065 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),Z5563,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2269,Z6953,Z2269,Z2269⟩,Z3458⟩,⟨⟨(R u12 Z551 12),(R Z5180 u20 20),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5744,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2585,Z7203,Z2585,Z2585⟩,Z3752⟩,⟨⟨Z773,(R (R Z5321 u26 26) u27 27),Z773,Z773⟩,⟨Z1885,Z6313,Z1885,Z1885⟩,⟨Z2829,Z7467,Z2829,Z2829⟩,(R Z4172 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4967 u100 100),Z179,Z179⟩,⟨Z1072,(R (R Z5446 u27 27) u100 100),Z1072,Z1072⟩,⟨(R u121 Z2125 121),Z6856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5084 u20 20) u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z5660 u100 100),Z1378,Z1378⟩,⟨(R (R Z2347 u111 111) u125 125),Z7038,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3546⟩,⟨⟨Z621,Z5225,Z621,Z621⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7267,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3784⟩,⟨⟨(R u65 Z840 65),(R (R Z5353 u26 26) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6677 u111 111),Z1924,Z1924⟩,⟨Z2862,Z7516,Z2862,Z2862⟩,(R Z4294 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4503 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R Z5376 u26 26),Z905,Z905⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z7662,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z288,Z5015,Z288,Z288⟩,⟨(R u7 Z1137 7),(R Z5494 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z6892,Z2200,Z2200⟩,Z3328⟩,⟨⟨Z436,(R (R Z5128 u20 20) u100 100),Z436,Z436⟩,⟨(R u94 Z1479 94),(R Z5687 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7107,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3661⟩,⟨⟨Z679,Z5272,Z679,Z679⟩,⟨Z1763,Z5831,Z1763,Z1763⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7382,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4914 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,(R Z5394 u26 26),Z945,Z945⟩,⟨Z2044,Z6789,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z5046,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5534,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u111 111),Z6924,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3390⟩,⟨⟨(R u12 Z497 12),(R Z5151 u20 20),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1594,Z5711,Z1594,Z1594⟩,⟨(R u121 Z2542 121),Z7157,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R u7 Z723 7),Z5299,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6005,Z1820,Z1820⟩,⟨(R u62 Z2777 62),Z7440,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4947 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1009 116),(R Z5416 u26 26),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2081 u100 100),Z6823,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3055 121),(R Z7788 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5069 u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5573,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6976,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3500⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5196 u26 26) u100 100),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u1 Z1666 1),Z5763,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z7227,Z2596,Z2596⟩,Z3757⟩,⟨⟨Z788,(R (R Z5326 u26 26) u27 27),Z788,Z788⟩,⟨Z1897,Z6329,Z1897,Z1897⟩,⟨Z2839,Z7473,Z2839,Z2839⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4991 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1076,(R (R Z5451 u27 27) u100 100),Z1076,Z1076⟩,⟨Z2136,Z6863,Z2136,Z2136⟩,Z3231⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5090 u20 20) u27 27) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,(R Z5666 u100 100),Z1387,Z1387⟩,⟨Z2407,Z7053,Z2407,Z2407⟩,Z3610⟩,⟨⟨Z635,(R Z5247 u100 100),Z635,Z635⟩,⟨Z1724,Z5791,Z1724,Z1724⟩,⟨(R u116 Z2647 116),Z7279,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3801⟩,⟨⟨(R u65 Z849 65),(R (R Z5357 u26 26) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6717,Z1937,Z1937⟩,⟨Z2869,Z7572,Z2869,Z2869⟩,(R (R Z4322 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z912,(R Z5381 u26 26),Z912,Z912⟩,⟨(R u7 Z1995 7),Z6759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2933 57),Z7673,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z296,Z5026,Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5502 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z6896,Z2212,Z2212⟩,Z3353⟩,⟨⟨Z473,(R (R Z5132 u20 20) u100 100),Z473,Z473⟩,⟨(R Z1499 u125 125),(R Z5692 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7117,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3670⟩,⟨⟨Z689,Z5279,Z689,Z689⟩,⟨Z1787,Z5842,Z1787,Z1787⟩,⟨Z2738,Z7387,Z2738,Z2738⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z5399 u26 26),Z964,Z964⟩,⟨Z2052,Z6795,Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z7726,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z5055,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u32 Z1184 32),Z5543,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u12 Z2246 12),Z6933,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3428⟩,⟨⟨Z535,(R Z5158 u20 20),Z535,Z535⟩,⟨(R Z1600 u96 96),Z5718,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),Z7182,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨(R u71 Z739 71),Z5304,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z6067,Z1831,Z1831⟩,⟨(R u62 Z2786 62),Z7454,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4952 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5423 u27 27),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7809 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5076 u20 20) u26 26) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5583,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u46 46),Z7003,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3506⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5204 u26 26),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u65 Z1694 65),Z5771,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z7257,Z2630,Z2630⟩,Z3761⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5332 u26 26),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1903,Z6457,Z1903,Z1903⟩,⟨Z2851,Z7478,Z2851,Z2851⟩,(R (R Z4266 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4995 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5461 u27 27),Z1088,Z1088⟩,⟨(R Z2161 u46 46),Z6869,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3255⟩,⟨⟨Z387,(R (R Z5095 u20 20) u27 27),Z387,Z387⟩,⟨(R Z1391 u92 92),(R Z5672 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2413,Z7062,Z2413,Z2413⟩,Z3617⟩,⟨⟨Z647,(R Z5251 u100 100),Z647,Z647⟩,⟨Z1735,Z5797,Z1735,Z1735⟩,⟨Z2656,Z7300,Z2656,Z2656⟩,Z3818⟩,⟨⟨(R u65 Z856 65),(R (R Z5362 u26 26) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u46 46),Z6725,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2875,Z7605,Z2875,Z2875⟩,(R Z4346 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27008 ok27008)
