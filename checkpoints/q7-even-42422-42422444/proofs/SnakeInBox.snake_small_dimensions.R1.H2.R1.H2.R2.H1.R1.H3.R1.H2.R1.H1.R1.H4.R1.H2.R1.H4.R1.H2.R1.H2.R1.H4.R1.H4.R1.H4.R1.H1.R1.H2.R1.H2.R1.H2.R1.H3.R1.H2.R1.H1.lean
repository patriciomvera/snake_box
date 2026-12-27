import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s41626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1044931880908357658) (lf 90117)) (node (lf 12819112095) (lf 1116976278525018136) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878448541828) (lf 126458870415456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772475619) (lf 7453205256490795139080) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001325701) (lf 3457393) (lf 7674755351953225105444) (lf 92919001325701)) (node (lf 96218610196643) (lf 116553870049308) (lf 96218610196643) (lf 96218610196643)) (node (lf 112713499443340) (lf 126450682888250) (lf 112713499443340) (lf 112713499443340)) (node (lf 15772442827) (lf 6051207673089068548108) (lf 15772442827) (lf 15772442827))) (node (node (lf 10805715081) (lf 119856096296988) (lf 8191264200311683235902) (lf 10805715081)) (node (lf 3288719399) (lf 8486322021404397453352) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8855446073854818779212) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 112159514787912) (lf 18143619751945) (lf 18143619751945)) (node (lf 1405189058061467672) (lf 1117012562409111596) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 12765696389844703002650) (lf 127554087198752) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227925) (lf 8191048005539336503318) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3457357) (lf 1044953871141240858) (lf 1204359)) (node (lf 10625756950164884619280) (lf 7527091320773662916632) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120453701) (lf 136355548954736) (lf 44535120453701) (lf 44535120453701)) (node (lf 127558718603460) (lf 7453232278088559411208) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1155085) (lf 3391869) (lf 7305793449980110340134) (lf 1155085)) (node (lf 22542605918217) (lf 100060390408220) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 1144039658134208570) (lf 1695947) (lf 1695947)) (node (lf 17114685647) (lf 7969687071156861091852) (lf 17114685647) (lf 17114685647))) (node (node (lf 10403111059) (lf 125353654517804) (lf 8191264204709729747014) (lf 10403111059)) (node (lf 62125695688749) (lf 9150503887250951602216) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352151) (lf 8634112170965712289876) (lf 14564352151) (lf 14564352151)) (node (lf 16712122600) (lf 7453205263087864905748) (lf 16712122600) (lf 16712122600))) (node (node (lf 119307817394325) (lf 1117004867103031372) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 105785658228184424664121374) (lf 127557845344344) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 7969759134248457289750) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1044942876427452448) (lf 2483134469)) (node (lf 15235063971) (lf 1080947480969412632) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 7822338321638029361206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288199) (lf 7305793433487435923464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647215) (lf 756688309610414104) (lf 7453277332776530870314) (lf 647215)) (node (lf 128104984289445) (lf 1117009263874179100) (lf 128104984289445) (lf 128104984289445)) (node (lf 101553310987325458780586000) (lf 1080980466318344264) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175145137) (lf 7010510422517748121612) (lf 16175145137) (lf 16175145137))) (node (node (lf 954846693886673028) (lf 15033491552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 12214255660) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060246) (lf 9372063002007264231514) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17114587327) (lf 1044926382947483668) (lf 17114587327) (lf 17114587327))) (node (node (lf 85231410240267290920763402) (lf 1035953267949748324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 14630469704) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 6124985639985762959368) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 1044946174291296278) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3424613) (lf 7231889378995314442276) (lf 188423)) (node (lf 92370051022980) (lf 8855446045267516456984) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 8412724203990356328502) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 5534689831825006821388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842271574581133446) (lf 1035911486239457304) (lf 7453367408067613327408) (lf 7600842271574581133446)) (node (lf 90068884532267570048622602) (lf 100066832859176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1080989262411497544) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7969903243938975268876) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 17046683659) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 1144014369366392876) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481624) (lf 666609718919331852) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 756688304174596120) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 139651667968076) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7453160220494521352200) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277113) (lf 7010501423015074758682) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 1044939577489866778) (lf 155659)) (node (lf 14966579355) (lf 112160387203096) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6493992579054663139336) (lf 15772442787) (lf 15772442787))) (node (node (lf 756683911430455428) (lf 3424627) (lf 1044953871812329508) (lf 756683911430455428)) (node (lf 127005338443943) (lf 475164) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465223) (lf 139646433034298) (lf 5436465223) (lf 5436465223)) (node (lf 129207784521898) (lf 7231799293808627335180) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027071633) (lf 136348770959388) (lf 8191327250706466537534) (lf 14027071633)) (node (lf 4228243495) (lf 1053934678895444008) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 9371972922318135263308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 7231817312605183361044) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972893717) (lf 119856096297032) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 1117021358502264876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 891806192560029738) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7674566193072293806102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7453232291282698944544) (lf 1335435)) (node (lf 15100813471) (lf 8486322012608304431128) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453641) (lf 1008906378532044854) (lf 44535120453641) (lf 44535120453641)) (node (lf 127558718357668) (lf 1044926382142177288) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1044942876830105638) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 128649974464540) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 981896874993221704) (lf 1712209) (lf 1712209)) (node (lf 1144046262452797646) (lf 6272613637970259607564) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 14161240211) (lf 12214951990) (lf 7969930299621600002122) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 9150539916047970631720) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577667271) (lf 9371999948313946046548) (lf 16577667271) (lf 16577667271)) (node (lf 1040507) (lf 1044923084412551188) (lf 1040507) (lf 1040507))) (node (node (lf 7969714099905612644488) (lf 1053958870366240852) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1144019320927797406) (lf 13690830906) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195727) (lf 6051162634893771505672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 1044931880639922198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 8191264183819008819232) (lf 9463472261)) (node (lf 12013887651) (lf 8265060162915189489688) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8486421108292781178934) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 1044942874816839688) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 10201686040) (lf 7453367404769078444074) (lf 1302673)) (node (lf 1044931881915957412) (lf 1144040757645852700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595533) (lf 1026940568519524424) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 7674611223571009454092) (lf 974965) (lf 974965))) (node (node (lf 116558434312324) (lf 15301959780) (lf 116558434312324) (lf 116558434312324)) (node (lf 1499191) (lf 14227767340) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9371999954911015813216) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7453277320681902964756) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 1144039659006836836) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 15704342600) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 1044953870872805398) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1044928583044513828) (lf 1237127)) (node (lf 125355399856260) (lf 9371972893730832941080) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 6124985642184786214924) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 1044943977012838448) (lf 3288473613)) (node (lf 128654538793098) (lf 116559507521576) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107586627) (lf 1080990361923141704) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 8191291194421656813580) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 116553870278700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 909804098395127820) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7969930269934786052116) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 8412471985918548705304) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 5903651732698609958920) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440955) (lf 1044925283838492698) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 7969885237237047148570) (lf 548883)) (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151012419) (lf 139653278580836) (lf 56630151012419) (lf 56630151012419)) (node (lf 1603345245797105732) (lf 7674584199774221926408) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 106507) (lf 3408249) (lf 7305703377987562766374) (lf 106507)) (node (lf 6715398561535624495238) (lf 14630469660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989319) (lf 1117009263874179130) (lf 6375989319) (lf 6375989319)) (node (lf 16175161519) (lf 6051225687487578062860) (lf 16175161519) (lf 16175161519))) (node (node (lf 1543675923) (lf 11275427880) (lf 7674755369545411149892) (lf 1543675923)) (node (lf 1450159) (lf 954855485617012776) (lf 1450159) (lf 1450159)) (node (lf 119311307415701) (lf 9150666036628746534988) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 7969687075554907602964) (lf 2023655) (lf 2023655))) (node (node (lf 5972893705) (lf 126452897726536) (lf 5972893705) (lf 5972893705)) (node (lf 34638576148527) (lf 12214403126) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489179290) (lf 127554758287402) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 7453223278585886048278) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3391829) (lf 8191120068630932701216) (lf 1597603)) (node (lf 1008894837821472912) (lf 1026904284635545624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933166948361) (lf 954863182198407222) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238163494748198) (lf 7305703361494888349704) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112159850864778) (lf 3408255) (lf 7674755353052736733222) (lf 112159850864778)) (node (lf 10920688686960707141640) (lf 123151745351708) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 53331750412361) (lf 1053954470104891464) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262184165550) (lf 7453205258689818394636) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 46731190542357) (lf 1105992) (lf 1044953874765119568) (lf 46731190542357)) (node (lf 132503030849705) (lf 8412724196293774934056) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967005335) (lf 8412724223781565628506) (lf 14967005335) (lf 14967005335)) (node (lf 25502367860) (lf 7231862348601457147924) (lf 25502367860) (lf 25502367860))) (node (node (lf 972865490711117960) (lf 1035947770391609434) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1450145) (lf 15301640250) (lf 1450145) (lf 1450145)) (node (lf 17114603743) (lf 7231754255613330292744) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 1044939577221431318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1044953871543894048) (lf 10000375941)) (node (lf 55528357404707) (lf 8265096191712208519192) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314784459) (lf 8265096208204882935862) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 1044943974328483848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 83572212432920) (lf 7969903260431649685546) (lf 1433739)) (node (lf 1044931881915941000) (lf 92363808931880) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132505178579089) (lf 1117012562409111624) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 7674638245168773726220) (lf 974931) (lf 974931))) (node (node (lf 10256524826167014998022) (lf 16107233392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691307031) (lf 15435874348) (lf 3691307031) (lf 3691307031)) (node (lf 66526426865737) (lf 9150666050922397696102) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 119857170497674) (lf 819738698689249304) (lf 119857170497674) (lf 119857170497674)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 8191020976244990836744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3359083) (lf 7969786163542802956324) (lf 40134926082057)) (node (lf 56628003282983) (lf 819747494782369820) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920055308) (lf 9371981917422762115126) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1117024664621465768) (lf 7231790286609372577804) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957257) (lf 9328492572) (lf 1044946176036126768) (lf 5435957257)) (node (lf 24741897609229) (lf 126455112319016) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1117024657037197384) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 5903633724897170210836) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 1008906381418037302) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 131948912115756) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 693636813839089686) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 819738698689380376) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 139652204838996) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 6493947543058389352456) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 7969741122048971030554) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8191264180520473935898) (lf 1138821)) (node (lf 53328528777233) (lf 136349643374616) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106338197510) (lf 139653412798566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474425541) (lf 6494001586253917896712) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1155211) (lf 3506553) (lf 7453340380972290916390) (lf 1155211)) (node (lf 8486322024707295297670) (lf 15704342556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 1026943867054456890) (lf 14966989007) (lf 14966989007)) (node (lf 17114734767) (lf 7231817308207136849932) (lf 17114734767) (lf 17114734767))) (node (node (lf 10134659219) (lf 1138732) (lf 1044953873959813188) (lf 10134659219)) (node (lf 12819226791) (lf 1053934678895558696) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 8412724220483030745172) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147481) (lf 6493974571253223391252) (lf 8121147481) (lf 8121147481))) (node (node (lf 88520954929289) (lf 139647305891912) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070564040734) (lf 123157516910646) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034767) (lf 909831586588475454) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 7969741119849947774998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 7674701306558673305632) (lf 1409359877)) (node (lf 2886000675) (lf 981868287690866712) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039078920) (lf 1035927976699035702) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 128108608643239) (lf 1044931879700398088) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 1138695) (lf 7969930279830390702118) (lf 647185)) (node (lf 97318121824393) (lf 131948912115740) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843418185) (lf 1008922871206674504) (lf 62127843418185) (lf 62127843418185)) (node (lf 24696987696) (lf 7453223273088327909388) (lf 24696987696) (lf 24696987696))) (node (node (lf 10182981044251920580612) (lf 14228217940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132503030800529) (lf 9371972902526925963304) (lf 132503030800529) (lf 132503030800529)) (node (lf 16577716375) (lf 8634103167064992415834) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902398014) (lf 7969732111551181389844) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738724379) (lf 1026943869671735392) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 16643981370) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 5534689829625983565832) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7453376400973216923670) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 7674593222366639472676) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634004080183119200394) (lf 9150539923744552026166) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608659625) (lf 7969930263337716285448) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 1044953872214982698) (lf 1695879)) (node (lf 58827831877675) (lf 1026913080728453160) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080978823360118928) (lf 1080987063388209224) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 7453367388276404027404) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 16643981323) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 17046683692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 765686711295754248) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1116976278524887064) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 126457528238156) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401054597152) (lf 6124994647185017716744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 1044939578160955428) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 1144006672784883740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260804) (lf 116553870278714) (lf 114362968260804) (lf 114362968260804)) (node (lf 1630370142498865226) (lf 7969660049559096819724) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 9731940489) (lf 100064886702108) (lf 1044942878440718398) (lf 9731940489)) (node (lf 1351104630041640972) (lf 139649252048936) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 9150539935839179931724) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 7453160227091591118868) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 9328721978) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 1026937269984591916) (lf 8120623129) (lf 8120623129)) (node (lf 1794139) (lf 909811795379175450) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 6493947550754970746902) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1008889885857513496) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 131956025983066) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7969687068957837836296) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7969759136447480545306) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7305766421785276301338) (lf 155653)) (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276495052932) (lf 128657893703776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007363) (lf 1044923083607244808) (lf 15504007363) (lf 15504007363))) (node (node (lf 92919001391241) (lf 3482023) (lf 7969903257133114802212) (lf 92919001391241)) (node (lf 100616656707747) (lf 125351036813340) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968211596) (lf 128649974579258) (lf 114362968211596) (lf 114362968211596)) (node (lf 15772442795) (lf 6124994649384040972300) (lf 15772442795) (lf 15772442795))) (node (node (lf 11879456905) (lf 123154631229468) (lf 1044946176975650878) (lf 11879456905)) (node (lf 4228259887) (lf 8633895973994342301736) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 6125012668180596998164) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 116553870278663) (lf 2214797333) (lf 2214797333)) (node (lf 171531867324440) (lf 1026943867054456876) (lf 171531867324440) (lf 171531867324440)) (node (lf 12765696389844702937114) (lf 936839989810561062) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162391) (lf 1044919786011836438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3490125) (lf 6125057710773940551712) (lf 1335431)) (node (lf 10625756950164750401552) (lf 7822239225953552613400) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933166964805) (lf 139654083887216) (lf 48933166964805) (lf 48933166964805)) (node (lf 127558718603428) (lf 7674593206973476683784) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 42334217805837) (lf 3416479) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 3288670247) (lf 1008906378532012060) (lf 3288670247) (lf 3288670247)) (node (lf 14966972615) (lf 1117021358502264890) (lf 14966972615) (lf 14966972615)) (node (lf 17114685615) (lf 1044919785340747788) (lf 17114685615) (lf 17114685615))) (node (node (lf 12013723795) (lf 136348770959404) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 62125695672361) (lf 8043735271623384268840) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967054535) (lf 9150621005030519259220) (lf 14967054535) (lf 14967054535)) (node (lf 16712122584) (lf 7674566191972782178324) (lf 16712122584) (lf 16712122584))) (node (node (lf 119307280490633) (lf 981901276328181844) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325167) (lf 136351656640566) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357932668928030) (lf 5460866824533992112136) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 1044928582104989718) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 7453376406470775062560) (lf 4630618117)) (node (lf 11476983971) (lf 1116976278525247512) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8043699250522946633782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 7453367386077380771848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 83571943768088) (lf 7969786166841337839658) (lf 81605370723245044590002182)) (node (lf 128104447385737) (lf 1144030862041055260) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901283135817486237712) (lf 1117009263874179144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 7453232280287582666764) (lf 16174948529) (lf 16174948529))) (node (node (lf 116558434312338) (lf 15033171979) (lf 116558434312338) (lf 116558434312338)) (node (lf 12282388643) (lf 475180) (lf 12282388643) (lf 12282388643)) (node (lf 1108004269683425430) (lf 8486529217773582450784) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140204243140798) (lf 6494019607249497178132) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590831888008332066826) (lf 1053967666459263076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 15033172040) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 6272559592575707807752) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 7969930271034297679894) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3457381) (lf 7453250307880231714852) (lf 319495)) (node (lf 125355601207458) (lf 9150593950447406153752) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921925) (lf 8634085132875273601078) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 5682263784414951669772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187857) (lf 1035911486507892760) (lf 7674728336952530599984) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 11274764328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1117018059967332424) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8191264172823892541452) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 17046790270) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 112155286781996) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 720652914045222924) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 7674755343157132083220) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 756688305114120216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 119860995244116) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958062288) (lf 7674521149379438624776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309881) (lf 7305649328194964455450) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7453367395972985421850) (lf 286731)) (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 128658162139236) (lf 43435608825923) (lf 43435608825923)) (node (lf 8634112179769926238370) (lf 7231862342004387381256) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 756688309476966532) (lf 3473779) (lf 7453250308979743342630) (lf 756688309476966532)) (node (lf 127005875314855) (lf 589852) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 1026932871938015290) (lf 6376005711) (lf 6376005711)) (node (lf 16175161575) (lf 7453160222693544607756) (lf 16175161575) (lf 16175161575))) (node (node (lf 14027202705) (lf 139647305891868) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 11879702699) (lf 1116985074618155048) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486509076) (lf 9150621000632472748108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 7305604288900155785236) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797321) (lf 123151745351691) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751532957909018) (lf 1117024657037197356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 909820591069544490) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1044923084546768918) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3244369) (lf 8191102054232423186464) (lf 1597579)) (node (lf 10805780625) (lf 8855256894083166552088) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964745) (lf 1053942375476838454) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3539325) (lf 7453376409769309945894) (lf 112709673787525)) (node (lf 26940786647049) (lf 112155286896668) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523156041) (lf 1008918473160097864) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262452797614) (lf 7010483400919983849484) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 7748434236364146507923) (lf 475147) (lf 8191291228506517274698) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 9371900844932887904296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564253847) (lf 9150666041026793046100) (lf 14564253847) (lf 14564253847)) (node (lf 1007723) (lf 6125057704176870785044) (lf 1007723) (lf 1007723))) (node (node (lf 972865490711134356) (lf 1144030862913814612) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564849) (lf 14227767354) (lf 1564849) (lf 1564849)) (node (lf 140202833862875) (lf 6272523563778688778248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293473) (lf 7453340372176197894166) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 1044946174962384928) (lf 10000343173)) (node (lf 15235113123) (lf 8412634115505134338072) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 8855355989767643299894) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 7453376393276635529224) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 819738704125280280) (lf 1044942877098541098) (lf 1433745)) (node (lf 8560081976655523119240) (lf 1117024657037197340) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353743) (lf 1035947767908483144) (lf 132506252353743) (lf 132506252353743)) (node (lf 958563) (lf 7969759128750899150860) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 3691405351) (lf 14630469676) (lf 3691405351) (lf 3691405351)) (node (lf 53332287332425) (lf 9150666047623862812768) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 7969786154746709934100) (lf 3227907) (lf 3227907))) (node (node (lf 86871821664394) (lf 1144042957541720170) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161600707) (lf 16107044936) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 7453151213295266594824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 6051252716781923729434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3408231) (lf 7231916400593078714404) (lf 1368199)) (node (lf 125355601207428) (lf 9371981900930087698456) (lf 125355601207428) (lf 125355601207428)) (node (lf 1495239061920104516) (lf 8486529194683838267446) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9150666052579048063144) (lf 6272559594774731063308) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957261) (lf 1143997877296545816) (lf 7674755358550294872112) (lf 5435957261)) (node (lf 128654337392778) (lf 119858042454056) (lf 128654337392778) (lf 128654337392778)) (node (lf 6107586579) (lf 1117019159478976584) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1044949472155140108) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 954863185889493046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 123151745351724) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 909804098797781004) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 8191291198819703324692) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 9150341748868272947224) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 128657088397396) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709555343520) (lf 6051225685288554807304) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 6272640667264605274138) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3490121) (lf 1044943975536443418) (lf 548899)) (node (lf 1318945) (lf 126454038577176) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 128658296356966) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603345245797105700) (lf 7969732104954111623176) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 221195) (lf 3424633) (lf 7453277330577507614758) (lf 221195)) (node (lf 8486285992611741450374) (lf 15033171996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322848423588720623686) (lf 1026940568519524410) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114734823) (lf 6125012663782550487052) (lf 17114734823) (lf 17114734823))) (node (node (lf 1812111379) (lf 92363808899083) (lf 1044946177378304068) (lf 1812111379)) (node (lf 11745452199) (lf 981877083783888936) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708356) (lf 9372026965513663807564) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781943) (lf 6051252713483388846100) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 128652189450312) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576148511) (lf 112162400469046) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410617757850) (lf 909823889604427824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 6494001593950499291158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7453277327278972731424) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1053925882802421784) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 981884780365283382) (lf 48933703852041) (lf 48933703852041)) (node (lf 1612353544697462822) (lf 7453277314084833198088) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 112159649513604) (lf 3441023) (lf 7969903258232626429990) (lf 112159649513604)) (node (lf 97318121824421) (lf 125351037042716) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434569) (lf 1080976068271767624) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144042963649282222) (lf 7674566187574735667212) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 46731190509573) (lf 1138760) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686383) (lf 9150593959243499175976) (lf 16174686383) (lf 16174686383)) (node (lf 14161600663) (lf 8486511200076538052698) (lf 14161600663) (lf 14161600663)) (node (lf 2089087) (lf 7305649324896429572116) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1053962168901124186) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 15435874362) (lf 12752126112) (lf 12752126112)) (node (lf 15101321375) (lf 7453115184498247565320) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 55528357437477) (lf 8412670144302153367576) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 8486457137089800208438) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076843046387410583718) (lf 7674755336560062316552) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 954846692946640920) (lf 8191264189316566958122) (lf 1695883)) (node (lf 1400875) (lf 954855485616783400) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1026943867054456904) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 7969786150348663422988) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 16107266160) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680295) (lf 15704342572) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972287513) (lf 9372026979807314968678) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 83567715778584) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 119860458373196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1044916486537379848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 7231844337501482516506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3391851) (lf 1044931881579446308) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 92362869375004) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 8855491097756464660534) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621449384) (lf 7305577262904345001996) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3288604689) (lf 1105948) (lf 1044949474571059248) (lf 3288604689)) (node (lf 26941055082509) (lf 128654135607336) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1144046255204073544) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 6272568606372032331796) (lf 958549) (lf 958549))) (node (node (lf 1677910037) (lf 1026920779659116598) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 136347495497772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026649) (lf 765696606900404250) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211535) (lf 6051225692985136201750) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 83567715909656) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 123159932829786) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 7010456377123196321800) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 1044926383350136858) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1044946174559731738) (lf 1204357)) (node (lf 10625473221738958618640) (lf 139648178307096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503777987) (lf 131957099724906) (lf 15503777987) (lf 15503777987)) (node (lf 128108474425509) (lf 7010510420318724866056) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1269899) (lf 3187075) (lf 7674701309857208188966) (lf 1269899)) (node (lf 1384489) (lf 16107044892) (lf 1384489) (lf 1384489)) (node (lf 1712335) (lf 1080987063388209210) (lf 1712335) (lf 1712335)) (node (lf 17114685671) (lf 7305604284502109274124) (lf 17114685671) (lf 17114685671))) (node (node (lf 10403094675) (lf 4832198663) (lf 1044957172494745668) (lf 10403094675)) (node (lf 1433767) (lf 1116985074618269736) (lf 1433767) (lf 1433767)) (node (lf 118761551593620) (lf 9150593983432754987092) (lf 118761551593620) (lf 118761551593620)) (node (lf 1693419988264583256) (lf 7010483405318030360596) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119307817394327) (lf 954875280517398604) (lf 119307817394327) (lf 119307817394327)) (node (lf 96114251522628260181950494) (lf 125356540198966) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 127556100464702) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 1044926383081701398) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7969849211738563002400) (lf 2483101701)) (node (lf 11208532131) (lf 1008889885857742872) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1053942375476953142) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 7453340364479616499720) (lf 16577798375) (lf 16577798375))) (node (node (lf 385035) (lf 9060286475) (lf 1044949473899970598) (lf 385035)) (node (lf 128104984289447) (lf 136347495497756) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 1026937269984591944) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723467824) (lf 7674584201973245181964) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686353) (lf 9150638995239772962856) (lf 16174686353) (lf 16174686353)) (node (lf 16577519767) (lf 9371981937213971415130) (lf 16577519767) (lf 16577519767)) (node (lf 17114783967) (lf 8191093040436098662420) (lf 17114783967) (lf 17114783967))) (node (node (lf 32437673615379) (lf 1117015862219309152) (lf 32437673615379) (lf 32437673615379)) (node (lf 5033746499) (lf 17046683706) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 5682263782215928414216) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 9371900836136794882072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226456714) (lf 9371900852629469298742) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803303) (lf 1044949471886704648) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433759) (lf 1008889885857349643) (lf 7453340386469849055280) (lf 1433759)) (node (lf 58827831894059) (lf 1035920280117411880) (lf 58827831894059) (lf 58827831894059)) (node (lf 8855446076609906966672) (lf 1117015860944044104) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 7453376395475658784780) (lf 811059) (lf 811059))) (node (node (lf 10268893331) (lf 16644137080) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 954863182198259756) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 909801899371872264) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 756688303235072024) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505150531) (lf 128656551526476) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 6493929528659879837704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178809) (lf 7969714100451206758426) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014209030) (lf 3375473) (lf 7453367401470543560740) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 360476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936861435992506508) (lf 119852807815226) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630370142498865194) (lf 8191020978444014092300) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 10805715085) (lf 9328721948) (lf 7453376422963449479230) (lf 10805715085)) (node (lf 1351106279510409228) (lf 819747495050919976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 9371900864724097204300) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7674521155976508391444) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910025) (lf 125353654517818) (lf 1677910025) (lf 1677910025)) (node (lf 8120508441) (lf 1117009263874179116) (lf 8120508441) (lf 8120508441)) (node (lf 52232909840411) (lf 765699905435287584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7305604289999667413014) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1026904284635430936) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 136354072559706) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 1044919785072312328) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7453340374375221149722) (lf 286725)) (node (lf 10671579287) (lf 10201022488) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 6125057697579801018376) (lf 15504007331) (lf 15504007331))) (node (node (lf 6198790635083801870468) (lf 3506545) (lf 7969930278730879074340) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 139646432804892) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 131948912115770) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 6272568601973985820684) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940553) (lf 128652189450268) (lf 7969930293024530235454) (lf 14026940553)) (node (lf 3154468903) (lf 9371765736944066543656) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 8486529206778466173004) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 6272586620770541846548) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 116553870278667) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 1080987063388209196) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 127554489901094) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 6272613643467817746454) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3408207) (lf 6493992592248802672672) (lf 1597575)) (node (lf 10805829785) (lf 8264961083723387158552) (lf 10805829785) (lf 10805829785)) (node (lf 40136939708425) (lf 139654620758136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1044961022799544484) (lf 7969741112153366380552) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 7674728331454972461094) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 1080963973643681820) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 1144050653250650170) (lf 1695943) (lf 1695943)) (node (lf 17114652879) (lf 6051252709085342334988) (lf 17114652879) (lf 17114652879))) (node (node (lf 14161207443) (lf 12214919222) (lf 1044949476047454278) (lf 14161207443)) (node (lf 62125695672337) (lf 8265096200508301541416) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577716441) (lf 9371981933915436531796) (lf 16577716441) (lf 16577716441)) (node (lf 136905708339416) (lf 7969714097152671875092) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 119307817394313) (lf 1026937272601968724) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 12913288357382577569822) (lf 5682227753418909384712) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 7453277321781414592534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 7674755349754201849888) (lf 2483200005)) (node (lf 12013854883) (lf 1143997876692123672) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007367) (lf 7674728314962298044424) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 83572212203544) (lf 1044931881982099498) (lf 1187979)) (node (lf 128104984289417) (lf 1026943867054456860) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298454544) (lf 1144030862041055304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789224625) (lf 1044926382410612748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954846693886673028) (lf 15033524320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388627) (lf 589868) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568620961942) (lf 9371972933313251541088) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 1080989264223535204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 15301640264) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 6493920521460625080328) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 8191291199919214952470) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3506533) (lf 7674611236765148987428) (lf 581639)) (node (lf 1026913085091496068) (lf 8855464059666025971736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 8855446061760190873654) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 5903624713299868942348) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140957193) (lf 1053925885017407512) (lf 7453376415266868084784) (lf 1140957193)) (node (lf 95668988559498) (lf 11274879016) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 1144039658134208584) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 1044946173620207628) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 100064618414134) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322647) (lf 125351036928044) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 738667312554737676) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 7969903248337021779988) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 7822176175558769311768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734143692805) (lf 123159530176596) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709958062240) (lf 7969669054559328321544) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 1044942876024799258) (lf 548875)) (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 131956697071716) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069))) (node (node (lf 756688309946753158) (lf 3252619) (lf 1044928583178731558) (lf 756688309946753158)) (node (lf 127005338427555) (lf 13690830876) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 1053954470104891450) (lf 5302214727) (lf 5302214727)) (node (lf 17114734827) (lf 7674521151578461880332) (lf 17114734827) (lf 17114734827))) (node (node (lf 7674638256168252833928) (lf 92368305225768) (lf 7969885260326791331908) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 1144006672785031208) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 9371981929517390020684) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 7453178241490100633620) (lf 2089207) (lf 2089207))) (node (node (lf 48930482233353) (lf 123154631229512) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104749883086422042) (lf 1144050653250650156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244874) (lf 909820591472197674) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326231) (lf 6272631657866327261206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1044926383752790048) (lf 1335443)) (node (lf 15100813465) (lf 9150404799263056248856) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852101) (lf 1080963973643714614) (lf 48933703852101) (lf 48933703852101)) (node (lf 1612353544697692230) (lf 7453250292487068925960) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 79174300680324) (lf 3359103) (lf 7674737338654227218470) (lf 79174300680324)) (node (lf 2751766537) (lf 116553870278684) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412365) (lf 1026932871938015304) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080992568866095278) (lf 7231844329804901122060) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1220629) (lf 1138746) (lf 1044949476315889738) (lf 1220629)) (node (lf 11216124826914795094032) (lf 9150566937645734903848) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577667223) (lf 9372026969911710318676) (lf 16577667223) (lf 16577667223)) (node (lf 1007707) (lf 6272631656766815633428) (lf 1007707) (lf 1007707))) (node (node (lf 972861642219094152) (lf 1008926172627337306) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564833) (lf 14630469690) (lf 1564833) (lf 1564833)) (node (lf 123710025195679) (lf 6493884492663606050824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 7674701301061115166742) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7969930276531855818784) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 8855355973274968883224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 9371864823832450269238) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781927) (lf 7674737322161552801800) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 819738704393715736) (lf 7453376411968333201450) (lf 1695889)) (node (lf 1044928033423917192) (lf 11274649640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353741) (lf 1053962166686400584) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007735) (lf 1044928581433901068) (lf 1007735) (lf 1007735))) (node (node (lf 30238650343447) (lf 15704580202) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309031) (lf 15033172012) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 9372026976508780085344) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 1117024658312331376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 16643981384) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 7674512142180183867400) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3424615) (lf 7453277329477995986980) (lf 1630343)) (node (lf 1368103) (lf 92361929850908) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 8855464076158700388406) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080992019110461608) (lf 6493920523659648335884) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214731785) (lf 1143997877564981272) (lf 7969903263730184568880) (lf 2214731785)) (node (lf 26941055131685) (lf 123156577386536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 1117021358502264904) (lf 1745107) (lf 1745107)) (node (lf 135255098540210) (lf 1044953870201716748) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1253401) (lf 981884783385329718) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161174) (lf 126450682888236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 936825696159399948) (lf 16711884953) (lf 16711884953)) (node (lf 3260685) (lf 1044949472692011028) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 9371702677753190219800) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7231871359099246788634) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 7674755346455666966554) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 128653061865496) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 131956831289446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604253569890156580) (lf 8191093033839028895752) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 352267) (lf 3449251) (lf 7969786164642314584102) (lf 352267)) (node (lf 8486322021408760414342) (lf 15301640220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027448523) (lf 1117012562409111610) (lf 14027448523) (lf 14027448523)) (node (lf 16175128751) (lf 6272586616372495335436) (lf 16175128751) (lf 16175128751))) (node (node (lf 1812127763) (lf 1026913083346157608) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 12819226795) (lf 1008898681950765096) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 9150566961834990714964) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023607) (lf 6125039689778361270292) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 136348770959432) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (node (lf 999919527894007962) (lf 909823890007081008) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3473749) (lf 1044931881311010848) (lf 1089541)) (node (lf 2617548835) (lf 918817891968155672) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 1008906378532159542) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257891) (lf 7674638242969750470664) (lf 15638257891) (lf 15638257891))) (node (node (lf 139275) (lf 3473791) (lf 8191264187117543702566) (lf 139275)) (node (lf 92919941079177) (lf 126450682888220) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 1117004865827602504) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1044923083875680268) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 13691347020) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879653521) (lf 9371954888128416448552) (lf 11879653521) (lf 11879653521)) (node (lf 16577716423) (lf 8855446081551400173658) (lf 16577716423) (lf 16577716423)) (node (lf 1720444884832141406) (lf 7453223277486374420500) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 32437673631771) (lf 1080983766665396314) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 15704342586) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 7674476113383164837896) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 7305658340891777351716) (lf 13221601413)) (node (lf 55528357404677) (lf 8634031073187070640152) (lf 55528357404677) (lf 55528357404677)) (node (lf 129207314768067) (lf 8634031089679745056822) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404901) (lf 7969903241739952013320) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302663) (lf 981868290979348504) (lf 1044946175633473578) (lf 1302663)) (node (lf 32438747504683) (lf 981877083783659560) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670284) (lf 1035951066443415624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007715) (lf 1044931879968833548) (lf 1007715) (lf 1007715))) (node (node (lf 10256632915856673923078) (lf 16643981319) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307581975) (lf 16107044908) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 9372026982006338224234) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 954846689523630104) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 5682272789415183171592) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260721) (lf 7305631313796454940698) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 7453340379872779288612) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1053934678895296540) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 9372026953419035902006) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 229387) (lf 1044953872617635888) (lf 5436088337)) (node (lf 1351106279510458404) (lf 131952670539816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1794259) (lf 1144050653250650184) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 7231799298206673846292) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 1116992772206690358) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691323417) (lf 954875276826345516) (lf 3691323417) (lf 3691323417)) (node (lf 136904298930329) (lf 792718204664676378) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244303) (lf 6125012669280108625942) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 918817891967926296) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7305604282303086018568) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7305676349792728727578) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 7969930273233320935450) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 819738698957897752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503843527) (lf 136355146301546) (lf 15503843527) (lf 15503843527)) (node (lf 125909316706469) (lf 7231871349203642138632) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3219847) (lf 7969849215037097885734) (lf 1400971)) (node (lf 26940786663461) (lf 16643981340) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 1053967664244621370) (lf 13893198023) (lf 13893198023)) (node (lf 15772475599) (lf 7453178237092054122508) (lf 15772475599) (lf 15772475599))) (node (node (lf 12013707411) (lf 9328721964) (lf 7674755370644922777670) (lf 12013707411)) (node (lf 1564847) (lf 7822338313941447966760) (lf 1564847) (lf 1564847)) (node (lf 14967054547) (lf 9150611997831264501844) (lf 14967054547) (lf 14967054547)) (node (lf 136905775456473) (lf 7231844334202947633172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280507017) (lf 981896878281670732) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 126456051843126) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451407) (lf 972891876573773904) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 6494019608349008805910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 8191210140623480274976) (lf 4630585349)) (node (lf 11476967587) (lf 1026904284635660312) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1080963973643829302) (lf 50032947060803) (lf 50032947060803)) (node (lf 15638257863) (lf 7674701293364533772296) (lf 15638257863) (lf 15638257863))) (node (node (lf 385055) (lf 83572212072472) (lf 1044953871946547238) (lf 385055)) (node (lf 128104447402121) (lf 1008918473160097820) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 1035944469373550664) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 7969732107153134878732) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108257235077) (lf 14630871130) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026295952) (lf 9150666016837537234984) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108007568621060294) (lf 8855491117547673960538) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114783935) (lf 7453232284685629177876) (lf 17114783935) (lf 17114783935))) (node (node (lf 50031738740763) (lf 1144037459983581280) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 13690830920) (lf 6644359235) (lf 6644359235)) (node (lf 14967070879) (lf 5903624711100845686792) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7674755344256643710998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 8191102056431446442020) (lf 7231862348606289805445)) (node (lf 125905424130211) (lf 8412697165899917639704) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058123378647646346) (lf 8486484158687564480566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404841) (lf 1044953869933281288) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1695903) (lf 1008889888743620632) (lf 1044939578966261808) (lf 1695903)) (node (lf 58827831861283) (lf 1053934678895329320) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670224) (lf 1035953265466703944) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 679987) (lf 1044943974596919308) (lf 679987) (lf 679987))) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 1080963973643681836) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 909801899774525448) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 92369177608216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042021443) (lf 131955086458956) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 7231799291609604079624) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211577) (lf 8191075029336124031002) (lf 3211577) (lf 3211577)))) (node (node (node (lf 84122371432581) (lf 3408241) (lf 7674728330355460833316) (lf 84122371432581)) (node (lf 88859811120685952419553286) (lf 4832198684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936861435992506508) (lf 123151745351738) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630370142498668586) (lf 1044916486805815308) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 11879456909) (lf 112159514787868) (lf 7674755366246876266558) (lf 11879456909)) (node (lf 1433647) (lf 819747495990444072) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 7969669061156398088212) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 128652189450298) (lf 48929945346057) (lf 48929945346057)) (node (lf 171527438139416) (lf 1144030862041055276) (lf 171527438139416) (lf 171527438139416)) (node (lf 50033349713947) (lf 909815093511405600) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 7453178242589612261398) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 1053925882802307096) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964839618) (lf 139652607492186) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789635) (lf 6051252706886319079432) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 7969849208440028119066) (lf 548869)) (node (lf 12819095707) (lf 10201137176) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 136354475212896) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772442819) (lf 6272631650169745866760) (lf 15772442819) (lf 15772442819))) (node (node (lf 684626317392527492) (lf 3359091) (lf 1044949473765752868) (lf 684626317392527492)) (node (lf 100617059377319) (lf 12214255644) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465227) (lf 136347495497786) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 6493929530858903093260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 131950724382748) (lf 8191291221909447508030) (lf 11879587985)) (node (lf 4228243499) (lf 1026913080728567848) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 9150611993433217990732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2040055) (lf 7010456383720266088468) (lf 2040055) (lf 2040055))) (node (node (lf 48929945329673) (lf 116557561364552) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1080989262411497516) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 792727000757698602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7453205264187376533526) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3178833) (lf 7453223284083444187168) (lf 1204363)) (node (lf 123705863954585) (lf 8412535036313332006936) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933703852103) (lf 981884780365168694) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 8191102041038283653128) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 7969876236634862157862) (lf 81000833945388945089052676)) (node (lf 2751782921) (lf 1144014369366392860) (lf 2751782921) (lf 2751782921)) (node (lf 1827023) (lf 954875276826345544) (lf 1827023) (lf 1827023)) (node (lf 17114652847) (lf 6125039685380314759180) (lf 17114652847) (lf 17114652847))) (node (node (lf 12013756563) (lf 12214255627) (lf 1044953874094030918) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 8412670153098246389800) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967054487) (lf 9150639019429028773972) (lf 14967054487) (lf 14967054487)) (node (lf 16712007896) (lf 8191075026037589147668) (lf 16712007896) (lf 16712007896))) (node (node (lf 720660063086346376) (lf 1035944471588290644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551833759) (lf 589882) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321435) (lf 5903588682303826657288) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 7969786155846221561878) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 7969903254934091546656) (lf 4630814725)) (node (lf 15235080355) (lf 7822338305145354944536) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 8412634131997808754742) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007335) (lf 7969876220142187741192) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187975) (lf 10201653272) (lf 7453340383171314171946) (lf 1187975)) (node (lf 792726454291169416) (lf 1080989262411497500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 1008926169741606984) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506722107568) (lf 7453250294686092181516) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 116558232961156) (lf 15301927012) (lf 116558232961156) (lf 116558232961156)) (node (lf 100067571941522) (lf 13690830892) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108007568218308758) (lf 9371981940512506298464) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3187075) (lf 7969759133148945661972) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 15435874376) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 7231790284410349322248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 1044949472826228758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3539301) (lf 7969759141945038684196) (lf 1122439)) (node (lf 1026913085091496068) (lf 9150611964845915668504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 6051198665889813790732) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 1080947482513244184) (lf 7674737344151785357360) (lf 2214731789)) (node (lf 1053937981793255562) (lf 112161460944936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933395) (lf 1053968763756265544) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7969930265536739541004) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 100064886849590) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 136347495383084) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 882782501033508876) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 8191264177221939052564) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 55530236715013) (lf 125358553464916) (lf 55530236715013) (lf 55530236715013)) (node (lf 123709957996704) (lf 1044917586049024008) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 7969732114849716273178) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3408201) (lf 7453376403172240179226) (lf 286739)) (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 136354743648356) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531981545509) (lf 7453223270889304653832) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1138699) (lf 3375481) (lf 7010555472807673069606) (lf 1138699)) (node (lf 127005875298467) (lf 14227767324) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1053958868151468090) (lf 6375989323) (lf 6375989323)) (node (lf 16175161551) (lf 1044917586317459468) (lf 16175161551) (lf 16175161551))) (node (node (lf 1204243) (lf 11275395112) (lf 1044943978355015748) (lf 1204243)) (node (lf 12819243183) (lf 918826688061177896) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 9371999943915899535436) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 7674539170375017906196) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959257) (lf 125353654517832) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 12214288438) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 936842188833816618) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7453250305681208459296) (lf 1597587)) (node (lf 15100813457) (lf 9371765728147973521432) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 918834384642572342) (lf 44535120437257) (lf 44535120437257)) (node (lf 1612353544697692198) (lf 7231916385199915925512) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 918813498284261508) (lf 3383707) (lf 1044943976341749798) (lf 918813498284261508)) (node (lf 3288670217) (lf 119852807815196) (lf 3288670217) (lf 3288670217)) (node (lf 62127843434573) (lf 1035940071326974024) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262452601006) (lf 7305631306099873546252) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 46731190509587) (lf 589831) (lf 8191327257303536304202) (lf 46731190509587)) (node (lf 11879702697) (lf 9371927866530652176424) (lf 11879702697) (lf 11879702697)) (node (lf 14967005383) (lf 9372062998708729348180) (lf 14967005383) (lf 14967005383)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 972865490711134344) (lf 1026940571136852058) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819243169) (lf 15033172026) (lf 12819243169) (lf 12819243169)) (node (lf 15101321423) (lf 7010393326728413020168) (lf 15101321423) (lf 15101321423)) (node (lf 3227941) (lf 7969849206241004863510) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 1044949473497317408) (lf 13221568645)) (node (lf 1351717) (lf 9150503878454858579992) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 8043735279319965663286) (lf 129206375243971) (lf 129206375243971)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 83571943997464) (lf 7674755355251759988778) (lf 1302667)) (node (lf 1044931881915957384) (lf 92362869407784) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 123709085556881) (lf 1080983764853276744) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 15704612970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309015) (lf 15301640236) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332377) (lf 8855473108646722584676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 7969849205141493235732) (lf 3260675) (lf 3260675))) (node (node (lf 119857371897994) (lf 10200776728) (lf 119857371897994) (lf 119857371897994)) (node (lf 14161633475) (lf 17046683720) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7969660047360073564168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 6272613645666841002010) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3457383) (lf 7674638258362913259556) (lf 1122313)) (node (lf 30239724216359) (lf 11274616860) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495237412451287052) (lf 8855473083357955145782) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117020816129425576) (lf 7010429357724455305228) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288473609) (lf 92368305192988) (lf 8191264192615101841456) (lf 3288473609)) (node (lf 26941055131661) (lf 125355600674856) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 1144042956669141064) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 5682272796012252938260) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 981884783653765174) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 128649974579244) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 936825696562053132) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 1044953870738587668) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 10200907800) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 136353669906516) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 7969903251635556663322) (lf 1106053)) (node (lf 53328528777241) (lf 131951596797976) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106405347334) (lf 136354877866086) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1603345245796859940) (lf 1044925282630533128) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 614411) (lf 3473785) (lf 1044931881713664038) (lf 614411)) (node (lf 8486322024707362447494) (lf 15435874332) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027448519) (lf 1144034160575987770) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 7010456379322219577356) (lf 17114734799) (lf 17114734799))) (node (node (lf 5570256915) (lf 1035920282600914984) (lf 1044949475913236548) (lf 5570256915)) (node (lf 1433771) (lf 1026913080728682536) (lf 1433771) (lf 1433771)) (node (lf 972894631594852500) (lf 9371927890719907987540) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 6272613642368306118676) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507029) (lf 139647037456456) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732412989545260630046) (lf 119858981978166) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 909831586185822270) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7674593214670058078230) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7453340377673756033056) (lf 872488965)) (node (lf 2885984291) (lf 954846689523990552) (lf 2885984291) (lf 2885984291)) (node (lf 12101424440460528091144) (lf 1026920777310076982) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 128108608643271) (lf 7969786148149640167432) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 3506559) (lf 1044946175365038118) (lf 385041)) (node (lf 128104447402149) (lf 128649974579228) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 981901273039798344) (lf 53331750395977) (lf 53331750395977)) (node (lf 24696987728) (lf 7231862344203410636812) (lf 24696987728) (lf 24696987728))) (node (node (lf 83418980732527781374738436) (lf 14228185172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686377) (lf 8855464068462118993960) (lf 16174686377) (lf 16174686377)) (node (lf 14966907031) (lf 9371954915616207143002) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884832141374) (lf 7674584206371291693076) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 32437539397651) (lf 1144034161448697946) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 16107044922) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1044912088490803208) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 7453232293481722200100) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 8855392002071987912728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8043708269824413548682) (lf 8855392018564662329398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 1008889885857349639) (lf 1044949474168406058) (lf 1433735)) (node (lf 32438613270563) (lf 1008898681950535720) (lf 32438613270563) (lf 32438613270563)) (node (lf 1008921229322190992) (lf 1053965465221333064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007699) (lf 7453340366678639755276) (lf 1007699) (lf 1007699))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 16643981356) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 630578722474393608) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 7969876226739257507860) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1026904284635299864) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 125358016593996) (lf 55530236715075) (lf 55530236715075)) (node (lf 1585320401457250336) (lf 5903633718300100444168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 7453205266386399789082) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 7674701308757696561188) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 1116985074618007580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 112155286896698) (lf 114912724033677) (lf 114912724033677)) (node (lf 58830516477995) (lf 7674512144379207122956) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 1138716) (lf 7453367415764194721854) (lf 5436219409)) (node (lf 1351106279510458380) (lf 136350717116456) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 8855392030659290234956) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 1116992772475125814) (lf 2214797335) (lf 2214797335)) (node (lf 8120623145) (lf 981896874993221676) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454554264) (lf 909811794976522266) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 6272586621870053474326) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 954846689523761176) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 128657491050586) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7453250302382673575962) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1044949473094664218) (lf 1597573)) (node (lf 10625756950164884652048) (lf 819738699897421848) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 139653681234026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474179749) (lf 7305658325498614562824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1663115) (lf 3375485) (lf 1044939578295173158) (lf 1663115)) (node (lf 2751782949) (lf 17046683676) (lf 2751782949) (lf 2751782949)) (node (lf 14966972619) (lf 1080989262411497530) (lf 14966972619) (lf 14966972619)) (node (lf 15772475567) (lf 7674539165976971395084) (lf 15772475567) (lf 15772475567))) (node (node (lf 14161191059) (lf 119856096297004) (lf 7969903275824812474438) (lf 14161191059)) (node (lf 1450033) (lf 8412634124301227360296) (lf 1450033) (lf 1450033)) (node (lf 14564352199) (lf 9371972926716181774420) (lf 14564352199) (lf 14564352199)) (node (lf 136905708339416) (lf 7305631310497920057364) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954912905) (lf 1053954472319729740) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292319) (lf 128655075131446) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393756454942) (lf 127557308473424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 7453250300183650320406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 7453367399271520305184) (lf 1409392645)) (node (lf 12013838499) (lf 1053925882802536472) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1116992771199664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257831) (lf 1044939576281907208) (lf 15638257831) (lf 15638257831))) (node (node (lf 647199) (lf 756688309341978648) (lf 1044957170481479718) (lf 647199)) (node (lf 97318121808009) (lf 1117004865827602460) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750363153) (lf 1053958868151468104) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175145169) (lf 1044925282898968588) (lf 16175145169) (lf 16175145169))) (node (node (lf 83572884127876) (lf 15033171975) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466419) (lf 9372062974519473537064) (lf 1466419) (lf 1466419)) (node (lf 999917878626533526) (lf 9371999951612480929882) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 140204310257855) (lf 7969741118750436147220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707987) (lf 1035953267681312868) (lf 50031738707987) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 14227767368) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612367) (lf 6051198663690790535176) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522857) (lf 7969903249436533407766) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73735) (lf 3391845) (lf 1044926384021225508) (lf 73735)) (node (lf 125905424130181) (lf 8412724187497681911832) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478159274122) (lf 9371927874227233570870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 1044957168468213768) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1695919) (lf 1026904286984699928) (lf 7305793455477668479024) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 1116985074618040360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898653840) (lf 1053967664244621384) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111830139851395718072385586) (lf 7674755338759085572108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 17046757502) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 1116992771199516716) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 666609718516678668) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 7969885233938512265236) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 6715371531134182948888) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 136353133035596) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 7305586267904576503816) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 6125057707475405668378) (lf 3227961) (lf 3227961)))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 7453376408669798318116) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 112155286667292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968260748) (lf 125351037042746) (lf 114362968260748) (lf 114362968260748)) (node (lf 13355992207350703931434) (lf 5682272791614206427148) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14026940557) (lf 116557561364508) (lf 7969903271426765963326) (lf 14026940557)) (node (lf 3288719403) (lf 7822239234749645635624) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8412724216084984234060) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 5903651739295679725588) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 112155286896647) (lf 5972893719) (lf 5972893719)) (node (lf 171531867439128) (lf 1026940568519524396) (lf 171531867439128) (lf 171531867439128)) (node (lf 12765696389844703002698) (lf 909815093914058784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195157) (lf 7969687076654419230742) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 1080947480969183256) (lf 10805829783) (lf 10805829783)) (node (lf 954875284410613892) (lf 125359358771296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789603) (lf 6125039683181291503624) (lf 15369789603) (lf 15369789603)) (node (lf 3457347) (lf 7969786158045244817434) (lf 3457347) (lf 3457347)))))))
set_option maxRecDepth 524288 in
private def p41626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a903d20701854b463ba926f00ed1d4602f803b046e1d44171477b8ef6030a967c05f02ea05428b2c5cf22c94b36937882aa5971dc40615201a40209e2964c17b24294b1e02f82a1007601ca962c385072d4b0e93787d2a58305d407682a50602485602f924d109a1eec13b800f000a4852926c05f0ec61e2c926523fa47e09f23fbc8790fed4afe362833ca57b173c95dc0c32437486c11052b9822a07c404a838506aa070495692430f25488e00a80c324461d2295bc84d0f914ad618886b2901b1fec40652b3847a09823b9c7730185459606184c522ca1dc2958d27104354abe11d8260a55b04540a751f180d647c2955c8b10fcf228c3f352a9a4861e9a953c8790f8d4a96033804b02060222951c2df2543029494fc7c9109a1dba94ec09901fa497294dc55117914a6611685eaa52f28545f5813115311d463e48015109a1d4294ac30d05214a4e3988891114622823acc759106d47c618691f0a523137c2ea483f914620fa947d2430f89224e44a88928ef31de40614831914620c28ccc7c123320c9a946c20707514a2e02480f900ce494a944c341072a0e2a943c0fb247122b645788ad23994a160cc808aa507126c0705281894e171a93fc04b011549f607c8752a3ef032406791f6a4f7030c91187c2a4f3226c3e051a5809a469293bc5db0a8549d6061923f23fd49ce44687b6a4e31e9c937c88d0ebd499e03182a524cd49b603080c32482055a3f2c8af0fc949ae06e83a8a4d31f0c924832aa4cf00e40395265913a1da28fdd1fb0655453636f8731229a221a39cd2610e71498e37791cd24c31cc48a688aca41b1b7c906885ca4bf03fc92ec0530159496e44e87c2a47f48fc3db523b80c649523a9c099009202b23a3c7b30f761d1c3a9875b101648ea92cc775018548ee91d8076a4af22344035255847209e2929c16d010d49461dd8418a49f05ec91a5191809646423a6c06101de0abc0bd80c30ee21dd43a3874d0eb61e1c926c0730006053a8b4c04d22d1492e05283270ed2492644e87d0a48f027c24a80e0a48b4904061523da47a030a921c88d0f0d49063c3923f911a1dd291ec777231a053a3ebc7530fad48ee0038414a47302648fb478391361e0a91bc061007603b40ba923580e647e606191f90eb548ce43c8794a463466c1935211a4221eca917c1f1029d48b60338086a457226c3d9522980ce0212913c89d0f21200e44d8802a44b030c3c89223913a1dca90fc09505fe03cc90f5207a40e1de2910c063054609dc10d87b311361e8a90fc21b243b030c90dd1f90f45073e04d81cea43304640b552178f1221e43dc5215829e01cc909c7832423226c3ad520f843604d43d2877f913a1dfa906c8af110d09ae04e826aa4170124904c199010d460e04f9182a40f09dc902c7530f75480e18c836e90e7228c43952018f76030c3a9877884d70c54174426384c6007413541d38136074a8ffc23904ed074e09081d2a3fb0c9c8fdc0c30f9e47e644d8770a3ef014405651f58192032c1d451f380d60c648f8c23b0521022e033808a91031ae43abc757110147be37b8737227744ec38d51ed803e00c413051eb809e45628f4c2a30c5d479e081833ca3cb12a423c51e38136074a8f0c71502c20d0c1b651ad8aae12f48d651df8aca1c8a8eec245048e1bb28edc4bd0ba51d663ac8898a3b3020c0d751d7842e17528eac16106dd474e1ea8482a3a31be438d51cf8372077a8e6c6f72381472e1a18032a3931c2439151c7848200ca8e2c6ff0e71470e2e988311146214a8e0c7290e71222644486de8f3b1e74419c895106546fe32d91bd8e0a1c8241ec8af107946ee32d871ea373182c37651b786760ccc070460b805a00bc30551b5862a0b928d9c31305cd20061fa847887db138c27583ed002a200444d8744a363114423c51af8e521cd435b88ad115e21ea8d6c71b0ba6137e449889510a9135626a80cd09bd46ae00d802f07fd46a611e82e4a34f019c08182bf0109469603382c30115468e08e813ea2c30f248b051a1813e12741e4845ea33f064c8cec119027d466e3d9919991361f3a3f8c89b0fe1465e06680dd046146562138e50a317462c2a1519380da1c4420f519180ce04040cf8086a31f20248c6c8790f1118de20f86370c821bb28c5c2030e1a171a8c4c0d301b200ca8c3c6f10c2e46163988861112a2292120c23f04821bb229fc7110a7e01b424e841ea307127c22f51818e0e1c7a8b9c067021245ca8bfc6c7062245f625380e0a2f71b843738540a2f31c143925177820207fc0cc8230a2eb04040339173834a021a424c89b109145c60c98119028145be3818722a2db177c24c84dca2d7019c08182bf011145a603382c30111459e40191659136209a8b1c3110d61458604f849d08ad15162a286e30a7d457e2a0853f0e2245728a8c09f078645428aec49722b701b41e0841ea2b3019c0828088a2af080c2ef84990b8d45560338497083d454e0338105010d4546239849508ad453e2bf8731107a4536457889ea2970c5c174514984860b928a3c72d087e19f28a2c89110bf228c42f42f58e5a0bd48a1c7310f96220c45351418dd61b8c145836ea27f1cb421f8584a27b193c899513b911e44e645788aca26f15d439141cd8252073289ac4f109e600ca899c24306260a6238dc6ef0e35340e25c84bd1a05) (ReplayFast.packedGroup 6 0x1eee95880728ed3024c181838504720b8c3b482a525b11dc6770852b1db51da61818e010f9236ca3afc0930606422c71090291d860e1407781d7006e0bbc3dd40c3a6923fdc7638e2d24323d140c281d9211638b415280ef00c607cc04980390606499c3ad875d0ebe226c44e888d0ee21da43e980c3014e0cb423084850d6a12bc99790cea6930c0c04a93491fde37dc74e823901de0a941779198a693025490c830303e60e149aa823905c61f144469348a6af372c0ec8db2a6ab02547618f3d05de044c0ec82e10f2a070290cc1ff00d2064c90c5343810e4d0c9a9cffd21261ede8608093070a0c2411c87b6a69f024c08981d503814d0e0438789268638b49a783b2a5c3174421992e0a6a3181c019534fa1160a9407780630606026407d934102da064c7a2834d24ce1d6c44d87b304ee08d492e90628f97220c3e55343a6860eca9a6c55707011ede17187c5111a1eda92fc1ed054a03bc11c8063012a0c0c04c818124ce1d6c3af889b111a1dc43e087a70fa6030c16f8221065a0bb425a8fe524be40529a5c18103aa4d1e3c8821aa687025418180870f124d0c11c934102da064c9a4888d0f8a0b8c1c28df71e1a4d149089346a6930c0c3dbc7b7268f018c1a6932523fd4d160779266a68703ec18180870f1238847f7805f01de0e149a0816d03263cf4157803900e61d6c44d87c10f254d060ff933980d205ac07d9338a67b03ec0565339803602b604c80aca66701a40ff819902d54b1618487c3812608e41c282e30f8622743f981f3069a4b12043c789010e0eca3e4c0e905de075c3e45321821e04649249305a60a075c0ea8e74a60b3ac40ec8f208f9302541c282e30f9221343b792490006029296fc30325594b663e2888d0f6e018c18192dea55b03cc1935199a3320b7a950c34d264d494e17782ed1d71492604a81f3070a4ccc0e0475382021d4a3c8c0950f521e9443c889d0f8e1e4496c47f5a4921f0a043c06903fe06640b5801b010d1eee95082e0810f01a40cc8101010d1e263fa87bb2132436c80290c71f560c040f882390f1240dc079927d1dae075c1a8817724411e2611c811503e2024c18080630f123b5c17782df0f8a22343db835125591e26180806306a20a8c8ff87b910f21e240a78173250e3d323ddc7bb1ffa424c8608fa5012607cc1c2830904720d5499c47bb860649f49a093051fee3e7c76381f3022a0d5407487bb20c6494c81781d702ee4aa60f9921b2552086a929c04d00ce0404929835524361e2443c87b926791eee0318235053a09dc3dd884d0f16055a982c303012a08e499093051ef94c8611c809500c60c0c1aa934306aa08e404a806306060e1499082e2a6873a7417782df26434c843e253418606422c7f78f951d8602540f98385022a0bbc17087c9109a1e5c0e081d703b240a499fd1911e794cf60318303054609dc119823520c64cb686a82c304c14c8644687b725594c161c282e30f8a22343db806306064c8c956c2a323fd486e0f9806306aa4ab23fac7f5265a401290ac031005e09a44008146a16b4c142e7921a8feb4c8490a9093211638847f78f9526461e1a3c9c09501320b8c11b925d20ad1e1e08a81f301de017c1c2809506061e4c0e3933d216a1e1c0ba902901f64cfa3c3c1f300be0c0c9568787111a1fd4962533f82da05f499b90b2a67b49b40ab859d0f161fe41cd479380be1e4c4468787255a05d40b8902926774a1c79e5215a6424c8c90a53358bc2137290ac309266a37dc7fe8f7d01de0a940fb92c1242a3f5c0b892871e194cd6184809303e64cd41c2823926730b8c3e1889d0fe64b1299ad33521814cde10185dd04614cd618481f31f3e38b4964c2a525914cce3ca82e2a663171c953c4f50b251e569538794a65f042426c5321a6424cb40f99323265e424c8458e211f2a0c0c15780ef02f64b1492687f9909a1fe2997c1f306124c949978e331f4a3b3c0bd80e524294cbe18481f3264e3e7c71692c981de4b22993c30900c607cc962932723fd4c961519324a65b426486d8e3b1f560c0407782a502f64cae0f8932986a24852993c7b7111a1fd2992c2a71c654c8e1a6834f1f294c867f790051bee3ff47be8309054a0d54077817b03ee485240dc7fb1035469e02691a6810b012c042531f91361e3a98ed1ff05b248c298dc49b08fd4c6604880e905e60104052416f822205bc0a753178136082497f408980ce022298ac11b006545ae026916aa62707fc070531180621012987c15902554c3611d8264950b0bc4542527ba4f60b8a8a5c09d22954c2e0279152a61315f48a65307820248b2982c0f70916030a3bbc77701854ae603192b8a607042c980c49701c14bfe08592fd8932038297dc2c5011148260349208810b065404252f9812a49b297bc8030eb5466e02f919aa5eb042407052f38a220502978d2a9044148fe91f80c2a5df0c148ff52ed82164baa40bc89d102d4bae04e830b01c1116e04f845aa483041c1184807818649040a8477581861dc43ba889b111a1d6c4038075000e104a974c36107514b9e2b183fea5cb03f4971445f813e117a971c06b061a0382970c07b24e2088296dc1f301264b6a96fc34d23fd4b761aa9214a5b704541aa926ca5b30b8c00781c0a5af00dc05452d5a4de1f128cdc2a5065a466c8ff52d380be10a420a52d1a5a2)) (q (ReplayFast.packedGroup 6 0x48c60748301046a0bcc91882768f6f0e5c180840b010e0d2411c87b71d3a0bbc93182de8f6f08e418087b724c71f1493982a304ed4976939920a8f6f0b8c16f838505de3b5a205c39724fa102c86d87b71ff91fce0ba91fe881749f41cb808706921fcc7fb90c71c5a07cc15280ef081640bc44d81811f3e3d14028925d02da065c8689237219e497e07f80aca4bb062c1a482a50602497c13b823524b9497e07792050ec64b1c92ed24b20c5102e1b490c703e6024c1a492871e8a044c205823524ab418c928c053267948562ee85e121a6122c8674d99881e4852205d2871e8a00e407782a50602018c13b87b5240a1d8c3bc8d99030e01dc3a490d10816485629590cc9b3303bc1528073006a4cf23f9c397060249f40438349047248543f98e3b1b2e36648029037054a226c3af920b1f563d343da925b05be0bb483a816124951fce11c8301069249441528df7070a48bc171925b0fe5494611c83010692482c3da87b9240a496c3d487e10ec60b8c16f838505da37dc7eb8fe501de497c44d81ed1e1a3df4925816d032e01ec110934d202d492e8b692498e2a0daa90ac349249238ec152920b240a1d8c94392151e9949261a4932504720c0490587b5240a496c3b182e3070a37dc9438f0d242b06149a24787a4960b8a1b8c11311550da61b486e506e10e5e04383491fde42648459093070a0c1c1cb8ec305de0b843e387f7245d0e5e7f7909903e6422c18383852126021c1a4809924fa388407787871f2a01a49289029072e49243f98f3d24b6014408c82e3046608dc01990570f2602cc07f9214a4a33fbc0f9838501f60c1c3c9924b8f8e1fdc1cb50b581ee42d2924c1e9269548fe031931ca44303cc910523780be4b828ccc2ff2331485600f9214a403024492551ef80c648028e2c063247d1ce6394873887db13a41f6463780da18da8cdc04b24591d4604a8750a32b0c048cd474780ca1d1a457c1eb246d14fe29f854091570c1c92448a986124b6a453c48f24a12296394926282df07ac0b748a380da4bea450c06d260522760f592ce913707ac960489589124b4a446c09125ad222e397928891131ca48f748838e52471243cc433232901de02f807680e7017c039407980be01e203ac05f00e901ee02f807a8cfb1cac33e467f8e5619fa33dc72b0cf519e639586788b071cb42c1457f8e5a15fa30ac6f10c29070604981c084ef018c13b40a9812202a216fc09505bd070e04981c2838f024c0e3441580ca1052052c0910149110e04b844288270194209441980ca106220bc065082d071604981c484f7018c13d427f80c609fa13cc06304f109f6031827c82af01840ab415180c205420a9c06102a505560308154829f01840a74441812e1102053c091014d21de25d846a8a171bcc28545098de61422283c6f30a0d0b8e04a82e2888b025c22247358e521cd21c4c72f0711161639685848b031cb42c0438d8e5e0e321c5c72f0715141637985048e6f1ca439b42e1812a0b8230bc6f10c2d184637886108c271bc4309408580d20212438c895111121b644a886c8fb322543ec4861912a218242dc8a31115207e451881e8f37228c3cd474b911a1d2a41cc88d10711f7e44687de8f5f22343d74781911a1e0240ac89b25951d1644d87448ffb226c40a47ef8ffa1fba3e6c7fd0f991efe3fe87be8f431ff43d0485990b62162422c85b108920de42d88369047216c411481390b6204a3cfc85b0f3d0efe44183be90df220c43b4869910621ba410c88310412046441881090c7220c4314755915e1d52427c8af10e1213645788688ff71fec427482d8ff620b23f1c84d0fc51ec642687b0909721e4425483b90f220ea3f0c8790fc11ea643c87a88e9322743a447ad913a1eb2398c8ab0e61227e4548730911722843984887913e1cc2412c8a70e611ffe45287308dbf222c36f4755910e1b7a249c82509250efe3ff83be802b1d5400a474f8e9e00523a5c74b00291d263a480148e8b1d1400a47bb81da017c3dd522f870a07cc18383968303017c0f480ef03020a9401c81d50f75482e03192eea3ff0454030922ea3bf07a49a751bb81f2012491451b580d64a528d9c70723bd46a604e91b2a34702748da516d80ae468a8a4c09d235144f6084916c88af027c22b40b3813202ca899c06b22790a46035829088b3027c22c445d813e117214cc06b05310a560358294852701ac149429780d60a5a172c09d05c90b9e04e82e685d3027417447f5813a4522175c09d05d5107e036841e82d701a40b5408d80ce0232057c099015d02c604c80b0839b026c0e641cb8136072a0e8c09b03a11c1638291ba8f9304148b447c1809e45d23d9c06b22651e3e02480f924591e2618e9282810f1e2404387c121311d7e15280f303d208e4049830100c6044c0c081d50072499c3ad889b0e8a1e3c3d980150ebe4d3a3e0c3b3218e08e4802809321b60c0490c8f4d0f823b5c07482ef007e076495147c1a00a48647a690c70472024c86d8301013203ec0618e3b01de4d040b692670eb6226c3e082df05da497483a4769826e13948a6475f838649548ff85f709d20e1c380914c818703ec034920a810f1e24043934326a60c0c061875f1fde37dc74e8ff71fae0a9404882ef04720b7c3fa92de8ebf07cc3af80630ed238b4763902f01de0a9401b81d70316) (q (ReplayFast.packedGroup 6 0xf485990e0a6074c0c244806d21c94d363f288869eb7038c03d84290a463d6a9a5c3c107fd4d260188400a67320543bd875b101a4ce21cbc3971fad4d0e219807aa67301dc0038412a607122c979820f21dd4bce242831d01c14bbe18e86b0a5970bfc3d587d706591da634485fb0c1209a2281c2e105460e5e170823905fe021c1cb80ef0a061da475882ef006e0b7c3e2926f1afe01ca3b8c07300f600dc98e8edf086610a43b850478822122c81fcedb0a6e3b8a3b4c3ad010d140e1cb80ef05c20bfc04385030ed235fe04a81851e4205b4031819102f6411c7c3820b023205ac29383490a564124905904303ea35f690292ce8ed3140c1cb80ef05c208e417f80870ede409c029876925463e1c10581191afa032c07f90451afe065c823843300f61d6c3b1922b0fae09dc91d83490c560ea4386832d0e461ad482592cb0cd135fe07f90450232014c0b58349241648143b1807300f600f4219903f25e6411a6bec76f204e014c056479583821e5417147698a060e5c3b7902700a635fc6be80ef05c208e403182ff012a021c7908113268a00e43ad875d245649e43a2877f04ee48ec17185f706921c041c38769036a02b440a80cb019203fc1d492dba08a4ade24587412091140e1cb82e1010e140c9438185256d4b4e1208268a56f03bc20592511e6945c69378076a10712948ad4503a2e249443b792a31f22066c0c990831e6a044c9a280390eba1dfc99e805520f6140c09c5171a4a21dbc100823905fe4a1c95b8f35268a1d6c915827706924ce23b7c0ef05fe0bb48b8439785c208e404a876f25a60e5c75882ef01d246621cbc16d25b6038c0748db324c63ae41cb91911ce94b6e11c809525de4b6c6d952ef82da040493192eea5b70bbc8cc52d38ede05b4969878f1c014b6692e87c4a5a71dbc96a928725a54b5607d925382da364a3b7c2e10ede038c07492d51d6236cc929804d24124c72929c0e904720bfc9298eb905be1f14939827706924c741cb92191ce94ade9518f91072e3be23b7c2e104720bfc04392d526063ac470082ef05be1f1495b92730ede09dc1a492db25b24a8c7c3820b268304640b552db9d624c1496d8f20a60708e417f93031b660bbc16f87c5256e490c939876f04ee0d249a092191bc207c408a8150a68336cc9ab92db1b954c0e8c89302a65f1ee43f0837ca6070404977804d245a066498e82ef26054c769518e8aa60708e417f82df256e1dbc9518ef91d1600fc0ec80a4a5f7129407052ef84724b8604a840b23320bbc75c52db807e029296ac2e125aa01449438e0101f248b496cc19525ad4b5696a927d1c0149a617f926905bd4b5e9518f86a5ab49f4969cdcb072e494470752cf89221de2951c3511f2b482c90b91fe9b27012491642e185c240a47ca92a31b254b2e0568147016603fc40052c18c3e100a951c29b055242dc82b804d254605b48d252a381e607a417f90db1d86075c10d87a524ca496c17780a5000a0b7a86dc0f90111166641e85990afd3e56170902901e6436c7108f9500be03cc0f482ff012a062c205905700a64a7c79e92a3007a428c05680ff216242ac03d92b18eb61d843b188150f521f5c11084b506594a8e02f80f305fe0254039875b0ec21d8c40a87a90fae02b4110832d01fe12d4858529f83d2075401c87baa52b187c13150b388ee02ba855c433085242cc85b90ab24cf144430f92018782100a8b8c23700760b7c96a8072a1b70b8481480f324fa3e5676181d71b2b0bbc17f8095240200148cc47d1808208dc052929f05bd102e04a82ed1b290b8617f808708163b0c17780e905c2364c14d810124963cf40ec8113007e02943b587670f0249e416f823720ae0134914816d02690b8676180e905de0bfc1708f3d03b200fc90042e19d8603a48c88e21006e0b840b6819300e63e543ad81f1022a1e0c0a842e1a1b6415c02b8201006e017c07482ef05fe025419392010fa61f443e7926f24ca496c039807701520b840c8817b036a42cc7ca881522e212ac2b190b1021208c286dc0e905de02546cac2372331364e1578e20878f0f1c1e286ec8b3b01cc90991fe881749f471082af0816494482b440ba6760e5e17f82ed008a061e11b82df04ae1ebc3e24087810e0d241cb80630816061c86d8ffd2182364c6ca8ecf060e0e140f9809304720b8c3e287c724b649cc91987f704fe0e6c37e92672066075c07381c50ee61674944d2610e69499e86d8239242a3d24183838506920b8c3e2927304ee0a6c992924b8202067c0259228a42b07641b84187830e0eca8fcc89f0fe321642e947b786020a74074804105e648020c3c3970546021c1cb87b71fee102c763836901d2431c0f980931b16363418080630692499c7168037030e1ed4902922b0fe249943b187790f9e418c03b8073090a0cb46cc81910966029c86890cf08c24854446c10909ad061e8638ec706d238b4180834904ee09f4007823520c6366444680e903e6024c1808063030a061c8fc93449b330764446cf450326492a3f8c03701d248143b1807724561f3c3da87ad24ca0c0411a82f304b2223419583e1097211ac257c823113d061e01b80e9060207cc0c3875b0eba1d8c98f87f124ca1f5c0e18399014e0cb437e859d095e46ba0c3c07700e636640c390d0a4cf04040cc9231a462418c931c04d2459) (ReplayFast.packedGroup 6 0x43340fa84910ef2205486a92050eb609dc03b8235084a418c86480570c3614443afc3c70805088e0b682a31fee024c1808063044640bc07981e90306063c0bb8f4521a23e7c08c820b02d6149c295834921a643342488779240a09dc86a8235234a418a111d2d51d8e04040b682a304463e7c918810102da0d24999834b803648b2111c17323223d120c9c2e103020a8c7fb8087032640bc0f482231c5a0d2c7638493806e075c3dd434b80c60c0404982a301e607a49958f9f0696433c09c925e869748dc868852721a6122c95e4223a05e3fdc0f480f306020e3c11193531f3e082c249875f03ae1edc831834b244208cc996434b9fee40bc079822326a63e7c0f481d704361e9c3c087a5244e36341a4834b1ad136360eb81951e8a00fc9a74d699fee40bc0eb81e91b1636340b5810f03821da69a6838889273b1c07c80990602088c9a98f9f0416019c0f480f30126018c3c781951e8a07541cbc21b0f464bcc40a422383d203cc3c187a30436075c10ad27d1d8d064e170818105463fdc180819301c603dc07480ef219e3b1c7168049044608548ff878b240a09dc11a839720c5064e043820105c206041518ff70602124c716932b1f3e35a4763803700e61d6c3b1880324561f5c0c980bf03ea434c3b4819b21a238b41518301065a1ad429b90cd08563d9413c801308293d963158f5b894e4d523b4c2a31c5a00dc039875b2456200c180932b1f3e1da400d816b0a4e14dc1a490d1219a09dc215801308251da61518e2d006e01cc3ad922b06024cac7cf8f6504ee08cc11a90631c5a098413482cf0cc6187c89e87692192433c2178a3e83270a8c716803700e61d743bf830126563e7c7df81931e8a044c7ad4fbf80c60c0404982a31c5a00dc039875b102a48ac9958f9f04023d9413e862b090a01a471682011f7e434c2458491219e43348ae831d0a564324868843111a24bd27dfc62b090a14dc8668489219e435435f93549ecb38b401b80730eba1dfc1a4816b2432043c7a28f5b83b204d26b4c18105c23fdc15184931ad135f61b2835d0dd935ae1df86de9ad338b409c933c8edf0c748be47538bf61a2209cc09300c600d4028805300aa01cc7a2906321921d7408982350efe1eb43a4813907ba096a249c1811fee1d4c76384930ebf00d4025804d1e8a418c08981d905e6029409a87810ed5124e0c087531d8e0b847fb93070332067c7cf84931e89140e90b827c892700fc0ec811306a247fc3c2877f02690e5e3e490d4844701240808351042b48247cf418185c208e40c082ef01d20254151919883030b840c08e9d054608540b68223072e062c3c78df6844705b407d92871e1a06146c98df6842b0b840c082a31d3a021c24980f308163f94029850303ce02fc0f581ef1efa406493e8df70ebe02b407f901504460854059919d08c2065c80b843300f64b34260422382321dbc0cb90170ba210cc111927100f51dbe0b585270692405c90585d10f721ea4111475f854608e4180838f1e1a4d143ad922b24f2482c171834b07161f946bc8d77110d19060ca922c8a0703cc151840b1fca014c04a927d1bee140c786923901fe40547ad9237203601cc03d9017007a10a48059267201d140e079830100c64d143ad87610ec620543d487d7015a088419680ff096a4052249c1811d3a3f5c17082a30ea637dc3b792511fc9060604a82e10602018c043850301e607a40c082a3092605b40c7817703063b847458e75041604640b58527069214ac771920b1afa3b6a249c2a3047203cc04a92e11ad635a40f4830100c64c747df8db30ebe39d402b8f65233a065c77092371dbe124c01e8ed90c8201ec3ad87610ec648ac40a87a90fae48ec2428221065a18ac2e686b526aa3b8a320c05708563b9476d861f22ba4804320850f25a5124e07981e9246e08e404a830100c601cc3ad875d0ec248ac93c88150f5248ec1718221036e17343a4885b0822124a7dfc2a3263a08e407992e103d2084c0268f65260a3ee60ca919c9ecb0a8c11c80f325c20c04031921f043612143d387ab24e61f5c91d832d0c561ad418e87690d59060628182e1010e49f4965818b054a02640f480f30ede06040288f652472031c06580c9019a03fc88892371eb642d4039807b007a10a47dc8fbf0a4e14ac8904fbfa25e14dc88f4fb99f223ed47dc8fc124ce3efa888cfbd02324444894819723394446152876f210203cc895807300f600f42159111225a447430f83c123264804019850f048144ae079875b0ec248ac3d4920b04420d242e683a90e8244aa7b3c4330ba201ec938821c9ecb0a949514f5b81e60254180806325610606152876f03d203cc04a830100c6060479a8053015a03fc7b192371eca42d47b392b11eb542d604a830100c642d2965c1e901e60254180806305464b2c0b6818f02ee060c72a8de11b96082c08c816b0a4e0d242958e57241635f472552cb81e60a8c2058e0f00a602540f4830100c64a8c6f0806904164d640ea80ad1b96033407f8e53216a395c8ce81971caa174411087a7259649cc35a923b0c564d529add32f24154d66151809901e60c04031921f043612143d387ab24e61f5c91d832d0c561ad418e92ef01c21d0407f8e570916394a9aac74125dd4d4e1a891fe8fa30bc43e8534f822604d2170cfef05c2422a859c0ff006a)))) (q (q (ReplayFast.packedGroup 6 0xd540e28f0d007e076c0b781110f0a1e2c8c6874f24ca1dfc9028777014e04dc13f83d909ca17dc20883bf104907161aa927d1d3a06047eb81ed060a0254031804b038a3f948d381a3202e406c3e488a3202a403c2e884892575356e3dc8599a31a05520e2c30504720bc416f87c524e63e949054181860a08e493e8e9d038a3df40cc91a71fca0bc40c041c5860a08e41aa81f7038a3c34925829b057e482c7f287b505e2496c16f41c5860a08e404a8063007e04440a787850f1646343a492050eee0ed413f8485082218ac20f900e83030a7c16f834d25b1045e061830504720254031808703023ff43c9900b1f82356c6ae8e3b1c020e14455879105c6045c10e87c724b648cc3b988870b3207127e0c3050fa23f048b590749f830c143e88239242a4ae4819906d032a469c7e09026a0170284182823903ae4c14700903700960e1417187c52486486c7c39321032a04fa7fec305047242647fe8e3b070a485480582e29ffb0c143e890a320ea0afc02692851ff942ae18886c10679428e1828239070a22ac90a92b905c6043c3e292732116066499991a706923cd4905829b249542660508305047207648498e3b26ae096e1c282e304b61f1a849d2c51e9a012c925819f05364a8c8ce8faaa1173be4925829b2646482a7fecffd1f5541b67e08f20a0673f047c3500b8f8e372c12dc7f704b53ff69518fa5853602226b4c34d24151eee034931283030604061479383e607a481b4787a4fa02b4700805103aa372a0c0c087060a08e40c084ab9dae0b861c281f3069a1e1a0c0d29d24fa383c71d829f2541030e0438fef2116060471080c31d860b847d2902903d235a418780e5006e017c04987bb04360a6c3d387a50f520ab49379265244e42dc82b8075014a029c255877705aa477c3608f3d067a1e4c08590b08957118424284ab2162042c36284d89f4b021c1d782e09ad3075c1d7902885c3060471080c31d8603948458fef21320c1c1c282e10ea235a48144f6581be135a3c9c057085e42ac85147518762021a170c0c31fde3b0c04381d7076240a212dd22f0692486499140c3830238840618087253a0ab482b40c3810e06047108fef04b640a417087510076030a3a8c1e90f7507061c28307263e49e40e0800f05c50b8607e81d524723cf20e0c38503e6070212dc0870302422c7f78fbf1c424a7482b803b01fa0c1c1c287930f8a49bc03c933b0f261f143d7803b046e044c3a8825b07ae02b402a90a28303021c84581811eca3b0c7f78fa505c240a27e0c307070a35a27d2cec30536422c9258f3d1f4a3efe1d790989f4b4854119823720ae01341304f6583020a6c0438103009202220c0cfef21160604814927d1d86021c170c2e101ce075c0f4804105e202943b687a904353d26107876e9d9f1ac435786010d1138ce2e884c09b1b4c8c9174d6983d24d1a3dbc10324591e261db84128303021c1d78180830f00fc0c347818d1e0382170d16b20ad064e0818d928303422c7f7808721320e1493e8ec30302415c15f804d250a0da49918afa830308dc90a933e81874a7482b40878302424c7fe90c100c60c140498087018638cc992818b032205ec0c2903321da3e947a4928724323b3c1a4852701ca482c877852b240a07d496790e4818705b484980c3053e064a061d0930186038c0b690c1060a4a2c3c040c382da424c860830525163b3c0618d692065064e83691a521e1030e849830505c205b4983408783023ff48609093010e030c719932525463e941d6903303d2064c2498ece832703b40f4820b01260c14031878901fe43ac94f92371e9243b408c819702d60d240c992748f13026407681e9041601a4049830500c61e2487292f3102a1d6c039807b216610a4875478981321e241cb90ea8f1303b40f48093060a018c98188150eb601ec219852b21d90e5e10580690f11030e0c0909321820c147fe8087018640cc1cb829b053e43c4836804d0f9243ac044808b0196033407c8ecf03ae363424487b721c9363607a81e90126018c40a92590f46490c10e93530ba23e940ce90ec8f6f122c87787410c7a1acc20f83cd0d110e5e0c080c32066424c86082391ffa024c031808725463e941cb80e301ce03d476790eb009248b40ca8f49022607543db90e51b1a011409a877d015e1d1423b83b721c11ede7fe90331e92075408990c10126125c3db8d8da0da1f2487847b784720c140318045026a1df4915874524760ed4315841e872f424c7fe92a31f4a40cc0f48093060a018c6c681951e9207541cb8ecf0fa241b47b282e10f6d3d960ce90ed020a43ac2e8821d0f46064c40a47b78f6e02221cbc20b00ce026407c830500c60e5a6c6d0931ffa40cc182878f1d9e35a60eb82e10fa241b404587b7858643c2061c18121260404061829b053e41b41b2c04d0111030e08081812182424c1828ffd25463e940cc836501861e0676780eb21d64c2c8708043245a0134836818785e2061a1b2c1812182424c7fe92a31f4a0664080830501863b3c91682e1809601347a4906d044707643e841938912122c872853721dd030e0c090c121263ff495180c31f4904d602281348303021c1708063060206047fb80930546064c1118e2d01de062c0c8817b030a40bc8688f9f1e8a4a1c90c8ec706920d941ae8527006e148429590d30dda) (q (ReplayFast.packedGroup 6 0x70c0da84930f863d3481b811301ea43f48b59075053e012411c8063008a04d43be80af24561d1423b923b076a43dc3159155076e43ea249c371022622ac208ced701ce40da1b8cf2101ce39d20dac0c30472021c05280b7014e070c93e81b50332469c0e0840f022622ac14f9074838304e47a68ed7030e41d209cc239027106d60e081b501d63eac87e92a3053e440c3e49074838738ec1b88dca836b08e495c81b483833b5c95c8e8a814f029c0e19305253a103c0ea81c0881f0a7c79a41c3814e0a6c11c909903860f646d98ed7250a0a7c02681ba87b30a6c94e83d9053e383a1ecc0492509070e11c82f524fa3b5c0e18e8a85eb08e471d8de103870e1490d928f05c5029e0e182390272029a0e1c181213249f49508ed6830308e471d8139870a0d3496c82e2814f3d340ea9036814b029c04380c3030202947fb82a702723b1c1d7902f036f07a42494139854e3fdc07e8139015902960c080a71fee362c0618087063e431c18481f3054e0d3499582bf1f3e418c0db8309054e0d3415f906303e6362c18f8113007201cc3ad875d263e499494e8ec703b202920dbcf45036e3b1c01b80730eb61d7498f922b24ca09dc00783d9014b029417a81c287b3075c8178d99243106de18482a7069a06dc15fc235258e484413b4181810e0eac0c0421b894a107a0c0c087014e38b40618181053e0f620c0c0a7010e38b4061821b010e029c0618ff7218e10440c09063234e013415f8ec7069a040c207902f03ae4aa47cf876702ba29c2208c311010d103e942924b06d23d140ec8a7087b345ac831421ba18e06040dbd29d20c506061a68309046a045e9978276814f030c0438117014e06040db8e9d054e00dc6bc8d77071e0c1411c80730eb648ac93c920b05c60d040e2d34d071506de1538181036e12b407e8099061e48ac90583af06a23f5c7be81ef080a129c80c41b781fa026418784ad060a0254031922b102a482c2428351080a3df20c0c2a7036e07d40f481e7061e06041d78eb1209200dc039875b2456482c1a48741075106060db83af01fa02640fa81e903ce060482480690edd06de15381c5061e0c1404a8063075e0f64064810b09b606dc01b8eb11dbe48dc77085270ee23b8c3ad848b102906de11c8305081e0b8c04a806300e61d6c3b0922b102a1ea4905923b06920ea496d849304363b7c0db90470e890f66182830f012a018c1ec875b0ec248ac40a87a9241612141a484db041610141d4802702d6104401b80391d6239d411081971dc217343a08ee288230c3c11c8305081e0b7c1ec875b2456482c1a482e309b6082c1d48063012a20542428405004e05ac3b087a90822124c17892b7208a17dc3bfc6c3067917de81382c120951046182922b2476018c04a881504723ac494f821b044239d40db81970e8a3b8420885cd207d136e182931d0926136a1ecc07307b200f401b8ed91dca0b0494a43d9a58e01cc01b8eb8838b0ebc153830f013203f41828063012a0f643ad8815090a10143c184db0bee4a7c0e245f781fa48e226dd32b1f0d1016034820b01c10f6615380fd07b1029e08b80a7010e030c2029005054e3a7401b80730eb648ac6b444ad8eb64b1c94e8fe4880b401415380fd069a482c902876307b301cc01a80ac843b1c342d88742814f045c0618305012a018c04380a701fa041c0858793043a3b5c81b90fd006e075c15392a31ece01cc7d590ff0eb6149c40a848b220108763c9830504720e1417182a7081d029e08b80c3054e029a0ddceb9242a3cd20dace8b242a3be209bc20d02d5029e08b80c3060a08e404a8063010e23bc10e81f30f2612b476b803700e61d6c3ae922b24f249943bf920b05c60b7c1a481b503760bc490c80a70e8a41d47a68461076a04dc27f83d921ee016c202861f220512b60f98793060a08e49438f4d022600e4039875b0eba49e43bf82e3036a04d49289074843b021c061811711de0c1411c809500c629d420782e30e5e0e141c38d971dae00dc039875b0eba1d84915881524ca1dfc3d4920b247612141a487010bee3d3490c903703ae029c10e84610b9212b487e84db0d8a440a2fbd31f0bed103e182809500c61f1492d926f24e61dcc039807b2476121401e8037081e18ac76c915b1db529d604380c3022e23bc53a8d6b206e4a7c91c8f4c9ad702640348305012a018c0ff92871e9a00e4039875b102a12146aec31101c129d61828239012a018c1c282e30f8a496c94e926f24e61dcc963807300f648ec242803d081e18ac83d915b20fd17de08981d90e8a070c05381370bee104427483d91ad523be182823914ea3eac1c282e30f8a49bc96380731f2200dc4774a75860a4caa477d29d1d15045e04383ab022d1e5693e8e9c8f230d440a74785875e3f5a3b3c067057e23bc0708a750d1e0cf23a7c01901110e662fd8620838b4d4c77c41c1853e409a0c0c1e903e23e1a08bc0c3060a08e404a8063010e045c08180fd020e042c6fb8e3b1c0236cc3c98e53070a075c3c8879505c6070410e800324b61d9c3b984ad014d045e0618305047202540318087022e40146fb81811fae07b493e8e9d038a3df43a7834d04361e9c3d587a324e61fe440a827f07321214315873320361b048b1474f83b63c341dfc04b1f71071693e8e9d03023f5c0f68d791aee0c1411c809500c6) (ReplayFast.packedGroup 6 0x3ae638a85469d631c541b64e9d89da145a72bd14305f13956412886f0cfd0f1637386230c42016c1e283fe9c9713b428a4e3b866e1b1a716c4510b2538861fa86269c1f13342f54e018e2a05841b64df78a0e378641b889e9b9711442c64d998f3e227a6cbc8530ba5364e38a81610ace15026c6c5ff0065362e27188411066141a6bfc5ff0bfa00ca6bcc4ef0b1935de10381ca9ad7134c2f34a758d320382538c3ad0bcd23be18e86ac91570f5423c48a7840e021a402c86f10491f4609381ca8f8f198439047c38fca1e623cac31522911e4e33187878bf6188a3c2c8870fca0e323bfd2930e351df644988748ee7126426980e08ee3138c2c2476f862a4a323b3c0631016495c9029259001609e23aec09901f603823a8c01b04c11b7e31788690dbd1d2e02a80ae87370e141cd464b88b6117c1e184828c83499440245f781e203940778ed08b131054255d2f700ed124e101810925f9103e03088a7231e055a1ecc03d084a10541dad2f700e90dc602480ae84470c44361849b0d59087e0909332842b16e40e6c4f50b1907061028121039506ee2c481cc836b0b0495f4187869e053a053c103009e029a0c0c4f50b4e1632075c16b0a4e06c205bc11b014b07f40e5404381d6010c23480a8810f072c0e781290b1902160438085014a02dc71683b1031640ba09cc33d026b037c26c40b782da040c1d8902f0306466c7a240b58126018c18481f3240d02960428087014a085407180b501da03c407280b71fae4114758809902f604e47c38397206d02de05b8e9d250e061478640b7843e4a1c09c83d8816b0854071808502da02d405b8df71fae039c6c98e9c816f02d410a80e3014a021404380b7026a060470081b501ce05dc6d98de101320e5a0c0c21501c602140b6919a826b0c140b684ab234e038c0b6808d245a0a6c02483710446039c0c040b7816a0854042816d010e04d405b8e0101ea394a09ac13501c605b46c984aa816b02d40c391911bed061e1da80b5814a0c14042816d010e02d46fb8f0d234e061a05ac21501c602940428087016a0ebc2fb830502da06d48d3927d038206ec249840e8bef0ebc182816d036a469c8b98049011a0a6c0e040b5810e0ebc10a8087010a029405a80eb060a05b40da91a70bee3ae414f81c08bef029493e81b4876b029404383af232206d210ac085042a1d441da818b1fad0ed63a88215014a02141da8085014a08543a8818b027240da26dc60926a10ed618282a7031635fa12dc6450c961bb209cc2a70271087e1d78305076a06147a64215814a0c140318095010a05b4043821504b637dc70081e90956087c08581b5031e05dc1878e551bc20464105852702d6395c1a4852b1c9612443bc920524160a6c3bf421f83d20c1411c8063012a394c0c781771caa37842938e570916173c3b988150eee496c3d1884b05c6167c0dc821e895b0d5491744ab9c02060c6e5425b810e040c052808502da466c12d4139860a04e212dc25b1fae060c786425b82da469c081830524a64c1411187d11e6a060c81342239cea060c7584215814a0c1411c8085010e088c12d82151bee0ebc0da4215842a3c340b981891efa405c2f091768927062487f4223810e029418282390446096e8c8825b1bed06d618282390369096e1d7825b1c7510362d885e28447021c052823900c602140b680b5044637dc6e581891caa041c99b8e57075e07d424580c31c75088e0438085014a0c140b691a704463c340c3cfe5053e061c3ca4223810e0214052821582da469c10a83af060a070420781bb1dae088c83a41bb84720a7c0dd4215820e494a05ac107060a05b47298f63234e420414f8189030e44a476f87c1009202d2052c085014a38843a8818b2051064e1e683cb0dd9045e4068412814b021c042816d0206466c05240c3812a0c1c1c2927a816f040c8cd40a5810a3cf4052818320510296043808502da469c82b8f3d1fde08dc0528ec3242a3efa052c16d0325021604380c3014a02dc04282151c5a03b4072902f1d8e49541d782a1046a431c1a68116842b02140528751205e039c10a40b588f202ba042c0a5010e021407680b507623f5a05ac0a5010a039407680b70186021c05a840d1d611046153920a881b0ed41ecc3af1dad0ed61538138816b02940719239014a02140618087016a0a9c04c80f101da038c1d79045072e4b5a17ac3c707fd02d6052808501e203b40618239016a02dc03180870ea240dc7909045070a044c01c82e30f8a49bc939874b253a0ed481382a100f248ec206862b20860b8624b841e810b02940618087010a37dc170900524fa3a74073878485c345ac7f2834d053e4d6a042c087075602120e1c4ed0a2506067588187204d04d609a80e701ea3b7a09aceb101d64112053c2c50111021605280c3014e04d40c08411010a36cc0738e008303029c0618239014a02dc0da805101c602147d292a30c823eaa042c239016e038c1c282e30f8a1f1c93987f71ad20a6c0428d8c826b04d40538087018608e405280b7030206d61708e3a830302dc92582c52206492c14d812d04720e1495c82e30f8a49cc845920b0692486209ac0a7025a030c11c80a5016e021c09a900b0956021c06180a5014e02dc071812d0f0e04d684c90931b660bd41ec8180814f030c11c80a5016a02dc0718087014e))) (q (ReplayFast.packedGroup 6 0x23b42b3917b0d11261e48c83411ae6183404780d101320064014809b0d360a641348e9691cb1bbc39781a106f21cc43f783410df60344014809b130e43b48aa88e50fb2222c1c589cb09da159c386854320320d341a78f74a2ab1cbc443884f05b244be2f8867a930f1cbc443809f013626a416c85f11ae61d540dc84e10b26268a0d0c5c90dde033c0628099013a44bc8aa89a90342155c4c35155a1da253c1a085c90dde033c0628099013a0b640d08d730aae06e44c4512f813e02743a98948a25b153489641a18e5e4d340d0512d8dde1cbc49486fb0efd44ae448871a83430d0416c8359071a0d3c7428fa103ae07647c28ef3034208c2846c4030901071648281c5070a4232866c5631c953f8678981d71ccd3a5e74b82f1219a3f8274bce7f1d260d5474b508d8132026c84681c4a243076c7b8511f9222094c4a4511d813e0264266847ea22317c43094eab920226cc16c89049d53027c04d85ab0b21241604e8eab120a075c0ec8f16920b3aac04c809d1cd6075475447d98fb22412880c4e30a0d43b604f809b21d943fe47b88c9026224e233fc5f105b210fc33f50ed89de164a866cfdf06aa3dca846cfdb06aa3bbc7b881db1cfd405e27685670a29023e04780cf004e05ac864895a8fc30a9c03987610fc20e0a808c6350dd93f6e04c809b1f9a3c0c0ed8e929fa320943ab86b69ae71cbc04e809b071a35cc9a64fcf85b20e3433d8f0790de1faa440c88110493c1641288630c213aae04c809d01363a547e781db1e09259e437867a926b26dc1ca896e900b201433d48b984e64232423d2610e6d1f660dc89b2872715ac8694391813e026c27a85bb0b290d663978768838b026404d80e581ca0e4a047c8f7125a009c067816b011e1f641ac852d0336149c377872f03720e441c781c48fb30d0449444e9a52647421c8c74307660e4419b892906ee24421c8c0d301a2027c04e8ece86b343bc49e408fa1de023c49e4219845a434a072d0cd1e360764755408f819e009c10c8e4b125a05ac068808f045a179486985970752039447b81b906b2026404d81b9072226ac1ca83939e0e3f421c8c1b909c615442c088470fde222c4cc40e591f225ac0dc83590aa2259a047c0cf004e0864725892d02d605b404c809b09d24ccc47b81b9011e25ac8768f111d4237e409980e507220df403987e30ec50e46068802901360a6c15382911fe1023e47b89450df60d040dc8e4b011e0e2c3f488931272153438d408f804e4ccc0678e4b02d605b41c88393011e1d162a68938811f034404f8099011e00a404d8f11202e3a846fc8377069a00fc02f80e500e63fc43ad8299102a1234327901089d30864725892d09d223e487681b906b113a606780271c9613a40b543598132026c1ac8f1089d306c4274838f0766251447b809b03720ddc1a689391222153415c8ff089d3251447b834103720e2c3f488331272026404d84e30a9a141c1accfdb03b63a8210cc0cf004e43bc377892d0e5e05ac0b6814b01a20264047809d0052026c90c8195126a0e3c1d4870d21a624f487f84ed068e1bb42f6910112520d0437d88b911ee25140dc838b1fb637e47508ff906ee1fa410c803700e61f64438875b06b213a427582390e89440e2ab8966a20325142ab8932a1ff009c00c8146a1fb1fbc1c54935a1de24f4494892d11ee06e490c892d025a0ecc377872f01a6031404f809906ee24644888337113e1cc43cf87ef03c6222c0518963126a087487dc4dd08fd43de2cb8395114943c62cd8580a1df027c04d92a6a1db25ac2a689708eb31d642834e9f83b6075474f50eb813e026423f50e58eae2092870cde10a094356396885aa1a716c42f250d18dde1c6c44890cf90be216c36a86129e0f3c1c0ed8e96a19b07540eb8e6ea1931c1c2b68722a18f0c4c1218292964f0c3411d82b305252c765938b1d07c22c42860c16109da144c2a085430946456a85bc72910b622c4840476985b21da2125c24904961bb285ac83f10a61752859c09505fe1de2858c23b056e0a4a851c115100d42667c3845ea127025c2478814a1170c240fd925882fb05f40aa50818dfa1cda83fc10720f708040705075820e41b610180e0a0c71b1424b84d8a093412471c82a7212d415e080804d2451412615182af1c5122b6456888ea08f13dc29a83cd0dd940ce0349032a08b1bec38d504388ca118c738503f8eae225a1dac3b5082540de73c817d1cc140ce0368544a05f042407d8e768957122421484ab082d40a61e68645083d40563839014a04f10a420b50198c9e0a6280ac5690b621502807c859113d402e04e831501c1401608881151cc5201e03088069ffb016c0194ff78e261bb27f7c0cd01961d0435742df85fe08dc17682de9fcb037c0668fd7852600740444f4d893a3d327e0c1eb248a05527dfc30d05720cf2057c0fd015d3e661a78f989f7317bc3094fab8c5e3e96426885c9f3f17547c8c859116d1f1e38487c69f0f13d42c741498236072a0a1c1490036050a7bec4ef0a253d9e18b91489e9b0f2420f44078c22218443a43fd87fa007c2034f45904a1d5c35e4f3d87860ffa79ac6610e4d3c8638387229e1b15247254ef989de1452772c45103013b8e89c87349dc320c442f86110db2141276dc4ef0a313b662778ed787ea1462768c2c90bf60c6c3594ec382c2) (q (ReplayFast.packedGroup 6 0x15947d692a925633bc49588183256f05dc6dc52b180d23bc40338dd79bae05cc6de52a98042005c0a04ef1831606140bd8ef0a54709fc90b81569f5b0354063823092d30ea41d948e191c225a42a4856d11b223ac37e8ee30ba523867e285490ada238432b91b31f593b8e77188508fe31fc48e04fc58e0e1c823f8c7f1116d3e5e38487209c730a7471c48f391e6231a4b4d1b30ada15244b4929512e724944638375121d25a6381872101b2031c035806900ce009400b86670cca13742018fad252a3e5c6f18e231c8a0d444b2896907c625ca7cbc06d00d205ec7e28fbb1f6e10944b287411f2d3eb646788d911be3eb446952a1884a38a294fc5f90ca53eb64d78d969f2f01ac7cb834f06a2426a7cbc06b00d23e5c1a68faca52b01ac03483a106d14a3e162808ca51b0074148528b8ec220242148413000e01d293dc30123dd499e0bd93288e8f1d1c13c5255876e108c2095171a2e220aa929c04f011549168c4841ea473190c8585035a06a0a94816523186324ba2910c0cd01961d04359521f8786115a90ad1dd052148462bd81c6822b07c408a8156a41313dc1e886eca40f047400e813ea403162c8b051df860a09fa8d3c059080146760fb8156a333112410a517d87f6015c31346d38df616c43698eef185945ce07090f7845e43da3b4c3a104391b4e10e838f0df61b4c36686ef22e61da41d08b5ca2e716c437c86fb1dde31bc34d8c72a2ab128434083d108b145360e08540933716c410e8563219a434c4cd85e324320d74276853d0a26457432286eca25b10ec2c85121904a21bc33c51038fda21142c0484390de210a87ec64b08fd43de26785e6a1df284454a813117cd23ce4798131126d27c60358293005203824e8c9f101462742846c89110be18427edc4ed1f0b1c543764f7187c63cf62f886109dff058438a8eaa9ddf1c3c1d087429d5713d42c68f4d0a8d3a861f086109d2f13bc2ef85e10b1e02dc77c49b58402402a4d9c6f70e3526be2a589ad87c63b82280c6d90a0218524d1cf670ea5267e228848092d7208c43249358c46188402d8f3c923f028c485c825104211c2483c7150a79101e2f884070cf121de2cd857e895f12bc43b49038bea19e2480c18b0322176247fc055016523f6306866c8e47218443f41c58ae61c8a0d0c92d038a24f40d0895a838b06840e2895a91f31bcc478c34111ab0e541ac447b84a6185a0e2d1b311e21cbc06980c5038a240c3838f210e42152423d896b09ad11ee47f86f323f223ec04f80990056006425e84b7120e23f4330847a838b267c47c808f01a6034406780c5004e006487790c90462050448581c503720ea44d6891f134623544c4868d042e04c44da84dd097a3c8a478c09f0136165c2c888f9011e033c062809f0056009c00c809d11e224d44d68901136646cc8648753134608c40a088d51312100c4d7821702620f8c78e4935933e027c04d809d010a033c0628027003215ec8d990c90462050447b890b8136026449a8fdb06a2448477748f18e0e19d448f91b3133e033c06280270032026c48588f1037243241188141118a48b44de83511fb5242e1a090c905b2165c06780c5004e00641188141120a240c47f859b0de6242c3a1838f06b1247e06780c5004e006448f91b3219208c40a08eaa9d1b12e435b4e898bde1bc48a64d73813e026c2c849cb93963a342318e88939711942338fb6933f03440148299133e46f24decf71031637524d8c4bd1fa1267e06880290522197c14c4977897647e24b5c09f013200ac00c908d01a6031404f80990cc243ea23dc40308f523e60d08977133e23e4877896e91f325ac47c4971a01e17524b5c971019e03140138019013606e48d990c912d623341188141042e04c477f499f834225dc49ec5691e410686494808f1232068487688f7133e24f24d4c22d0355267e1a086ef0e5e034404c8029013606e43988d730fde267c1c582ef05e20d341a78f751ee63de41598290933713b42d8857d8e1a15020d0c9190342023c47b857d05b20d043778099004e006404e83591ae6266c1a78e8503ae07647c28ef3045a05024cdc34105b235cc0dc86ef06b20e544de8391135915f60d089451232023c47b86ef0e5e027c04c809b0afa26a43ec899b01461cc43f7899f0372268c754859121ee26aa2bec72f0afa1bec377885b11221c6c2a889928afb246404788f70fb215f24cfc3411cfe0d3c1c5457d813e027404d86890dce164c2be4987a2721cda3ecc09f013a1d4c04c802b003242322bec3410dde1cbc04c809b0afa267c3ec80a31cfe1cc41a790fc8afb1bec37780d1013e026404e802901361d4c34485ed0c020a64042898701461ffc8a6893510c215f44d189af133b0fa4308498793364534271899c926b39fc1a88e9291db20dc28241a191ee2464377872f011e44b40d0896b0e6243b43d0896f0372440c47685c9019e031404d88cd0462085c0ef81731ee123b604c809d0136159c7508ff905de0bc47ff8fe7076245ac0d741a1a25a068449c48e58b2e22920d0c6ef0e5e1cc43f7834121da06841c581b912790686876808f123244b447286ef0e5e06841bc8887109a1bec47681b9126a2354276870d0ace150c204869b136217bc31648ed811e246489688e503420e541c790ed06f2172404780d3019e027c04e89870b8e) (ReplayFast.packedGroup 6 0x11cc24a851309e213bc22f51bda37a1512a0cc70d0dd9505e24a85e2a82b06e4559477d92061df48e8541394360de45d2541188be1254241540f842e403a9ccc09f006604fc9cc540d8aae156c51e44df8baa137c38d5315813e144c28a83c32629502e43a88611e79502637786f1181d02de05b85e4a80f03740b55405805e007c0a2540386f6286aa00d1d118314ffe01691e2a7fb12f435b53fb89ee00ca9fcc3d108bd4fde2a8871aa7eb1c4429e53f38952179a9f8c29f0c5d4fbe41b8864a7d7128418b93ea8b0b210c2c253ed87a20f0c31053eb85ce00c422f53e98a9a154466b53e78aa22f2a9f2c3d50c41074e10281d2a7c7042426e53e189421aba9efd20908bd3c162f78f049b17152c6c588768a13138c6f08508a7bb12f48074f29842e3ca29edc87d0d6d4f6637e8734a7af12f45e453d58612499a43bc4e310ed4f4e27c86eca7a30ddc5cc53cf89f2059c75c53cd87c63b8444853cb95c60ddc5c753c98cc2188a9e3c23d0c4d4f168d68bc8a78721bc45a8736a7831bbc3798beea77f100c2414fc180c23f0272ac72b1ca94ef639493bb90b64ee644889b2a76f1b3442d53b586ee280a9d9c21307654eae37893aaa7631c0c3a153af8236051a9d6c39511164aae9558736a7571cac2f88e54a7531bdc37d8ba4a74f1cbc3958bb4a74b152c2a68bcca7471ca43958c1ea74315342a78a1881d7083407540c383e6030a91bc0f1246d4dfe212937ea73f1bf4316528b81e24a2a933c2a724cd422e031908a895703c425550c18ace4302207c1f9081d0e6e183839a9b2b03a46ca52c986024b229cec105233546560779194a5b712a496d531f80824c7a908c1f52421418e0859062a0ff0c3c83f42198ad608620dac10b0369061e0fb8186a55f0ad4957537580b64dd2220c48708814d9e0d2936aa6c308249b3535584124d52470d0cd11c1266e386899aa463082c9184fbf82063efa80cc31b203105be030816e9147040c45152c58c724d8286dc5652589012602490da837708240dd47f586261fd29cdc45b08b213bc9ccc3c30a314e5e2008512a72b12ec2e953938e5220928dec9072431197e32f91bca723195c46c538f90fa1ae29c6c2531f714e2e18682968eeb1dd4000800d07694e2618d8296a70f08ec14a538581de16229bfc3b7007a0a9c1a8937f0eb6200c9158415018209f298ed31d0e354e0e375836ea55f013495751f1856647c29c0c0ff01614b7e17692de8e8f128418b86850d5916262c48746a6ff05ec03c537d846a0a7c13b537b894e083c3a085c6a3bf08e48ef53478b763e1a981c057028d27564ea89d30aa227620c4c1891b714b6e214934690f34b6c72d88791cb94b6e98192daa6f30fa41f18b0e91d723ac44488e8a6ef030405f8d5b9ab609da1b8c235061209da07cc0f906e12a0653f8a8307d22a029bac2c10c3e08f4132537389de163a9b8c20902914dbe3028032a2771bdc89d873488830ee42318440a6db18f410d51a9848646a29b5c10101194da60c580ed00e54d9e24f858b0b8d4d965378a7b04a62a529b1c09f00d20d9c1af91dd0dda0f4401946ab84760a62354c6a901be1aaa7d5c5ef1f563ee29b0c6e10dce0aec8ee935f861a0a4a9aec05501593bf66e7817b1df94d66027922ca51f040c947532980d24ca421284291f6d4d5e2718504a5eb08d497a500fa01e17629aac58b23c54d460f580f3100d2386034806d0a8a036406a8ef911c2171a9a7c1f902a14d1e887842f22494d1606a802103954cfe18091c4a6771884997c6e70a314cb62bb932b89da1462994c06900ce37742108de2a64b40fc35b53238042005c0a38571027d4c861aa889aa63f0bcc054531da07e1aea989c6eb0dca151a982c0ef054a0c0440a88070eb6000c0395303885610a489852f7847247ba91dc30524750afe15082bea1831c5486052f5853a49ea979c7030e3d4ba60bc81eb04414b8640884389ca7394c2338db4a5b744942199126a5b3202492b918d24b200240a852d78bf2188a96ac6e70dc2150a71cce391c514b3e33986710bf2189a960c5ef0c21428e18492dc9fab1c4495c4eaf804a005c9604e9b9d363f540ec8eae9d37076c0ea8e9aa0ab1e0c0a74fad89da3b5a6f4c6f70e69369e1aa83091f8136960f890a291c31c3495c48df91be36f46d181d71b75237e46f8da703b237a246fc1db03aa36922c4c013000a162246cc7030e411f8679085651f8a1f840108017219205123f0c7e11f5a3c844708025002e237c96584030cc215b446c48df9f5a3c842b688ce8fc33eb4470806900ce237c96781a70fc224c4470806d00d6009400b8429085e428420186650c3e0ec482a890e8fc300e407887170fc14b3e7d688e125aa22fc15392cea5ab199c46c88cea59f2384036806b004a005c4678429085e236485086610805237e4988fad11c201ac0338025002e432446988d90cce198445f840311be0f8c70e82a30d8238ba7d6c021002e05b48d981451f5a4242965c06d25964b36214842f1ea14b2e0368067256337242108dc6a12301a403392b091cf1d6c401841291b3236425e88e687b30edc1ec505580da01ac0338e1f20aa0aac84852c58e0e4ae295ec29d054238da954c0d901aa01b403492a90b8d4ae6036806909da150a470c8e11e414aa627a854291c301a403388e102da))))) (q (q (q (ReplayFast.packedGroup 6 0x15242a250e38bf61a2411e95929c6b38d4871842521cd5696a7e8592ab4730c461a854d187d561eac386c6ab432c6c59984b71641567e38995850dd956761e09244ab370dbc09286eca84f1bcca13559997720b6460e55978a3a149412055958e2a4f4aac9c6892b231a44172558f8bf61a249598622ab0b0d0cac251cba79e472c7ed558d8a5a1484376558b82b6069aac4c0cb019a1acaac3c49b09ad56161a28032ab07126426b551986360a4aa6fd4df146e156c65c54df8aaa153451d530580c64c12521d4df1486546468d55818e2a13e41a286ecaaff05841b4557d920e55ee38a86eb06d555e67618576a9b3536462c557798e21c6aabac3470dd91dd60328774aae705a475c5571823a047c376556f868a0daaab6cba506ee2be2ab5c2390185559625b9564aad3166c8e155678aa22fc2ab2c3df0a964452325c4fb08b1111e23f864b088e460a52aca0b0aba2efa4fbc9f70aa215544f949f796d215744fb4a3f94aa15442aa8a3e94ab32fc2ae8a54aac70f8ca4e4fb389c654226eecfb71bba10a47d955618a8604dc29e555f8be23a82aaec6f70df631d2aadc5f10cf155661679263059134a6394872b1a5155561f49554aaaf094c8c353db90be4f6aa84d509110d54d6a9a82faaaab0f8c65a447b87c611eaaa9c3e907c632a2aa8c4cf098e0382a3cd479173554460968514a80f5444a0354c186f2281a421c6791086160a9b7c72b2981181638886ed0c064dba142c605050a194aaa7c3ef0a31553636e8580aa97084c4b85403a8062be2aa4c379142d551e2ac8bcca3ab1c548ea541f8df62492897c6f110b6221ca0f887d109e1ae4176912ea817502c89751458e364514888554587d20f8c659554387c22f0aaa0c3e92a81261e4c3887aaa830f8c65547258aca1c92a9fc5970e7154f643088549f3f3e7c8e0553b87c633eaa9cc6d10b0154de25d900e9dc73b8c2ea53c3a78644baa4ec72b293954d63e68866aa67094c4ee4d3d8e5a1cac69e4d398e5a1cac69c5531935e4f6a4b3c8250be2259aa97c5f52a5b1c04139862eaa57129c9d85529908619e2a93c5650e09204e4328813087151ee2a5947aaa4b1bc4a0f552387d24d5ca90d3ef0c2d547e2a085430946171aa8ec4b908d5546e310805b04c154662ac8cc2aa2f037426b55158aa62f0aa89d5050ba5479621d91e4aa23127c22d550f86461ae2a86c4f70dd9542e21d88aaaa1320f42c054b7897652da8e1c3df096e152c8e19356aa0f21044199356aa0b2164442550387be4382a80c62f29ff213443d54fd893e1162a7dc6b7207e4742a7cc4a90b2e174aa7bc5f90c4953d6271843f0a960f7c25b850508d653ce4108834a9e3138c2c054ef89c644faa76c01d00620ffaa75c5310dd953a636890e09fef17e47fb4d3f8e5634fa878c4e321e1539e331825f0c51537ea6f8a42a9cb15342a885551475538e2ff825d0c4d46868d0853ca9c31bfc39b54df8a9e154c66d54dd897a536e1918f44a9b3319c2a58c3ea2bf48648af54618df230629d2d3a5179a301c2a58beea74b53649d29460a9b32f0c2a88be494c731442a88c349487298c521854b14b143ee04c809f018a034c87d54d789a211fa638c6f70df61be463854d58ab6155c50354d3897612f45de54d1941e15745e154cf8dde216aa66cb9906f2283aa65c5f50cf55326396872b17ed531e37d9490a98b0dd45cf5109871e0eca883c31f076544162769418a07340e488385d1207940e62e685cb207140ee81d91050b9e4422a61c309057d501e8d0845b280e151aa08d41109015306443883d227d52fe1fa94bd87861162a5dc4b708d552e699289b2a96f12dc5b854b589361372a59c4ed0aca144aa58c24104c152be33c86cf0e6d34fe394872d1a7d52b6282883310fd52ae2ab93bca8e31cb4a3854a987a21882a53c66511b152961e1845ca9471be4a4854a1842e077aa4fc557179152768c28f3ca9371c4c30286eca4d7037c93554998cc61882a4bc4b70ba552562ab86132927451438d54918dde1dfaa47c0dd23c5520e2779482a91b198c314548b8bfe097431154898bf219543104d0d8dee1be468654878aae2ef2a42c7110dd9520e2898ef929030f0c8d3547f869a21d4436862ea8fb13bc02d80570a314f1e9e382e6a8f70f8c79e88ed91da2192a3cc379142151de1f483e319614f1e2ff93c6a8eb0fa48c354738a960f8c282547189c64382a37caef06ee2e6aa2fc1311435508ea2f9422a8db0f845df5435a86a2192a35c70906d551a60518a9ca8cf1b8c3a1546584e6417aa31c6f917393636314862307f23632a30c557177d517e18886c6a8bb198c36352b5a56a1b1aa2dc71306dd46062b69180a8b313d448350e18de64382a2bc4cd0bcd51563849444a8a71bcc2a893bca8a313342f1544f8cce2362a26c0530165512e11685e4a89306cc2c754478e42196c66e54458cce1c82a1ec031003e50f2a21c0a308dd510618f84a90d8d50fe051889f104611baa1ec3d10786189c310866304c150ee1ff8626a87312542f35437a28a26caa1ac8370a154ee677093b8a86712a42f154319d72241c0b08576a85f128422c542d83663e1aa15c5f90caa188aa14c49508b1509e6f0850aa84b0f2424e8458a847128435954218dee1ce2a0fc72b0be250768c28612a2431cac2f89120a837) (q (ReplayFast.packedGroup 6 0x8240e54f798306084c77892b69eef0d841d94561842615840828f758ac617aa747ce6d1cce102c7354e83805e100273fc031005e0d1c1e34a8583d64bc40a7476d812a0bfc17691fc8ac3084c9ac85710bca15840e093712cdd1586109935902da59c42b885eb23d60a6c2f2849900ce172472585b3032a59cc3b681e904421eac3eb85611d1e0af48b482c51d063a041d98e870602402c19382ed1d091586109935902da17243b681e904421eac3eb87a524ca1e9c41c85710bd617942d38e4b032a16cc86990c92ce247ac25484ff03ae158426683f52812586c7e88a9a8ac305b414d84990b2e019c26c86b5066e0ecc1c7900b0ac23e9c6b88fa08ac315843778719150a3e747d1931922d23e32542cd711f5245a439c8a851f1d35c617f832c8edb084c9ac85710bd659cc2f28e4b032a16cc869816d2ce247ac14d84990b2e019c2e484ff1efe35c473f876d09b21ad419b83b31ef20e3c8058f7705fe0bbc19687d31072158438c873916b11db610993590ae2392c0ca816d2ce217acb398e7f0bca47ac2d990c90932172423084cd07ea1db47b982c31f051db614d8067263e1dac3b692730f52088405e8f83057a19a47ba862b2ceb08d413c567388ee03e298fd31f00823de405492eb05e23ddab38c21303d6172411087a7248605549ac85710bd6179403383492ce20ecc0d08f48ace30d248f5849900ce0cbc0d085b301c159be2b881aaa07704140465039a07240eab36d33300364a12b35c24306260a423b3c767082a003400991eeacd34b1459386269c67109c7195667878653f2b23c5f92c8d59962d5858ea82f16a4a0b858c838b1c1c0e2566382c206ba988c05b262209a2b30c4870985597e02d82688c07180c20d8652acbb1bc486886cf0d9a5072b2dc6e70b1e164c1e894fcacb3127c22b56578dd61b942a053dba7b64442b2ac3e30aa2524c30b565385160da2833c6212b2611cc83356518e52211ab27c161035959362258480ac9708948f2c39f07651df68f2877cac93199c7e256478cb2188a768c3372856198c363862309363b42b22c4f90a8546868c191a0ac87016c76556418b7607324b3c6f112cd503e397940ea70b0c049c252d180be4b42b1fc64322b558f615a823b052110461a88410ac77122492a52fd820a019c10792fcac73027418980e0ac6f12341dd8412a6ab04849aa563583f2055aac1c1050bb6560aa98c4bd2a6115ce2b9916eac6720c4407563181de01dab17c06b00d20da2b16c89923a149c69388074ac57109488b494b8292163a2eac70712ae17543888715128201a4033894b2c56159c8198597035e084c49892918aae4a448e8562b924a58a61bc88c68bab1c1c4a0806900ce008400b85d512ae24dc2a69629118e051477e562980d2589e0338021002e589a2eac70712ae149438687110e2a24944a0894b12be152406a806900ce008400b8379118e474444c8859028e069c10985d50b3624ec0e58f86ac4f051c0d656258b2e22b27d2c6e90dc20dba318cfa50c61588e0108017028d1d663ac871aac430c5cb0fc24b05cd587632795189f571bf47d5439b83e60e6a964c35125911c7e383871ea7d71a149f5531f81d24c7ab0dc729192d4c263969308a47f1bc44b84da780c6369a91ec06124790b6e16d923ea5b3018496c5619869a0dc2b0bc42f007a01d2945c7b90ec201cc0028278876b05d49458429231a22740088003076958560498da4ac2701348e356118de2216a867c6f1219d05068d58140ac1f0c749d8471f8ad21c7a89bc703226d16de2db85e6ac1b0424941560b845e580ab04c6630c45581e2b8851494eb1a5c53a479d89c604c4283879d239d58161889074ac070e941d180e0ac0315c4a2555ff8b56179a456c8ad136557f6505837b15d157ee2cd8882abf3032c06686aeabef026404f8480abeb3d341708478abe7059c96a55f182ce57be2a195a70a8157b6389828b02ce0dbaaf5d5852b2935ce04d809f019e4cc46b9415982b20dbaaf4c6eb1d61579e37186e5025557961fa8620a9cf0fe4a7355e38bfa0fcc31055e19d96164a4c6c6290c4617f41ff48dd87f6539a468c8dd0aae156c46848dd91ba15744c655df8dd21b841b655dd8c9a1bb2aedc5970bc9419e2fd893520cd4d2e331942b0bf20a2caec825f269557663898652a9b3057c0d74a6394c65362aebc4ef09e6478aaeac05902895596a1886eb2b5950ee2ff943aaa1b1c54a8655078c3e559243bd50710ed574e130823b23a957462d38f86ab6f2b942ab8aecab63015c13053ff8e5e2eea64bc72d0e5e325a9e9c3f309e21462861c71127a5365e42d85971b2d419e87195b09da74ffc1724ecb813e56da75ecebd21863b4c17890709d7b3af417682f31d953af675e82ef20cd573eac28f84ab9b0c2c1744f8589ea3e12ae5d43d08bd5726a1e8458ab8f0c2c17255c585b20e22a8bc0c92a2d570eac49586ab1f17ec311958f2b83016c310551b8dd208fca8d55bf86ea2e8a77ecefd030a05cc6f255bd835e058410583a8ab770814090816aab73081c8f14751805a1d42adbc3c3006556d61e184a108ad56ce22e85fd0786189aad8c5fb2b2650ee00e8031287556beacc8b56ab470f3c22b53fb80d204949fd4a6394c6155cad155ad82c2475475895ab86320a4aad4c31d0d65569e251841ea1cf) (ReplayFast.packedGroup 6 0x1cbc6444dd79de23de46eb56d18852108472456cf926a0ff2b66c3b10bcd5b2e2769484859750ac14c82caad9308b41d956c78dde25c24bec72f0e5625f2a94c4bb0bb1448627181310a0d3a5616c809f0132027404d80a31d8e3a5421f81b912f93f861fa95f69f97165c777457f887e54a42bf4d7381a635ca45ec09d117a370a78bc2f105de3cba789c6f122413bce14582ce920b028c23848bd813a241478b8ef302ea22f2780cfe11e013a967528fcb03b23c4a753c1d91d4d3c2ea158e9b803200a41304dad9d363c2a6d5cdab1b535b1c6d482ed1b595b1e17782f11c115b16062874e9c57033c04f809b2661381e27685630a85194e14586530dd20daa6d5cdab1c0e0bcc71556c389ea1652b60c0d301a24bcc35787050d655afe7a682e108fd5af6018802f068d5aee09d815b0ace06b2997c3f5265e3882b5cc72b10b55ade01784fb2d6b164c7d0858ca927524c79e56b3890611fc1ea843b080d5ac622485a90b195abe04e809f0ea55ab62a4916e91031bbc44056ab86a22a12b54c5cf03de0882b53c59722755a96250858cad47061415689dcad432e541bb8ae8ad3f2bb45ff8253169925ae238896b0c2d5a765058551140d48362a88555140d434e9068610881b087420690d307460e94b06569b8eb601cab4cc2270b661792b4bc4d107f90cc61988287059d5a5634a960ca28f10742a24585908610fc8a386d90b09210e21f8842ad270b641c656918dfe1ca41ca8846ad1f5814777568da7da1162b45c52706d15a262ca81c10a8d5a1e1299110ad0b0c6490a4587879e161c22f5683aae200cab40c5bb0e8559fe27785152257164c9b8858c9dc33b848955349803a4d22b3ec051016559e632d88d8acef0404118567387ea144aaf5d5eb006558162539604ac671c342e28742a7730f7c9dc509789ea568a21ac4352c664d5a71cd0971c72385a84bd097054a0a848395097a0be0aac84b4b5196a22ecc16c8c129ee720ec1558f72ace3592c1d083b3045629d2b37c4ed2b7b1c540b08542aa73166c6f44d9389da364aa5ed0cd0ac652be02c8512a9070e541a08388a63f1bcc50552e986721a2c14952c38d821d1a08fc11b023e163a938c4cd08f1499604e83172c1949860ed81d51d25481e82881831edd42ce18c8290a0271aa43569009894e1d0a801c72b200621bc33c94af0d964982801c8b5104a1b2439b4ffb9ff60a7c15490969ff741cc151905e9ff30a2c16447358b3644e441e95390e693fd6b0187429fc7199c3934fd38bc604242f24ead8de6216a74cce9903b207547564e999d32076c7e94f0b9e1639ca781cf031cd13f5615c8f769f4f48148594f159e12075c78e4f0b9e3e075c7854f039e06075c78a4f7f84a6303a7bdc55115c9375602694b0907700ec6ea4561807601d2020c0e70ac24334288883b1bca01026fac31d0d5d37960bb818b031e37926f5c2a52515010610980e70ac20104866883b1bd537c601691a29bd714440d789ce937b14440d7483b8426433402080e70ac220ea47bc31125fd20ee28885eb0bca0834034883b07660c4447b92fe9077144408c8059027e0c7486995bc8f5f092c17247a5893e487a2afc63f052501068668fa70abe039c2b081d70f4a084c28885e50756143c02c85c926e220ec29b8119027e05b44de8df11bea59dc7bd85391be637bc7bf82571bd60aa402042578c3e597a020c2ff064e1f4c3d78041046e095a7bfcdf123ba09046f682c705462b326f9c24b234526f60eb80e7006e26f42158ffb055e01cc3b087630f521f5c11080bd064e0bbc1798ff50f2a3f8a4dec03703ae039c7ff82af00e61d843b187a90fae088405e967090774dc424c805903ae039c10981af137a04fc016811d234637cc01b883b1ffe3fe415782ef05fe01cc7b9d2c3064d20ee01789bd1ee620ec31b8f829ee7043c07381eb24e24ba26f9c9bd042606bc6f8967713dd26f6a5e8df902ea3dfa3d2c55f1f4e075c0738561042617241d9810b219a0164288850f0bca12649b8893d0b6637cc0f68fd51ef6400c09f802d004e00840878119290622848db832f09b2098423087a502ee26f23d2c0e704421e9c3d2924324ca054498f8f72a0071264109816d035e14dc8094fd58a22016408586c509b20fd43398669065e0aec7ea80e1004e0684abf813e9be74dc46f990070856400c8048537078218dcb1f81af023a481c1b48346a027042c0738df5200600dc0f6901304421b143d384d924de0fd49b4829b0ce5520e9b881d7021e046441d817703d6039c11092718f4e490c0a84f7ba04210ac6fd4dd5855601ca41dcdd51efe10ac7bd4839a906164a2afc213219a14442f2805901ce15842e493710abe075c0b6813f023252f4938455f81ce158410990cd0a2217949b885c909fe20e4b3787611076157c0eb96729073039c2b081d70426433428885e526e2172427f8df92cf207b411087a71072157ab3dc38f276559e66f983ab1be22d14b3bc2ef05e637bc3ca8deaace7039c6fc803700ea1d843b187a90fae088405e81ed200e0eac7ff82af2ce30c9c17782f31ff21e547f3566f806e01d2a5ec18d02f23752938c0e71bf23dfc01b81eb02ea49c411053198bda1a22978c0c901ba136295bc571036147f624a94bc9f4f084c7ba4ef788523bda741c01b1d053e8e1a0838a9f43))) (q (ReplayFast.packedGroup 6 0xd2c13b87b9231a0c74070809b00320684731922d02c25c6a3d6c067020226d4735830522d2399c11a808d26ce5b6404481991ce2006401a8e6120fe0d4414f8e6d04ee0bb43da8ad10f5a096474e83e315a54cce033810104020c749b684a5005603821a5c349020239a41a88e61266606641a55675870a071a951c1f700c20d54005925924da49cc007827e8017002400592a2a4f7025411c92f524f6399c14d82a506ca368a0bece610c5608e473c817d063a39ba31bc6371cf905f617e80cb03ee0d5413f87b9231a05540be816d245a368a2b0c62b1cf20bf4027805b1b46399c81b80f1086615843ad922b2e4639ac1898e69054259d2b91ce670c5609e4734830d051239b417682ab15a107b60f581ed2de739841b08e6e84f308dc18282a104f15b7e0858e770912122cb798e72a5d3040c6d1803b020e39940858e7701c6032c0f5817525d239a4b9192fb05260a6414d834900e6484cb6f572381c6040c6d181071cca4ba4734817503d600ec06597251ce65c8c149829905360d24039875b0f060552b92c1071cca040c6d1810b1cee038c1da57238062033420f52fb8912122c739852f1cf54ba60f5830524cd48860b6817523c705ac7304d7185fe0bb47b9421f83f207d40f78e611cc6399410f96fd1b45131618c802d024e131437695950e220a62262c10f005e00b40a5820701360c6403586e10c8e0a4c14c829b0692478c73584c502a61e2c3eb821b279e3d247ad922101c61ad49748d711cd91316730817f02ee05ec73c8e651b46131408092fb0a8d478e103835b0632090c17386831f0a56548f157218f065c7c1a483611cc205ec0aa571f8f665c7631f8e7cae370454730516589164592b8cd2671cd15c5e2918e78961f10b45875715801e09e2b89c29b22d20224733801f1fca0a7c7344fe58c863f9420f571180ce040c070570f902a002c13b570d83da0c0c40a570b83da025418387770fee48bcb83c1cb1cc5598634282e6a6bf1afc08652ed812a0c1c92c51ef8cea3a3a7fec301060a39b49768e6a878f0f1c7fe516780d620ec0398e67006a08ec01e8033078e39c2808c191202113160d28101266d0ad60328487012e03d42628421084e5bfc7388e791cf6013c0538e6d2e0638cc92c881524ae49cc3d187cf2e0e5c0425e832d05460aa47348e670c3e0ad2719c1eb23dd131607a83bb00ca121c04b80671c6639b4b819709103220ac92c81ed03de07ac0f48e6f1cf639847319167098a40428b3c09b090e1ad47a48fef0cea11142bc81d29c6703d424380a720864a3c9af81eb1cc2067473c91671c654d7e0538e7102060b1407a83bb00ca121c04b935f082a495c41592592cc20bf435a833ca6bf12a421d80a708fa410c08182c50c5645a40448b0f1cce007414f935f1cd15c2692b9636ae0f121c04b87cf234a399c2918e732e0e494c73884212c6d5c1eb81829b057a39a4b0c92f5065a39bc31597058d6a3d6ab7fc0971cfa108473880a71cda5c0c3e08e6501ea122403281ef0b9e1de440a92050f465bfcb8080cd26b15c0e17e82ff060239ac7348243057a157ab7fc7c11cca173c0f78097084239c473e80a71cda013c07a848900ca1e8c3e797010116469414d82bd1cce39a411a9619060249ec1968e6f0eee18ac35a92ef10961ccc2d1429d853a08d4180848900ca03dc06684a7094239ec73a80972dfe39940f785cf102a49643d192572c6e108473893592e0305b411056ff812e122403287c12c6e202c92b920524b209dc0fc81f50692398410f8e62adfb1f0473680f7055600ec03b875b10061284b1b8e74adef0bb4735563b8c8639f29bbc4912dee39ea404d2851cd204049b396d91cf239c4180817f05460d449bb8e670f9239dcb1d8809101646349028153001e09da9bbc35102fe08d49be93770f7a203492a52858202019c204831b0c7e0af4149829726ce0074014834324524a142a28f491c015bee9478e6cade303c403b569b875e39ba8b3d1672c6d1f0621484270842368c73c87c11ce14da634291a8a51b4a3404452f7812a4bda8f7c5271cc109f60c592671cc209f41a68e6f238a024cb788e62a38b20548f7875b000a4da213ec27d238a48ac000969aa3fb11cc8fe56f9841e1264033810520160c743a08f49013e39f435f8eceadef12342448e751cee027c97e56f59cc25bce29b8e7aade304846bb52c9a592398296ece61206e4b729aac1eb03d24d52b77c3ad1cde07cc0fb93559cc64d5473056ed845605aab75c2df2dd31fd4735530d8556399a15ac2b5261940462938e788c7718ec80854e582921452a6fc3390d8e3e3e08282d09c8f3e3c723842922293e3e21084251cb129465218535a9be53942ae855714a114a616c89668a3f14a428f86ec8a5f14bc29a91dc9d0f5ba414b4e819d020bc41768e869d033a041778f8eadd31aac1684da99b523d0c73582f31e5936a678b8da91cda03bc74756e78a761bb2b72d5851d615b8e0b487150a8129ee4f78a7b02622d22b70d0431ea93d8eb708f6308ce39dab70c46908c639d28b8c0f122e25982b6fc17502a95b760f58154898b12242e8842709895b6e02c8146acc3118cb3056d9809e0222b6bc80725b2004420956d5a0be0ab47144227844e179281ad0351c05517ea2f8a9eada7546c1314ef18b8e35cc0704c898e52) (q (ReplayFast.packedGroup 6 0x39a414e81fd0402368c7318e6f01e222a2077ce7d01de368c14e8e6502c639a43c88e6d060203cc1b847918192036c16292be86e303bc6d187c91cce0a7473281631cd20dc40bb8e61041608141068fbf1cde398c73d927301264954845437182c639a490d8e7b24aa1e4404980091cc608141038e611cde0dc41aa8fe4a437486c1068e60a4370824731820f1cde058c734835524363f9690b8fe4a4ab124492a8e729fcb058c73480ef1b461f24b92479181de368c3e48e6702c639a403181e70eee1de48c692051f7e1e447304fbf82c639a41058e6f069a4df23c8c0ef1b461f2473381631cd2018c0f38371200a081c7df8e6e86e3058c73481e70f2103be0b18e6901de39bc10582072dba39847318371231a4d4a1b8ce7d01de39bc1078e7b2dba081c1008e6501da0dc473992551cc6024c0b18e6900c6079c3b092c71cce3f943bb5255891e415e82b8e749fcb058c73480db06025ca21b8c0ef1cde081c731809304023994076820f1cf6082c73090052dba39f40b18e6903ce036c248934f260a46347368761258e06d473340ef9cfa058c73481e701ba032418480ef1cc2081410681ff1cc639ec732809301da0dc47f28e6d0d8a49543d182210b92137292ac1631cd2018c0f39093102a39d42488e7320af0f249b64fe586e203bc73081ff1cca03b473e81631cd2079c06e80c9054a3f9411085c90d7e13727f2c37101de39840ff8e6501da08147318093041a39ec0b18e690612018c0f387a30f52205494584910c56415c73943719fca03be92a81631cd20d5418481e701de4a1473280ed24cd03be0b18e690f16481415381631cd20d5473e81e701b6428c1b880ef1cce5ca60da8e6cae4f1b0c26e5723a42601eab6ec201041639940ba8e60a0ff598473a5057891e49920b1d07f02c6399414e81ff20ae368a0b1d07f02c6084cb6e8da3057205dc730820b07655b760c5907f82c641fcb6e56fb81ba032426e56eb81e603bcb54ce65053a368a83fd07f2dd61e0c0b196a91cde5ba46d18a731ccd5aa60f3820b040e5aa473056eb8eb65bac83f8da2a55b0bfc17692aca0ff41fc0b156eb82c639f415d82b71cda399c077883aadd30adc73e56dd9cda4b7e15d8e7ca51b39c48ae8e72a50b07fc0fe8e6123fe398a3fec2010416081c73287fd1cc129ce07783030bef3dcc17696e882c729cc0b18da3251a0574064808c82c729cc0ff8e650316058c53981ff1cca03b402f820d1cf6082c73785f703ce032406d80730ec649bc3eb9285052259ac11d8e6b1cce4b7c9768e6d09160cf43618e76a50b05a4539416394e6036c06a80cf007600f47338e7104760a4c148871306be058c1e34a7394e64a126adc17b1b4529ce064801d011229cc6ad8e6094e74a1473282011cde07f473185f71abe35841218e6b070a29cc6cc81e49ab7368c2fb80ed02ea4a1411d82431cce39ac01d80730eb61d8c3c187d72dba356c73756dd83ce081cb54d00502a14cce01d8e66a51b032406d928c9faf5bec73e45f78bee5c7414d80c901b63f5a2fbc0db1b4639f4b8e90b10bed4a1606d971a9ab74b7c73e8d5b1cd949e60ff818f1cc949560c58e6503fe415e0bd8e609fcb39840ff818b1cc93e5673985231cf536963ad8783030d356e06490aa8ffb1fcc73147e3842647c41d947bb85fe39b4b8e92e88bef0ab47334443820e1eea1dcc0f108850b7e14d84a9057a0aec15b863f1b4639b42fb8e6700760b7c73984292de21d6c3b092790f520ee4b7e84a71cca39ec221c18b2d510ee6736831b0d5a19d4b7542df807618fc25484a522b61f8c7388675085e5bc43ad92790ffa0b7c73587471cea3d8c24383b908851f8e18d84a50d59166614e8e6501ea05dc03387e30c5639f415a8e751ab6040c73683010b324df26adc4a1013e0c7407082071cc6024c7ca8da51cd60c049618e6c8fc708d413d85998b321ee22afc29d1cca05dc0f580651ab639dc24480f51f7e39a43f1829b055239f47368103061a022400e855e8fc70a747328177069e3f943c587e306f93f9614e96dd1cc9166614e8e6502ee07ac2cc4fbf869e08d414f830904ee1ee4939918d24b200240a74d5b869e0a74732817703d63efc7348235053e0c246ad4fbf853a0e3c73e83b30d8a3efa404c2b907650d2e1a78e60853b0a7473e4329809e4c1a14ec101069639cc14e8e6f065239b416290aa869704041a58e69057a3f9400f8088869704048b48e67266639bc1a5829b069a58643dc918d26da007c9169175033239e47308e6f02fe07dc0aa434b8202022400f936c86534a14734834b1cf20ca44048491091239ec73b86bf2279202608096d91ce24a14734970324aa20244058e61240a415a1a5c32926cd0a76b918e692e4e0b0c1628e671cda0d2c24d829d1ced5c9e18e93772e4639a408093672db239e47389255101648141d78e6d060220247309057acda06641a490572e4b4df4733572382025c8c83f8088ae4741fc00e83192e375c7414945038a060552932cf4d1ce941fe15e8e7c8f5b45247334329820245a4733829b2c3249cc3e987b9231a0b14736834d06120ca473587ad03fa07fcb8d8e628f5b0c5c04e810100ce499473b829d01c10ca608091691cce357c6b082ed06520c9c07b8fd0869704048b48e67046a09b40338201136a39ac18287ad0536) (ReplayFast.packedGroup 6 0x494091802d05321c4437686391cf90c1e17e802d12fe0c1cb8e8298860f0c1c4bf4da79cce42c473e4a85a5be0a4a1b3c02d20321a04ac04307868a0c1c73783611cc213e4262812a860f0d141b383071cd61a0caca47fd8042009c082930086cf25fc17e810f005a2a1424d84a5094e128473b8e731cf639d46d38299069238cc1b38e612c6a463cb1b4367805a25fc17e8da7053204941b383611cde58843fe4e3388525bfc6d14da7950a1a9431584a11cea129c73d84a51ce625fc17e810f005a02ec1738e6b060e39bc1d492310692103c7304a8592fe0bf40108027005a02ec07082e71cd60bfc736971d06731ab419c82928c8f191caee497f9cd20c2473783051be239aa451c73d0d061bb244ac4a10d0242623a3c7471cd520a673280e31cda05d40f58349063602ec40b814f231a1d8441d8e671cfa18fc8584817821e072c80247fd860e39aa3c8c1f724de018407892ed1cd61d6c40180090022205418483031cd239b43fe8da30f224b7c86347fd85725c7486347fb81e201d421484331ce639f473c92c50a3d1f3e0fb8007000600ec0a78e670f1a2c9c40687918c5622543278e728f13018c04a80f1054e0d34905927321164bb473d81f71cc2149c80893431cf106d618581b48b430a94b18459f894a02ec18897110032228c73e459982160b1405d80672d8a161e1889282896303b40c6807488831ef4915880d0eb61054003807886e30dc473743cb8c56105a1b8c0f1075e39940f7921d0771030e0618e69061a0aec19e40c386e2368c315848901e2019405d84a706221ab47ad86751cde0f2c97580e11cd6026c11c80c31cc50f2e18480691cc207dc933437181760a741628e652d8a0ad473a849f04f70c44b884205840a1b0473642058c56081413d82a91ccd09ee8b480cb21620a8c7344205ae061ad414e8e651c6618ac24480f100ca08147339169234a032c0ce90b11cc239a419683510fa61f3c939970e840b5c0c35a862b053a399415a8e75091203c4032806704f6081473580cb093e1a14ac485870e76587a13dc49f013e122407880650176038418b876d1cd5081604a82ed23f507f673e81050932019c05d81fd1cda0b14b628d5c83fb0a7418f96f90765058e96c841281df0a74077801f07820f2473e81e722a6058c29b81aa83cf007c4518e6d2e060a7473280f3079239d404b83c11ce200bc73b847d1ec6121c2918e790ba210b4260897f1052209c40b88152e1a11040f48e6f0af256e473141638902560a07ad63b1cd103bead3863d1cf902ee0f381631cd203bc73b80f101ea0f2c6d1829d1cca02ec73d820d041e08247308e6f1cc640141848355012607f491e84b1150907f605d8e7b041a39841e58da3053a39940fe8e7302f25c5a05dc3cb1b4603bc73b80f103fa39cc0b18e6903ce0374064848b040a05b4931922d1cce007c20f862b01764bd47eb420581de39dc1e58da3053a39942e7848b01e2058c734806303ce09ec730820b040a39bc731830901264aea13dc0ef1cee122c1e58da3053a399407881fd1ce6058c734827b040e39bc184835506e218ac7a68e75012e3f0213dc1631cd20f2c6d18599060239b48b58e67046a398c0778e77053a39942e7848b03fa39cc0f3835126a60a7c3c5878d240a1fec13d862b1e9a39d42bd859e8b33398c049900501de39dc24580f102c639a40f3835124790f2e07a80ef1cee07f473980dd085e39c473e863d22b509c69b68e7c81eb03bc73b80f5091639ec0fe8e732e2e058c73480ef1cee03d42458e7b041e39bc1068e6106aa080c7328209200a03c42e88179150903d60778e7701e203d473282711cde082c7308177041e39ec2e78207200a058cb558e6884e303bc73b80f104e202ec07a8e6503fa39cc0b18e6900c6079c18487770f520dc4730820d1cf6173c110852b24f239e21b8c1631cd203bc73b80f106124a8a05dc0ef1cee03c40b18e69012602ec7318205040e39849518e6e84eb14ac73040f581de39dc07881631cd2079c14e81ff0402368c73093d51cdd03c607880f52d5109c631582711b460a7473281fd1ce603bc73b81631cd20374064841f1e9a007c1e083cb1cea11f49168097208605b40af8e611b4e39bc103820f1cc6165473d857b195109c631581fd1ce6058c73481e701ba09c420f8f4d078239d47388097007a0a9c968427182c639a4184827504e239bcb6e97230ff907f60b18e6903fa39841058e6f061203bc73b81ff1cca03d41b88da3085212242cc82a70b1116660778e7703fa39840ff8e6501ea12241028e630126079c0b18e6900c6082c7378309102a209c1068e7b0b9e0dc46d18429098211848b286b50eee212c06e80db0c561ac473e87332762168433885790af60a6c73a92d1243e00f4738437182c639a403180ef1cee07f473081ff1cca03d424482051cc6024c0f3820b1cde0c2492c925701920dc40ce922d009e39c42afc4210f110dc60778e7703fa39840ff8e65041a39ec2e78e790bd20dc4213815f14750dc673c81fd24f239820fec0ef1cee07f473280f509120dc473782071cc6157c0bb96148abf058c73483011cda0dc473780ef1cee07f4732848901ea0ed46d181631cd245ac733829f06a216621b8c0ef1cee07f4732848901ea0ed46d180c91cfa45a42af8e6683fb03bc73b848902c6)))) (q (q (ReplayFast.packedGroup 6 0x7e407a8e63024e0184183802d24da4bb40068e6b08320c4c3158eb10531055e0ab8e6d024a39840fc8307021e0c447eb84c324da071c1aa8503ad363992261c02d012a025c83f8e6a838f055c73683111fae049473081f9060e043c0f94157824a39840fc8307021e5bac0ab8da3053a39940e381f382ee201a0e3c02d012a025c7358e750d0a0baa0abd6eb024a398418381f924cd03d607a84c31cd2049473081f1060e009c05d83111fae055cb8892671b45055e0928e6103e2024c0028e7300c20c1c24284a1094e126c3bd8e751cf639dc40683bb1c66104a07ac1251cc2130c73483511cda03d42618e69000a39cc0928e610042009c05d81c71cde055c242848926ee03848178da3113639920abce6d2dd604940ab8e60838f03d4b7584c31cd2049473088a9000a39cc0928e610042009c05d84850912038473b8105205e368c9908e6481eb5bac2618e69024a06ccaf38e6103e20014739810f005e02ec06f831d062e39bc7358355070a07cc07a81c70922123424485791cf639d473b845f0d464a0427c9276881f001473981251cc2043c01080270176038c07880e11cee126424a8e7b081e39d2261c02d2e3a130cb758e6d061a2a12261d71d09860494730850306260c647358e6f069e03d2281c093024a39840f883072e3a130c087802d05320d2493644c3800a39cc0928e610042009c01680bb090a12442448e7b1cee0c6cb0692ff0532038408288291b45055e0f883070126043c93640f5824a398404981f1060e01844bf400582ae03d40928e6106a200121b3c2a71cd1055e0178157083d0a2601e80f122e2130c73a84612401055e0028349024a398401680df0532054e1a88e68800b00142518e7b024a398424281f9092e39dc078810f060e127473a8097247a05b4066801b245a356a002c1251cc20c1c017801b0176107c31580051cee054c6d1829d0ffa04147328089245a07ac14d828902da140c734415386ce39b4017841f024a398408781530a4639ec0fc8157231a05ecb75862b060e161a0a9c3671cda5bac017841f0c5613e48c98125060e150481b8153231a161e6f580f486cf001473b8021004e02ec005c10b0b0d0016017841f0c56049418380f1001639ec2918e7901de368c3288153206e10cc736878b231a0d9c90287611cd201d4002827e8ca3002c73d85231cf2049418381530f16463481b920508661d8425686371cd1002e078802f083e18ac27c81251cc20c1c08781f9091649b4049800b1cc639a40938648895b5bacb0b8e712c7e39f21b3c027005a02ec256830d25c622841b38e768b4b169403b4637854a16842d2c00504ed054e0928e61021e148c81b8152895b0494730810f005e12b4186830f061639a47378e6b083e18ac8ce921723bd12b60928e61060e043c0178021004e02ec070971101c6041c6d18e6502ea07ac91e80931cc6049c094863686cf121c73a864f06ce0ce21a5c12506950d4e324841e84b70a641a4811483e71e5c3fc84ac824b0c1c087802f0242048c0928e630126096c0f98311063a0c5c18d8e6d1cde39ac73496eb070a018c1a98e730a6e39ec44a8e752422123c912435384b60c44736831b1cd20a8c18e8e6f062e39ac6b4825b063639a403181211cc60c7473783171cd60e1411c83111cda5bac0f980df01260c1c087802f0f6a49cc92d922724b20b8c0e3848d0cea15e422f8e7483e7096c06581211cc6008401381f503e639ec7a48e6e84b702ec12d8e6f06a6059c1d44353804e008405d835301c2038c12d8e6f0ca239a403181211cc6024c0928123060e00bc399873d0e821bb473d81f5073639d4247857b0eee212c2d2439b8d0242621cbc2a71b450d4e1a98357894a39ca1a9c3531cee19447348fd7090a018c0908e6301260c1c25384a11cf639d40fa8e332e1249621a9c0cd04b639bc013839684b7194473480630242398c0498307021e00b40f98fd704b648cc1a98485094a129c250877b1ce639ec73a881b0af648441dd83851f7e11121a9c12502460d4c31d8e7c86a7009c01080bb01c2096c9198fd70242398c0f986511cd20494091810f005e00b43ea915306a639d484582e7230639ac2bc967486a700bc8a98fd70242398c0f986511cd2048c0928027004202ec07087d504b61fdc919810f005a357c34182e70d6639ac399873b070a0e6c37681c706ae0d4c2f693088d07018c33a85390dda1a0c7f251539fae04847318093060e07cc3288e6900c600bc0918125004e008405d80e10faa1dec40d825b2466043c0168e7b22a639d42bd9211070a39ac17386830cea1bb422283bb0a7639ca8a9ce63211642662c7845ea117018c33a86851fcb55ac73547d58faa39ec248848f1ce639d444ac8952dcd1f5629b8e73091239dc3ea848d1ce91f5684584d122aa14e4376425b9fae048473181f30ca239a40318093024a048c183802f0eee3f9473d825b091214dc739425b805e048c09281211cc607cc04983070ca239a40318fd70eee009c01080bb090a03847f28e7b0faa1ee40168e7725fe04147368da3054a0cb435a825b1ce6123473a908b0c5648ecb308e6aa1171ab435886810e761bb27f2c4911ce6096e12d821a9faf008401380bb01c603c4070849b1ced3efe33a82e71cd525fe3bc87f9245d19460b3897e8c93192432886ec92ff) (q (ReplayFast.packedGroup 6 0x49bc14990c725f639ac97692e92de50c9e73c85271cf50c4e6b88e6a860f07b411040778076038c25880771cca0aac0838e6c85fb0a9418096eb000a02ec937927300f618dc0b6903704fb0d240b54271878209c2111ce71007a10cc152970522e249920dace6103ee4b720d4c42b08624a320abc5fb0c4d053631e915b26da19a41e6862680f301e47368e7d0d7e126c254814d019640bc0828e651b46055c73481a9036a39ac0e3830103165bac1a482bf0f59071e7368e651b4639a40e38e6106020abc02f818b2dd6001405d816b01d639ec295856d24aa07bc739827d0eea18ac21286710cd239c40fec61f058d06d603c8e6d095239f40a6902f1cca04146d1849b0d7e055c73481c71cc206a418082af00be062cb758005012a06d40fe834901d639ec2b6925503de1db491a827d1cce00f43158e710c3e19a20fec0791cda12a46af8d611fa246520e3c351113506d604a80050176149c0b58e7b069249540f792748353126c35f814d095240bc0828da302ae39a473682af000a02ec73c81b1036a39ac0d4920b08220d248f141b58952053481781051cf2126c35f8da302ae39a473682af019606d4315863d1ce610ac9c29255091a0ecc73d8e750d0a3fba0dac6b122de19c433482c704ba0b920abce6d055e39940c580cb2dd618fc85886ad1cce19d474787b3105229ccb79414d9cda1afc24d80bb02ae39e40da81fd01c2027473581c71cd218fc35886ad22de05320fece7900ce01a40368da3035a40dc739842b119d071e1518e79036a1afc24d81a92476482c315834d06a21ac43568e6f1cc245bc0a6840483530a8c18096eb035106d6b7582fd063a0c5c18d8e6f1cd639a41a682a3241606a6939922b0fa61d6c19382ed1cce1f246d1819100f610c42158e711ce60f049b641578d7e126c26e84d91cda5bac05d85db0bc239ec732925503de06a473480630546055c31581b5038e0c7418b8e6f1cd60d3492e92ec838f1ab40fe80e0836b019c03492c91b4506a673696eb017601ac18d863f13e258e415b86ad053647ba0abd6eb0176018c18082a324f609f47358da3013a0c5c03380e080f339f435f849b0176042c0ab862b0b3218fc31e8da31cd239cc02f84d909ba0a9c03c8e790bb6178473d8e6524aa07bc076818b07b239c42398e750352025c73091c500d23ff203cc2a7085606440e38e7108e639d424683bb082a1104406923b0eca39ac03c81b52665071e01e83b701760644153937f00f239843ad80691006002c0a5841482af02ec73e849b02160c440f98e6904461afc0ab84d909ba176c2f08e7b1cca07bc0e38da303523984034800b03fb5abc3ec856f0cd107ce15d89f0838f5c44162874e835305dc07682a721460eac7374157893639f435f916302ae019c034806b1b4639840d690371cd20d4494a88ca82af126c35f916322de088c05d800b029b5abc3344125861a5c6a087cd771cc502e66d180b9017e0304092814b017623dc087414b800a00a400c802b013e39d473e848d1ce618f4922412580d65c62087ce651b4639b407a8485017603840878e69024a20a46d18175017203043f18e7d1cce18fc7b987b32ded04967328da3021e39a424280f502961d04092937b029a4d8473a848d1ce6193c291852f05320a4c9778e7903523be4a2a8a50829b02ec3a080f502ea02e40029005113a0ea48c6835b06c61d841579166824b052c24280bb0bb655443b98f5b0c9e1934739848d1cea425c2a1410f817202fc060926681eb0c6c18e8e69264239ba002c0bb004e008401781251cc2001473980f51cc6049c094810f090a124424684891cf639d473b858b08be115c34086ed0e76455c9b08e652aa20c6c188831d1cd239b473781fd2642368a087c0f51cc604947308307021e008401380bb02ae39ec26284c3094e03840a68e77205e4c5c0828e651cda368c0ba9350829b13140ab8e7b0986071c0928e61060e043c0a68e6503d607ca0a6c3b5098a130c0ab8e7b038e0c4c73480051ce604947308061060e0084013829d2c0a1f046d18e6d2672103c405880d240a1d9431b814d00f5103e0028e730f82055c73d83b5053a368c0928e61060e018426281c709864ce4b1b96ef1ce90ed61898e6902ae39ec010802705360ed4732829d2c0a368c1528e6c876b131426181571cf6071c0028e73024a3984183810f003607ac1da840f100d131626283131cd204947308307021e0c7418b8e6f1cd607dc1aa92f8898b5bac1888e6c881f05b40458da28627103c1898e6b012a0c1c1868e6d2dd6049473083191cde07dc08784c503e63992262c29d1b46103c1868e6d2dd6049473083191cde07dc1898e6b012a032c0ab8e7b060e043c403816d266e40da207c1571cf603d47318129024e04947308307021e00b40e3864709860a641a4926d03ee1314737434b82f601ea0e3c021004e02ec07180f101c2126473b415781ea398c0e3834b069200b40ab8e6906320a6409481270c8d0d2e0ab8e69038e0c640928e6103f2001473980f51cc604a40938307021e00b4b1a878d101a0d2c9368095012e00347358e75083218ac8d482990d0e0d8c376434b805a5bac20785791cd9071e0ab8e69005a39bc1a581c72dd639b4186840f0af318ac54241c79cde0014739810f024a39841a596350f1a203492181571cd2) (ReplayFast.packedGroup 6 0x1847348239091200446d18429018601847348301054a03c413b87bd24561d6c2d08007022d03c6030834d1cd1018618d82211cfa18fc0788e73018602ec0308293043e27c2030c0f11ce6030c8588e670022368c155803b040a1d8c3eb96eb05be1ad40308e6b02a21eca030c2ff00c1054603580c3063e00446d180bb2c721044b7e8e6481e3190c05d84a502a5030e0088da31cda39f40a880c31cd20c3432181ec818700446d182a71cda054403680c3017603c473382591cd648ec915875b04ea096c73a809f1ab9096e0788e6704b239ac73680c3247648ac3ad827504b601e473b815100da39f40088da30176121c3c48e6f061e038431e891684eb0c1404a80791cee39b40a880111b46017c24284a30f120dc473d425984b601e473b8e6d02a201b473e80111b4602ec975825926ea127435a8e711cea00f4217917081e301e473b8e6d02a201b406180111b4602ec078425b80f239dc736815100da030c73e80111b4602ec14d82c10576399c73480f181e21d6c91582791cd6129497540f18022368c01d80f12de24b1c219817b04ea39e212cc30b067905e6008839682a3030c73981791cfa0a6c16081511ccd081621496f082a300446d1803b00f212ac73b40c382a2030c73941519cfa18ac0a88e7720c645747a6848082a312940088da31cfa05e41608e6700760544734829b0c5602ec8ad8e71085e5bc43ad922b2c3239bc187815281870544734817900f239dc19b80111b4639f41608e6700760a6c21480c32de239ec3ad876124561ea4b0c83b90a05079e9108e6482f342ac73e4163854208d401d96f104b21ec43b1415380da0384015841e82a339f415d90aa80cb4774149406185da0caa008ce7d053a39940328e6100c207ac03c8e7701e2004414d82c5057a0b0c7368e691cce05dcb81835126fa1ee49399205231a1ea43e9814f01de0cb400484b50ef1004603c8e7701e20a7473280651cc207ac030825b1cda5c0c0088e730c7a4db47a6801f03ce39d40458e7b2126173c3d1970080230a7473280651cc205dc14e8e6500ca398403c8e7701e2096c7369703091207ac96c81512dae4d447e0842100220d2473884192db218ac065829702a5054612d8e6d2e06019473080791cee122414e8e6503d603c496c81791cf20ad473a84a1012a00240068e6b02a2058c20c83170d0a490c210862b0d5a1e9c738820524a639ec2e7970082f312240f58179084e09ec00696d684f705e421383ce84b75b1403c8e77053a399405d859f04b639cc15a8e7480cb0194110c0791ced03beb75822080cb0a74732806503de39ec29b8e73056a4d5473a40658176019473682c52d8a096c14e8e651cea0ad4739852b01de39e212dc4a104f503be73a84a900ca39b416280a7020639c423e90432e262c3a032c3272e060a7407880651ce6096c0778e7b09160a74732816d04421e8c42480ef1cf65c0c18f81610a7614cc2d18733051220540318e6907660af4b424289812a024c7358e630ede0eca12dce6501e212a429585371cf239ec2f4818f0916236c46b92ba80cb0a7473282b51cea00141448e7100ce013c765848900ca03c412d84271cf206748d292531cce0a6c29685210eda092c735425b853a399415a8e75051239c41e1804f013e122403283272e06019c07880050176096c00688150f46209c2508221098205b4230816b22aa573c22b4327853a39942e785d1064d096e14e8e65056a39d41448e71009e0f0c24480652e06096c07887a71056496411084c11316063c23092e71cf10a2624480652e060a740788005017610841db8289033a46940b58e670692104c4059257240a4964154937d12263f54734428988420a7473282b51cea1224032970301e239e42e8818f0512088473487ab0f460a8c3eb88150ece0cb404a862b0d6a1d1a144c29d1cca39e42e882b51cea10842548288879f07ac0b14289853a0af404f8067000a0a241548e67047645a402680330196022c1e7963d26c606aa144c5eb162909f67398e690602019407884850942129c73a8e7b012e0eec7198289000a02ec0f781f91cca398414e8da32c6e202c40692050eca01ec2d2816d04f90a560f78e64843f0c7c2508e75094e39ec71983bb012e019407884850476090c7338e6b05fe087c144d25904b7495c209421f843e07ce0fc81fb2de507b625283b5017607b20aac0bb0946055418683b503db07cc73e41558a4639e421984a31cda14dc2978e61206e12b43ad87650f0620b40f6829b06360a6412d83491cc6055405f81f71cde5c1473e82892c7e39c20f6c29505260d2418c815503ee39ba076c18b03da03b41a4805f000a02ec2078e6d2e16105473b848d246e12242458f951cf1123615684419cfa399c31f8b26882b042c05d848502964b8a207c31f2cf50f6673693b3031607b410996eb00de001418c836106c60d6c1ec8e61034e103c8b388c10516238a207c3490176103a208ce6d055e062c0f683492dd6001405d809d2cf639bc1b0836306b639848b3840f8eb61e0c40b814e87b30abc0c581ed04260d24b75806f000a0d841b1835b1cc2069c92687d707b222f48b3875b0f0647fc08743d98c564ab46d343b5820e39940c583b525be4e2a1e6c0eb1cf50ed65938e670076041c732810b1cee017c07180cb03da0ab473e80730576))) (q (ReplayFast.packedGroup 6 0x7dc03080e3069e01da009c0131cdd01de0a792131075004e00980931cc6001405d81ca8027001c73081f70022368c1a480130e9a39b203ac23b078d004e03080e30022368c02f80071cc207dc92c92430692001405d81071cca1fccb83400d801a205492c923d0eb649cc001800f2c2e01d413f8e71085218ac8ad8e72801b01840858e77000e398407180111b4602540048e6b029e4dd48c68e710ec2585a003c0610022368c00381071cca062c03b8e690022368c15380771cd2003491580130692482c735871500c2001c0838e65021639dc06580111b46571c3d782330a4209dc73c80bd246d01de0088da300c2001c0838e6500260d8473780ed1cd60ed414795c68027001c03080111b46004c73483b50e2201da009c0bb000a05ac0308007020e0044009800d1006018400381071cca042c73b80e30022368c0028429091258dc20b8e750c5639f49618e6b060a1dd40f783cc80ef02ec002816b001a200c0308007021639dc06580111b460ed48f8862b1cce00ec03b92150a6639ccb6f902680ef01840088da3000e0ed4315810b1cee041c14d84ab002706c42958e72801b018400381071cca042c73b80e30022368c00280bb0eb6003473483b50e22004c73c852b0a4239cc8ee842900ee46d4910829b00f501de0308007021639dc0838e65002639e42938e7b0b9e003473487a301c600446d1818b060d004e03080111b46001c0068e69076a1c443ad81071cca042c73b80e3018e03140028433031a01dcb0b8e671ce247c411d835f078d00363ad80111b460a9c0308007020e39940858e7701c600446d1800d1cf214ac7398429031601ea006c433031a01ea003c0071ce614ac73c8e6d001a39a418080111b460a9403080e301de10cc73b902f002639940d487a9031a18ac94540ef800e39cc29b8e7b0a5639e40088da31cda0034734806101c60bf43d3882b002639dc24585cb098209c482180c3a0ae39f2009c0071ce614dc73d852b1cf239b40088da300c20424732818d03de1734077400780f2001c3ad8803018639b40068e69060200446d18061054a48ac00280bb1cee04342448413002609dc1a496ec818700446d184290441001e0088da31cda003473482a500c2038c00280bb000e05ac0b6883b00e601ec733803d085210ac7388e77205e39f473c81c70c3e159cb4b40078022368c736800d1cd20a9403080e30692001c73d85271cf210ac0a5807a800f0c040088da3054a018424880c303de399481787c1040a18dc00381170f79030e03080e30022368c02f80791cee10a40a8400d9cda018407180c50022368c02f80050176030c0b5871506c20d7c7378303055e03d4739800d0eb6459c808818b1cf6399424881f3205e1f040a8d33900020812006c0f51ce639b40618e7d017600140b583611cde0c0c1af871502a218ac31c800d0dda14c473d41518022368c05d800502d60abc1b08e6f0606018407180cb00be42c473381511cf2149c73d849103e61db48498e6b26d239d20a8c0111b46064453940f581760014061816b06be1c5403080cd0a66064c1a940c380c2032c0b080c31ce614cc29d91dd2c760a62061c16102da39b403080e3019600446d180c30eb620ec733823b01e35ba414840c3900605840b68e6d018639ec07882ff2e3e39aa078c0111b4639b403080e3019600343158e8721621ecc1898e66801b1244401806101c600446d1805f082e1064214800d205e0a5440a40c380c2032c00880050a6214e407591dd205e1f0414c8489079501860da80f11ce601842518e7b03f2398420e80f480c301e473b80f11ce601b40088da30186018473482a52dd602ec0a88e6f201639ac0f6862b247648ac3ad817d0a5639e40c8934282fb00446d180c300c239a415280791cee02ec0788e7300da0544737900b1cd607b4315923b24561d6c0a98e71036a39840f881f91cc639ec04d852301c215840be41ed82a239bc0da80791cee03c473980111b46030c0308e6901ea39840fc8e7b0a4639e48ad822281eb01e473b80f501e239cc0308e6901865bac0088da30a5614dc73c8e7b0866172c7a682fd1cea20ac2608271208505460da80f102a239ca0dac1b51cd602740788e7300da02ec0f6831701c107b60788356836b01e473b80f501e239cc06180611cd20c040088da3054a5bac02f809525ee4964315926f02a6420c7384153807a10bcb78415183ee07ecb7a414b802206446d140f582a639ec06180611cd20c04b7580111b460a940a880f5036a39bc0788e7300da052c7a441538186018473483012dd600446d182a502a203d40da8e6f01e239cc03680bb0916123c73b8e75063a491a07ac1511cc212140788e7300da030c0088da30176054c73d848b091e39dc73a92471e9a03d434a93351cc9054e07885231ce505460788e730a6e39ec245822081e3088420480c300c239a418080111b460a94b7580bb04fa10a424480f11cd6027418b80e100d239840a988bb02a1054e0fb81ed1cdd03c60308e690022368c06182a506021224b7584290b1218ac204827d047203c4737831d02a607b473084050136027c7318e7503ea0eec73d87410a4e56a417e86750f8a206417181bd088907b618e80bb03e2398c04d934501c1054e0308e69012a12240088da30852030c18082a52dd6054602f933881e3) (q (ReplayFast.packedGroup 6 0xace31f9388853b473414ac8b10fce20fcaa6838a8513072c0e882090b1909fe72284651c8509d64e58fb484b7096c13a8b1e84fb0164a02840284f702847408f8d05e63e7213cc02d006253b46c6840284ef2f145de83e9177d09d658e825b07be2c5a138c2f305de418212dd3791639096654b8be90262284a122c0fb0161090e02a875e84731cbc42d422383320da2110c1011369087e3858742840b3a4c7f582f11fbd07e6102848911cd07de16c94ca83e71ffc36a861083e320241b441ed845647620f3c287073a55fa0e3c5af0bd2125c2a241b58cf63c1c1c441a98c420e642fe9410832736648e741919d6a119c820418d8b3642d42c04189adaa0a9c14f8e16830f00c40bec31705c905e62a6949082eb18240304155809a022a0a9d5350c25054625d86b6829f380c2e78e5e82971a443c0412587ee146208bc6d10d9a37da07ac057009a06b2078c6f717fa03d434980f117e6045c37d87691865045e35286a70df61b442d8899b043a1da44b7896d189e15441d2960b22e6179c62184a907be52b435b410f89723f4207ac6f90df603d2083c1311bed03d662e87691a6503c63698d3481df00bc00f813e81db04c454940c397da04c454d40c197c604c454840bf813e127c8364007800e3b5475f82ed1d9902f605e8efb030a378a05ec17302f6373205dce47085e393a05cc5ef0d6e1c8c308407580d601d203dc4ef0dee3be428c854907aa524a03cc4ed2ce501de0518e5680e70b64a41406188a21a2202fc0ad019603fc8d882e6807b497c24040138e5a00463798fb2801f1ba4370836a801b3bf40bf81910311002618e907a800f001c86282f120e5001e17982ef20d10016290852d23b9000e35486b109421a22000c0050692003473480071cc20004030800323e2399c3dd8e6b066a59aa001c0110006002403040058022000c0308005001301e40864005801a39a400080071cc201840028e6b0f761102002c00f1cde00347348009000e39840088da3000639940ba806101c600141218d771cc6167401a803b1cce0acc130400f80c2042c73b800d1cd200240038e610022368c0018e6502ea000406080bd01c61f3c039875b0f224152006c001000a0c24737810f000e39841a88001060a39ac03083011cda00240088da3000639940ba80e30b3a00f401d8e711cce4dd473e40098022368c1b38011001a368a001c00100c200446d181071cda0c047348009000201840838e6d060639bc17f8e6b060239a405e80111b46000c030902f0022368c0838e6d001e39cc21480071cc2038c1a5400f80020c0c73782ff1cd60c0473480bd000e398403080e3018a00446d1800522660d6c1b1817b22ce000eb90875a8003001c730806101c600446d18001017e003c001807b205d003e05c8e6d0022368c15280c31cd1000e000801101720184086800f1cea39940098e73000e39846d1805f1cd2000c3ad878324563d3431597151139003e0038e610022123c00740039cca017c73480071cc200446d18175017201840868e6d00ee00040098e7301c601cc05d80031ce245743158deb231a227202fc001002639cc03080cb01da017c73340ed800e39840088da302ea02e4736806101c617da061c0b91cda00446d1800980124c3205cc001017e001c730806101c600446d1810b1cee01ee03d971880ef00040098e73069201dc73480b9090e030a05cc0071cc201840088da31cee40bc0858e65113639b203bc0610022368c03b8e6700f639dc817810b1cca39b415583d880f7004c73980111b46122c73d864f02a901de03080cb002639cc02fd2391cf9004e0038e6100c2004424484911cee40bc007c0b91cf5002611d829b0022368c15781251cd900060088da3000239a4004800d85360abc1568e6d1cce08ec0924009800e39840088da302f600340038e6103e2398c00480051aed003600480011cd200340038e6100c2038c0088da300be48d4001803b247a399c1a480f0801b0014049810e800300446d180071cc205ec004800100261d6a000c17900c2038c0088da300e6003c000800c80271e0c0038e61000a4d4c087400f80c2001c73081eb1cca40bc0fc8e7b01c600446d1807b0f8210ccb8b8e72801b003473680071cc200449828da2801b001c730806101c600446d181071cca07ac9334009800e398403080e3019a00446d1805f1cde07dc0078e6d0216041c73b8e6502ea00247348355057e39f40068e668013001c73080111b4601840078e6d020e39940ba80131cde038c8f88e67007601dc45780730012369203bc0111b4647c4733803b00c2001c73081071cca05d40858e7703ee038c02f829b236a59ac1228e6b25da49bc3fd400f802600446d1800f05560a940768e67047639a2007c06101c600446d1805f000e398473781f700ee4964939924301ea39a41aa80ef001e467207ac0130022368c07a803b1cce03c611d8061019603c207ac0071cc239bc0fb80111b46017c03080e300ee493a05dc0111b4600f405d4077802639bc0038e6100c2031c0088da3000a025404b8001001239ac73a80771cce08f4b218e7101da02ec3ad878302f6061a077c35504ed03b603080cb0022368c14d82a5052239a205dc06101c600446d180050176054c039902f03cd01de73780111b46001c730817b0022368c00480071cc2) (ReplayFast.packedGroup 6 0x22442c385971dde2e7c8228c1d2192285410b84648b0f110442980a1180610442cc8c1a888311045f593a71d5911069d385870bb611041fa94b3299e30722edc411183602846018bc9097a12b460f88531122174c2ec8597042e3bbc50a8b9f2192411460e4587a74e0284601841118362f6c2c385a590fa05422c3c0a11806306c5ed84bb10b61bbc60e856509aa3672256c4ad219212c460e44ad8142300c2088c1b095a215c3ab93fd179112b60508c03142a085c2088c1b08cb4f5c2ec44118822302c2d28bc908ca2fdc2568587095a307c2ed8b9f0dfe3e1c5da81b32759176e2088c0b0f8e30742ed8bf7179211960508c03095a307c2cd855708c9176e256841118161f1c60e8587129a253c2ed4465895a11922edc4f50e2a3e1c2c681c1287a3ae47558645291250ac02d959e8b970a4c59385ff0c45169660e84c38cc23f12256c6970d32253c4a6841118161a4c54c80a118061c3415a80c9067612b460e90c90cc2511450a8f970d8e2bcc9c482172c1a041481a44ad979212b49d386932946304a208c5a30822307426193a72c2222448e886931825130e20884c3183910468df8c1308222e7c9d3945515e61bc45a991852719104638390c9288a104450a459f896e167a2d1c4ad179116862cd87f08b3f3a841f08812895b028460185570ab212b460e459da9221c6c36a908c8b0f165c60f86f70b0d16260d985928b0f028460185870b1228548c08c1d293e162450a8c1f219244ec60e45898b0e307c0508c031f8a30742ad8ee30142300c10b8a988b0f161c2c48c1d0cc2199c6058af321922854a628bc9274647242b28beb16a60f8caab4589979202846018c1f0aae44ea2c3c5871816162460e8c1b01424f146014589a192306c0508c03183e28542c48c1327b222dc42c8bc9097a15642e94599a3b62f222c4c7070cae162429191788b13195c94f831b0add161e60d8bc90de24e8c42d80a1180646b460e84bd10a6174c2ac84ada192285224bc28f0499028605084968883584460541dd8de637da050c1dd142a12b42c48c1f2d4e02820eec1dd17d602842d38bf709c616249d1858683bb08b4050857103ba162460f8597176a598c4528395173d0776866813d0ae2162460f86f70dde02842cb844103ba2e7c5da83950e7111068ac85ea83bb166486681950ae211044a6894f010607c42f581dd09b116662b880a1093217aa2c5c28705161ab22c4c5b10141161e377859715322ed42bcc1b92a1115be25386ae8a77224c37793a30ffd041e37981068143028424bc93d1839028624b80a1274614ea2b0c1310eb114ee2208c1b0a5f1bbc7e845038ad6512a0eec39f073a5542050c0a1045a4fca050c0a117d612a42b185e2814312a42f18a150952125c60f85490a062f6c2f382130ad2307437b871b11221e6c4188a990262141c880850b09c22fdc1ea858f090606cc05081dc8a07110460d84b91791125e24b8503092e15242208c1b0a5e12a42f3821d13362f245f584b917b61584352853b182620dcb164561929a253cb05453b894246645fb88ab26ad14be2978eef173d14be24b86fb0882306c2a493250e35125e4a6894f1fa617942f1822d1dde28545cf800927620de460e40098936002222dc00904391106220845b0a5e125c60e92f30d7e178a297c4970a0715a460e445b88b614ba196c32d0a25116e22d8a150aea140c5ed93a3179214ec393445b983e125c60e8bb502da140c5ed8bc9088225344a78a990ac215bc2f18fd30bca1c147f191c916a6132c9c0808d1d2e08a46098af3173e028c22d8bf701c2021c1398071072a36bc0dc83191d25158654c8497183a05b42818bdb17922fac0a1813107be154c2b48f350a7f0ff47ab453b8cc2196c6058c130a631bc42f791851d41140e281852f892e3072281c4410ad25142262c47f00aa4cf225ad34b2911125e25a8bc9088215242ae84970bc912d625a84c3983e4e8c260c6ef277512d64a7894d096a08bc1148a74896b11044a6894f0bce132c2699603043912c637793bc895b15745e44497845a2852246c5630bc9121627880ef2a9d110622084cd17b612145f584a9127a2d4c2d88bc907be307437793a3123e2a62243c3d5123d121622085db0b4e13b428983d5127a307422084cd17b6532425486ef1532247c5a94441927a30742cb84410a9216c4232d13b183d11163898652888324f460e85970b62110460f8beb253644ea220c5eb127a30742cb85a70b62433460f8de911621e6c0968bf704262a648e78bb4883303f4223441784e642ba20ac551277110461ba8af2817702ec891440f8cae3e5a1eccfd309b2178a1e7c6eb0686072caf043cd89365c9a1e5c5f50c5d0ee60438590876b1a8407085c11fe90e5e051914305f50e2e37886f319750dc6091834686cf1a2418b86b086c7261c35b435fac0a1b1a13ec51104f90d5e2f0888c84f709ec7408e8486a7070429f434b8ea24c0a196c5e322be1792195c5f929090c9e2a181192ac1050602c851102810c4e8b7852727610c2e1b6836f06320192184d1dd2a310c1e1c78fa2860b0e545b3430182c247b407a95852ba50bfe2dd84f51b950bf6436952c85cf01843738e2c85c7551466083e119ed0b7e89d9402857f13bc228912b0a31017e2fd806102ae267c11e805300bd0ad6b01963314e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175e10985d684af215444988531062474438d8991137e269c36894728047232c2ee8879117e255c033875f00d601a44879629059e0b1c01185190b462492011c02304ad22fe2ee88790042005c6af813e915b01b40348067265237746b08fba90f3255c4a085dd00da01ac0348d9909da21e42ab85d50a8e165cb1488ad124921e66cc8941119e156c43c837912c91776b1185dc8f1b1bac3c645dd8bba24c243cc06b00d20da494a8c5d071e58944cb45dd9196243c43c806700d2069c10985dd035a1524035894112ae01a42ea88bf0b2e23ac456c369252a0e3c456895e91d7507c26f48bf92ae01b40348c5d0a8e138449b89250df61c6c448889910622164a3985d9128e12f4a2e895090f31774465806d00d601a40338577001a22fc46782cf058e3abc05d45dd92623694465806d00d601a403385dd0176003443c8da7117d17766d2806b00ce15244798d9d11d6177462e8973059e369e75782c691d736941d985e721220e3c2d888ea9b4b01a4033822d034d3676036806725963d747aa84251b99232e4ab837b118e232c627c22d00d2019c6ae9323034d232e4658c4f06ee36744924da38ce218826cec06d00d601a4b1792950b463b0c1c7895f274a5892465cc4f0aee232c81992950e2a4aa2627cc4f118e36662b38796989f357c0368069189e232a6bbc2ad054e4172465c377119525d62aa813111c5232e4ba837b119535c627181069ad3432462e89729ac310bc6ef4d5f8ae235760348067045a06ba6adc59723ad34ce244841299ef169c7554ca58e5a1ffa62ec06d00d601a42d18eb8989f1c547034c438546382260fc0d9018e4cd260ec34f069a3e6a50aca15213d0aae1558e2498371bc47824c1387c2247a601cc031cb658ac8924b018df21bec58043178d120c5c3d74c0b8e5e461a601d2db2da239425f5c34117312f6e1fa933a8a1f55c42878638979317fc11d8622976b2ed478041d9979207640eb8f22979300040ea8eb284ef09dc5f383df17ad2ed675281db03aa3a425d6c0a300012e7e0649340833f405c0cf83b296cf44648938421226106460c8904a96a75434af549cb86360a4228bc7610a2d13ee27e84fb006509d64e582751d1611a47de4b1d8bd6080c2f14b158bf61a7c1b340098e86179400485e2961f4c0cb6d862695e71cb47824a998cca3e5a320c7290e5e32922afc7f504d60daa021c55f0c82010a548c42927092a1608590aa85df419475d82ef20dd182630386090ec129ce8d894f91b951fde3fb917a942b0d447d849b580ce012cb41498b95f2261e1298b5892ff13d42a0496f8e5214c24b6c0011e8e0bbc7a540c38186285a4a7cf17000125362d48590922f58143a1491382161372473c4cd0d8e11fc07e88d691c70fa4a1a899c91b706ec9b8851491af11fc9ae8478918303bc9cd48bd8bde3a8245dc70f0b561d0a45bc597286611aa457c083058d22aeb3986e71c4122a6304824c914319c43c3489d8dfa166c8e0489b8cca1c8244ac2170a9e1e72425c895109654545f24895940e283c2a58a0a90af1cb43978bac909715642a78bbe90931bc4a4e483b8aca01e2416c4bd179920ae10481ce8b9b138c0dc872f002637dc2e68192905312f4a07482789da194c40c481b8af21b44a48481989da405c2b3874d0ec20f0428948178e2e4e92100c2012c650dce080836483a30744094802f06e51d8e3b181cf040e38021b9c7150ec6073c0e980dd041255cc1038373083d2056ac280330c123f6a409c59b0539202e2a88b90901316ccb714807853a2baa3fed45f17e11fee5d58551174d1fe6017801f028d04ae0b3812a8fef569c96a47f38372138c8818fa28fe31f0c445429d83720a723ebc0d12b0a1f5a3f1c56b2d311f668d596da8faf1c5490196e48183030450647d594322a740988bee816f158c05b90cc8fa74d3444547cf9d5a214c37983df096e152ca1385d903b6242a3e2d13921011f063e891b9039519263c792532076120a1b9c64906e51ef626686c68f7713d42dd93470ef2163425081c120523ae23dcc44d06a706042d383528f6b13d41a9858c8f6313d42dd93470e1a45323d6c88b0b2e50b23d5c1b311151ea63c487788f4f19241b747a38df631323cbc5d525710d4e27a83531f0d1e4618d82988f1b1b942a1478ba7ce2fb23c4d1550b191e0615692e08ef313d42dd93470e1a1d0ca0c8777840e1f423bac49d1d551dbeae885a7014a179a3b6c5fb0c4624d44d1449d8a4e07047c343c98a8a15041e4849d232502deae885a7016d1d9e27a85bb268e1c346bc81c10a8e3aac34d94248ecb2e642ab8b908ec7049c0e84761827604f40194009821200221e5c6fd0795113622696b68ebf08b495b43cd82160f32110c0670441157e244855e8eb7068c8cd474f81324b923a6c5672cdd180e38886028e8f13b4a5e472580ce584a369c3452b351a1e394912e8d071cac89746538686526a328c6ef17f518e602b91c68c6f0c3483a45f7827e050c02c8f7c8bb708941d9405580aa0f0c23a84008b471b8c9c140bb8176391c21584270846391205dc0bb0b4610c42168e4c8b47442c2198e40817702ec886459986320a5a2c3c3e90a9a3b82256c6ef0ffe524443086cf1d411196a74817888831d5c0a844118e0e1c92050c5a3153212b460f80a11806104460d844110a6) (q (ReplayFast.packedGroup 6 0x965e6838b00222f2c5e080d909c620943ab812907423bbc2cb80251fa21ae421d84a9063e0ecc26284788253003406c81a117221bec0bc9491178615242064015aa16556a008cbbd02520044346838b037632dc63c8cbb197e17c418a8f971dde196c2cb8cbd0afe1b4400a43158e0651140dfcb11186243241ba8a368377003409480110d1a0e2c1c281bf0376262466685f1062a3e5c8e485490d82238cb3880c0862b06fc0dd8ccd0be21c0ca228b1307d230ccb3c8ccb25822174426952c83770fa43819445062a2c640dd8c3b23921524a91825316dd06ee27180d9037659e467343858e06332463f8cdf09c610fc1c28597288e17d42bf438581b21a4c7778cdd186e17d41a0870110e221d433c41bf98f60c546414129977a00440948693037d0c1e1a086fb10e106fe0068bc5037e262465b8cd1199617bc37c8587198e1a5c15a85b109a608bc2f48aaf0ad625d451c41bf978a0e2c34681bf198632f437c8015997e17c421f8983130a0c1caad83db07d621d4430886d1f7218b43178235070a13ac00a880d0826124442181b915590e1606c857d0afd06fe0df831519d906fe271831507d2036467385ef0df2434c2c3834119ae1da461d41bb8bde0d0438090d28253004463f8c7b0d1a320c21f8f1280232ef4094838b0af6004465b9553037500462bd8129070a06fc008457d90e2165c1a08eef186106fe18a81be802315ec0948011197e51dc27180d92d5a43822bdc129070a0e2c2be8cba870b320c63f838518f10c1e21f8406802304a41c580d90af632a465a8c771962329c65684e3104a1ffc443886910de224c3f28685195e00440dc8aaa8023036400885971dde087c1838c2e8d0b54942f886f91d1218bca6591d106820a7c2aa935a8af704a42bd8cb718f232fc65d81bf887e4eac16c8b68837b06f40df92228af70e2c094857b0afa0fa40dd838b025215ec2be84e307d252741f480d919da43849f48219147d15f66648cdf09c650549b7457b990631fc1c2cc7b062b10fc1f48406837752746664129977a2efc18a81290d36074c1fe81bb07d20e146678ccb2582219441b885922de152428284e10ada405451c84d5198e12eca9481771f6d0e160dd83e9070a04a20ddc315025206cc1c58cc919c245bc2a480d9110e51c441e877108c63f42094c69b062a06cc0948ca9196a329c65786f901b20044a4881790d0904a65df8315115a074c1f481b30af61b8c0dd81292b721d0a2bdc0d9114e332c27190e1002215242cb857c862b1a6c5de8bbf062a2f141f480d91186306c66543158d360c542bd8cb5194e32bc37c800d13021b8c06c8179292232ac2a485b1001115ee5df83150cd215ec1fe88ad07d2403406c8c1b199606e455a457b87fa31fc63c8c7b07d222fc2bd83878d42568a18ac8c7062a10ec1c58387195232d465388a30df21a6c65748a389c603640bc802529221a1665585970a921a841ec43878d360c5406c88a3177e1a1433483fd0716036427188b7190a33c46748ce105c61be42f7900d21960e1c86948b789c610ec1c580d9115a0fa425788a719aa227ca3880251046152445b4315862a231e5de869b01b2228c5e28bbf11870fa41c2d6ad28e10c5618a8bbd0d360ff406c88a30cd222b45df83e9219615ec80688bf070a1d0487c48bf990e320437c85870b6231f2456c00d01b2263c65d8ce319ba1be4a5181790a9210346694315862a1c0c12586a305c9229e06c8c1a862b0c5434d80d9114e32d46538caf0df205e410e8caa914f0c5434d80d911461a6c33483fd071622fc45388ad18f22da40dc80a3201a406c75184632702407a456c3e9201a06e445648bf914e2ab41f480d918362ad2456caf31901229e06c8cbb19c6337437c8179043a334a451ccc9196e332caa98c1a8af7446c889857b20190c5618a82e50492228a43cc3fb22fa14623f0c0b311fe014c0ab479780c218047ad475f88a2229c2c847599986555467144db801a136a36dc00d0b563aa400445dd8ace3be22eac2731b0913f681f815084ff54140a8425788a2372c2c884fd03950366644872f0e56320c3968c7b018f1c342dd87b1093a1a6c755406d843e0e3c1c486db0cf50096396914e80430fbc289401784fe36c2006c017127a003200bc00d0baa1c84036800d01b2031c0128021002e095c33384dd21b643240a28403126236744568173118d01b62ea800d00da199412bc00d0fc2165c6b4406d8e420032035c4bd017901a621290a480cf379c0c58f8a801b255c03388c7002e0084033813f00ce003403580692c5242440368924836f1cb448f40d782ee06da06ac17b02ee380a036c3af06d1019e6278d99126e36644ab800d00d601a40338021002e051c0d38213075e0da4a0f80690baa25042a6806d09be165c2a3874309ea257c2cd893a80471b3436b8758801b00340358067059e232c487400d8046003406b80d5002e008409f9091118d035606a80c70bc208c206bc023001a152425488cb01ae084c1168c1f128236642ec890f0cc6197412b895681af01a40338021002e069c9918d99028d003603480670042005c06b85dd027e003447440d781ae177603496271aba1e5a06bc8cb01ae031c035806900ce008400b813f0bba243c479800d058e02b446188d3119e45242a8896c8bbb008400b813f11c1) (ReplayFast.packedGroup 6 0x223408583b294fb15c494c4a7589de44aa51cc4f50b7a55ca108c1690421274e06480cd0b8d26fe508837b15dd269e27786ec933b06e49b74591881a233a0aec15d06d1146e4c8859087df146c28a851307de1d8228dc4f1081a1d841fb851a932f26449cb424388f2090c23f441988321ef2200c74708012646a578514931f1d1c2b184018802070a4bfc43b1af1230627788c0925f129c77740098b62002248dc5a728b1239619a83b282b30d140ac46a58d4e1a9407048c1a8fa4b4a441c72b1939210e1c781b4907b0e7c070460589ee181241cc4bb123d15862aa8560852b0e54afd859b03720a52409c2dd17991f4e8668563038604b402042dd80222e443e98bcf174e2f0c545839510262f0406c839505b91f4e5c8801106f22f3c5d38a07072a08b42b588e50bc90b76377888705ba22923d6c597065b13b419646dd87aa19fe2b181c2865b43342b1832c83bf08b4707404183be01040f146138b4e25fa2c4c5492bb50f262bb95bb0791160e1ca91390fca220c2cb8fa303664dca294c1b90fa50fb60088bce85bb1f943d640478d3a1a7c0704011802246cc0234097918253f2023cbcd008e025c77785bb1781025e0238bc50dde004406c8ba7110e1f945c88341168a2f0427780c7014217c416c8e55071a10ec2c44047978a1bbc41c80d9174e19fc3468eef0d26165c29481b9110e20942bc883d0fca218c36c86dd0b060e3404b80471f9e0282023c6d912362dbc5b682dd10864b041f680470c2514a641c868d01b229f42948ab68cff2e9c5e286ef1072036454581b917221bec1a08887104a1f944278863071a02543498bc70bde3a249608613008e24bc5a282510d1a0fb433f80a0930b24dc1d949838e1a5a0241cc011236620e24b9c2d9014124c619a832f01c1243e1d0800b076520e65e58bcd0022243c5e280d90de220943ab88870fca2a2c49886fb292224cc2a48ba7168a20e41c786b90d060c7c05085db07661a8c350822b01c120e61a08fa307120d640d981b905a602845e084ef05ce20e2498cbc5121e036437888250eae24cc5c883a11dde129c35c8b45063e1a0c2ed83b3014208ac498490f978a00445e694c117223bbc2cb8a0713362f0c2ad890e92cb25941bc837713c5259650f837b15f9257e276860492af0f548c349519576274c2ad8ab0928f338ca068cd29283047c2fb43078b760c1a475c0d910b504d606581348b87170c0704469875e23aa00bc27502f6005c729846308d236ca49dc375172124de1d081a1114524c635180e0924b54f479e49178516180c46747b7a6b20b1a166c2cd0592013c3db490f81b22f0c5458a07042e48fa15ac697056923de11780e08a1f03f4058400d801a143a27dc00d09f50026006800891e700345a94517801a145a304c00d0c1120660068818904f00344134815801a205231cc00d0c7123ae00689168c6f003431b4761801a1d823ebc00d0fad116e006845a8603003418043cf801a0f3a1dac00d07690d7e006835e817f003405f4279801a09e2302c00d0c09052e006814a856b003415a48e9801a491a1e3c00d078d238600696428017003400548d3801a5b92467c00d2b3d232e0068d7e918f003477848c3801a5a3a45fc00d2ce122de0068ff4915b003447b48a7801a5a52451c00d2c0521d6006960a8f530034b064773801a29d23aec00d1d951a1600695ce8c9700348e54635801a5542316c00d2b0916560068d8c8b23003498a4587801a4e622bfc00d201515f6006875c8af700343b94493801a124a275c00d1e91131600691b6882700348bf40e1801a0382019c00d00651036006913487d70fa451a43db8b56372a1c5c5ab2cca192c2c840b987d22aaa008c0b9071600421ecd4250b290e2e2dd8693060f1c343ba87b08173004405c830711b20bfc2dd91990ef2583c31a86ac860f00442dd801109ea1ea205ccba700222f1405c83070b762dcc27a82ff0b1a33b421d82d927550c1e05c8bc5002216ec18385490f610c1e77780d929221bec27a82ff0b1a0c1c61d438581b25242183c43b1e2502e61c580d901723304653830719720c5625d8fd0860f02e4661801101b216ac1838eef0a92531c61840b9978a2e9c008838b070a0c5465a8cf10eb2336c25d870d0b763bbc3a18c3f071e02e41a08ceb0d3633b41ac8b72862b0e145e280110716036418a854d2a82527460d93e90d36335218ac7bb06290e1600883070a9216ac7778bc507160c5465a875901b243843ff86d910c2267218ac0d90ffe52444308314860f16ac18343158d9e1bec4ce8c2e860f1b6c1ec86e3282d06fe006870b0d4a3fd2012c3e90b0e1b3c36888ed0c2100460088025060e1c0ca228201037e2e9c0088025060e08041c58315178908060068200862b1a4c5e083db070a0fac27180d9062a2f1a1f5c703288a2b921c2c38515410f6e88e81ba870b30d444a90c9143d08063468f97074254ac34c86bf0d8243f41d982010eb90c562f783410e0209cc36f4307977e00440128307274a00342a4911d08190c1e012838b01b20c1c66887ff112647443498cca860f2f341c58025174e138c5e28a8b0d1a03641838fcb0af10c1e06c87ff112647443498c3919ce17c41834025977e00948648bc1004a2e9c49e8a07151622545e141bb801a15a42064025804a2efa094c5372ca5))) (q (ReplayFast.packedGroup 6 0x126426c4e91a80e00bc22e4e8f81be033419e4e8b8226483a17dc0a305f539be2d985af09890a8615088de967739bc59d4e878782464a73cc49b11dd27564ea85530aba2b02212cb290aa627aa0ebcdad11be109474c80011cf2075c7844605a18618140194e85a43e0d9a740d2cd1eaa10947ae4e4d8922122c726442f885e10a486f4e7da562373273dcf632dc23d4a73ccf1d084a3c7a73bc6012d95397e1ca90029c93397c7248431085a396a724ce490866445a4fbc9f716f6154c5004e5d88f23d3460140d79cba3f248288eed01ae408272fd119226210bc72e4cdb99e232d425d8cda948317fc3134a35948228d425d8a3a85432ed41508d8486ab379c1aa8e2894c341440bb8fc8949b18fc1634a49949a298425c8a489c6f1a3c22b4e27818a034419e4e2596c60eca526c4b7097a293270ec1570eba1d4a709c75d0d1131066208e2308624292620c433085a387256ece5f054e42fa4c9c29f1c4d26266208c46930326044ed42ab85564af470982a520e10aae84a82ab20b5260656c8add14da33cc5694979845e1dca48ece371c4923ee4c9898112f2247447d8e95131138de853842f2171387e07392ba99b3336471184271c3d3366215843321592dde5bb82a3054e38da5bbce25055e425206ac0d506a20d347d740d59f324272033c0d500cd01a60348cd896eb29fc7144b638196036c1184a7f854e42bc21490ba93eb2d8c5bb8a7f16ea1e744fa4e31855e0ab415390529c1b383470884211c1533667188e22987b10a482c45cd8de6173255cccd9187a2ae2718ce1d0842387a034c069085e10a4850406980d242b201cc039006e0002717ce2f084238c26f1ce5902fe378a73ac18502f63bda735c4bd1cd539ce24c85e48273042c09c4e7187ea1352737cb21087e2cb2736c2d9100933ce09883e3286a3dc2667c2d916f5321625b8d10987b32146798c3d052a333a735d5130d7939a637895629ccf0c4435646d98de6209443183e30c221b6487046138e2a15ac0b086129ccb1cac08b4e63919639863168fda9caf4cbc1fa93d32822014c05680cd01fe117c4004e55805e072a00ac85f10e6005479e4117822e5242729c3d5287d394694380ad099e17aa727cfe1265e388409d813d1195391e1ea81c29c8b19643104e43872a42020f9c8911126217c0f941c38ace070a20cc56b0011104e20c84129c833224b234e3389de56949b94e1785b20bac7664e0994ae2902703c5f92d9537de96786288b8b028c25c8470864f1c442768563064d170e2e285c29bd7004466247f78bf21fda004c70d001100962a6802484f300a413c439b8dce0e6a676c6e519d933864048ce09bbf13342414ce580223392619c5fd18653776278954e8af31cbc2bc48058e562012232c54d08c907ce37881f283271cbc0c942cb8cc60b2a1e7c345079d045e3648116829b12940a6433986360ce22e5c6ef29550c3618685ca83f310a40fc49678e56259a13cc01d04f10f46aeb94e487370f441cd48adad5e22b22f9c65919d10f5e1eb85f30c2136ce0289410955f1964a7b414994ea116406e8149155d33b63758ced2cc9323e1f183e1148d296e2a8855d14b531061f18c40955318d42f34a578aa2157452b43c989ea4d1c2dd83c92c8128ce2ab855d141d158639786cd0dae1cac5548c8f0ac228ca6d8c377174130ae397872b18553146628854d0ab6288a6d7c22d0361369e10b85d891df23bc10e4da5980a15345f64d9d836204640d74d9997fe15345f34c6b8df61be46354d8d9d0e0b3a6c2cf0324c23a9c7e64d7fac661dca584c72f0e562c226a4c6fb28c53146512855518a134a63958d290a9a35226b4c33705a20b3c18d86aa9ac3083c10585449abf08a463c49d193a228823d4d5170f5135762d3832c9aab0f7ca134401a19a03bc2004ced8b561ddc3a14ce98bf25792673c55d0aae2982671d549174133862d9832c87df159c1f74cdf8ec2405a66bc2d901463b1a66acae106f22772668c4eb0765333619b86c72b0e545c24d80cb07522a82665c4ed0b1a164c4d385bd0fa10c9e866840108360c9a0efc57103bd331e26984ea997f43dc0df4cbd82860002451c21d0b6243dc4514cbb8e561f3a65cc6d70a091e2637385ab0f112ade55b86c6996f0e848094cb18ea61a8422b4caf80ea0daa656c6e9061532ae27c8c3a98ff0fcc63f4ca989e6322261ccc391911246e0c094251235329e394872b1aa932765ee80a1087e2fe2644c25f04ba00ca63dc40d18f5321e26385e69907036c064833c99030c34085833c98ff17e41fd859098fb57e4a5a4c7b8ec2581a63cc5ad0bcd2026276856310110cc619880e0880b134c265840498ef17ecac04c5d841e171a627c6d10df243846924c3f8d1e487a0aec39f02b930ee38a95f098730f043104c2f8dd230ba61bc6e9186130be3708c2e986b00cc4658c3387e218822cac62907e21652618d51b0c450dce0d68373035530be1b7836d179256aa60fc4c90d8d2dbeaf183f517b618842ff876096db159c03c47f78bfa1fda5b4cbc923a9132626884c901c12d4ea8d8ff69633134c3634a4b93ae292c05189fa96271334a1188e69623152427095108c17182cac04af38bee3be2441c72f11052ade24983b280cb57a40324ab589da151a557d373093e29d2555c1ab035e012c8ac4aa189ae) (q (ReplayFast.packedGroup 6 0x31bc5ae8c2d2296196455780a305b223fc766499d81e2047c3b388910dde34f442d40f181e2267438d91d10df6591c624499d9122047c377885b04721cac64640f18ece067c08f86ef15721c6c36686d10df6216c2d280f118c62a8c4ce8c289573047c44988910dde5ae46528bf692a32d5464e9442833f591c0cf48eb8dde216c258872b1a1d067e4cd811f1aba31c469f9490823f1c5c7c6811f274a1e4c7c685fb02ae047ca7691ab0f0e19640cf8faf07aa1bbcabb8891106223ac42d84b10dae141469648eb8bf6055c08f94ed23561e1c32c8f8d033e3ebcabb889107aa1ece418881f0dde216c25886d701b214145be8ac30b8a33ea0cfc15707aa1c5c66093a50dde55dc448883110b61b5c2828b66823f3e343c3865902ae0f543c985fb0e2e1bbc55c82150ece0d9c21d87b311d615240cf811f19662dc467380d9287e25420cfc7872d5e067c1978335058a0ec4a6c80e0833f1e1c32c879325de067a08fcf8d0f261e1c32c8ab90ece23ac2a48ef902ae0fec09f811f0b2e1e4c3c386590f6631c437794130e521ce47da838f058a46441d948eb842a17ec3b383670876055c1ea86ef2aee224440f8b850962344c6a694bb11d52e16abb889102ae0f542588b848f6717ec3d987910502000a5c2c81f0dde23aca8e8be09573055c1f987931f1a17ec3c386591a023a1406f80030f663e745c28fb324d6067c18f8881170a1bbc55c85571526353469a8c650a52326a0cfc19f058d3ece3c985fb02ae0fcc68087870cb2420c7ce85491f6600b47a94fb58dde216c43e82c7063e1ae25c2c7290e5a2e1406c4fb38bf63a1406e816b094e15127cec7870cb2055c1f98d0118e2325ea4884b1192d34062fd8d0122093e363c386590f26055c7c691ab1f3a3ec6ae8876f25e2072a7cec1570f261e1c32c8f8d1f6253b47ce4fb182ae46aca7685fb19823ebe1a383a69f1b266c6ae8f8c9de33ad4778832f009e0b1a7cec5fb1ea53e362fd8e850ac6126c25385e29e7b08941158f8c9de346aca768ef107fd34deb6c81010355340637586e50bf60c5c658845701be1eba659ccb30aae34025c2c5571a6d2dc65c2855716e1382624d88d6997332e442d4cc182ae17eca7691ab0d463cf41728e1c94af382452b855519813aeea768eba998b5624b6c4a5bab1202c23a7c74f21f9291652d8cc50aaa291267cc2a905ed2dee67c80a316f538467088e150b9e37f27ccc2d90b093e56ac6836e9f1b5abc7c14e9d8ace3a721aac3551c7d3e2e53b8b2101462b7a7c1c6a30d420382636c3412d2502be02980ae988f31b46308151188d2d6e1bb8b5a8b0b06e42c246318e0209cc318938c9ee70bfc7b8c70d09ea16ec3a1831d0d5a129425096889ec70e343b882d308761d4a57dcafb06ee0dec50e4afb95f60de44f04f5d87d23c1276cd4a31a85395e76c8e5699fb028c67e4e358216135a4d1c451134538be06d80dd0d5909fe13f9528885f38d42178e2e9eaf18d423f43a789ea5062108c0e10b860e9c1084d8987f2189a414c55910513566b0786ac9a07363c6ac84291b11252e895845929fa03744a547599a061d6271bce372b253d4e75a80df1d093d2614182871d690f4e1e98032957b12f425c8abc9e2b1a2435191489d333a6478a800099471cbc3958ca29e7b007c00e86a30d420b9422b86889493073c10382090e8528d65248a349e6b5044028925f015a11e406693f89e3f178c784c59718bd34ee00c8d3a9e0f562405643d389f60f4a69dc02b080657da0c3c4db030e00ca564c8af01c129ae37784b10ffe524441986f91a7629ac692912115913c0e38a85a72ba207047554e898bda3b8a3bec77d0d6d35062f7862e8ebf165ca1943db8b560f6c3af946685cf0d0437f86f10e621ce474487ef0b2e1384a248fa283670b4c0d982e694cf1ca43968d40928f251c2ae8a669ac7028c6b14d079e9a35e482395a696334664228836682e309ec0b88daa95673d3410d80311a0d2ab6a2694df016128de931916b163102e655680b915650fae51b83eb14793c062f68ebe9dfb56ec29393729a4f3a542f24d1d8d9a167268bc48309025bec08288e894c34e74241417f94c205fc0c78f8a999f0434070429985320b22648cd27199e3242303c34d1f551406412942721c2218c280444f8c0e061e0c3844e9a0f181cac94c5f8e524a225b3c7290e5a345a011c0232921108e5b38423222e109c887442d8e521cb462f4423885a108c89243d388aa0f4a526ca4d05a1340e6818d071a393bde2b583529de3115427d96b49dc705f43444d0787be0f8c6834d0387c20f8c67c43d98a460f6266dcd0319b5008e39490d10046347a770c023022d3b562f78ebe832309d40bb81909d9736ac0bd827a9d8759242bb4ebf8de25072533ca67281a297a75dc75d2b253ace0178eb2992b1cb43978c9499271cb43978c929a531ca46944d73889a35cc0194eb585ca000a759c4552d693abe810817f1f0532861978e24966b1bf41b1444f889e1a2210ac45304292cbe3978ca0965743cc15190ba964b15dc2a14b0d897a312a53ccb2b161a2cd44f68b2f112a29e2591cb250b362c8a753c5bd0f693a9630f866e92273a3c4894ea38df605e2711ce23055a0a9c82c4c419882151a74bc8df054e3612711ce11053e388a620c1970a792476620891c9d2b) (ReplayFast.packedGroup 6 0x13cace42378cc6537cac340e98e2e03c405383b50e2a03a43388df7078a08dc3ec88ff2c4205840038577098108de617862281d31c5c07880a7076a50ec17585b90aee03a434c83a10f760a4c1d98369042609148bb8ebd055657f44ed8a6d159e1e7456a40e98286029ca1d82eb0d6a03c41a48a5b28063af44d98a7b112e000479c8f471e9621a40748237055249a45678adb05b60f2a2dcd43b02c256b437483450c4e2c3c2dc83b3034e0e8466245b9875a5464abf43d987b255e4b3392a6876b0ed431380f1014e16e43ba94c90ed229aa3bac1610ad61fda2dcc3b5014e189c370965b038233da260ca7b1edd11be1638f77034d0ed605383b501e21da43ec91ab079e4e8c7d88a6a876b029c0788769076a34fc3ec8ed10982500c1e7c22d0ad605840d543b58e2a246c2d38774814f03c4b5781570bf6029c1f983fb1cc1088e11183b285bf26cca0040a782ae029cb2394ed0f265abc07883cf05be0c4419a846f0e1e0ed2237c5fb06223ad21e7d6470f26055ca7685fb19823d4a16fc717014e1e8c07881570bf61e4cb239083235653b427a94310b7216ec1b3875d009e3d2416340a785be1e8c0ab878701e21c5c1e780a70817152452887d92c9d0f3e38b80f10f460b7c2a4815714a253b48d587d916090b7e0ab91ab29da1e8c3c380f10e2e1f643f08ac30caa135423783cf06220cf41d580c90d36072c31f83692af6163c0b0859705bd0f3e2fd81572d5e102c2bb8f852c960f3c0278b5d0456011a205c78702ae19d4582925316ba2d8c1728ebd0c7e29ec5bb8f4b1ed23ce47a380f708152d76b5791e5021a011a582c157160a08acb6c964e960b055c1d981b12346013c70e4ac382ae1f648d594ed0bf65abc3c380f10e2e19c4a8c868d1d76564c02795b515862c0e25894029587057456181b1093a069a561c22b02952ae690695fc91771c54a758eb08f471e8c0ab80f10bf60fecb5783f31cc11e8e2fd81572d5e03c445d87932c8e1e8a45dc0f10e2e22ec0ab878723563ec423748bb8fc217ec0ab96af0f0e50ec8d595930d823aec25095b5009e202c1ce83ad073e4d7c070480b87660294ae847a38f460e8445d8cc08f4753b47a48ef11ea511be2fd867129da1a7434f921f05ca1a2214ecb4d181201cc5d7411f8e5a1cbc61340f1853a2ae45ca8ab901e22b84561811f157203c4558880b06f6280c9d387a3043211ba561cab901e250ac5618b5d19aa2c0c580872b02f22a9410c8b050962154457e4b5d95862ae407880a10e5650ac5ce86f902f22a94405837b140612c457dc21917490be667c82f895872ae45c8855109621a345d24ab9853a03c41bb8ae91572047c05093a7159a0ddc1bc89dd0df61bbc0bc8731154a1fbc10c8af900e62b8a55cc29d06ee03c45748ab901421cac1bb837913ba1bec0bc8aa51ef612c410c8af895730a741bb80f115d22b942a884b10d1a2be2238c2cb08e12ac66d88af4823f03c414e81570f0e047c5ca87170ce22e4434d855109622e9208fc6fb06ee2ba41ea811f15ca22449fb481f84722eaa14cc29910ad047e40f811f15e92a969e88aec853b0a740788aa50ecb56dc1bb8764954b0a740788aa506ee2e3c397949108de1be45d0942b17392a9657086fb29221cbc5714aa386ee2e4a4cec6ef12f308e45d44807968a155c5a642cb8972534c5e1429d859603c414e880706ee0dec4948ba114060cccb008a7d0ae208b4106c20d1555201e57a8cd50666580453e8571045a2aac0d0820d841a15ea14ec0f1100e0ddc1bd8a87140658041168b8f0b2e0ecc4cd8d5d071e2e9414e8b96900f3354b00822d0b2e0ecc4cd8d5d071e29bc571880715f1259611489788f1317ac58e85c5845e052a165c2cb0d6a29f4978960109321364065810b045a0ecc4cd83a885970b2c07889650aba4ed44ee42cb81e2266c57d872f0f11047e5738acd15ca171453740f181e2047ca46960928763b4419b86990bfa0b2c02783fe92a302845f68c0517421cac75149038286030c00042998a923aa4004411f81e21c5c14c93a5053203c43c58299023e03c49d386ef10b621f448185511d1a2f42481c6ef0a922efc7e8920d11d712a494c4299823e03c414c88eb01422fb454d8bdd180a32ec5e548eba74e11be377949110b61bec5c985a517310a6614c84b118460a64078811f17da2a6c5ee8bcb07be11bc5ee8bf912a253cc9ab47a3a7461e269d494908533047c14c446f99da1e241d342998dde4e9ca48885b0df621f45c98e8d172103c6078866328563b4419b869929160a62078c0f108de1e8c3d6cc050aae2f2a3d1c46f01e2152408f88eb17ba34f43778a9b16aa3274729867e88df03c408f87a30f5a12bc0788549023e1e8c3d6846f1df23df41f981488f5b152447587ad1a7e1bbc5f08b9317a62a342948ba891d713bc77c94171efa52fc53a47ad9a7e1bbc42d887d11623a345e787ad1bd11e8e078811f13361d9c23784afa90e2f52237c0a10e561bbc412882110de067c21f89030a762abc1ea84af2a3a11bc5b580a3156114ee5e385571801067e5f98557178103c608f80f1033e329caae9490833f067c078811f0a7623ac4d987a30e3523ae47588908a771bbc29d89b32aee1c6c55786cd0df630241ea8aa710722d82078c0f117ba03c408f899d0e36474437d8c73154a)))) (q (q (ReplayFast.packedGroup 6 0x18c2278c4ef1d6512260178caa854b0a94244439b89420e6a010c4f100412b5635f9066837b024c0de4ab98e5e14a204bc49f012d2a4637890d2891312245484aaf81be2c5219cc0cd067125064a08ef8917b2f8460c88bd07d929b680b84ed237929ae11583b294b73954a1444419122225c220897894af350c6a781511a0928fe377889112f200945ea83e903e5252e3978fd0800f19cc003467b90e619ea483cb4f17ae2a540508bb11f322fd2481cbd907d22fa2461c3e907c237aa327c557292d18de9c68b5a8c4b1b1c0d084c48b735af4904455fa1da13bc7be865318fd145e2a883df046d145673985ea892f5abc0ab8c770c4910a627685670a2d102e86082da859b17ec61f8688846f1bbc11b88910e361b34a744237906232e2060c50b26ae03020b1c72f110105363738cac8293404c7338e2481e3051c0d840e98bea39b2053c71701e2029c074813907421c3c497814d0292058c2a4855f0e9a1454327957e82c71524528816123c255fcaf485430b1658720a4c0f102721c3c1d080a728560524a15814d01e203a42a480a70e2e058c111871701e2029c074814d02c650ac2a4851482c750ac52882370b7105360788769027105260a68ad48273058c0748549014e03c438b82cd0272102c46895cd029218dc21484968eeb13b41f98c3b0c49125e38a84ed19063a3ca8f85c702ce241c3ba85f9092e106c28983fb00651dd6338841f07e618a231bc0f1059a03a42a4840b2856088a312c3fb07e6398a205c0a701d20b340b1854901e2102c19b8adb0a290526b3f8ef91efa0f0c0a4451589da364c3a695a708df0fcc289440b814e03a409c82cd02c61524078846f1906102a237c0f1059a0f16a1590c082730b340b180e90a92029c07883c502720cdc214cadb044504e6074854901e210a471381391d1e178c2f58637075e0da4abd85151322467a214c0f101d21524a158ad6878b4304a158b02859b058c18f80e9014e0b3451f872b1102295c19b8ab8859b03a40538163063e15240788717078a34a40b087f71102369419b833b05990f1607480f10a92058c116846f0eea0f3cb3187d9058a18920b1c16301d2152405380f1078a10a42afc8d109da088c2af851288530f140b180a7085203c22b0c22923c910a686687470cfe0b6c09f80270abd0f160b180e90a92029c078964b078a102e3a683b5284a59fa1e2d0c12c8e29aa0b1c0a701d21c5c9d18163274a3b4407880e90a921bbc1788a4514ae1bdc7e8875f18bd0bc611685eb0bca126426c810503da3ddc16341638e2e03a40b193a4859b189cb6c840a82c703c40748549157208b452d85ea829b0c4419b8163202503a61e2942b0bf203a405380f10e2e573424b894b0742058c713814d18fe37da0a6c0e9078a50ac078894b0742058c09c80a70a1e2d740a641638cb20a2c557957f0599053635385f92b9a1c4ca15831f0c1a1c5c713833d1186040c5b581430aee15845368881029a18fc06189031e723d1c6e78f691e7e3d7c178842902c52dae4c68b67aae22c3a5aec94b0ed203c2582cbb501ca237ca618d84929703c41e285f901d2029cae684972856252c2588adb1c4e2064a014b03ac0229f40858e94929703c405383c5285603a44a58adb8e261964145832f253e1074357446f845a05841e7856b254a06ba1e2c0e9014e03c41e2846f07421c3c1889012878b03a40788337078a0e8456ac6c115a92b0e876849d11a50f1607483c515852b5e1d583b10bd61b1456ac623061a003a1e2c0f121820f12536c14321b242247768f6f05e229ea1e2c0e9078a03c41d586270c5259a400743c581e2029c07494ed14da0f12561c337160529b61d0870f0622404c19b86c12a32003c31143c587aa029c9d183c4931b05840d3455f8bf231fc8a5849681d303c407485f9131a157c1d08eef07664b5c313863f07f60da4abd8527233e14522afc0f101d250ac38b87a31bee03a4561898d14da0fec1f980f1014e17e4389964b159e18b44d3855f039e125c3b08033081a4c3a567d0ed07692b0e07880e90f4626345358a6d81e21e8c5814a6b845a15c453e8a5b82c22aaa4c6c0f1014e03a42fc87a3131a0e84777914b0766165c109824525ae189c31f91ab2cce0da4abd96b50a4e532475e96c70ed245dc5bb8ad6931b03c407487a3014e50ac4a5c7172746246c1ea8df692371bbc258889f292220dc36888698a0a2fc23d1c6591ff11e762f3851d0bd5125e1a184968797181401986eb0836151a074c0e9014e03c41e5846f07421c3c77783b305b62d8c80982370446149c758836909830d0c149446f814e4e8c17543d98e2a13b424e8cad19950f2e07890c101d10ed627685670e2a0584a8f422389da392c4c8822285b743343a384ed0ac6088e0778c3b027d077611182c681d303c405383b50e2a03a411b83cb03ba0b6a1e5c56105d60e84650901285d71bbc94982de85b70b444c6804f0c51077607480f103ce058405383b5046e1c5416d94c907960f5431386e92bbe47541d082eb057a069c09684b129221b4437c81dd1a490f2e65b94c9078b52442588c4e85b703c41da80e9046e1c5c05384f50f760b6c31386e90bfa475415e82eb129611ba175d3a30dde084c25894910df234346a395371aa50b6e27a964b29da46ac3ec81cb07b20aae0b081ad2b7a) (q (ReplayFast.packedGroup 6 0x1a341d9888304265b1c5ff4471812e029ca3c4097804a12b40538159012e1a4c37781f3169a30145ea8a93036e028c44f882308e114c65198010895b025c01280a703e6029c012815918022f545d7872f0a6200420f9c5570021025e0538025012e12b40f986cd0df625d43d68b9292f30e84b2944ad804a029c00881f30d9a1be42568bd88f5b0a2c1d0957e812f00940ac809712f2267439786cd0e36226442c87ad175126760ac802512f2029c377949110b61bec429897514122a345c98fcb23ad25e60538bd5036e25d6256801088c71bbc23189751dde165c4bc844112e225dc10b8a0888831bbc39786cd176e110438d49778dde52444bb89898df230524bcc6ef15362a5c22091d092eb1bbc6a4871b2922224444c872f10b225e43d6ca89140a085ca948bb688c73004a5181b78e5e2eba04bc0250d26056401280a70dde06dc04b81f30d9a1be46a4885b14262a5c77788531ab507ce38d889103e600441f0899c812f0cdc012815917aa2a4c4a28b4d01461eb41d08eef0d321a345d783b32296025c050824509260b647648ec708c6502a3d6c159299906de19b86ef0f5a06dc1d08eef0d1a0ecc2cb93a72a9506de6a481b70e351eb65ea8a9317ca300450785ef12e9009601287ad014e30423d6c159014e00942588bff0aae2f12012c9890f5a155c0128bce8f5b00940ac8c08804b00944c489d502b21bbc394885b10fa1eb4a6986b693ab05643778729113e208c5ea8a93169a3014051847197aa550c2384025804a05644c489ad9812155c5e7402582b200944d68bd4804b26242ab855b02b20cdc2a48025014e2754050884907aa3df450389b52c960ed24eac68b13aa28fe2ab855b140e2acc3a649d5814e26d62ab82dc935b1ca40ac86ef104a218c4d680a12abe2f0a4d6c1590e521a2c6008531178526a625683e11a3926262588be127fe12b45e748a5882a3062012c159014e00945ff8c110b962f12012c71702b2009440fd3a5096100966048bf1004a2f820dbc6ef112228fc40f415982b222940db8965845a05842b58aab25310566452896502b206da4b2c8a5036e1054475c40b0e7122960db87691149229e11788e4914b029c20083eb10eb12c43fe8ee117e10fae9068a54879f277450982f1a71a27ba15ccc8f07d5056611687150ad60f3cb3182f100960ae45818159028d1fe64da804f1db51ce6116856b079e598c2448081028d105619b865d1ff110062b18400864f154416e420d95462b9a0dbc20d064e105453e96010952165c4cd867f1aba0f540db466b8dde1bdc39c41b78dde4ea4335873916b22f8454f81b717f91ce639487391e8a0e3c18f96c88cd72a6c5ee8b5518461ca448f4415814e0c9c4cd8b70880b0f8416e4327814e0c9c5f3841517ad0c9e1938219080a029c5f8841517c1101620280a70dde1ca416e945317a22a3c5a484b91825101610680a717da10545ee4327864e029ca3c86ef274e1ffc44980a11092101439981a109321c6c16e88c30df6262224cc5490011105628b82dc864f0c9c34d8405882a17a4b4e4327864e2b5c202820d014e2ac410c96010b2e15c411687170cd6126443a87b38e524ffa24cc4990dde0ecc1c785990e723fec57c4405841a029c19384050a92029c5588ad7045a1c5c33586ef0f66229443a83b30ff216647fd8aee914b1ca4396829917f921d618f86ef11d63d123fcc22d0766166442b8ffb15e22ba47ae8ae68f67152411686258b4e1792202cd490e362244377885b0e5e10145d84499933631c2202c89103e6207c1f48978864f08340538717080a18945b58a7d2c021264334832709b11896202820d014e1c5c334862514fa58041938e948c4b266c20a45e986f215545ca4405880a152410680a70e2e19a416e83fd0aba154450583270c4a08b421185e92b4e14dc3fc89a88c4b08b42a48d26882b12c4a094405841a029c2028219014e083425883fd05ba1c5c3349479082a44641f188c317a11056053820d080a1c5c33485b1043a0e940d084150bce08bc1d7955905a21e4400e9174882b39e40058f8f1f05101625882dd18e21c6c4488c23080a1ecc28b88c31a3d101667d89ad1a110c9e041833505a1089e08284d8805f00c4017801f0b0d083605384050d2a1a4c1938ad7044e1b0c53e820c844f2b5c116871707660e3c40983a90c4a083c2b88226864f101405384150d261a545ad94130dee0c9c4ea44158cba0cdc0d083b30d8e08a4453420d95ae08b438b81a11026105457c84b10a924a6410685e48c4b105457c8589914a16242584405880a1a5c43a8ad7045a068431286c30b6e1312312c22d0c4921d619b81a112ca189643a83b2880b2d7456b9389014e1c5c33784050a9215c458a4405845a101436185e9163a129c3124405845a0ecc2f581a1063a10145554b5d866e2d745be96c914fa58040d08cc696fb2d740538b71a82612c45b5c54908012d7619b8c71014e2754b64831d16b71f8c1d449d58e2e1bbca0994790e5212c42a48c5f0b2e27542f14b15814e0ff438b866f15ae15ac88c9089217a2b6e14f825a882b0ddc5c98b95174a10545cd4ad799aa0dec9da4a478b2e140a4fbc5a71f0e0604add8f4d21cd275640984a90aa2157438b86ef13ee2754647891f148d21d634b8741034224dc43a8d6a9187183446146318bde) (ReplayFast.packedGroup 6 0x1bc45cb87290e621e845438b8f03721f4a14ec29d0c1a5a8416e8551279a26ca14ec4b1102e12c414e81b70c1a12b4050878b0d0e0c9c5a444ad8bd215242669299064e282a220c1b921e10a7614e871708824e944d9444191221ca4b08429d834201540db86f100f612c42f4829d088208b43fd83950b11110650289cf1572283214ec4b10bd215243068a032532140c16e84a90b2e514c3358c5680f70cdc266878906721524884888880ab0a740db860d088212b43d580a10f7213bc03d912b096215247be941b00aa5aca3dcc0a10de22544343969116851eae0db8451110606dc22886f70e521bc439887ef0f5605e4b488baa8f572ebc3d592a6895b18343dc84ad09621524b3f8f7d05ba10ec1ea8557080e318a3dcc807036d12b638b8a63096111060db84b10a921ee2202cee5036d0a760db829d15ae1104266822d2532179c2a496a6853b183416e84050de212b43e280a10dee1ccc394873129221fbc2ab829c8f8b101425686378c1a0b7437b87292922155c5cc44ad866e06dc39984cd0f7a1974ac488d7089256a4b6489f71366224400a80a0880b1ca434587c5080a4f2c256839505cd10160db87c50c1a1c5c3458405154a1bdc39481790c6e218c44b8765136518de0db82bf18a618dc57f47c5836e1ccc19b87c50dee1ca438b86f1104a524443182bf2749239e1ca8888910759fc15f8549286d201e37b87290e2e1bc4412949110c60afc53147c5834213346af83390d2225a23d9cc09038626b41f68a1b0dbb12f46d346078d42228a15fc4ef08a20afcb5a83d5005a3a2430845c594e6497c373801d1dc512be378885710b5118e0398b98880b114433788e6836f18340db43398452171214ccfb90f8a21720dbc1b705322e4c37d8097049e10140db82990672118c34d8be088c72f542e58bbc880b0284257914486732f642f78bd517261bec04b824f292a2ef214cc299036e2e4c106837914120ce410c8be086732e4c37d833917ba025c12787b317a259545de4339968e0cdc34586932d9202845f08ba9071e0b649e14299836e2e4c37d8097049e2f647dc885d10c644e444b871b0c0e2f845de855113362f420dbc40506720a6404b824f07da0f8423181b7230d0a6636e8299012e093cb2e821916d50a6604b824f2cba0a648c383e928d91b7604b824f282651345ac80a3100e29f425486dd12d5201e1278bf126220fa46b391868f9b4d24b2f46078c0e4202202c729012e093c202918686730ce454f8a8706f2273c10c8a9308c6004219cc339012e1eb6127852faa4a028219cca8706f2273c3948097049e14bc19c87ad0f662a4c2318a8a8f67580453e8597095219aa3d6d475151d14be3948097049e3b5219cca970d162a6a0eec56303b90be621d82d30d1107ce3948b2e83bb184c2d3894082b30a0c8ea40bf8c02233a04bc0bf014e025c0ac81f303ba2ec40538bd7181a1cbc3d941dd82b2029c0ee80bf03e62f5c54a8b4f01462ffc3778bb10e5e1cc43e682f905b20284346868b182212c451f8d9883e702fc053809702b22cc458f81f3166e12ec297872f160d07ce04b80a7017e07744df8159122a07cc59c83a1117e1a343498d7f2afe478419c41f3966212c42ab8b1683bb025c053946f017f056437780bf03ba07cc3d6885b10fa201c5ee84af2cba0aa435c4807812e05640ee81f3017e1eb440384630f662f2a403c159012e02fc0ee81f30f5a30143d9c0a70e2e1bbc33984d505963d1415490868f5b1ca4397872b01421a6c5dd458b8e5e2812231c557135107ce04b815903ba02fc34987b30dde1ffc43084fd100e5a1c34580a083bb025c5738159012e02fc0f98aed03ba1bbc57c8af509761a6c5848fd083e7025c05f869315f2056404b81ddab6e12c20a9c5ef10c221b49f88fb8817f025c0ac80a703ba162c05f81f30742054c34686a30a9a118a0a9c0a1274e259ca4886f916a102feb4f80bf15da30045a68bd51526217437c85ef014621348f481528b17056404b8d49041a1d94a4889a901b11536abf91e1052513f6258898b2cb911063b284b083bb077404b8159014e13f42c584410a9a155c8608bbe8b173024b4f8c010e523b52220c4410962518227ec159012e31c43b28440895b2bc41bb8b9c88e3036c0a5444189620f3e9ff949083bb025c0ac80a70dde500c39484b10ffe218405f855b079d02feb4f8fb91801025e01280bf0d4e029c04b8693088211c414583a1125e05740ee869b063e0cd44418881138a0382238c977004a02fc053809702b21a4c37784ad276e21f425686fb188d11060538097004a02fc2388eef0b2e1a6c3dd8906817f05640538097004a11043d684fd12ea02fc3dd8c92817f029c4978eef07421bbc3ff885b10da21f452b86f9017e0c7c19a832f0d7227142e140bf83ba0ecc13682870fea162c115862f017e4c624bac337117e00442ab89b889fb25d44ce89d50e5e1b3464f8c8b09fa1c6a4eac6ef2922216c37c887d14ad267676c872f193125d6777859707420cdc34688bf0766220c4dc82132d8d1eb6053809702b200944ba87ac92ef025c0128159014e25d600889478aae2ffa3d6c0a7012e31ac256d4910e5e2ec2220c159014e025c38b8947004a11c4777859702b2029c04b84ad17fe2f5c2208976895b00947778597074205640538097066e))) (q (ReplayFast.packedGroup 6 0x364461953a84cb240c378860d10b620944588863210222f20f8c2650ae207c2298c4bd27b50afe14587ad058d099613282bf21810ed6ac484c901c2128446b426586fa1774132828b02ba0ed220dccdb1a96321467842bf82b21d3420d87608557212405041dd8de220944318fb9182d026608b81dd013109960ac84ed0ace3a7424482aa83bb1bc44128863022e3ee43078bdf1d422f320a2c9570a31045e3788f05182d026667583e11a15001e30681170052027400c802701320314068800703ba09942c88531223e051415f809721fe44740008f2d067a3c5a2c8c90d06f62312298c2bf022e00640038027027e433215fc1170c1a077400386a5223e2344b2e41dd83ba1da415f8117000e258c25888c90aaa24e215fc1dd000e16720eec117000e183400c802904d2033c062809704622344258896307420ecc19b90fa800f045c06880c50132006404e80290e2e18340ee8265057e246404b911d067a001a15fc60d022e077448c911f0a620afc31b85492cb90afe4b182bf096114c60ee811709fb033c87682558ace18dc1da41dd83ba045c3068019005209a404b8d3b0c1a00640148269012e447406980d1013e02744cd8ece83bb077408b860d003200a41348d3b012d077608b80cf21da058486089790769045e08b81dd04aa0faa08bc1dd022e09543b4887483bb045c12a860d0a62152427e8263012e00840ee871509da1d1c86688090446394409f80bf023246843eb8f5683bb077408b4531822e095427e84b10ed2500a27ec11704aa1672108cedb087629d208bc25509fa14d427e82550a6216441088be5175e03b439781168b23283c108c7bb042114c627e82550a6a13f412a887489fb095430684fd0a6213f477785970b221bc442b821115262fcc40d8bae84231c3c42b8a491dde165c49783a10de247e44b8965d29221ffc2548213049e1b3c43083b3012e184418883d5090603f410844fd84aa13f4a6a94d089fb19ac27e46f589623022335c4b10b221bc43068a9f17fa1cb464b965d10b61ffca5186cf049e214c4308c190c2210541ea87b3184517de507837b15d916463dd84ef04aa16442a48ef9132219ac38a80ef0bee18b434281192be61e9c18546a593de0dec566466b89de16442a489911df2095407785f70c5a046411186458516516a2c8c4fd0962183412a87151436302454f83ed17762304378872f1052528c4528c2284ab16444b2859104aa15240f8c22d0bca4a640b081e72cc64bf40f845c5a2820f222a6c3a10d261a642a645918b221c5c9d285c48c6f05841d091e12afe57a4b0e95bc8b8b17143068263012e13f41d0892f0f764784abf96332a321a9434d822b121e1d3c1d9437d83ce0df22e2c7170b224e9412ac4b10b220a6c0b6834903ce09541bec3a11dde170c11588e484ab59745f8896112ba2d641be8a9f177608dc12a82510fba1cbc1ee8749025e045a2c8c60d0b21167638a8747219a04fc1a2816706de0a2c16d4159868605622c8c59121820fbc1a1828f23a91646276856702c21c5404b80f525a511f6276958108fa233a095c4f902551626578837b1425150e0248365020a120a29dcd370359083e1078010895f364c3a684a30ace0ed462e82032afe4abcb3144ad86860dba24cca1706f62bd2133c0290032099a23ec13f1bb90f260f683c90a8510160f381610ace1d346c981ed083a231a1e4c41d01c10e4e480843886a718042c88fdb0dd62642193cc7d27c211f215fc7451289083e3348e5c836f0934019411f841e0c741d44055857e047c1bc80550c1a0c9c0db899b06a6152437881c30f620f5442b88491e0a028434d853a86a726d450741b7935a2eec54f872f036e152401086f106a62ff40dc87310f421f4a193c2bf00aa1c5c3068327274a068424c4327864e2fc215fc11f0df606dc1c9871b1122217c25782bf274e52421c9c11f07264e9ca634393823e1bec1c9871b1132216444881b70de212bc2ce823908a20f545d791b10b8a267a1c9c1b70726047c1ed8857298d0e4e02a8bbb0e5e2fc430686d905b90a76228967e823f0a7408f860d136a2e6208fc3c9095a0e4c08f86f1292218dc4124393853a162430682dd07262e642028c2b0de226c45d044058b120e4c6158405292118de43186cf1c8e1842256c4ad0c1a02845ca8e6905b912b62c484ad023e524434d8d48895b06dc2c482ff18561834b20843b05ba3c4c36c8c54880b1bd430681a1268e0ad427a869301921f021e4c29d173212b402a9413053a2e64378860d0792047ca4882dd1362338c3498d48879306dc1e4805528260bfc61594910dea0c1c3d885bb0ef23bf43228ab487930f2408f866a87930154a09871707910e4e17f81b6853b015414e83932826266c2f488cd0c6d0a7602a829d0726101214ec055053a047c57d866ba9221b445018a87020e2e5231bc4992825162602a8ba4880b266ca094393845a01541c98ba4853b015420281b7053a06dc2268ef6853b504c2d58ea921ee06fc15a8f70833f15c42f5405580aa0a742c484b10e521bc430682dd033e155c5498529175d162614e8636895b155c2ad8a1e853b12c42a481b7053a015437b86f1095a19ac116960114fa383c2cb84a9235e16245fc466b895a0de402a87290de228344e78529140916263948a9b0a522eda256c29d00aa) (q (ReplayFast.packedGroup 6 0x1f54a2a868d0c8204561938bee815300bc0408007015204543ea84f502861c540fa84511b960774b5a8df10f2d07767168dcb038208243e8836c822b1834054865f09ea1c542b78115005e0ff48e487bb0102050c0b8838f04ca07743fe83dd04b1077626a8f55146a077478e832f02ee062c5498ef51b8e07043c78e9883bb465c977417189ea1c542b791c90cbe1eec14e8b631d6a1274aef4115a39213d43dd8dcb16321274aef91a30f2d02a601780810286001c30681dd0d3602a43ea8282815307741d096331f06239408480fb0202038c7778597125e24c43518715149200bc04081430536001c30683491f2e472400885490a46147429387af0ade3ac41b48345056e045405483fd1d0239f2054c67508c2061c01a80a8822b030c53d86d702e2283a054c0011b5202a43b592430fbe0e0405e8e751b7204546dd41dd805e02040a18007041e1f540ee81f594a215dc20d84d51ed1077653387d5028607d452885771e4a07741a9d42707c62f32193c6f1180e227c41b8bfb274244020faca670faa050c10a8a510aee1804ac080a51e22024c1458f3f232e4f8c7b4862b16c6084c14d86f1089e301c4b8859703ea122c1a99653064e45dc22182ce86a70d241cf83af04623d2c071933e864f4db4abe428394a215dc307420f805e02040a1860d0cbe4724141961b064e0ff41a9850f053a0e3c1cf8265039e083a1a9c60d07fa586c0408143076647941c7839d039e1ac413280cd0162083e74c8a93041e0cbe26a8f1d1eaa173c51a8f5902ee149c77a41f99ea23d546e383bb03f10c9e14e839d0cbe1ac4066844b1c110afe3c78d168577100c8a88744853b3e5c32f83b3065e0aec1a1946a80733dac7b08dd11eb20edc01c81f88507197c0408215a32e2d8c358420f98360962063c3a1018e23947c141dd94b2346c10b8ac082931d6429f402fa36600ba05fd03d20563f74993903081333cec0c28e1480a3062c0c18dd0805f00bc04080070c1a014419b8099017e0e844978eef0d321a4c1d98203092615f418390fc817f05241ce839f017e0ed20a4c4ed090a0cdc1d98b63232e02fc1da841f040655ca04cc60d017e02620a2c3372b8502666518098817f0cdc38984150c6e13b402692d280a300bc040800700a21c5406d86a900a302fc02883a10f760522028c0bf09da0a2c389814502920e740ee945b1f4a0d0c1a283cb07ee0494028832683bb328c378885b10fa059c1ae81dd26560efc15f831f0d7230820eec3f712bd0526276828b001e11f400f83f71b6604920a2c28b0e2618348cc88c1028a0e741cf80e112620b1c155878f020a474a0a2c28b0e26594cab7849d15e5036e1d0892f029102fe20d8ca30de2216c43e86b7184100be0408007005e02fc1cf845301b60cdc8f28ab3022f080c0ff95e92ae5036e05f8453073e036c38a84ed02d215bcaef96331d6902fe05f8117066e1a2c346844f156605141ce83ad0992052c3a289d3279e20520a2c44f0d1a0ecc5b19197046215f408485c729ae120c34083f70c95045e05f8c95028a0eac107860d022e4cac33481dd049e0b443c78a60841f0eac389828b0c021b4c7ed86eb0686061c092804b00ae29320a2c60d028a0854777844f1f06088c47285270202042410783f711a508560a280bf192a183422781170cd2077412783530e2a13b42b7932b02ce0efc01982d100a25934498411787aa045a0a2c6010e9a11f41d983f716c6465c118857d0212120a05fc4ef1b9638b41048451053a13c414482ff14ea07043e8801b0c8a2b0c3eb8215075a231c97794d724fa375c50c402f810202fc0a2839f0b820cdc8f281ff2bd20da4aef82832b2600bc71b45c1873e114cb1980dd01b61ac2229c39f02d2594a0a2c0bf028a114c0038c950131114e27686011afa1c5418b937b22c23ae20a2c007010202fc64a809909da0a2c73b874d076608c408082c7049e45b40a240c78b823bba05fc0bf018e001c320809886a71d3c1b440bf89de1c4c14586010ca613c436980bf06a65ad4a3e84530ff20b1c498839f093a594a3a7d5df1e911d3619a80468e8b01fc055810c8cd70a2ca2d87772ca516a645385a901c224c414383b306d255ec40581c1005a006c2c780ad04d2177c3db84828b5316a422483b88c2b033422584c711ad0cbe19783ab0576003c75a460f8cd23dba2e2c2690f9a00b409f8eda8adf0d0c1418241049622a21c9c553097a0e4a1eec729183507c64358d4081034324003895b0102079e0f887390516057438981610ad6079c2e243c9873a18d20acc5a928722532040c00703e218341e49455066e22fc0ac808107ba19045e683e3022d0f76306815901020cdc45f94550de234bc6918d1b0dfa185462f4081866e105431b808104d10f26003816d05360d241c087db100607c4864837d0c820f242b7860f274a1bc4443884d022e1b641ee8cf519d617742f78d33273d183e00390c90ade35443358cf08adf34bc6958cc31a3612f430743c986fa001c864864103ce058438a81f1051645040ae83c90a921d1436c8bcc8797061c2b783ca8e8b1bc46958cc31362346a36bc4bd0ba61b3ea8286b68d4b1cbc4d8466b87c61bc43208f048c6f197477946158b2e166c77f8d148c1f1bc42eec7291fa1164622883168a03140436a86d711da1852132c2650e52) (ReplayFast.packedGroup 6 0x3ddc6eb8271046a030c3fe8687252d09c64fe89ff13e614c44fc425982861834b4f936500ba094c154821714f63c62100c3b30742472401793a30a9205a20eecf01041105a657486d915c9054e01c802f0c1a098c8e48b6326ce465c0a991bf02d20274040801d0062001446983a10d6505a60178b63232e054c8df91c9007246cc13282e926ce1834131854902d2077412c86b30f760802132d33d0afa0074149809884b30ff412d906b04e23ada0eec14303ba00044a782f31e8508d679782af1b7d054e01c91c902a608d41d0968b1ddd08d68cb8b630d5d05a64c08ad082a700bc3068f970c7e19b201dd33d048a03ec00f845f11ad00e601d8f970d8200e204cc39f02d20da201cc0392366050c01d91bf15661a34017860d04c6472438491e507660e3c1ce8099046a13d424e87af01523e941858eb9013a01843e885972376494c81d8115008609643fe86fd02a622cc8e04235813200e48f2803b029603348d98143237e3e5c559868d005e1834131961b03a2171c35f81b7013a19248dd808b022a007400f8f011c6d06de0a1802f0c1a098c0408f77003a00c404584031bae017411a82af036d08d67068e11147506de2178a06818337f41579024817f41ac1578e0a813300e41d9839d23ca46cc0a1803b0d1a46fc33a802f0c1a098c8e487090182026427a849d0f5e3e9418580610fa227746eb91bb022a2ed405f4099807646fc7cb868d007203048f283b3029603348d98143156619d4017860d04c647242a4961b14f207442e393cf046a1afc04c86492376022c5da801d234602fa04cc02f0d1a586c53c91e5019a171c11a860d04c6043404c83d504b611e422780ab27d61a0431681b6846b1bc4306969f26ca01745758217046903068d9814323921524384802f01023ddc054801d0a3a13d40458a791bae01744f289e307c6026201cc03b237e2acc01c9241075e045a01cd1c9005e4d9c30682630072027401d91c9237e2acc5b1919704ca00e406083ad093a0da2132c35709920eb408b40c1805e46cc01d868d14f2586c01c91c9042646fc559854904ca0eb48cb91c9005e4d9c5b191b30a9218341b481170a4e15f404c83d50906096a04cc1430c1a098c4ee80991646548406042658de21834b4f8aeb046b166c4b84039a3923e5c01793672366050c01d91bf15661a3430682630e1209b486380810152007401880050a3a13d499e840311a61afc1c78039046a010c12c8fab0ff908d60a181dd041f0aa41568dc48073050c306826314f200e4021829904b100e60a1860d04c65a7c0ee8aeb0b3600e2072cd771c2902a68ee8080813b027405440bf87fa096c8308eb71b2a41aa05ad023054e37f2054ce311886381204ec2a9053e0ab470c405daa6627ba01dc0a90d36472405486010e12083c05491c90c02560404e91b3028600bc64181cb24823e5c94789131d1e18ac30695c702921a7c31e804701c603f401d82090b463ae462e8e2d07fa01741e9403b828600bc306826306920da4293849d2c3600ec5da918707aa120c12d82e301722af4711403b84c65a7c9b28b051d2e36b46c288df01ca085c05f8491046a00ec25580b51fb10276054860123921c2404e820f86860a3c7ca409da366050c8e480a90c025604017860d04c63e5c04e839d073e468c0e581490d3a18f410485a31d72317471684d507fa0f4c02e91bb26ce04540218a7b04f60bbc0b98a34808700047968f331e6e3cc44a78042822b0ff49b28e9915b6361202ec60d07fa098c02e857d1bae28d415c811520f908262908d7c829318fc7cb409d82861804315802f0c1a098c2a486f10766084c5b19367232e0b949f186890c7a18fc21d811706d215f424e961b013a05240618a7b1b56061471889e727ba278a0a4cf2f1b7e3ccc79b82a51e5502760a186750c1a098cb4f81dd013a052402e83d50412261c5a5887716910826306969f14f22b4c43b8aea829319d40c38e130291077653d96a31b55052604e89f5296e09fc1718f54822b18341318a352a66388c4ed40a99f2e00bc47e409d84a636a2040c2932b563892017c007005e256c01780d128aa034c32f86ad005e027c04e808107420c4caef8688810300bca2a80d30cbe0344358404d83722fea017c04d000e020401780a9025a43343ea40a9809a001c0178769015219040038bef01020d4c5e68553143102a601780810b39013649e802f805e020400381dd28aa1f5419b81430c1a02a4389828b0cba105431b804d04d20d0c1b58695073e307c0a440a9805e020400381dd28aa1f540a180a90c1a0524a2a87d5066e050c3068a510aee04541d0892f1dde452c34c80110766080c7a384c90afa324423f896d07c610ec2038b88822b51543ea857719461bc46128115182e113437e8f090f6907d6b29853708890776054802f0102001c0ee857719461f540a18a5106a632448a58f4683bb197c8e4870901b607740618a7b0d064a5a0eed3a30c1a1524378820909ea182c24e96b51d5610ec2cb889f110e077441b884f03ea0f8c28386d12ab6317c6774209a9921bc444f883703ea1b648808bc083eb1bc442d887d17ca2fb49fe8bbe83bb1bc4a1388491e0a3482054c02f0102001c05494550c1a050c3ea81dd029329442bb814883bb515434585770912077427a844d1d4e072c71641dda8aa))))) (q (q (q (ReplayFast.packedGroup 6 0x363a017c06505361ad40a4802f04a90526032829b0d6a003c003871509da303c0a481690bf2194c43c8c7f04c237da0b4ceef0ce2036c2fd8317073257943d24149801e01946128b5717f62864191859b0ab239aa07dc827218101960328aed00ca03ec00781150186300437c8169274a05220b4cc010df24304507855d02935244258872d18121eec5f94115800e2ffa07dc065001e301a079d47d2961019625e80f30dde155c0328eef0b2e174c8d693b710a5019603280f30b962be2079c065001e2bda063c44f006632241fc815681733f4435b86d50d9a5402032c065017203947778597097a003c06386ef235a1b347e840e59dde0e8432c81f4818f3bbc2cb83a1097a305c35b80c710fe221436486cb278221b442c862f0ba609b42a4957f0445031e77785970d6e3f444428ca3192a21642eb80c681730194061800f01ca172c05c8c1881cb12f460b8c250dfa1adc8d788850b2e166c42c8bfb1dfe28642ac85d9042e2a72061c6590bf20a2caec84a50186026449840c3851617e438986590da6576461c87a2810326cc44c88590bb2084c4d988970eae020444440b98aae02d625e94fa815317ec58c4081871e441c35d4021804222ac654967280cb003ca0484bd000e252c5d84051a1ca543a01ac23b2a31003e86480072392003c207865f237e2ffc577806521de050c13180350c92494c9b381dc806b46fc32f91c9008602e41d58913029201fc71183690b9e149c040400f806a003ca2a87c704c5003e86480511f2e00d400782630c3605c40548795073a000a054c171040101962b291c880a3003c0b88214801f47247cb8035234a001c1a4829b15320adc160800f07660e3c1d08795073a15940a18051093a3e940014051a1de15240b4806500a2375c0c580f30a4e14ac6e88dc11b92370c0f7806309223e9c905400f801e00d2032c1f300c9003e7cb82b7075a2d8c007836922920c4c0014085976a0a7c6c2407f816a0a7c1568dfe80a343bc0a181f30a9205a46eb852700a201fc68c8ac51ae234c203fd0ef02d207cc08b80650b9e085c7a28ac680cb045c443913900ca403c03f84bd181901fe6728cc9113a3372032cd452102350a01ad1c900fe515401a83a11dde1a642938064806b432401a408181ca35dc4c9403580fe3e5c360800700fe1f1c8e480350aca43bc0a1945501862bbc021c20f046900d6384807f0f8e51548e48f97000e2acc2b2814321de02041d683ab006a13d424e8df30152053418580610eee1afc1fe80431bae02744f4403580fe1f1c00391c90aca43bc040839f02960eb40a1870928aa3e5c0e889d30d7e00d437386eb0a420dbc86395190d12007421d808b1bae29a45298a5f147a362c52e403580fe1f1c00391c90aca43bc04083ab0e122acc9e783ad028619d4a2a8df30152151c6be835d09b60e6c01a8243010a0ff407d8043a376045402140fb87fa027412d81f8810347242b281430cea1f1ca2a8f970d824724384800707662d8c8cb936704ca01940408521013a1ebc6d48ad880ff01fc07d90c902e30e8438480db0d460c4c03240fba192472403f8eef1532004414d83a10e12001c06d86750d4646cc3dd85c30a3a149c0a190ef022e324c19a88e501f604043d781711b5226c45c14171970e3b2c532407fa19201fc354415387e20fe4316407f80fe472438481530bf605c4100839d0412000c75a87f5095908061d98e8f22c505c68e4870916c60eb403280031d6a1484125407fa19201fc35441178de62f9a028c0511e4d00ee01d90fc80ff001c54c81f32392152403f856521de050c1fe8117075a05c40eec277065d05c668c8cff1aaa334a08bc215053901fe0038a992392113c10d856521de045c8e485650286113c54c8709000e0e741d683ab00fe05c47ad8eaa82e305a46eb878f057e4c2c9ac82bb08fd05a65298a5f13ae28c42e68a5c80ff0eac1ce91c902ce0d741b0958d058e136c15f807f26b1045e8e4856502862a6400390ef0cea0a6c14e817116c6465c1d8811717fe03842be8101058e1fd46d48b79150627ec5b2889516fd00e6b3e81b0805f320cb25400782d2001c01c802f15ee2d5c129852f0072001c5dc872f005e2bdc5ab82531d7e17bc3458c16836f04b48664169800e00e4610802f15ee2d5c1298323219e4e3a01cd0c9007200640b4860d005e099c062922901a200a47cb81b7237e0a4c360809c836f00e43068019018a3e5c017866d02d2099c9148e270c7e02720b4c039005e244201cc93d0071054e3368f9681831bc428040bf901e214c1c94039a19200e2032c70900ca0da2040c005052500e60178f9701024a3c05c80bf2366030401c852e8183050c306969f26ca017412982ad042e29ec6de40bfa39200e48d9802f0a922c240b440b98e122d8c8cb9241075e110c641836d06d246fc2604081807200bc306826323921c240a991e507660e841ce80b9237e030c8d9814303ba096404e80c101023ddc1ad80a91ef2007401882470a3e147420181b7017e132415c41dd82864e8c0178549040227740ee8dd6840318349b2805d15d202846798ae48187562404640b982a600e48d98201005e09640a1860d07660e849d1826b23ca098c06186492376022c81d801b03962ed48c382e301722a0455e82ee81871834017825902860ecc1d08263013a) (q (ReplayFast.packedGroup 6 0x39438a816f1e0604340a187d516ae023401c8dd7038202c4000818d179a01c446f8a9c821b134cac4879d0bce17ec18b943d2cb1039638a84cd1c1e515c3ce8f030b6616bc29381cf098a0534095864907661bb41ce81712b520d0c08680ab030d026600782db028605bc3ea8b5701020264122800128d22f7a04cc22f099a0ce446b8f03287a128422f4075801e0b6c0a1816f0faa4f040638081022a039416d81430ce23c0c0e8812b0b2a5b4c03a81a90c42014c46540758e2a0f1c03a824101320dac1e4879c831b29dc0518b20822b031c0b7800f16ae309416d93c101021f540c68143048a0004394811501462f7a0c6c22905b6050c38a86711e06073c1d6812b0b2a4944b698caf035104ae1a2812a82e3038426584eb0bcd05be49e800e82b305643608163ab520eca0a2c56300f1031e00780810ed2031c19b81450486198c768856128ba102c39c958924c605762658330818f24f43b480c308161ce49e087d50286031c072c641022a3c0c072411595762b2c0878abe81cb036c00087e10d51036e5bd80db09c633f45c040db81ca028c65a80db149d03965008b7301b7154c08340c781861da435487690e2a17ec63b86151e92113c0638367013232241a194e30ade093449882c7249211cc110879c8103001c007893d181d0196051800124fa143ca2682d08073280452781430faa02c45d689d8805f49f41228038801f0204017800700ca2f1406d8a07031a00bc5e78065005e003c04080db140e001c5e284b10a920c0405388ab2749036e1bd8ae4810302040178bc28103045406d81630101036e032802f0102003c08a870f0dde0e84777892f01ca0df43dd96330b2e036c49885fb18ee0ecc45d80d904261bac1a18317018e596400f858714a225c208ac02f179e02040618065005e003c258855b274a430450340fb8e36225c3ab877c810300bc0038bc480cb00bc0078bcc805f003c003802f00ca05740408c0517fe17dc2a680fb046a1bd2040c16f022a058c040411582ba04520b7c15d005e30120aec17102ba01942ab816f0d261a342a680a10b121caca51416f82ba0e840ee817100ca00bc0b7849883bb05c40ae8065005e001c4df854d181905c60b8815d00ca00bc1d08eef125e03940b185972c6624c41d98213252230520b8c15d00ca155c377800707423bbc49785970f7658cc64989312a960eca0aec0650aae001c100820f02e2500c60880fb02ba4e8ca48891b0df20f54a448c1882bb05c41008065041e500c0038c1101f6003c0b085570bf631dc3458b0f156607740ae82152862138437585a32b5a00d452083d518324744448883110d1094e39494ce828b198c0a2942a848f198ca4594e71869090e331948b0f2631dc87188e107310806100820f01033b443318081028b097c0a2420f805e05c46114201800e30440b8c5cb00c9059e49a958e80cb003c0328c06828b0a2c301862d2bda3222040c6630e2a0cdc768945d09360204a1e84f70bfa30cc18b81448103097c38a8c890c5a31dc0b395a906d9019604087bb0102019414d802f001e001c6078c2109ea0804040800f00ca00bc6108007181e309414d8c1709ea1c545ab8a9d0e5205c49e08bef0f9e2f7c10780a12b3207ca0b8c4f50e2a05c41ec849d287a053443c8684840319545a9942a83bb1c5427a816106160d0c0a68ab3062e546451c84552afe1a141d6814b00fa2632040c065005e003c0408c2117f62d5c387829b0a9a3bbc3468a190b2e2ee45248a9d22960284acc8071037216146f7864917bd06361d0816faafe478470095190dd218fc618408180ca0a6c00781dd04022d5c5fd8c250b3602045f791c317be003c5fd8bef09c64e94612859b153a0d245dc844103722254420818d14320dfc4198161042a1d8c3ed91011f021e0c0b74081953a30945fd859b010228642ac821723ae2ee442981b90f360784a5080a3025a3eb45ef42358a922944180816128561fdc2448627161e14ea0aec5fb0d16057411a943b02ae1e94ac9423582ba2acca1d9564842b08d4a448215285508d6940820323ca0264360830c842b0fe40a9861f16d209820aed1ed21c600d422b815d019a052a100c007001e303a0eec00f005e3082032c02f001e001c0ee8c0f15ee30840b18c25153a080438a866329162374af1881902e2398c342862d143215240b385f91a0e085c55a8eb1182e165c1c78064841f17ec2c842098cc6522ca738d728403198ca4584f50e2a0cdc76886c704be126c0fc82010bf2245a100c1452b521acc6b982872add07e62fd8ad483eb56448a541f38bea20120eec02f001e2bdc61081dd000e058c60741dd800e303c54e8bfb184a166c33183371da21b1c5dc84a903721cd442885d3274a15642578a1882c7198c34c833707422adc7774081895e0f12032c6fd1f3d00be032802f01022d341918163175d05c67be855f0ee9020604087bb005e1bbc42b89b082d31a6c0504081805e01942ab84bd0dde020419186bd10fe224c38d86cd29b902062ab84bd01022d620a4ce4f014d00be0078c07005e019400781490f764f040b484bd0bba2e320b4c64129b9052625e800f005e4f0464a8fd0805f003c0178c0681e713bc079402f80ca003c01784ef097a0a6c35a8007181e1c543dd80f30c82125cb108b572b320c8ca6e8d871226) (ReplayFast.packedGroup 6 0x1e941ea8a671e9a10ec80b851114da179c08d8bdf184a301c81c8129022a2a7208dcb331f16568459f8b2d0b363ba208ac0a3287e04541568d56822b01dc0518d6481bf0454ad98157243e0b3406f80dd1da5045633191ed0ea2523c22b4027813e4fb4013845d08ae0334057c0dd0295009e01386c727da02bc345942e815f02bc8aa8934815f04aca3e8b27015e046c08a8027013e12848aa8621210645ac1d884c5066e07040e48147137a04fa0a3c1a71bae2774503836914fe0d5451089d1144a12dc6da412ba2aa188a08dc12b02364dcc49a412ba7da1b9c2fd94fd0b1d02c60588c5118b2153c6334129860a2d7a08dc5bd093e027c2624115804e027c36384a122aa188490f96cd0b5a1312013c10d0bf60e6401384d32d9e1a4467088e881df08fc1b84027821a0e643c3805b0786125490f80ef0bf6027cb6784ef26e60454013823b0d0a1c443c84027800204341cc84950bf6487cb6780ef26e6545c013802d0395009e072810d0bf60e643c38495243e5b3c27780ef26e6045438387110786135c0858105111a009c04f88e10a36337c08d81210a9236348248dd713da27ac4f088e713bd04563768241024e2382086d42923fa52a2077c09f01de0434348857a821b125455040ef892a0e6490f85ad2a2d039634684a12b91036e046808b0192006c0b540d39cf605cc13a40cf80020152063c3e11d1a1c8c30b40c38ea62abc8a440b198a228b2055c88f227254e204cc7f70c4d009e0658f64800f00b400d8268800302ac000802b0032001c04c80b10bf23c2c4b280c3004e0e84abf863f21f60ffc310402781560264058840f000e0004785800700020064062808912ca030c9e0816101325abc4be8027028e26340d682130a92031c4b189b3112225f442d40c7939a26ec9ee8994818713f400040b18156001c00080d301a2033c06289f102c243244b2957f0b460e8405888c70185001e00080d301a2036c389828b018e08b400396af0cb24a7c20487690ad6184c8ea957f0d5e598c707833f071e0cdca44945d00de23ec1ea84a9086e203c3f380a1125a571448c40078002031c06d828b0cbe001ca0489c70ed255fc28189c9071e165ca1040c781b60a2c32f87130002034c0678027018e5abc32c929f08120584abf9141071e0e846fa8405066e5224a2e84b507aa12a4104951f0a92256c4448999136e10d44d540c781b60a2c32f8001019e001c4bd89c713721cbcabf83a11392101437b80c681b723ac864800101a6034406d96af12fa058407283a11dde0e4435695df2bd2165c331833728ba18841d9915d0426462c2a4895b2d8e2512072d6af01a6034435940dba192000404f8029000e25ec4e0940902c2036c1d089212bbe3b8c07489c281b7000400390c9138e26e44e086f912f61cbc05880c782f22692058c0cf159d02ae00080990156103c063871300020264b5780d301a203141458659253e556419b86af074204a477740ab800202ac05880c79222256c1bd88c8818700ac013801900524914a1840b18002034c06880992d5e1f1c35640ab80020264b5780d301a21acc00080992d5e034c06880cf018a0e8477786ad066e51741d985df046102660038949000100f601e84d48103534c5e5407b808645ac967403b9d3236b4210802383b23f640ec8e9f1e1d003e2b88c7b081a11ba000c001001e008c4b24039a8ae2c4c783801b003e0fe47d0927102b2460a011c00103ce003a000c00f0ed2000401c94030dee1ca40119490804b1ca437b94910a921bbc42d88b10bba1d7c9ec40238a92001c01c8001137e003c90695fd0162088a000c00f0072000419b856100460094061866328ba28dc269815c8047003c00083370ac200e400384cd0f7a517432e8c1100f60ed406f839d0b5200ec1d94001810200e400780ab01320094a26824f000e304437b80c717ce050c87780010046155452540c7a8fa1712055d61b0072003c2ce80810156030e012944d000e3044258840117ce050c87785551496000204cc0c31e050206040800f2ba207043358f028103020427f80390132586c055c0c307d60baa04cc0810072001c60884b10aaa2842040c081001e02640a28bec8133003c040961b00721bbc2ce80c31fa2216c254889105be152438c8f1f1489020600780070b3a2f9a03ac4512b1d00e60078769001e031c4b280388087040cb6c403980ea0204063800f016200e4a1594890caa47b402d83ff00861ef201cc00f018e020403a80b102de4f04612872900720c7c04c8c21179a3d1425c8bde81333a3c64180431bee47b43a8929d0396120c24095d1099e011c22f40438bf20fe41f88153119e23cc1d5828f2af500e600780c7010201d4058814302de1f5461287290bf2158401c83b3073a56040e595d10086026400080db1539010e2fc95810e2618d43ce85e71fee194c6be85af02a6038424180ab079500e600780c7010201d4058814302de1f545ab822f011a010c1228039000206346108bcd064601c46e24043810201d42fc800f018e02c40a1816f0faa08bc0469581278230943948b570e260eb4021925101ca120c2548af729b63082072c153195d010e6fb804307aa2ca458d8425284d02c62fc90cd0e8e13b407788ce80eb031c007896500e90266a2688ff1bed01d600780c701020b6c0a180750132))) (q (ReplayFast.packedGroup 6 0x41e0208001020e289c7e285771446289450f854b025628b46d0817908ca1be41ea9489145104ae5118a25143e152c3798a2b1b4226c2083cfc50002015451640658b1a188449a84732d62372c95a40418e3e01040048a188083000402a812b0e2e002411a86ef139e2324501804102de522c4f78a050e5e01940838a0d0372221c3f28c6d0c0e0282083c01b09f65ac445140658002280c50283410e5e27bc0b286ef14360e542948a0d03520d6405040418012273c00080550256025ca268a0514121c5c11a89ef014609740008a030e5e0104a0980651c2e0282032c9ef14121bbc2fd839904963c52020c6ef2d210026000871f047600241bc8041028604c40328247012d0196000800906f201945cb8041172a17a438f823b02623b9473280a080cb1c7c11d800906f200040208b950bd22e3c39786ef1bc24482020c0090e3e00041bc8b8f047643341968d5d0ac633844158b97268206e475740098e3e08ec0008ba3177200248668d5d133619fc0968bfb184a06e444587c30081002638f8bb900022d5c0d0825504761f540a18bef001201945ef40098e3e00045d1818117f6041c2a4818f00120534612410789c61cbc083418189ea060477296b1087602844518e5f184909663ea8cbc84ab000456b95bf00022b5c57b424b8876394a123cb41172651345d6423b84760de454e423b80022a1a098c131172908d60008ad71431088e2dd93b082a701845fc823517da08ec4198a9b02a6285c2aa912082a7088c10c8152844708ec449815304461a6c60a82351b4a474211dcbb70476088c0008ba1068201845fc823517da091c42087e91ec5091e0dc8a9a84871c5c4504223976e01845fc8a9b037200045d083410df602840a9823517da138c39686ef12a62d5463681790fd21fb46028871108a17d4a778223182a32fc5ee4153984608d40308bf9048630146d28152848708d45f6806117f2308c5db800117420e541148a9b148e1fca0a9c6f701561c6a030cb5502a602845db82d91536054c050872b00c208ec053824f17ba1bbc03b8b5482a708d45f6806117ba054c6118243180a1ca454d87cf1795090e2d385030451054e11d85fb0ef1018612182ff0486114411d85fb00c2254c02f83f907e213d43428b19254e1c44376824b02a5090e11a8bed27ce2edc0008ba10df6090c4738c2284870284395823517da254c0bc8c050b5643dc0df8f72846b08ec11a823f80022ac211acbcb153608d45ee8b550146025ca26823f180a155c25b84d51dd635bc32c8989292108fe11d823512a6029c00082291562097412f800e846b08d411dc0cf181908d65b682298002338a111c5970b5616045fc42158e660fd41f685590aae0854111822921920802114c3d518421a3405095af2815088e1fa873307da15642ab82150e660fd41f684bd07aa0aac37882ff10ae3f4210aca110ae6303a107c71b00021bec5014201942e05960008a0302ca46fc2618a131422083c18f8333066e0a5c4f7805d04c627749c6863104e6219c10087bf0d8a0ac461e8a06841f05948df82150002088c3338d69041e0414363422382ca130c50891bf142617bc0008a030e022774139862f10d6217c1784221a7124122107d1bf288a3f8c3338d690dc63b0c916919b024905960008a1915ae015419b8a110cc6539ca2e84d1245a083c34981651435085600084cd127a286456b8055066e5174508416580021ccc464871715ae015419b8a1128ba3b44123866309361334268825d2ab2498c80c831b041e03842f9864d09f20594592420f800235a456b42098002280a00fc031003e09a2100d38920bd03962fa80e483cf0c4419e41dd852e1c2c90a40e585b20d0407241d9861238e20e8d0b71849072625387412b5104a608c812883672f244e541ad89ea18e20d4c78708a2030a0c6c00100aa51ba0c3c2ff233216ec6ac41718dfe0e5439b88b10fce520c0d9888a82df30cc644859482bb112c98d415989c651ea0a9c127068d05360dc87f1239d051e2cd8c5e81bf1bfc06f413f8b3e06144714037806e00fc6e9412b800251e2094c5112ba9045e37881168237307450a41158002068206cc931159102be57b8f7f16ad02060008812804b02bc5e68bcb01022f1c377893301b20454a51885b0a9221f408d802500122f3a08dcbbd02a22f0a08ac0af179a00045c88379140e0b745b68bcb015e2f340008b9106f2281c0408bc7022a1bbc06c93a509d10456499802508322f3a040c001015e2f3416e8b9106f2281c1bb8ae50dde24ccb238659049e097c12e8b4501022f0c0078a8b022a30cc5d38ef704322f0455c8bce822b03645de8077174e1db44b94081815e2f34000808117221bec1c240818b9202bc5e6800117220ddc57282dd168a19642fc86ef126603642a493a5004218845de8081090e2a2a057c001015e197c08a40af80023f14057811595ca24ec8648a06815f19945e280af022a2f1c0008b9101b21bfc3ff884710da0d346a04115979e529c1f640e5872a06d206fc073072a4aaa057c6f11789027e0008b90804f009c066943d08ad009e01380df0cc6027c8f6845d015e115a06fd5b302ae03940138661243e03343a586632db20b3416980dd014e037c32a81f5003a00b4a1d811502d604fc57b809d0762375c15089d8822b487c066874b22a2) (q (ReplayFast.packedGroup 6 0x560b68254801305b45e68067181e00045d18015184a1bfc5dc83950012198c19b945d028208ec25485591b4e3e4439b400980022e8c00a8c2517720e541a0800902da2f340338c0f16ae1bfc610804f028205cc2ac84bd182e16842f98bfb278206a446a80a0809f00045d18015184a019c607800916ae196460b8e4302f222c405087e7111608ec054804c80132f340338c0f00022d5c5d18015184a1bfc5ef8bb9072a031c61084b90012196459a8c16801305b45e68bdf002a30940008ba30dfe2d5c0338c0f17720e540638c210972256c004814102e613542ac8c170b4217e43888bfb09ea1bb400096bd0bf205b4b2386211c8203bc08e804f0179031e0b68663066e517400481412b0e08ec55696510212085c6b14067818e308411d80670d16305c0008ba3002a30945dc83950de21ca429482e717f5031e35a8bb900022d5c00a8c2517461bfc1ca8c210e6e22c43f3948305aa0b5c44588b50eae217c033895506c61ae419282ed179a031c30b84b307ae2f7c1f38171037a2fea033c001174600546128bb9072a0d0405095af0be206d200ac181002a05dc5e6817f181e028411d8cf302f500560bb8c07024a303c0c080a10be200040338ba30cd20cdc5dc95af0682005442183b2802b19a460b816d075a2d8c17481830d7e0d0438085f1036a00541a681f0830705b48cb823b179a2d5c5ef82451542028c25b8ec8824b05dca0480670cba2ee46108125179906060c0869b182d06060c0868d18410606033862b02ee1ad4334417985b205e20bbc0670cb2305c0008b5717462ee40bb80a12b5e05e20bbc0670cc605dc4ad816d04762d5c4cd86070faa050c5ef87e1175905fe2a9817b93362fba0bcc3410e0217d40fb947f036905de5e68c21180e156425e823b0d9e369a092c8290475019e0b68001174605040bb8179182e2d5c34d914b2b3202840338125100a35ec10b823a824b2ee41a086a7024a256c3658731104a0d643f7886f071e01b41d983350b85019e0bb806702da05e460b869b014200045d18bb906822d5cacc870b22961a9c09285f9001205044ad821308d205ec1c7821f0b2e080c24992d72916188411d9677049e0b3c80c817f0d9625c403b8a43042a2f7a0bfc8051a062f320bdcd9106b105de4ad80010d2635a40948101056904a619b83b30d8e0e94082877280cf05b403341258e5e2ee2033c01706f2303c0bc8c1702522f7c0bb80670426050400b83791842010400084ed179a156425e8125243207fc28c816b07aa048c73b80a1124a1762092c4ed02fe44c40bd9175232204920bfc71127c644f420e854682f73f1c0bd8e5a80cf005c1bc812917be05dc610814109da2f3425e818100ce05fc3c7818304fa29820c1c0670a324c2c123904e8303005c1bc8c21028205e460b800102ee04a45ef8c0f179a12f42ac84ed0e22256c02081810a560a140c18519024a37741ea8033024639dc155418384fa4d0406496fb0eb6300a0c0c041000244c490396fb268105de00b8379181e30840a0882d0082005c1bc8a4317de05040bb82130bb2214c4d78bcc82ef005c1bc814104761f540a18f288253005c1bc81810282308425d8461181e01040c2801706f230840a084bb02ee060c0c7846100822f3426a83e122623f1c7b68129222d061626a904e8303050400b83791842084c0c0952910a6005c1bc8c210082118426a8141097650246cf885a8303005c1bc9547028105e600b83791842005c0a0837917721cbc11d821702f220b435b41798e0221f443f885b10da1b2c6c0862f075a0d346cd41738282005c1bc8c2102e62f3425e8b3482e7005c1bc814d872a2ee20a0c01700823f145078379180d005e0208017025700045cc40179f8a005a083c00112762bf200bc0170162034e0008ba28163000402a947880b3313425d8c74802f3f1405881070082000412a8017066e1b1cac38105093635a4550869323e9005e08380b102f2010400084d5004a1564095801701a605040b98f69029a01649a0818b019248b472c4173830a060c72c83292099050612a80410aee050447f8173000256ec11d802303fe08c20b9c0012b76010406580c9066a05ac11d8123004659dc7038d8c81a70104000839901a605cc3c78e490a56300a0b9c173222a3b9c233912882e70104000852b18064cb45cf919a81a7509421185770a4214b477e8e90802f009402084d5020e05e400b878f009e0e640b980d3284a4cb4211417387321e3c02084d5020e46448cd80cd2d1a0642027c04f245a04040c08141048e3e240b98f22848f05dc0c18efa83033f0c0bb904c802f010426a810702f202f40968017028237940a64017804a010426a81070732300ca12967d002d05e60008b92829b00048268f69243246447e1817b1bc504ae25b8b0c8163041c7e28255008202c487d816f0036041c01285591866000411d8217025605345ed95e507ea13cc08c86e10bf657d42a38f350b2e16ec8eb885511260b7c5d1414d820e08ec0208001028604c42bb8f2516c60ec49838d8c825733a40a181310aee3dba058c10700820004261823b04aa0cdca7386c709a248b46b48ce9028602c40988ec31edd041e0958001145a287c0208a250dde041c0a68239143905362ab8055144e22448e88a2919d228842588a2f0d261694515412b8822) (ReplayFast.packedGroup 6 0x3f4203bc12b180201dc6028c090e521be4377893f1286221c42384b10bba220462f8001109a0c0c0fd80f709162e643bd834d101a18bc31983bd084e34ca03bc0c300ee02e42fd9499018d04ae061800102a204ac05c4151825601dc1cc8659154904ae34d80e91699049616c870d0b761d0c1c783a52b8a06d43f585ed10de0e9c33e87d1225903a63778a9301422ebc16c872b0e621fbc07481b917e600045f58389071e260a074cc6d0255030e0678bfe81732d3405c8bae80ef302438b80e900ed02e60508c090e521bbc39887ef0002118a03bc0a7049e2f545a680c301420f5460486f70e521c5c3778a93287e01dca48843f0cee2fcc05c93a481870f545a68c090e521bbc2fd8a93024a2f54053824f01850496604871701d30fd440f40c780022a92061c07705f250fa05cc88718be213c2cb897f0cf102de10c83a881534f949ab40a5926a030a033cea9014a019c117845a80cf57fc05285ab0152032487b83070d36019c1c540a9815202944c240a9abfe02942d58ea90d86042c00581bf1c5e0f6c26c40a581ba16ac25083b880bb388405340399cfe469a01ac0350072284402e808710762862043c03500722844502872f0dde021c949820e80bb017401a80c71192021c42581bb14310176063805d2722017498f8a19041e224c063869b274e1ffa02ed31f00ba031c381889b006a2814397815d040101765098a1923a202944484035806a284401cc05d018d00d601a8a17007200d450b80a914321bbc0638693142627bc34680a101d22812054c8d9018d00d606380a91432236450480a91432281c33280c7006a0e8405c4035818e02a450c93b10b2e282401a8125140a281c32b86650d6a08741118a0f09aa28340a891c310fa2214505887310b202dc9ca849702ae0acc929908319b1049633289dd0cae284c1398208816f284c05081f713dd00d60548a190cca277432b8a13018e1ad4503861f02aa00045018273141212e43818035016e15a426a90a507be159450540b7940a281c063891d09aa1b6c4e78a0d149206e46f68fed08623fc2054c0b70152058c0b28a130df21c5c00a858b024a52420b2c7170cb200520b1c041016d050638b8014818f031c08ad1b30229031e08a8a19018e28440a081450151050650c8a071436172c50741258cca0fac50c4115822a28240928a17140e12e498f85dd143504560a08a0b02c628445038115024a54c450b4163940e049450b8141263e058c50784bd143604942ee8a1682c7286c0928a170e521c7c332815d93ba01444f741419416286c3948a19018e1bdc50880870e3604e67568890824b059450d8a090282130c09c8125142505060a08a0b14124c7c50d87291432031c5088019141e281c1ef84b7139e247c4f7414194360504508815d14321984208415d940e05743778163014226ccb5c889082c7057439486ef0d1613a4509415d818e155c5088019141d050606391b3143104e650880c7143204e4a938a0a827328440638a190e0a28242b48a11140e283c09c9569141904e625b83e9018e286438285490e521bc409c86f110424e4a09cc46b0876365c0e64125942225bc5034115927a283a02ec0c71432281c306805d022a283ca9891b31415045646481ba80bb285c100944f141201745088a0707c2302c50240c78c1a02c205cc01513ba12e450186b50172284437883e1018e284c9c4866d0baa3c12063c84902d102e65019391142609cc35b80b910fe1b2c17e40bda9fe54ba05bca0f14120544503887f0aae224c10740a9804e029a052c2391409009e013867e810f152403c83ea80cf296c04340278c3e010200cc0190d7e009a01cc6630cc2005200cc019008100a6ae0862280330064052856b0bc9009e00c80a50bcd006600c802728ba134c08a84eb014a0eca013c3370033006401380a50b5e16c40148e6f02c500a638894890bf250ac32a803900524334af1800c8053016c8f683fe803300e405485b1003200a4130813912b500e605294570072019c36087410765019e05284cd007257fc2db9457223a009c2094039804e0294033942b0072019c05284cd28ae009c223942b08fe127c63c911d098a56246684067814a515c266911d004e019c23f8ddf088e127c30f8c79098a1ef2033c4cd004e4a7403386c6814b02dc331822d014a005205bc22d0081029633080a50bc21c9a052c661004e0294b60835f0bc502963308575008101962fe8626802b005411a4027ad5e0ce403285fb004e029494e80fd0c4e0fe405640a5804e515c34896af02ba02942d980e0814b0cec032c02728ae13342f586912d5e1a3ca2e80650ad616cc3248cce80cb009c2fd8065099a189c23a94570d2217ac344879d0a4a1eba032c0270f7a1334a2e94570bd6187c6ef80532b2e0982013c0010bf6019431086bf0bf60194a4c8627004e1d443b740278bf61a4403294990c4e009c06e90e323da115a013c5fb00ca189c3459499006a1a341d4802721c5019634585fb2d5e019431186bf0d220294205832d0ac633842d788f70bd5029605282cd00ca50ec0fa40a58bf6019431180b72ba246ac05281cb0d82081c1d940658d161a342fd861f017a169c05b84f500c902f63489149059902a6330871e80cf133430f86550906014c783405d80ba2842027c3ef090900260b6800904a9)))) (q (q (ReplayFast.packedGroup 6 0x44c0c680d2822708b47908019004a512c2d985af022636bc0d78d9d0a6e04c40ac84d916da5b6c9818df682b308b400080cb021602dc1d94131833e5b6c05d411380323c8494c810523d60d946fb4051a19215ac02880aa817b055461240ab80022e441bb8bcc80a3152405e80770ace044c9e08107053600040988377172a138c0ac813f0caa1c6c5ce8891111e20c49ab83d507be0834028868d015605a2028d13900020ddc49481070e5a0a6c05085f50eaa0cfc028953902d10146028870d074a0e8c34b84c927be11e20acc72d136208fa098c0770ace4f04083872d026226c407b4131820e159c5f784e301a602f403b811327821cb432a8c1704e604c46128a9d02ab0a545dc413181a61c043468bb901420d040c04113820e0a6c0c68c0f179a2fbc0ac817b014102f62a4829b017a06348648bcd181e2d5c2b38bef07c611ec9f7808a817b041c2b685670ad61524054811318662fbc271895b01a600045e6872d017a04c41ea90e082630a6ca4486290c42305c9c3821b0ea21b9c3708273082e1c940c540bd81a6301c07b813107aa0e6431080a10bf2305c05e93fc826312f4045883510221d5c21c82af0d75044e5f7829b180e2f345ef94f5014217ec0b340a98536031c1bb800117222e54083829b0152166c0b48051074a04c45c78a87039e06e47f982a3054e0a7c8008dfb22d63fa2054c16d000202a407b813f0e36137c4488899106220fc42c9357220253c42e983e503aa044c0f484bf241d04fe00086f71a921a4c0b440a9897a46b42e98d4910a617e441880a8826316648f990b304f253da08bc001018e319a083c10706ea00d4083837721922fea083c001172d04060d0877281271f2c17d407f8b7e5a92005c00b0b2e004a005c00b00271c343a1400b812601445dc8983020203dc10e8c071056002c10983b115ee2fec64a8b57153a013419180131aea2fbc2bc8193162225c2005c09313060054415805100020684080821d180e0ecc6418e8f0e760c4400581e72e2203f457b8bfb17462d5c54e804d00262fbc2b384ed1c965aec3d781dd0a2639fc31c807f040a388c2e8834d200d014610e898300a21c343a18597020e00043b241078dde2bac5378ae310ae206a028c00106ee2d044c1800106ee2e5c3968101047e1bbc02841018126005400081a1012a0ad205fca7715be2f7c59d80a119ae2c2a04ac33b14d5024e0048091806a15b48b7408d97be2a740518b5681172fbc9ab8bfa810b559c5e740718aae009200ec01d00021bbc0498095124e24ac39783410f0901ae0048034803b007449e8958803b01dc4ac90c911ea024c0488095006a085c0f087990fca24ac1c683410002249a00dc1010d1a05fa00bc39d1079002600b837900120074b24801a803b006c00b8379001205dc00b837900123c842a4801b0cbe01ac00e8c0d182a17bc012807117ba04fc8d98bec80e3005c00e8379001201c45db801b0cbe01ac54d91b3030e2fb444a8bf880e3005c1bc8009003a308c3948c0d1e4215248d980250db22fb200ec017003a0de40048bb10e5e009403591b3022e26c200ec06b002e0de400486f1004a00748d986a51755006e00d8ae5002e29bc1bc80091e4215240388ae30e5e021457791b30db22ba2042c01706f2130c004407180362b940358af5097a1b3c0c1406b802e0de4004893d00ed00764d783e3017d005e0b6801700360004570806b173a00745c8406b82da197c32c80b10011007600e8077127a000400486ef0aba47444488239171d00760008a8700362b840b680170ab2007400480b10df2198c38d80f7113221640c1401d8ab20004543801b15c205b400b86670cca2e845cd84bd0de2503c5c7401b800205b414d837500d646ec9b5808b02aa023493f801d0036032c064829103960214543406b85360dd40b680151e42000454381a900d6057403885650ad204c403b82171b7901ae1ba8107035205b41ba80151e4200040388569232e01dc2b2813100d64f8c5d084bd1b9901ae0b6800106ea005479080170ad22d8c32d829702da0054790856900e206a40008375125205b400b80151e422d8c8cb85650262370414f82a31b7e371413184430cc201dc1ba800127c601ac5d041a982da00547908565028506461e091a6831f1514743854083174a84854404d809a2ee20c2c6a10e1a22dc35185c28307156436e4131940604c454341818bea1b7a0bfd1f5076505ee339868b0cdd05e60bc82a3054e376a0bccdd9055e3e4a0b0c16101de4fec37641778e0e226a0b9c39529c105c615981b281b7067406d4169800255b2068c0d108e1058e000941282bb000449d41518cc638ea010cfe1004104ae7f08b6e81ef054c61040ed8122387a074c5ef07d22a42067c23f1679030e71f82a7213d02e627690cd0ac612343a3919f0a8101de05c8aed018630045e18077180e033c3328bff0bde03a401a80f70a9246cc5f283e30c22219441b80ed0a1503de03b8f21180d03a603b90c9180d033e03b8fc5180d01a6034861f16e902e603b8c07000202e45cc40c380ee301c32f800117322bb405cc3752192283a03bc077169a03a403b80b900022e641bc8a0f019e2ffc3468f3d180a2ebc17f872f00022e6454986ef17e606e439888810fde0c7c8848fa2817301dc3778bd50d1a30145d7872f0596) (q (ReplayFast.packedGroup 6 0x1c4433985f900f606bc0d3856716cd01261d8803f802a0dd40458035006e0a6c1d9803f045a069492580d5202e4e9201fc037002a05e41a8834f1c360abc8474037807e1b943718029006e006c14d8673065619c201fc03f002a0dd401a815f039600541ba80350092149c7c38050809300541bb801b00520a6c0058375006a43240248c2501ee00943398051022613d403b8913097a018c0a6909a80c7005414d82a7053e0d3483b8dd51c79012e14d8670809300541ba8035219200041d98199243208b40cd8b771c964e9201fc01506ea056c01a40378e3a3c82014c01b002a00a4151829f069a00fc01b80c322d6437201bc01b00520a7c00a834d007e0a6c3a88029002a00dc00d829f069a00fc824829b06ca00dc0149049020a2cac06282a3002a0d447d4820b00360a7c1a6803f04e60ddc000816b033a460401290f5182e109c388860321d214cc3924037803600a414f8015069a00fc1a88273054e0ddc14d8001061e320c7478e27075e0cf4b8880e301fa042c6f38db7006e04649a081971e42305c3888603035a014201bc029054e380c00a83751ba600dc0ed80491bf607a4745404980520a9c72d8e03002a0d446f3826f00c60dd400081212b7603ac0d88add029e14ac0f78e4d01d900fe14d8ffb031241e418791e680530a6c00a837506ee00a4037803f0186002c01a9181029a309201fc02900de0eac82440299c5200541ba829b000200d40248ec500523c8406d81a503463e6c8168f4103d6044407381db007e483a014c01506ea00d471480010052012c06580c90456040c4b4404b853638a40248ec5002a0ddc1b280890122012c8168f4103b62a72014c01b01ee00541bb895b06ea00d402880251c520a6c00583a500ce0e8c03b84bd2176041447492fd0771006e00080690536002c1d2801506ea00d4014826300e646fc0e2805127121c0c1d58101013a0124082801b00fa07241dc85b9277e50ba039c069002a0dd403a803480d301a400a8375006a00a414d8073219219ba039d1bf0d1600541bb8b57053600a40578c25181e0284888885d0fca01ca034c01500520ddc14d8069237e303c0578b570d160284888885d0fca1a4c612807380e62ee2034c29b00024e24034409183123fec00a829b00020ebcb36811a80d300541ba803500520ddc14d8263219202bca328c16805300541ba80350052198400a8377012230945dc839500d24f0432a81d1182d01a60148661002a0ddc0488c250caa305c139829b00a200042778b57177203941ca80a10bf60acc43c8069012a02b47608b6d011901a602884ef053600a4330801506ee2ee40488c250caa305c5ab80e5014217ec43c8ab300020acc1398bcd003247d41d5808901a2027403483a91346545a048c0290cc201d6028868d002a0ddc5ab8bb906820494050402980a20a6c03a81c511b200a203ac01506ee0a6c0008075184a002c1d18693052e1a3460b95af04d622e203ac01506ee2d5c0288019153a2f3403b807517de04ac5ef808d177212dc2c1881d120a11b41ea821080eb006403b8729002a0ddc5ab829b0f9e2f7c03a80a111f22ee2030c729123e51041cb4015813e018404887330012005408a85751e410056048872900c20a6c0008015174602a46ae8b950aa204e44d9409180022e94030829b00ce02440988140812300240008ba3226e00d2030c00100c2024c00480911749024e39980611e4200242b6811480c30a6c00080d300c21bdc3b2871b1122094c06940618536034c00a8093000202a4030876502d204fc38d88910dde5ae404cc68d0141024e14d80010116045c25e80d30dde2e3c39794db1681022e0048079a19200d2014d1bf0cc21c8437186e12792188401491ed0ea2098495983ff02ea5ad422491fd256901460288f2101520ddc54e80511e4202a41bb81070e5a0a6c049808b00f2070c1ea8c0f015e461a045c0511e4202a41bb808b043202ec612408b820e02a40288f2106ee2fbc27180ab00ee022c6079473106a218c23d8b568117014479080a9274a01dc1bb829b0002022c04c804d02e23fc415182a7053e3ffc6fc916b1fcd02660e9809901ea4ebc1b9408b86ee041c14d83d5011620bc3f280bd00160e3c5dc804d1f45024e0288f2101520ddc055810705362f7c0498bef029230940058219074a01dc9d281cf009a12dca7a901d01421a3426a414981520144790809301770ddc9e0810715722ee2049c0511e4202a41bb829b0002024c61280bb045a044c1968f750cfe263c55585391cfd024e276829b01520ddc0288f2117be0004005870d074a0e3cb4281cf177201345ab808d005e3a4c7d182a3053e024c3f540bb81520ddc0288f2100ee055408340a980a23c8406980a9020e0a6c098872d00021bbc3b2813f0efd02a6028829b1e4204c408b815d000200940ac8765047e12f405484ed00f2052426a91310c3e144a054c29b00a23c840988117004a056411f84bd00021d94083815d01522e542718167017605b41ea861f0a0a20d44088439055e0ab415390711902416a0b6cf21053637dc3e4816d150a2dda0b6c001056502ee790829b0ce200940b68df70a86396405d82a70c8642e20b6c3d50c3e141484287811069059e012800109aa029ca83820c82b301440ac415d853606340accf2101a504c614d80511e42) (ReplayFast.packedGroup 6 0x2401a90c900222f34000800517222f3c5a280a101be2e9a008c08100022d140088065004900465e6802500222e44011837715c9008e2fd862304ba07e40a840118d1a17ec377805d049e019431095e507aa2f3c54580611779002e12f804a800f154402440058002002c0d0801f00221d9400581a1003e0044002800729921c5c3778015018e2b944d880cf0d262c04a48401f914616c410e83ad190d004601180110016001c38680050076033400f88010196068401b94c9102e1bbc35685f91c8a0f54a488237004a1bec01f403b8046002c00380050e1a235c250801e8047004400581a1006e52d414d81a10e1a001400380110016292438b80ff0212041401d802316ce010412f825d007a1964302816f0246562c03a403d8082001c3868011000a033400f8105066a002c06581a1006e1aac12f82cf0c3e00f2020c0110016001406680cb034200dcb2386ac8077041419a80110bfe17e43c882c7002217e42ff8791020a0cd430d82ce806f054426882b48047017472b802104ba55c42869574800b0004008868d0bf6008c004870d00ba2d9c34d8243006a5abc0c280c90d461a8479e80d901061e440d380050361008e34d8d4900225abc01b80070e1a00ec00586070bf62d9c11e869b0d1a097478a8a490cea1c5c00a8141018e08fc79e867115ca1d9431084bd263a11cc23a90d71dd6008c6ca403b802200dc2fd869b0d1a002c12e87170ce2579201bc0110bf6002c01b869b1e2a113c34696af0e2e13e44708c891b4500de005844f00221a6cb5785fb0e1a1c5c376834701de1d44ab8821b1dae181c0c296450aee08ac041803680171c340088007014e000400585fb1e2a0e1c2dc91610dda596407793128017002c386803b0b6a402424d8a7080770044005801911de00ec1d283a30022002c00080b702ca010201dc21d0017000400880690076029c005825d034201b405385fd0c3a10a4035406d8e1a0044053800b04ba097c034803b0342103437683472ae2014400394c9004a3c34377885b10a6029c07794910df601b403b864f1362165c11485672cad01b662589b1188901a60038011014e3d9c38685fb1e2a32c400085b88077001c01d8001004a5324377806929221b4437d803f2a062e4a01fc03f18ad01a63778da50aa200fa029cd9d01e100ee005870d0002068434980110cc601a4036400b8022029ca26870d000e292474d91ed00f60d2c03c869300a6187c34b82b5083e00540058a6f15ca0eb401d810503ad01e60038011014e3d9c8f68cb129920004377807880f7001c00880a71ece47b465894c90dde01440008079818e083418a823e80eb14d42bb80d680e7097414082c680e30b041d9406f858a0eca008c011043202c2036c1291ad1004600080550022251c036800100aa31ac02a800719265242036c001000e015434d8d3900de01c40508bb10dde209443787310fde0b642d8806c80e301545a7406f800e000402a8c9300221a4c4a386ef29221bec60689b118c1007e2dc845e800f16ec037801f0e1a1d0c1d28257012e001c0e59346803f3bbc0d0806f00e2025c00f800700e650bcb6140738396032406e88b708b21b8cb5a40719f0e01c434981c10e1a3aaa038c0710d4e3dca038c06f09ea163c03883a5077211243568073000e072a039c3a500de163c3e883ab0c76191c164818c80e3087c3a186ad0dc601fa037c3070bf21de2032c66300e5016e02d80650e5e2eca032c0011a92524202dc07100ed014e029806f186e019400080510d1a1c348a581a1056a032c064833b0d8e307c08680ff05ea590402d8e39014e236405f405380de1a4c00080190c52188474d875123da1b9c37088cb0d2e01e402980750ee601cc20f8c0309a238d444681cb03ae0884537407581920ad2039c01515c901be03986210dc201ba039d1eb0d8e1a5c0818937001501be31486210dce3752032cbc90d265462031c3f300c90146386805100c60fd41fd868d09da000434b8411297e452c3b381a10d260ad419d86c7020a35a405994b103b2029c05f406988d21b1c34c87a880a313b4346806900c60fd4a5286630cc20fec05986190caa3a9402e914b00a101a603186190cc60fd41f9868d00de50bc0348d7880df0fd41f98e33134e1a5c09394bf0511018ea44830729121a3434c93c70d2e01bcae5800109da068415a80c9067601cc99580630c521b1c120810500e9018eb3e84ed0d1a1a5cae586630cc2018c03cc057296101d66b495b080e71324400406f8dc21cf4a4c800a80d31cfc0054063814e014600a80be8097362405340498aae2f9201fc9b117c900de08e958a803b0074911401b803a1d2200ac015053600049c4801a8053169c2814015802a0dd401a80510536000400d871109ea0c6c90a401b803600541bb8375053600040148037071e00d402481c501ee012c5dc8341007e13bc6ae8077004a19c433984bd0e1617e434d8b571be603cc05095af1c420d6426a8d8e809700541ba803500a2006c00a8375006a01240e283771772309401b800123ea160c43d926b1aba01dc39480f7110e009426e84bd1b060a8c35e4049803600541ba80790092009403b93c106ee03dc3528bb8809300541ba8035045a15ac3128050807f00541ba8051006900de00a8375011600d401b829b0052006c01f80490096))) (q (ReplayFast.packedGroup 6 0x4d429c91dd01b1001e8d9872d000e020a011d1b300d6070c7388567005e021404c83d50002023c3b0815f032a486427680310a72477401183ab126240240234031a366070c7388567005e021404c83d5000213b401880470e1a420c29e4047a4d60ecc18f80468063070c00084ed083e24c4620802307661c34018405187aa39c40428099002a03dc036809100c20144033872f1071016e8d980a4808f227c7a2882300d2016c4828064803f011c188802311410036029800d00fa007a016c4ed132d009e00a80928043000c03582190de2015404f8060800b24f40db80810432015403081b72782000402f83950dfe54fc002401d815a3b8c01f8021005a3e8200bc1470dfa004e3458094800b02bc03e80050162007487b84c70a0600d404b8055110e44e4009908100be025400b8713017201740408143004e3d3c2f08f1a812f131c03e88a2803b02c49c0808d00da001425480af00821cc448587a103ca04b400e90cd012d0076b00801c8163179c116806a800b084c2f380b10032000c002808d00da02bc254804b121502c6002806d015e014c02080f70092247c1ea867f003b01b4007805c800b001410980af00fa43dca2b85e70952131c41288870eae44e4009805f002e441c35e80f68027538402a400580d63bbc02f804d01ee001410980af00a6010403e807b2c02004c02e83a3074a138c03081b906821fcc7d181ef0fd61fb43e5879f108a1dc42478aa900da023489f843d0162078c05082d302fa04cc0978f8305ee08cc0718321003902c63b8843b09c644fc050869b0ea60254001870101d102be394872d000a015201fc593007d02b6228803e815716f401f40a98b4e00fa018c319075100ae0158030814f01347684071802a01c204fc72910b622c404f4011897a0042006c0a700ee02a400693c0815303dc030872f00ee26c4008400d8022113c07b8061008200345b6806a801b12f4397807d28123d14414831f064600d401e901719be070c0c2870d09da182400691dd115d029e04380a101ee01843978077002212f47e886b70d9619ec43e409f82e6000402f4099811a35b2026c00101160264029806100be0d0433a80870d2602542fa870d013e16ec0308693012a17d4020804d1f9d029600a803c813f210c3a1404f89da159c9fa40318062013a001c003181d0236001808c809b000c02640978006096204ac003182d024e0018f8a8123000c6034087800656ba042c0030835020e00186408103000c3ea407f8006268203ec00312b501ee001895480f3000c484407580062732038c003070501b60018bde80d3000c6884067800629da032c003159501860018bb880bf000c5d1405d80062fba02dc00317150166001892280ab000c612405380062d5a028c00315bd01060018a9c807b000c57b4029843201aa013c5530021008e0fe82ce8007000400140218b1a00fa007c3df0021001e9a3803e800b019c01f400380aa004401e8003003200142a480070042003a002c03d00aa000c331806b000a04ac007c051001700643318ccc800b00f402a8003000a008c0504005800a4ea402e4003807a01540018005001e009c00594910df6524425886d118e2316c87085f907aa3912005c003014200140058055007a17cc63883f50052009c38b80f701f6016a014c027005200242b58086805300140048717010e03dc94c84a929720192013c0550016001401e80110a92155c2a8802117ca02140148b94801f00149d1400b801600f402a80a704ba097c00481a1004e003c0434027807a000c02a800b00221354013855700ed009e00293a3298e52442588c712aba058c62686590ace12e4898400b80060014008800b000e4e8ca4884b10df60182005c00300aa001400585f90d51002e02a803d014e0104116825d04be002c31083ff0fb200ac2b581ab0a0614e40b0400b845a029c12f82c30ad6014a001c055007a5abc2fd805900be029c0058005008208b4013865900e20c7400140278bf60292005c25d0016003c013405f80b201540a2800500be0214032cba50df60f3a02fc055000a01640048011096215242a8802914464a6428187e3115a047cb6440298022154400486ef010e2a3c3fd8029157200fa02cc0590df6004403b85570e36225c3ab93fd02a501660a9803d00aa1bbc00880590a92155c0038021188a001425c85dd18d101660088059000a017c258806198b6145c626405f80b2015400285fb007a12c462d823707aa017c722842d18e2524202cc15300aa00f4004801100b217cc5b68a0f016a28a202cc05509aa12c40028b6118d231340b180590fc22a9c05185671dcd017638d88910dde5ae201ec05d00aa00f43b2405d800a12c40b4403d807a01aa02ac05517361bec008805d0e36223c448800518221ca43778ead21aa2f9c01f8583176101760028c110dde15742ab808700ee00a454a803f15722ec2001d1490005012e1f08010809312e4008403f8002022c5fd803f000a2ff437b87290116194442d889100221c6c2a88be2807f00145fe803f0022172c03b403f802200fc024800517fa1ca40458651028a043c5e9404980aa2fd201fc08b17f22fec02a803f17e9008e3318022807f006403b800517fa00fc25840418012021a01fc557002100f62b58112807710ac008403788660042012c3e30023) (q (ReplayFast.packedGroup 5 0x1e0058007095246cc0098077002203da009ca7d00d5002e00384a9003e004a003c023005646cc005800700060004035856703860f5423b8473003a077c26881a11092028434596bf079a052c6b085da803b46cc003802121f60fbc8d9809103860f5480b8007000600042768849014218243448249220a0072011c00b00461354009d1b3000e000c009804b00d9004e02680030106004a011c001065a02a439680070cfe0f5486691b30006306c04a87110071007e03581c307aa008c8d98083000e000c009c8490142306c009400b8016001c8d9806b202e070c1ea8003109202848758609004613b4000801d14fa024200ec003109202843788083003a216c458805f003e57ec02a4023a02e001c0e183d509da46cc0018849014243ac304869b003a02543968c1a803f017c030839500a9002e03581c307aa46cc0058007003e008c013804e803f46cc1ea8007000621240508e832692000400f872d183602541a38e76803f001c80b9481003d009e0038191202d008e00180950cd2306c0268082803f159c27680ab07a200fa005d1b300da01ac00591b3000e000c02591170782159c89891250076396c07c8eeb23660232005c00b005a001e003800b8ace01aa003ce4b00d613b48d9800700ae2db409d81c307e6002c00f861d0c3e30dc882802306ca032c066832b0d61008e00381c30c3e13b48d9805716da04ec1f9800b003e30dca2685670656009c6db8eed006e00ec77582e11db9007e12e8c890eba4624a26805901360314b57807f00f201d426c803f0142028c024843f1dbd002e5b68001009a002c02d4007a366007c003806b0ace1fdc0e19609007a04f4000804d00464644021817f0111008ea1581af07624e2404e401f803e393c035401fa366002401a81c307e6159c00384ed004600bc37295ef003e03e4b238050803f001c8d98009006a159c01796570f1a128c27681c307e61b94af78023027604f400081af044a08ac9b8801f0d4e06842e1401f87e638ac463933100660a3400f94fc805f46cc0038009006a159c01181c307e61fdc09d813d09da441401781af044a08ac1958031094e38ac070803311b64cc4a7e88a1062201ca018c1c30ace13b484191bc805f001c00480350ace070c1f9813b027a464401784a70a8a451c10d402f8ace1fdc88291b30046070c1f984ed031e38ac0198015007a159c3fb81ed2c8e569c311806f057a35842bf824c804708b494c81c7044e06ba003c119000213b4031800707ea393c0ab95bb268204dc8fb80dd21321202003c0630002023c90c84ed00b6591c035856702be1d840e080a7000e008c53e96010a2a) (ReplayFast.packedGroup 3 0x8b000e000435a8003001a002a001c06100aa4f0404f400181ee000c34580f701420184026805500a64f040004003800a4f0404a8003001e0022001c09501ee013402a8729000a093c76a8002801f03dc02e8053009a01549e0801921c601dc020843b002e4e4c056882100da003ca2140098142021c0f94001800223c402f4005802a00f407b8009006a029c00193c1009a020c02e8025002215249d28005045a179428480a8802303dc00480a7000600940268083284e014c06090e1008a094427284e700f6006c3ee80708017001c9e0800b00c21cbc02680f7062a01b2005c02900ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41626 : (runProg 6 (evenMask 217) (s41626,get4 s41626 0) p41626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h94 h96 h100 h107 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s41626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7351 u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z4782 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1761 u100 100),(R (R Z5398 u26 26) u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2544 121),Z6787,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z181,Z3829,Z7552,Z181⟩,⟨Z944,(R (R Z4927 u78 78) u86 86),Z944,Z944⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5527 u93 93) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u119 Z2757 119),Z6903,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4092 u78 78),Z7784,(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5097,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5735,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,(R Z4472 u100 100),Z557,Z557⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5290 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2318 u46 46),(R Z6341 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3415,Z7185,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7393 u52 52),(R u65 Z25 65)⟩,⟨(R Z783 u32 32),Z4802,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1819,(R (R Z5415 u26 26) u90 90),Z1819,Z1819⟩,⟨(R (R Z2607 u118 118) u122 122),Z6812,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z247,Z3874,Z7605,Z247⟩,⟨Z973,(R (R Z4954 u78 78) u100 100),Z973,Z973⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5576 u93 93),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2865 119),Z6928,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4232 u86 86),Z7820,(R u65 Z424 65)⟩,⟨Z1186,Z5146,Z1186,Z1186⟩,⟨(R u107 Z2219 107),Z5779,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7076,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z585,Z4548,Z585,Z585⟩,⟨(R u96 Z1586 96),(R (R Z5324 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2425,(R Z6695 u52 52),Z2425,Z2425⟩,⟨Z3458,Z7234,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7466 u52 52),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z4846 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5454,Z1893,Z1893⟩,⟨Z2647,Z6856,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z316 7),Z3980,Z7637,(R u7 Z316 7)⟩,⟨Z1009,(R Z5019 u78 78),Z1009,Z1009⟩,⟨Z2052,(R Z5669 u100 100),Z2052,Z2052⟩,⟨(R u119 Z2911 119),Z6962,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4286 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2238 107),Z5837,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u119 Z3257 119),(R Z7105 u52 52),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z620,Z4676,Z620,Z620⟩,⟨(R u65 Z1689 65),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z6735,Z2443,Z2443⟩,⟨Z3517,(R Z7281 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,Z7504,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u86 86) u90 90),Z4886,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1924,Z5488,Z1924,Z1924⟩,⟨Z2703,Z6884,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z333 71),Z4030,Z7706,(R u71 Z333 71)⟩,⟨Z1047,(R (R Z5073 u26 26) u90 90),Z1047,Z1047⟩,⟨Z2083,(R Z5695 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7023,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4311 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,(R Z5221 u86 86),Z1384,Z1384⟩,⟨(R Z2265 u43 43),Z6031,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4754 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5372 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2498,Z6758,Z2498,Z2498⟩,⟨Z3585,Z7311,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7368 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R (R Z4788 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5402 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6795,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z190 u100 100),Z3837,(R Z7562 u52 52),(R Z190 u100 100)⟩,⟨Z950,(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),Z950,Z950⟩,⟨(R u7 Z1984 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6909,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4116 u78 78),Z7791,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z5111 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5742,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3048 121),Z7060,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4484 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1469 u30 30),(R Z5308 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,Z6465,Z2334,Z2334⟩,⟨Z3427,Z7197,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7417,(R u65 Z29 65)⟩,⟨(R u96 Z794 96),Z4808,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1825,(R Z5424 u93 93),Z1825,Z1825⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6816 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3878,(R Z7610 u52 52),Z270⟩,⟨(R u28 Z981 28),(R (R Z4975 u78 78) u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R Z5655 u100 100),Z2030,Z2030⟩,⟨(R u119 Z2872 119),Z6934,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u26 26) u90 90),Z7833,(R u65 Z431 65)⟩,⟨(R Z1204 u32 32),Z5155,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2223 107),Z5785,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7080 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z594,Z4576,Z594,Z594⟩,⟨(R Z1605 u93 93),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3472,(R Z7246 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,Z7476,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4852,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨Z2655,(R Z6861 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3988 u26 26) u90 90),Z7661,(R u71 Z320 71)⟩,⟨(R Z1018 u92 92),(R Z5050 u78 78),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2059,(R Z5681 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2933 57),Z6977,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4292 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1341,(R (R (R Z5198 u26 26) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨Z638,Z4692,Z638,Z638⟩,⟨(R u65 Z1698 65),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6741,Z2454,Z2454⟩,⟨Z3524,(R Z7288 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R Z7510 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z915 u86 86) u90 90),Z4893,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1937,Z5493,Z1937,Z1937⟩,⟨(R Z2713 u100 100),Z6888,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R Z7716 u52 52),(R u7 Z337 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5078 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2100 57),(R Z5699 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z7028,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4330,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1388 u92 92),(R (R Z5248 u86 86) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2274 107),Z6077,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4762,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5377 u26 26) u90 90),Z1729,Z1729⟩,⟨(R Z2505 u128 128),Z6764,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3593,(R Z7318 u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,Z7379,(R u1 Z16 1)⟩,⟨Z754,(R (R Z4793 u26 26) u90 90),Z754,Z754⟩,⟨Z1777,(R (R Z5407 u26 26) u90 90),Z1777,Z1777⟩,⟨(R (R Z2581 u52 52) u54 54),Z6801,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,Z7581,(R u7 (R u1 Z195 1) 7)⟩,⟨Z964,(R (R (R Z4944 u26 26) u78 78) u90 90),Z964,Z964⟩,⟨(R u7 Z1995 7),(R Z5549 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2855 119),Z6918,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u26 26) u90 90),Z7803,(R u1 Z389 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5128 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7064,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4494 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1564,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1564,Z1564⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6485 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z7431,(R u65 Z33 65)⟩,⟨(R Z806 u78 78),(R Z4820 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1833,(R Z5444 u100 100),Z1833,Z1833⟩,⟨(R Z2637 u52 52),Z6832,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3882,Z7618,(R (R Z297 u78 78) u86 86)⟩,⟨(R Z993 u52 52),(R (R Z4995 u78 78) u100 100),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2035,(R Z5659 u100 100),Z2035,Z2035⟩,⟨(R u119 Z2876 119),Z6940,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z453,(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z7844 u52 52),Z453⟩,⟨Z1215,Z5172,Z1215,Z1215⟩,⟨(R u107 Z2228 107),Z5817,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7087,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4632,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u107 Z2433 107),Z6723,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3495,(R Z7263 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7484 u52 52),(R u65 Z66 65)⟩,⟨Z871,Z4861,Z871,Z871⟩,⟨Z1905,Z5466,Z1905,Z1905⟩,⟨Z2659,(R Z6867 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),(R Z4004 u100 100),Z7674,(R u71 Z325 71)⟩,⟨(R Z1022 u92 92),(R (R Z5061 u86 86) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2072,(R Z5685 u100 100),Z2072,Z2072⟩,⟨(R u57 Z2940 57),Z6987,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4302 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 Z1349 28),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2256,Z5866,Z2256,Z2256⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4736 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5363 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6745,Z2472,Z2472⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3801,Z7518,Z161⟩,⟨Z924,(R Z4906 u78 78),Z924,Z924⟩,⟨(R (R Z1950 u46 46) u54 54),Z5502,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2717 u100 100),Z6893,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4056 u78 78) u86 86),(R Z7721 u52 52),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5083 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z5705 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7038,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,Z4344,Z548,Z548⟩,⟨(R Z1392 u92 92),(R (R Z5255 u86 86) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z6169,Z2281,Z2281⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4769 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5381 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6768,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z7328,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7385,(R u65 Z20 65)⟩,⟨Z773,(R (R Z4797 u26 26) u90 90),Z773,Z773⟩,⟨(R Z1791 u43 43),(R (R Z5411 u26 26) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2589,Z6807,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7599,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R (R (R Z4948 u26 26) u78 78) u90 90),Z969,Z969⟩,⟨(R u71 Z2012 71),(R Z5566 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2860 119),Z6924,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4192 u26 26) u86 86) u90 90),(R Z7813 u52 52),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5134 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5768,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u28 Z3081 28),Z7071,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z577,(R Z4512 u100 100),Z577,Z577⟩,⟨(R Z1578 u32 32),(R (R Z5320 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2403,Z6579,Z2403,Z2403⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,Z7456,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z4841 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u52 52),(R Z5449 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2643,(R Z6837 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3910 u26 26) u90 90),Z7623,(R u7 Z306 7)⟩,⟨Z1002,(R (R Z4999 u78 78) u100 100),Z1002,Z1002⟩,⟨Z2042,(R Z5665 u100 100),Z2042,Z2042⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6953,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4276 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1227,Z5182,Z1227,Z1227⟩,⟨(R u107 Z2234 107),Z5824,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3234 u64 64),Z7091,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z609,Z4652,Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z6731,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7272,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7496,(R u65 Z70 65)⟩,⟨Z887,Z4866,Z887,Z887⟩,⟨Z1920,Z5471,Z1920,Z1920⟩,⟨Z2696,Z6874,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R Z7683 u52 52),(R u71 Z329 71)⟩,⟨Z1032,(R Z5067 u86 86),Z1032,Z1032⟩,⟨(R Z2079 u100 100),(R Z5690 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z7010,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,(R (R Z4307 u26 26) u90 90),Z522,Z522⟩,⟨Z1367,(R (R (R Z5207 u26 26) u86 86) u90 90),Z1367,Z1367⟩,⟨Z2260,Z5981,Z2260,Z2260⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4749 u78 78),Z657,Z657⟩,⟨Z1717,(R (R Z5368 u26 26) u90 90),Z1717,Z1717⟩,⟨(R (R Z2480 u46 46) u64 64),Z6751,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3575,Z7302,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3823,(R Z7537 u52 52),Z165⟩,⟨Z940,(R Z4920 u78 78),Z940,Z940⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5522 u93 93) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2740 u54 54) u55 55),Z6897,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4064 u78 78),(R Z7774 u52 52),(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5087 u26 26) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5715,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3020 57),Z7047,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,(R (R Z4376 u93 93) u100 100),Z553,Z553⟩,⟨(R u28 Z1404 28),(R Z5271 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2295,Z6271,Z2295,Z2295⟩,⟨Z3388,Z7177,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z4777 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5394 u26 26) u90 90),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6775,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7339,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7363,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R (R Z4784 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u100 100),(R (R Z5399 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2547 121),(R Z6791 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z184,Z3830,Z7553,Z184⟩,⟨Z945,(R (R Z4931 u78 78) u86 86),Z945,Z945⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5528 u93 93) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u119 Z2758 119),Z6904,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4096 u78 78),(R Z7785 u52 52),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5098,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R u121 Z3045 121),Z7055,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4473 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),(R Z5292 u86 86),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨(R Z2319 u46 46),Z6429,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3422,(R Z7186 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7398,(R u65 Z26 65)⟩,⟨(R Z784 u32 32),Z4803,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1820,(R (R Z5416 u26 26) u90 90),Z1820,Z1820⟩,⟨(R (R Z2608 u118 118) u122 122),Z6813,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z267,Z3875,Z7606,Z267⟩,⟨(R u28 Z975 28),(R Z4959 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2021 71),(R Z5582 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2866 119),(R Z6930 u52 52),(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4248 u86 86),Z7823,(R u65 Z427 65)⟩,⟨Z1195,Z5149,Z1195,Z1195⟩,⟨(R u107 Z2220 107),Z5781,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7077,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z587,Z4560,Z587,Z587⟩,⟨(R u96 Z1588 96),(R (R Z5325 u26 26) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2426 u43 43),Z6713,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,(R Z7236 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7468,(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z4847 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5456,Z1894,Z1894⟩,⟨Z2649,Z6857,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),(R Z3982 u86 86),Z7639,(R u7 Z317 7)⟩,⟨Z1012,(R Z5020 u78 78),Z1012,Z1012⟩,⟨Z2053,(R Z5670 u100 100),Z2053,Z2053⟩,⟨(R u119 Z2914 119),Z6965,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4287 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2239 107),Z5838,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7107,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4680,Z621,Z621⟩,⟨(R u65 Z1692 65),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),Z6736,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,Z7283,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,Z7506,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u86 86) u90 90),Z4887,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1925,Z5490,Z1925,Z1925⟩,⟨Z2705,Z6885,Z2705,Z2705⟩⟩,⟨⟨Z334,Z4032,Z7707,Z334⟩,⟨Z1049,(R (R (R Z5074 u26 26) u90 90) u93 93),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z5696 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7024,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,(R (R Z4312 u26 26) u90 90),Z531,Z531⟩,⟨Z1385,(R (R Z5224 u86 86) u93 93),Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6041,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4756 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5374 u26 26) u90 90),Z1726,Z1726⟩,⟨(R (R Z2501 u110 110) u128 128),Z6759,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3586,Z7313,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7371,(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R (R Z4789 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,(R (R Z5404 u26 26) u90 90),Z1766,Z1766⟩,⟨Z2556,Z6798,Z2556,Z2556⟩⟩,⟨⟨(R Z191 u100 100),Z3839,Z7572,(R Z191 u100 100)⟩,⟨Z952,(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),Z952,Z952⟩,⟨(R u7 Z1986 7),(R Z5536 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2852 119),Z6911,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4120 u78 78),Z7798,(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5113 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u46 46),Z5745,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3055 121),Z7061,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4487 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1470 u30 30),(R Z5310 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z6469,Z2336,Z2336⟩,⟨Z3428,(R Z7200 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7420,(R u65 Z30 65)⟩,⟨(R u96 Z801 96),Z4810,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1827,(R Z5427 u93 93),Z1827,Z1827⟩,⟨Z2613,Z6818,Z2613,Z2613⟩⟩,⟨⟨Z286,Z3879,Z7612,Z286⟩,⟨Z982,(R (R Z4991 u78 78) u100 100),Z982,Z982⟩,⟨Z2031,(R Z5656 u100 100),Z2031,Z2031⟩,⟨(R u119 Z2873 119),Z6937,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z436,(R (R (R Z4259 u26 26) u90 90) u93 93),Z7834,Z436⟩,⟨Z1205,Z5156,Z1205,Z1205⟩,⟨(R u107 Z2224 107),Z5786,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7082,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z595 u92 92),Z4588,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3473,Z7259,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R Z7477 u52 52),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4853,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5461,Z1900,Z1900⟩,⟨(R u119 Z2656 119),Z6863,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 Z321 71),Z3990,(R Z7665 u52 52),(R u71 Z321 71)⟩,⟨Z1019,(R Z5054 u78 78),Z1019,Z1019⟩,⟨Z2064,(R Z5682 u100 100),Z2064,Z2064⟩,⟨(R u57 Z2935 57),Z6978,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z493,(R (R Z4294 u26 26) u90 90),Z493,Z493⟩,⟨(R u28 Z1343 28),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2253,Z5850,Z2253,Z2253⟩,⟨Z3321,Z7124,Z3321,Z3321⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4720,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1700 65),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6742,Z2459,Z2459⟩,⟨Z3531,Z7293,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,Z7514,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u86 86) u90 90),Z4897,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5494,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2714,Z6889,Z2714,Z2714⟩⟩,⟨⟨(R u7 Z338 7),Z4046,Z7718,(R u7 Z338 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5080 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2102 57),(R Z5700 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z7029 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,Z4332,Z540,Z540⟩,⟨(R Z1389 u92 92),(R (R Z5251 u86 86) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2275 107),Z6079,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3375,Z7164,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4766,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R (R Z5378 u26 26) u90 90),Z1731,Z1731⟩,⟨(R (R Z2506 u110 110) u128 128),Z6765,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3594,Z7320,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3658,(R Z7381 u52 52),(R u1 Z17 1)⟩,⟨Z758,(R (R Z4794 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1787 u43 43),(R (R Z5408 u26 26) u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6802,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,Z7582,(R u7 (R u1 Z205 1) 7)⟩,⟨Z966,(R (R (R Z4945 u26 26) u78 78) u90 90),Z966,Z966⟩,⟨(R Z1998 u55 55),(R Z5560 u93 93),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2856 119),Z6919,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4143 u100 100),(R Z7806 u52 52),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5130 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5751,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z7068,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,(R Z4500 u100 100),Z573,Z573⟩,⟨Z1565,(R (R Z5316 u26 26) u90 90),Z1565,Z1565⟩,⟨(R (R Z2346 u110 110) u125 125),Z6509,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3445,Z7216,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7438,(R u65 Z34 65)⟩,⟨Z811,(R Z4822 u93 93),Z811,Z811⟩,⟨Z1836,(R Z5446 u100 100),Z1836,Z1836⟩,⟨(R (R Z2638 u52 52) u55 55),Z6833,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3883,Z7619,(R (R Z298 u78 78) u86 86)⟩,⟨Z997,(R (R Z4996 u78 78) u100 100),Z997,Z997⟩,⟨Z2036,(R Z5660 u100 100),Z2036,Z2036⟩,⟨(R u119 Z2877 119),Z6941,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z458,(R (R (R Z4268 u26 26) u90 90) u100 100),Z458,Z458⟩,⟨(R u96 Z1217 96),Z5176,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2230 107),Z5818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,Z7088,Z3211,Z3211⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R (R Z5335 u26 26) u90 90) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2434 107),Z6725,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7490,(R u65 Z67 65)⟩,⟨Z877,Z4862,Z877,Z877⟩,⟨Z1911,Z5468,Z1911,Z1911⟩,⟨Z2663,Z6869,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z4010,Z7675,(R u71 Z326 71)⟩,⟨Z1023,(R Z5063 u86 86),Z1023,Z1023⟩,⟨Z2076,(R Z5687 u100 100),Z2076,Z2076⟩,⟨(R u57 Z2941 57),Z6988,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4304 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1352,(R (R (R Z5204 u26 26) u86 86) u90 90),Z1352,Z1352⟩,⟨Z2257,Z5867,Z2257,Z2257⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4739 u78 78) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1706,(R (R Z5365 u26 26) u90 90),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6746 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3547,Z7299,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3803,(R Z7520 u52 52),Z162⟩,⟨Z926,(R (R Z4907 u78 78) u93 93),Z926,Z926⟩,⟨Z1951,Z5503,Z1951,Z1951⟩,⟨(R Z2718 u100 100),Z6894,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4058 u26 26) u78 78) u90 90),(R Z7725 u52 52),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5084 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5706 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7041,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z549 28),Z4346,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1393,(R (R Z5256 u86 86) u100 100),Z1393,Z1393⟩,⟨Z2284,Z6245,Z2284,Z2284⟩,⟨Z3384,Z7174,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4772 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R Z5390 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u57 Z2515 57),Z6770,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z7330 u52 52),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7386 u52 52),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R (R Z4798 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u107 Z1805 107),(R (R Z5412 u26 26) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2590,Z6809,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,Z7600,(R u71 (R u65 Z231 65) 71)⟩,⟨Z970,(R (R (R Z4949 u26 26) u78 78) u90 90),Z970,Z970⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5569 u93 93),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2862 119),Z6925,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4205 u86 86) u100 100),(R Z7815 u52 52),(R u65 Z418 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5136 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5772,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7073,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨Z1579,(R (R Z5321 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2404,(R Z6593 u52 52),Z2404,Z2404⟩,⟨Z3452,(R Z7225 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7457,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4842 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5450 u100 100),Z1871,Z1871⟩,⟨(R u119 Z2644 119),Z6850,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3927 u100 100),(R Z7625 u52 52),(R u7 Z309 7)⟩,⟨Z1003,(R (R Z5000 u78 78) u100 100),Z1003,Z1003⟩,⟨Z2044,(R Z5666 u100 100),Z2044,Z2044⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z6954,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4282 u26 26) u90 90),Z470,Z470⟩,⟨(R u96 Z1228 96),Z5188,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2235 107),Z5831,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u119 Z3254 119),Z7092,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z611,Z4668,Z611,Z611⟩,⟨(R u1 Z1672 1),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2439 107),Z6732,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7497,(R u65 Z71 65)⟩,⟨(R Z888 u26 26),Z4867,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1921,Z5472,Z1921,Z1921⟩,⟨Z2697,(R Z6876 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z330 71),Z4023,Z7699,(R u71 Z330 71)⟩,⟨Z1038,(R Z5068 u86 86),Z1038,Z1038⟩,⟨Z2080,(R Z5691 u100 100),Z2080,Z2080⟩,⟨(R u57 Z2946 57),Z7016,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4308 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1378,(R Z5212 u86 86),Z1378,Z1378⟩,⟨Z2261,Z6005,Z2261,Z2261⟩,⟨Z3351,Z7152,Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z4751 u86 86),Z663,Z663⟩,⟨Z1718,(R (R Z5369 u26 26) u90 90),Z1718,Z1718⟩,⟨Z2485,Z6753,Z2485,Z2485⟩,⟨Z3581,Z7303,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z166,Z3826,Z7540,Z166⟩,⟨Z941,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z941,Z941⟩,⟨(R Z1972 u110 110),(R (R Z5524 u93 93) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6898,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4076 u78 78) u100 100),Z7776,(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5088 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z5716,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7048,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4400 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1414 28),(R Z5275 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2310,Z6301,Z2310,Z2310⟩,⟨Z3390,Z7181,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4778 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5395 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R Z6777 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7346,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7364,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z5400 u26 26) u90 90),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6793,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z188,Z3831,Z7557,Z188⟩,⟨Z947,(R (R Z4936 u78 78) u86 86),Z947,Z947⟩,⟨Z1977,(R (R Z5529 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u119 Z2761 119),Z6905,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4108 u78 78),Z7787,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5101,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z5738,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3046 121),Z7056,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4475 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1461,(R Z5295 u86 86),Z1461,Z1461⟩,⟨(R Z2320 u46 46),(R Z6443 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,Z7400,(R u65 Z27 65)⟩,⟨(R u96 Z790 96),Z4806,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1822,(R (R Z5417 u26 26) u90 90),Z1822,Z1822⟩,⟨(R Z2610 u122 122),Z6814,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z268,Z3876,Z7607,Z268⟩,⟨Z976,(R Z4963 u78 78),Z976,Z976⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5586 u93 93),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2868 119),Z6932,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4254 u26 26) u90 90),(R Z7825 u52 52),(R u65 Z428 65)⟩,⟨Z1198,Z5150,Z1198,Z1198⟩,⟨(R u107 Z2221 107),Z5782,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7078,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z590,Z4568,Z590,Z590⟩,⟨(R u96 Z1589 96),(R (R Z5326 u26 26) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2427 u43 43),Z6715,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,Z7242,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7474,(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4848 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R u119 Z2651 119),Z6858,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3984 u86 86),(R Z7641 u52 52),(R u71 Z318 71)⟩,⟨Z1015,(R Z5036 u78 78),Z1015,Z1015⟩,⟨Z2055,(R Z5671 u100 100),Z2055,Z2055⟩,⟨Z2923,(R Z6969 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4288 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2240 107),Z5842,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨Z623,Z4684,Z623,Z623⟩,⟨(R u65 Z1694 65),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),Z6737,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,Z7284,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,Z7507,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u86 86),Z4891,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1928,Z5491,Z1928,Z1928⟩,⟨Z2707,Z6886,Z2707,Z2707⟩⟩,⟨⟨(R u7 Z335 7),Z4036,Z7712,(R u7 Z335 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5076 u26 26) u90 90) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),(R Z5697 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R Z7025 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4322 u100 100),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1386,(R (R Z5229 u86 86) u93 93),Z1386,Z1386⟩,⟨(R u107 Z2271 107),Z6045,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,Z7159,Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4758,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1727,(R (R Z5375 u26 26) u90 90),Z1727,Z1727⟩,⟨(R (R Z2503 u110 110) u128 128),Z6760,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7375 u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z4791 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R (R Z5405 u26 26) u90 90),Z1768,Z1768⟩,⟨Z2560,Z6799,Z2560,Z2560⟩⟩,⟨⟨(R Z192 u100 100),Z3854,(R Z7576 u52 52),(R Z192 u100 100)⟩,⟨Z956,(R (R (R Z4941 u26 26) u78 78) u90 90),Z956,Z956⟩,⟨(R u7 Z1990 7),(R Z5538 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2853 119),Z6912,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z386,(R Z4124 u86 86),Z7799,Z386⟩,⟨(R u71 Z1161 71),(R Z5114 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5746,Z2166,Z2166⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7062,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z564,(R Z4488 u100 100),Z564,Z564⟩,⟨(R Z1472 u30 30),(R Z5312 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6471,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7421 u52 52),(R u65 Z31 65)⟩,⟨(R u96 Z803 96),Z4811,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1829,(R Z5428 u93 93),Z1829,Z1829⟩,⟨(R (R Z2634 u52 52) u55 55),Z6823,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3880,Z7613,(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 Z984 28),(R (R Z4992 u78 78) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2032,(R Z5657 u100 100),Z2032,Z2032⟩,⟨(R u119 Z2874 119),Z6938,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z440,(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z7835 u52 52),Z440⟩,⟨(R Z1207 u32 32),Z5170,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2225 107),Z5787,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7083,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z596 u92 92),Z4624,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3489,Z7260,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7479,(R u65 Z64 65)⟩,⟨Z859,Z4856,Z859,Z859⟩,⟨Z1902,Z5463,Z1902,Z1902⟩,⟨(R u119 Z2657 119),Z6864,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z322 71),Z3992,Z7667,(R u71 Z322 71)⟩,⟨(R Z1020 u92 92),(R (R (R Z5057 u26 26) u86 86) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2070,(R Z5683 u100 100),Z2070,Z2070⟩,⟨(R u57 Z2938 57),(R Z6980 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z499,(R (R Z4298 u26 26) u90 90),Z499,Z499⟩,⟨(R u28 Z1346 28),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z5851,Z2254,Z2254⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R Z647 u78 78),Z4724,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6743,Z2461,Z2461⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,Z7516,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4904 u78 78) u86 86),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z5496,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2715 u100 100),Z6890,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u7 Z339 7),Z4048,Z7719,(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5081 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5703 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7032 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z546,Z4338,Z546,Z546⟩,⟨(R Z1390 u92 92),(R (R Z5253 u86 86) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u107 Z2278 107),Z6081,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3376,(R Z7165 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),Z4767,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R (R Z5379 u26 26) u90 90),Z1734,Z1734⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3595,Z7324,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7383,(R u1 Z18 1)⟩,⟨Z762,(R (R Z4795 u26 26) u90 90),Z762,Z762⟩,⟨Z1788,(R (R Z5409 u26 26) u90 90),Z1788,Z1788⟩,⟨(R Z2585 u54 54),Z6803,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z7584,(R u7 (R u1 Z206 1) 7)⟩,⟨Z967,(R (R (R Z4946 u26 26) u78 78) u90 90),Z967,Z967⟩,⟨(R u71 Z2007 71),(R Z5564 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2858 119),Z6920,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u1 Z398 1),Z4168,Z7808,(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5131 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5766,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7069,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z574,(R Z4508 u100 100),Z574,Z574⟩,⟨Z1566,(R (R Z5317 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2347 u125 125),Z6511,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3712,(R Z7442 u52 52),Z35⟩,⟨(R u1 Z814 1),(R Z4838 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),(R Z5447 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u119 Z2640 119),Z6834,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z302 7),Z3884,Z7620,(R u7 Z302 7)⟩,⟨Z999,(R (R Z4997 u78 78) u100 100),Z999,Z999⟩,⟨Z2038,(R Z5661 u100 100),Z2038,Z2038⟩,⟨Z2878,(R Z6944 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4272 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1225 96),Z5177,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2232 107),Z5820,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7089,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z602,Z4640,Z602,Z602⟩,⟨Z1659,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1659,Z1659⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7494,(R u65 Z68 65)⟩,⟨Z883,Z4864,Z883,Z883⟩,⟨Z1914,Z5469,Z1914,Z1914⟩,⟨Z2693,Z6870,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z327 71),Z4020,(R Z7676 u52 52),(R u71 Z327 71)⟩,⟨Z1025,(R Z5065 u86 86),Z1025,Z1025⟩,⟨(R Z2077 u100 100),(R Z5688 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2942 57),(R Z6990 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4305 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1358,(R (R (R Z5205 u26 26) u86 86) u90 90),Z1358,Z1358⟩,⟨Z2258,Z5870,Z2258,Z2258⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩,⟨⟨Z653,(R Z4741 u78 78),Z653,Z653⟩,⟨Z1712,(R (R Z5366 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z6748,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3548,Z7300,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z163,Z3805,Z7533,Z163⟩,⟨Z935,(R Z4917 u78 78),Z935,Z935⟩,⟨Z1957,Z5507,Z1957,Z1957⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4059 u26 26) u78 78) u90 90),(R Z7728 u52 52),(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5085 u26 26) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5707 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3018,Z7045,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨(R u28 Z1402 28),(R Z5258 u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2287,Z6249,Z2287,Z2287⟩,⟨Z3385,Z7175,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4773 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5391 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7336,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7388,(R u65 Z22 65)⟩,⟨Z780,(R Z4799 u93 93),Z780,Z780⟩,⟨(R u107 Z1808 107),(R (R Z5413 u26 26) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2596,Z6810,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,Z7601,(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,(R (R (R Z4950 u26 26) u78 78) u90 90),Z971,Z971⟩,⟨(R u71 Z2016 71),(R Z5573 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2863 119),Z6926,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4208 u86 86) u100 100),Z7818,(R u65 Z421 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5138,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u107 Z2216 107),Z5777,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3105,Z7074,Z3105,Z3105⟩⟩,⟨⟨Z581,Z4524,Z581,Z581⟩,⟨(R u96 Z1584 96),(R (R Z5322 u26 26) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2415,Z6673,Z2415,Z2415⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7458,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4843 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5451 u100 100),Z1876,Z1876⟩,⟨(R u119 Z2645 119),Z6851,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3976 u78 78),(R Z7628 u52 52),(R u7 Z314 7)⟩,⟨Z1006,(R Z5005 u78 78),Z1006,Z1006⟩,⟨Z2047,(R Z5667 u100 100),Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6955,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4284 u26 26) u90 90),Z481,Z481⟩,⟨(R Z1231 u86 86),Z5190,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2236 107),Z5832,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u119 Z3255 119),Z7101,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z615,Z4672,Z615,Z615⟩,⟨(R u1 Z1675 1),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2440 107),Z6733,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3775,Z7498,Z87⟩,⟨Z894,Z4877,Z894,Z894⟩,⟨Z1922,Z5483,Z1922,Z1922⟩,⟨Z2699,(R Z6879 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R u71 Z331 71),Z4024,(R Z7703 u52 52),(R u71 Z331 71)⟩,⟨Z1041,(R Z5069 u86 86),Z1041,Z1041⟩,⟨(R Z2081 u100 100),(R Z5693 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7020 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,(R (R Z4309 u26 26) u90 90),Z525,Z525⟩,⟨Z1379,(R Z5219 u86 86),Z1379,Z1379⟩,⟨Z2262,Z6007,Z2262,Z2262⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4752 u26 26) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1720,(R (R Z5370 u26 26) u90 90),Z1720,Z1720⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,⟨Z3582,Z7304,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z178,Z3827,Z7541,Z178⟩,⟨Z942,(R (R (R Z4925 u78 78) u86 86) u100 100),Z942,Z942⟩,⟨(R Z1973 u118 118),(R (R Z5525 u93 93) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z6899 u52 52),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4080 u78 78),Z7782,(R u71 Z363 71)⟩,⟨Z1129,(R Z5090 u100 100),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z7049,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z555,(R Z4408 u93 93),Z555,Z555⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R Z5276 u86 86),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z2313,Z6325,Z2313,Z2313⟩,⟨Z3412,Z7182,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R Z4780 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u100 100),(R (R Z5396 u26 26) u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2541 121),Z6779,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7347,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7366,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),(R (R Z5401 u26 26) u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2550 121),Z6794,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3833,(R Z7559 u52 52),(R Z189 u100 100)⟩,⟨Z948,(R (R (R Z4937 u26 26) u78 78) u90 90),Z948,Z948⟩,⟨(R u7 Z1981 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,Z6906,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),(R Z4112 u78 78),Z7788,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5109 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z5741,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7059,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z561,(R Z4476 u100 100),Z561,Z561⟩,⟨Z1464,(R Z5300 u86 86),Z1464,Z1464⟩,⟨Z2332,Z6449,Z2332,Z2332⟩,⟨Z3425,Z7196,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,Z7405,(R u65 Z28 65)⟩,⟨Z791,Z4807,Z791,Z791⟩,⟨Z1823,(R Z5423 u93 93),Z1823,Z1823⟩,⟨(R (R Z2611 u118 118) u122 122),Z6815,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z269,Z3877,Z7608,Z269⟩,⟨(R u28 Z978 28),(R Z4965 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5653 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2869 119),Z6933,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4255 u26 26) u90 90),(R Z7828 u52 52),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),Z5151,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2222 107),Z5784,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7079,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4570,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1598,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1598,Z1598⟩,⟨(R u107 Z2428 107),Z6716,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z7244,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7475,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4849,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5458,Z1898,Z1898⟩,⟨(R u119 Z2652 119),Z6859,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3986 u26 26) u90 90),Z7654,(R u71 Z319 71)⟩,⟨(R Z1017 u92 92),(R Z5044 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,(R Z5680 u100 100),Z2058,Z2058⟩,⟨(R (R Z2930 u118 118) u128 128),Z6976,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4290 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5197 u26 26) u86 86) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2241 107),Z5846,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,Z7114,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨(R u65 Z1695 65),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z6740,Z2451,Z2451⟩,⟨Z3522,(R Z7285 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,Z7508,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u90 90),Z4892,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1931,Z5492,Z1931,Z1931⟩,⟨Z2710,Z6887,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z336 7),Z4038,Z7713,(R u7 Z336 7)⟩,⟨(R Z1072 u86 86),(R (R Z5077 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2093 57),(R Z5698 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7027,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4324 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1387,(R (R Z5233 u86 86) u93 93),Z1387,Z1387⟩,⟨(R u107 Z2272 107),Z6071,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3372,Z7160,Z3372,Z3372⟩⟩,⟨⟨Z705,Z4761,Z705,Z705⟩,⟨Z1728,(R (R Z5376 u26 26) u90 90),Z1728,Z1728⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6762 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,Z7316,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,Z7377,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R Z4792 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R (R Z5406 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2570,Z6800,Z2570,Z2570⟩⟩,⟨⟨Z194,Z3858,Z7579,Z194⟩,⟨Z958,(R (R (R Z4942 u26 26) u78 78) u90 90),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5547 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2854 119),(R Z6915 u52 52),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z387,(R (R Z4126 u26 26) u90 90),(R Z7801 u52 52),Z387⟩,⟨(R u71 Z1163 71),(R Z5127 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z5749,Z2171,Z2171⟩,⟨(R u121 Z3057 121),Z7063,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4492 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z6473,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7428,(R u65 Z32 65)⟩,⟨(R u96 Z804 96),Z4812,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1831,(R Z5443 u100 100),Z1831,Z1831⟩,⟨(R (R Z2635 u52 52) u55 55),Z6831,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z7616 u52 52),(R Z295 u78 78)⟩,⟨(R u28 Z987 28),(R (R Z4994 u78 78) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2033,(R Z5658 u100 100),Z2033,Z2033⟩,⟨(R u119 Z2875 119),Z6939,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z447,(R (R (R Z4265 u26 26) u90 90) u100 100),Z7837,Z447⟩,⟨(R u96 Z1213 96),Z5171,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2226 107),Z5788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7084,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4628,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1640 96),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u107 Z2432 107),Z6722,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3491,Z7261,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R Z7481 u52 52),(R u65 Z65 65)⟩,⟨Z864,Z4857,Z864,Z864⟩,⟨Z1903,Z5465,Z1903,Z1903⟩,⟨(R u119 Z2658 119),Z6865,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4002 u100 100),Z7673,(R u71 Z324 71)⟩,⟨(R Z1021 u92 92),(R (R Z5059 u86 86) u93 93),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2071,(R Z5684 u100 100),Z2071,Z2071⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,(R (R Z4300 u26 26) u90 90),Z514,Z514⟩,⟨(R u28 Z1347 28),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2255,Z5854,Z2255,Z2255⟩,⟨Z3323,Z7141,Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4735 u26 26) u78 78) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6744,Z2463,Z2463⟩,⟨Z3545,Z7295,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3789,Z7517,Z141⟩,⟨Z922,(R (R (R Z4905 u26 26) u78 78) u90 90),Z922,Z922⟩,⟨(R (R Z1949 u46 46) u54 54),Z5500,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2716 u100 100),Z6892,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4052 u78 78),Z7720,(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5082 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z5704 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7037,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4340,Z547,Z547⟩,⟨(R Z1391 u92 92),(R (R Z5254 u86 86) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z6083,Z2280,Z2280⟩,⟨Z3378,(R Z7168 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R (R Z5380 u26 26) u90 90),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7384,(R u65 Z19 65)⟩,⟨Z771,(R (R Z4796 u26 26) u90 90),Z771,Z771⟩,⟨(R Z1790 u43 43),(R (R Z5410 u26 26) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6804 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R Z7586 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z968,(R (R (R Z4947 u26 26) u78 78) u90 90),Z968,Z968⟩,⟨(R u71 Z2010 71),(R Z5565 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u119 Z2859 119),Z6923,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u1 Z405 1),Z4172,(R Z7810 u52 52),(R u1 Z405 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5132 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z2186 u122 122),Z5767,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z7070,Z3071,Z3071⟩⟩,⟨⟨Z576,(R Z4510 u100 100),Z576,Z576⟩,⟨(R Z1574 u32 32),(R (R Z5319 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,Z6577,Z2401,Z2401⟩,⟨Z3447,Z7222,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7455,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4839 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1841 u52 52),(R Z5448 u100 100),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2642,Z6835,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R Z7621 u52 52),(R u7 Z305 7)⟩,⟨Z1000,(R (R Z4998 u78 78) u100 100),Z1000,Z1000⟩,⟨Z2041,(R Z5664 u100 100),Z2041,Z2041⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6951,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4274 u26 26) u90 90),Z462,Z462⟩,⟨(R u96 Z1226 96),Z5180,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2233 107),Z5822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7090,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z605,Z4648,Z605,Z605⟩,⟨(R u1 Z1663 1),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,(R Z6729 u52 52),Z2437,Z2437⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7495,(R u65 Z69 65)⟩,⟨(R Z885 u26 26),Z4865,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1919,Z5470,Z1919,Z1919⟩,⟨Z2694,Z6871,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),Z4021,(R Z7680 u52 52),(R u71 Z328 71)⟩,⟨Z1028,(R Z5066 u86 86),Z1028,Z1028⟩,⟨(R Z2078 u100 100),(R Z5689 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2943 57),Z7003,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4306 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1359,(R (R (R Z5206 u26 26) u86 86) u90 90),Z1359,Z1359⟩,⟨Z2259,Z5953,Z2259,Z2259⟩,⟨Z3335,Z7148,Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4745 u78 78),Z654,Z654⟩,⟨Z1715,(R (R Z5367 u26 26) u90 90),Z1715,Z1715⟩,⟨(R (R Z2478 u46 46) u64 64),Z6749,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3806,Z7534,Z164⟩,⟨Z938,(R Z4919 u78 78),Z938,Z938⟩,⟨Z1963,(R (R Z5521 u93 93) u100 100),Z1963,Z1963⟩,⟨Z2738,Z6896,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4060 u26 26) u78 78) u90 90),Z7770,(R u7 Z344 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5086 u26 26) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5714,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4364,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),(R Z5260 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2294 u100 100),Z6269,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3386,Z7176,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4774 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R (R Z5393 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7337,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7390 u52 52),(R u65 Z23 65)⟩,⟨(R Z782 u32 32),(R Z4801 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1814 u100 100),(R (R Z5414 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2602,Z6811,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R Z7603 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z972 28),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2018 71),(R Z5574 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2864 119),Z6927,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4224 u86 86),Z7819,(R u65 Z422 65)⟩,⟨Z1182,Z5142,Z1182,Z1182⟩,⟨(R u107 Z2217 107),Z5778,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7075,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z583,Z4540,Z583,Z583⟩,⟨(R u96 Z1585 96),(R (R Z5323 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2423 u43 43),(R Z6683 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3456,Z7232,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7462,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4845 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5452 u100 100),Z1879,Z1879⟩,⟨(R u119 Z2646 119),(R Z6854 u52 52),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 Z315 7),Z3978,(R Z7630 u52 52),(R u7 Z315 7)⟩,⟨Z1008,(R Z5010 u78 78),Z1008,Z1008⟩,⟨Z2048,(R Z5668 u100 100),Z2048,Z2048⟩,⟨(R u119 Z2910 119),(R Z6957 u52 52),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4285 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨(R u107 Z2237 107),Z5834,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3256,Z7103,Z3256,Z3256⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1680,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1680,Z1680⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,⟨Z3515,Z7279,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R Z7499 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z906,Z4883,Z906,Z906⟩,⟨Z1923,Z5487,Z1923,Z1923⟩,⟨Z2701,(R Z6881 u52 52),Z2701,Z2701⟩⟩,⟨⟨(R u71 Z332 71),Z4026,Z7705,(R u71 Z332 71)⟩,⟨Z1046,(R Z5071 u86 86),Z1046,Z1046⟩,⟨(R Z2082 u100 100),(R Z5694 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2948 57),Z7022,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4310 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,(R Z5220 u86 86),Z1381,Z1381⟩,⟨(R Z2264 u43 43),Z6029,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3353,Z7154,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4753,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5371 u26 26) u90 90),Z1723,Z1723⟩,⟨Z2489,Z6757,Z2489,Z2489⟩,⟨Z3583,Z7307,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z179,Z3828,Z7546,Z179⟩,⟨Z943,(R (R Z4926 u78 78) u86 86),Z943,Z943⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5526 u93 93) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2744 u54 54),Z6901,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4084 u78 78),Z7783,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5092,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z7053,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4469 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R Z5286 u86 86),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨(R Z2316 u46 46),Z6327,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3413,Z7184,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z4781 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u100 100),(R (R Z5397 u26 26) u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2542 121),Z6780,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3627,Z7349,Z3627,Z3627⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41626 ok41626)
