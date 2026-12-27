import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8191327237512327004198) (lf 57349)) (node (lf 8264866511433774596240) (lf 116558433779736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 954875284410613892) (lf 1117009267901005908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 9371972933313251541088) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 123157383184480) (lf 15637815463) (lf 15637815463)) (node (lf 7449731143) (lf 8043735279319965663286) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545429098570) (lf 6272640657369000624136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7674638256168252833928) (lf 139649520590974) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 116560313548884) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215052822) (lf 123158993305676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974947) (lf 828747003898052630) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 1035947770391609434) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 1080983768879988826) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 9150639015030982262860) (lf 1826911) (lf 1826911)) (node (lf 1974497) (lf 8191210137324945391642) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1138823) (lf 3342663) (lf 999903583229689918) (lf 1138823)) (node (lf 15235080355) (lf 8412670144302153367576) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865442438) (lf 1144034164200161370) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1044961022799544484) (lf 9372063008604333998182) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279761125512) (lf 116560716070996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12396644407632502292496) (lf 8634085132875273601078) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826572574827) (lf 855785093397463048) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295474323) (lf 918834384642424843) (lf 14295474323) (lf 14295474323)) (node (lf 1466419) (lf 1008906383632629814) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 1080992562758418538) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 1144046258291196016) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195727) (lf 9150593983432754987092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 999900283084193824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 1044953873154637912) (lf 4630618117)) (node (lf 11611185285) (lf 9150593950447406153752) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 1080992565509881962) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 828744803935240200) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 85772108619800) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 16107405424) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 16644522104) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 8191246156226359771144) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087519223940) (lf 15033171975) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1499191) (lf 13691617356) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 128657893703776) (lf 66526426865689) (lf 66526426865689)) (node (lf 9372063017957162926262) (lf 936849887629803542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375612447) (lf 1144000077460652056) (lf 6375612447) (lf 6375612447)) (node (lf 4228259873) (lf 125356809289828) (lf 4228259873) (lf 4228259873)) (node (lf 9371954918371161194654) (lf 9150566962934502342742) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3318163) (lf 7969930296323065118788) (lf 1122439)) (node (lf 10847144912193109417990) (lf 116559776546900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 116560447045686) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 7674539163777948139528) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 12081004679) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1008926173768187994) (lf 3288719399) (lf 3288719399)) (node (lf 186922882998354) (lf 1144034164602814554) (lf 186922882998354) (lf 186922882998354)) (node (lf 62129856716849) (lf 7674638245168773726220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 1053954470104891399) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1008922876307046484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 136355548954736) (lf 1794139) (lf 1794139)) (node (lf 1720444884026638398) (lf 828750302701420570) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14966841503) (lf 963869286505037848) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 17047126142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 8634085152666482901082) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 8781442903887011250214) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 8560145027595900534826) (lf 548869)) (node (lf 1008894837687255184) (lf 125354526933016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630279) (lf 1026938374865059926) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 9150666047623862812768) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 131953476206704) (lf 12416589989) (lf 12416589989)) (node (lf 16040730831) (lf 8634031089679745056822) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164155175485482) (lf 7969741112153366380552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269907) (lf 1474699) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 125356406571108) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 136353133035596) (lf 122610110881991) (lf 122610110881991)) (node (lf 1666396739890462770) (lf 8191048005539336503318) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416458905) (lf 1144034161448697946) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 1053965469650600032) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 8265105231896812109908) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195139) (lf 8560027928508030550048) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3260747) (lf 1044942878038360132) (lf 1204363)) (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1080987067951743072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 5534653800828964536328) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1342097980609806346) (lf 125356809093220) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396716473473078755344) (lf 9371981917422762115126) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826572574767) (lf 972878683709308936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295474329) (lf 1523847) (lf 14295474329) (lf 14295474329)) (node (lf 12148170915) (lf 1116992774689718326) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 131955757547606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 6494001593950499291158) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 94568470216728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866551) (lf 963870387895713846) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862871) (lf 8634112170965712289876) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260685) (lf 7969849211738563002400) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1071984267011932264) (lf 11074084997)) (node (lf 15369281669) (lf 9150611964845915668504) (lf 15369281669) (lf 15369281669)) (node (lf 8634058123378647646346) (lf 1144046258828066928) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 954846692946640920) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 1008918477186793548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430150867) (lf 1035940076964331596) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 7969930263337716285448) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 15435874311) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 15033794656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509781) (lf 126459138850916) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307161176) (lf 1071957876451164182) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 918828892184739864) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 136351925567608) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 972878685588357156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7969930297422576746566) (lf 1122313)) (node (lf 15503515811) (lf 125355869569124) (lf 15503515811) (lf 15503515811)) (node (lf 114362968260748) (lf 125356540198966) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528037642341) (lf 6272613635771236352008) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 1409159) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 1053965468576858208) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1053967669613379684) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488242360368) (lf 936849886958714892) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7896026205551489900678) (lf 963886874261880839) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1080980470345105492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114718399) (lf 7969732114849716273178) (lf 17114718399) (lf 17114718399))) (node (node (lf 6509830175) (lf 1053941279052611608) (lf 6509830175) (lf 6509830175)) (node (lf 55531042021381) (lf 1008918478797406284) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101272225) (lf 9150612001129799385178) (lf 15101272225) (lf 15101272225)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7969885249331675054128) (lf 548883)) (node (lf 3422855203) (lf 136349643374616) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504854511622) (lf 1117010367412633686) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727339044) (lf 9150621013826612281444) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637717129) (lf 12215091254) (lf 15637717129) (lf 15637717129)) (node (lf 14966972615) (lf 8265105215404137693238) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 7010528434717234380808) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013723795) (lf 123157383012448) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 136351522848888) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576584) (lf 1117015862219309152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454634) (lf 1035953270164340836) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909938767) (lf 9150548947436481200212) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 7231871362397781671968) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1071965575314260038) (lf 1597587)) (node (lf 1315106069256880132) (lf 8412679151501408124952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416455883) (lf 1053967669210726500) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 7453115184498247565320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 13691486284) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556881) (lf 14228602964) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291503) (lf 7453340364479616499720) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147990661) (lf 128655343837290) (lf 12147990661) (lf 12147990661)) (node (lf 12282388627) (lf 117660227829846) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 125358956118106) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 828755799991205910) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813403) (lf 918820096091717656) (lf 10805813403) (lf 10805813403)) (node (lf 140200551833759) (lf 1035927981933772854) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612375) (lf 8855491114249139077204) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211535) (lf 8560181050895361425440) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8560199081786545356862) (lf 13221601413)) (node (lf 125906229436549) (lf 9150638986443679940632) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 954865387798429750) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 11544002699) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 1035944472997576788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1008922877246570580) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 8781650052977196253192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 15704580202) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 16107536496) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043033) (lf 139653278580836) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712016089) (lf 8560199059796312801302) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805829783) (lf 1008900884732313624) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 14362771542) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 9371972927815693402198) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 7969903257133114802212) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188963496839159814) (lf 3391845) (lf 8191327257303536304202) (lf 1188963496839159814)) (node (lf 127005875298467) (lf 136350985846904) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 136351656640566) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803303) (lf 7969714090555602108424) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 119858311258202) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1144039660147687524) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 1117021362931564650) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175194321) (lf 7969849200743446724620) (lf 16175194321) (lf 16175194321))) (node (node (lf 48930482233367) (lf 981902375839809622) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 1008923975818674262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 8634085144969901506636) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 828755800259641370) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521357631641) (lf 9150404799263056248856) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289283) (lf 1144026467618766924) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 9371981937213971415130) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 1044936279760633894) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 8781695110963702595632) (lf 1138821)) (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1035947773143072858) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 9371999957110039068772) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880969) (lf 1053942378832674870) (lf 15637880969) (lf 15637880969)) (node (lf 1712209) (lf 9371909859828724056118) (lf 1712209) (lf 1712209)) (node (lf 129207784521898) (lf 7010555456314998652936) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10537345171) (lf 136351522578552) (lf 10537345171) (lf 10537345171)) (node (lf 16174686381) (lf 918834391085056054) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 131955623329876) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 1053968765970890854) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855786745484361882) (lf 1117019162968784998) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424664121374) (lf 9150566961834990714964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211529) (lf 8781442900588476366880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3375445) (lf 972891881070067792) (lf 872488965)) (node (lf 15369281699) (lf 9150566928849641881624) (lf 15369281699) (lf 15369281699)) (node (lf 129207314784459) (lf 1053968768722354278) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407277777123) (lf 5903633718300100444168) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187979) (lf 3441023) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 15033663584) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080978823360118928) (lf 15302344804) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735787) (lf 8781505937789120135176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 810733705035399300) (lf 14228185172) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622771) (lf 128655344107626) (lf 12416622771) (lf 12416622771)) (node (lf 53332287348761) (lf 136354072559706) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 7969786155846221561878) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 1035913686403563544) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 112162669756492) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699579599) (lf 8265123247394833252438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326223) (lf 8191327234213792120864) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3490139) (lf 8191327250706466537534) (lf 73735)) (node (lf 56628540203047) (lf 100067102130230) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 1035930181091246134) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8781695141208057757862) (lf 828747002958528520) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140957193) (lf 1278091) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 1035945572509204566) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 1144030866067931220) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 828750301761896460) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 100615582834835) (lf 16644137080) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 981896880496263244) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240088) (lf 139653412798566) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 69826438225983) (lf 8781623039076013375510) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095707) (lf 1116987275789402136) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 15436513382) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 9372026971011221946454) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3359079) (lf 8781695132953935151192) (lf 1138699)) (node (lf 11208532105) (lf 1474716) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 8486421108292781178934) (lf 5302214727) (lf 5302214727)) (node (lf 16712016101) (lf 7010501413119470108680) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940553) (lf 128654404313194) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 1144046257217454192) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1144050657277231224) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175145137) (lf 8560262104693537964044) (lf 16175145137) (lf 16175145137))) (node (node (lf 1261056275853262856) (lf 1144031962157006934) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12416639129) (lf 1117010366875762774) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 8634112166567665778764) (lf 122060489244826) (lf 122060489244826)) (node (lf 2089201) (lf 891813891624452122) (lf 2089201) (lf 2089201))) (node (node (lf 123705863938201) (lf 1026922979823222808) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 1026937275353432148) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 9372026973210245202010) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7453376409769309945894) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 8560262118987189125158) (lf 90117)) (node (lf 1008894837821505688) (lf 117657945423896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026932878448541828) (lf 1144030865665278036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 9150621011627589025888) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 125356406440036) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 8265096208204882935862) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545429098538) (lf 828753600028393480) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 100067638829110) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 117659825176662) (lf 16040452263) (lf 16040452263)) (node (lf 122610110882003) (lf 126457528238156) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 7010456384819777716246) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 1053962168901124186) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280857) (lf 1117012565899018330) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034775) (lf 9371999943915899535436) (lf 53332690034775) (lf 53332690034775)) (node (lf 139654621692128) (lf 8191327230915257237530) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1044939579503476798) (lf 1204359)) (node (lf 12013887651) (lf 8486457120597125791768) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 1026943872423198816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 9150666053121420951658) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230536) (lf 117660227698774) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12396716465226540220432) (lf 9150593966940080570422) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856929871) (lf 891813890416492552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295670931) (lf 963870384875814966) (lf 14295670931) (lf 14295670931)) (node (lf 3691405347) (lf 1026920782142144566) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571270) (lf 125358687682646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073885339) (lf 1117021359777448042) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719070564040734) (lf 1144050656337707128) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862875) (lf 8855464092651374805076) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 1044936279357980704) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 1071975470918910040) (lf 4630814725)) (node (lf 15369347237) (lf 9371954879332323426328) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 1117021362528911466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288199) (lf 7010438362724686807048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302667) (lf 98966248153112) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 16644276344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 17047175294) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 8781541966586139164680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519273092) (lf 15033491552) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 34638307680279) (lf 14228488276) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769369) (lf 131956428636256) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 98967590469656) (lf 2080595991) (lf 2080595991)) (node (lf 401441) (lf 126456320917606) (lf 401441) (lf 401441)) (node (lf 9371954918371161129118) (lf 9371927891819419615318) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3342687) (lf 8781623064364780814404) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 117659288174678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968260804) (lf 117659958689846) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129454243941) (lf 7969687068957837836296) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 12081004555) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 1144034162589548634) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1026943872825852000) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129454063665) (lf 7969786150348663422988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 1053954470104891403) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 1026937274816561236) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905995) (lf 139654083887216) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783983) (lf 7010483408616565243930) (lf 17114783983) (lf 17114783983))) (node (node (lf 8191210140627843104918) (lf 1008905282778824728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 954875283268862028) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 8855446081551400173658) (lf 15101321377) (lf 15101321377)) (node (lf 3227941) (lf 855785095410728998) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 855785096081817648) (lf 155659)) (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1035945574119817302) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 136351522717816) (lf 15637815461) (lf 15637815461)) (node (lf 13893198023) (lf 8855392018564662329398) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 8191102041038283653128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1466515) (lf 116560313245780) (lf 1466515) (lf 1466515)) (node (lf 7583703087) (lf 126455918198886) (lf 7583703087) (lf 7583703087)) (node (lf 135804653084887) (lf 139651667968076) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 8781343815899115896854) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1026943869671735392) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1080987067414872160) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 8412679184486756958292) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 6272640670563140157472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3391821) (lf 1071964475802632260) (lf 1335435)) (node (lf 160531180961796) (lf 9371900836136794882072) (lf 160531180961796) (lf 160531180961796)) (node (lf 99740291179273090748661770) (lf 1117015864970772576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 5682227753418909384712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994736874783047434250) (lf 128655343976554) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085573325) (lf 8855491097756464660534) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324327) (lf 999900281473581064) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147957893) (lf 1523851) (lf 12147957893) (lf 12147957893)) (node (lf 12148170899) (lf 1523884) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 136353804124246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 828753600967917590) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 98966516727832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866543) (lf 981884786405228598) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162911) (lf 8855473099850629562452) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293453) (lf 8191210140623480274976) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 7674728344649111994430) (lf 13221568645)) (node (lf 99517413499013) (lf 9371972893730832941080) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478159274122) (lf 1144050656874578040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 127008828350631) (lf 7969669054559328321544) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 1026904287253135384) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 1144026466008154188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698586323) (lf 1053954475473846348) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485263) (lf 8191327221019652587528) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 15302230116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 128658162139236) (lf 136903762043093) (lf 136903762043093)) (node (lf 206716307046488) (lf 8191210135125922136086) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375596055) (lf 954857689203769368) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 139650460450942) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 9150593984532266614870) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7969849213937586257956) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 8191327255104513048646) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 126455381196902) (lf 12282355879) (lf 12282355879)) (node (lf 112713499443340) (lf 126456051843126) (lf 112713499443340) (lf 112713499443340)) (node (lf 132506789404901) (lf 828750301493461000) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 1409163) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 1080987066341130336) (lf 7449468971) (lf 7449468971)) (node (lf 14564368595) (lf 1053968769125007462) (lf 14564368595) (lf 14564368595)) (node (lf 1657386792259289136) (lf 972878683977744396) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7896026205551422750854) (lf 1026937272601968724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1117009267364134996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 9150548943038434689100) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114587327) (lf 6494001596149522546714) (lf 17114587327) (lf 17114587327))) (node (node (lf 6509830169) (lf 100065759117336) (lf 6509830169) (lf 6509830169)) (node (lf 11953868503918561476612) (lf 1026932877306921036) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101206689) (lf 9371972930014716657754) (lf 15101206689) (lf 15101206689)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 7969903263730184568880) (lf 548899)) (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1144031965176905814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 9371981942711529554020) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1207006482650996746) (lf 3457393) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12416589961) (lf 954863187030343734) (lf 12416589961) (lf 12416589961)) (node (lf 16040714439) (lf 8412679167994082541622) (lf 16040714439) (lf 16040714439)) (node (lf 130857656139978) (lf 7305676339897124077576) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161207443) (lf 125356406268004) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 139650057732222) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 125358553464916) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1144037459983581280) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1053967668673855588) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451415) (lf 8265123246295321624660) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 7674593220167616217120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3244369) (lf 936859785516154954) (lf 1597603)) (node (lf 160535408844804) (lf 9150548914451132366872) (lf 160535408844804) (lf 160535408844804)) (node (lf 129206509478091) (lf 1080989266974998628) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214782563847118798918) (lf 7969624018563054534664) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 3359103) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 14228357204) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178579089) (lf 14362820694) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 7969849198544423469064) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295474309) (lf 131953878720624) (lf 14295474309) (lf 14295474309)) (node (lf 12550824099) (lf 123157785968736) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 126458467762266) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 828759098526138390) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361549) (lf 954848893110747160) (lf 10537361549) (lf 10537361549)) (node (lf 860289795624386718) (lf 1053942380443287606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 9150639019429028773972) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244303) (lf 7969903254934091546656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3391835) (lf 7969930293024530235454) (lf 1351813)) (node (lf 8412526040113556504708) (lf 9150666008041444212760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 963872587053187126) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 6125012661583527231496) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 12080873607) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1080980469271363668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1053958873520357460) (lf 14430134467) (lf 14430134467)) (node (lf 8855513644349823500462) (lf 8781695088973470040072) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 16644407416) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 128658296356966) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712016057) (lf 7969930271034297679894) (lf 16712016057) (lf 16712016057))) (node (node (lf 12819112095) (lf 1026915283241828376) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 14631207002) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 8634112172065223917654) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326235) (lf 8191327236412815376420) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10268778629) (lf 3424613) (lf 8781650089261079969866) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 139649520730238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 139650191573046) (lf 5436465223) (lf 5436465223)) (node (lf 16175145191) (lf 8560009900915381501960) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940557) (lf 119858310889483) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1080990364876013670) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1144042960695836778) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 7969885229540465754124) (lf 16175194289) (lf 16175194289))) (node (node (lf 48929945346057) (lf 1008923973604081750) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 1026938374328189014) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 9150593979034708475980) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 7305703371390492999706) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863954589) (lf 12483493912) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 963886880570130516) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 8855491117547673960538) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 891817192172601406) (lf 1204357)) (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 963883583311200390) (lf 1053962171652587610) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108474179749) (lf 9372063007504822370404) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 1080963976596946998) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192783) (lf 8265123229802647207990) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071985919098699946) (lf 7453277314084833198088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147957907) (lf 102266796335158) (lf 12147957907) (lf 12147957907)) (node (lf 132503030833297) (lf 954863188104085558) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 136353669906516) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 8191075027137100775446) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008792731) (lf 1080990363735162982) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1080992564973011050) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 8412724220483030745172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227913) (lf 855785095008075808) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 1044949475108126800) (lf 2483101701)) (node (lf 125905692565667) (lf 9371927857734559154200) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1080990366486626406) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608643271) (lf 6124994647185017716744) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 15302099044) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080987069898670224) (lf 15436562534) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090831) (lf 7453367386077380771848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954848893111255172) (lf 14362001415) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12148170917) (lf 131953878990960) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882073) (lf 139652607492186) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 1053928084913078296) (lf 2214846491) (lf 2214846491)) (node (lf 1144019320927797406) (lf 116560716267604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579551) (lf 8412697199984778100822) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 8560262115688654241824) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3162463) (lf 8560262132181328658494) (lf 188423)) (node (lf 10846928735012479320070) (lf 12483657884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 1080966177365033014) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076843046387410583718) (lf 7010456377123196321800) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 116558702215175) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 1053959971018719318) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043744303020015894674) (lf 981902378993926230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 1117004869317623884) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117012018962530456) (lf 131957099724906) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1720444884563640414) (lf 8781695096670051434518) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966579355) (lf 1144008873553674264) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 15704948842) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 9372062999808240975958) (lf 15101321433) (lf 15101321433)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 116560313417812) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 8633995060882726027318) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621465828) (lf 7453223270889304653832) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11879587985) (lf 131952939196528) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 100067639132214) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 116561923440716) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 8781623033578455236620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261056276323049480) (lf 1144031962425442390) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 16711622839) (lf 1008926174841929818) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 8855473095452583051340) (lf 122060489179290) (lf 122060489179290)) (node (lf 2089185) (lf 909828290133966874) (lf 2089185) (lf 2089185))) (node (node (lf 123705863938193) (lf 1053944577587494936) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1035944474608189524) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 9372063002007264231514) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 936849888971980842) (lf 155653)) (node (lf 1008894837821505680) (lf 119856968712216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026937276495052932) (lf 981902378591273046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442819) (lf 9371981940512506298464) (lf 15772442819) (lf 15772442819))) (node (node (lf 1269899) (lf 3506539) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 126455918067814) (lf 15637880999) (lf 15637880999)) (node (lf 14027448519) (lf 8412670160794827784246) (lf 14027448519) (lf 14027448519)) (node (lf 1630363545428901930) (lf 7010510420318724866056) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 12483723403) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 119858848432218) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 128656551526476) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091))) (node (node (lf 119307817394327) (lf 1080983766665396314) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622809) (lf 1144034163663290458) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034767) (lf 9150666036628746534988) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162371) (lf 828752502127362080) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1071961177267748926) (lf 1335431)) (node (lf 15235113123) (lf 8634031073187070640152) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1035951071677956192) (lf 1663051) (lf 1663051)) (node (lf 127558718357668) (lf 9372063010803357253738) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936280432214152) (lf 119859250954330) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 101553901350691461298487312) (lf 8634103147273783115830) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574823) (lf 909828288926007304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537345157) (lf 1035927979182309430) (lf 10537345157) (lf 10537345157)) (node (lf 12282405043) (lf 1053942379906416694) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 126458199326806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 7969732112650693017622) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 1144046256076603504) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 12215287862) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 9150611997831264501844) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 1071957877122252832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1044957171689521246) (lf 9463472261)) (node (lf 12148056197) (lf 8634103130781108699160) (lf 12148056197) (lf 12148056197)) (node (lf 8634004080183119200394) (lf 1144042960293183594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608413863) (lf 7231799291609604079624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433739) (lf 10201653272) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 17046929534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933395) (lf 981896881435787340) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 7969903241739952013320) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 14362706006) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565912) (lf 136354475212896) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1693419988264484952) (lf 999900282413105174) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 4228112411) (lf 102266125352984) (lf 4228112411) (lf 4228112411)) (node (lf 175926021586976) (lf 128655344173162) (lf 175926021586976) (lf 175926021586976)) (node (lf 9371954918370892693662) (lf 8412724221582542372950) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3375457) (lf 8781695121958818873412) (lf 1368199)) (node (lf 11745419427) (lf 119858311430234) (lf 11745419427) (lf 11745419427)) (node (lf 936861435992506508) (lf 119858981978166) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66527500755045) (lf 8191047997842755108872) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 12081004683) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 1026943870812586080) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647172) (lf 1053965470590124128) (lf 186922681647172) (lf 186922681647172)) (node (lf 1657386792662138960) (lf 855785093665898508) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7895918115861830975622) (lf 1080976070084001868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 1035944474071318612) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 139654620758136) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783935) (lf 8191075029336124031002) (lf 17114783935) (lf 17114783935))) (node (node (lf 1318945) (lf 1026919681288339480) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 963882482523619404) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101272273) (lf 9150593986731289870426) (lf 15101272273) (lf 15101272273)) (node (lf 3309861) (lf 882806693175001126) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 972878686393663536) (lf 548875)) (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 1053959972629332054) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139018789) (lf 9372063005305799114848) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1206973497100812292) (lf 3309935) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416491657) (lf 139650057601150) (lf 12416491657) (lf 12416491657)) (node (lf 14966972619) (lf 9150539923744552026166) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 8781397851398063046664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1728659) (lf 117659824873558) (lf 1728659) (lf 1728659)) (node (lf 7583703057) (lf 128654941454442) (lf 7583703057) (lf 7583703057)) (node (lf 122610110881943) (lf 117661971955796) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 14563877001) (lf 1035951068926492768) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 1117015864433901664) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 8486466160781729382484) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3457357) (lf 972886383511928902) (lf 1597579)) (node (lf 160535408844834) (lf 8043744270026546003992) (lf 160535408844834) (lf 160535408844834)) (node (lf 99740291233317385788735498) (lf 1144037462735044704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65427989127207) (lf 828739306377019400) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10994736874783047434250) (lf 131953878859888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132505178595533) (lf 9150666024534118629430) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833871) (lf 1044936277747367944) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295441541) (lf 125356808953956) (lf 14295441541) (lf 14295441541)) (node (lf 12550856883) (lf 112162669690956) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 139652339056726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 7969741119849947774998) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539944263818) (lf 102265051611160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866527) (lf 1008906384169500726) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 9150621005030519259220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326221) (lf 7969876233336327274528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3277145) (lf 7969876249829001691198) (lf 1155205)) (node (lf 125906229502117) (lf 9150620972045170425880) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 12483739702) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 8191029983444245594120) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 1035911486507892760) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1008922875233304660) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1080976073238118476) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 8560262102494514708488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832446984211) (lf 15435874315) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730988573316399126) (lf 15436447846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 131956697071716) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130793) (lf 8560145016600784257046) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375858207) (lf 963864888458526744) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 13691682892) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 8855464093750886432854) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8781505953182282924068) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 8560262136579375169606) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 128654404452458) (lf 15503581351) (lf 15503581351)) (node (lf 114362968211596) (lf 128655075131446) (lf 114362968211596) (lf 114362968211596)) (node (lf 136904835916005) (lf 7453205256490795139080) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 116559775956999) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1117015863360159840) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 1117019163908309094) (lf 14295916741) (lf 14295916741)) (node (lf 16175194345) (lf 1044936278015803404) (lf 16175194345) (lf 16175194345))) (node (node (lf 1253401) (lf 1035944471856726100) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1144030865128407124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 8634058123372137234508) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388959) (lf 828753601236353050) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6509830161) (lf 7822239225953552613400) (lf 6509830161) (lf 6509830161)) (node (lf 11953940561512599404548) (lf 1080976072835465292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976446263456) (lf 8634112174264247173210) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 8191327243009885143088) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7822338305145354944536) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 1008926175378800730) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727093284) (lf 8855491123045232099428) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1207006482449645572) (lf 3482023) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 15637881009) (lf 1026920781068402742) (lf 15637881009) (lf 15637881009)) (node (lf 16040845519) (lf 8486466144289054965814) (lf 16040845519) (lf 16040845519)) (node (lf 130857656139946) (lf 7453250292487068925960) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013756563) (lf 126455917928550) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 102266796605494) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 126458065109076) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 1270031589404983306) (lf 1053967666459263076) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 104466155389082) (lf 1117018063457157220) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418639) (lf 8412697198885266473044) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 972888582535184458) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 9371909843336049639448) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 1117018063994028132) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798886) (lf 8190984947447971807240) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 14362574934) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898670284) (lf 14631256154) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110621361574202983892762670) (lf 8191210127429340741640) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295670941) (lf 136351925231736) (lf 14295670941) (lf 14295670941)) (node (lf 12550824083) (lf 125356809224292) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 128657491050586) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 7231916392896497319958) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805813389) (lf 981870490875019288) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196298414) (lf 1116992775226589238) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612367) (lf 9371999948313946046548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260687) (lf 8560199065293870940192) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3440987) (lf 8191291221909447508030) (lf 1613957)) (node (lf 1368103) (lf 9372026936926361485336) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1008908583326974006) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 6272586614173472079880) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574581133446) (lf 12483526795) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634470564) (lf 1144030864054665300) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134419) (lf 1080980471284629588) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 828744804203675660) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517546408279848181766) (lf 16107266160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 17047060606) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570708) (lf 131956831289446) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1121531562716496056) (lf 8191327228716233981974) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966595743) (lf 1053936881006100504) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 15033860192) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 9371981935014948159574) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 8560262117887677497380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10268844169) (lf 3457381) (lf 8781695128555888640080) (lf 10268844169)) (node (lf 11879637157) (lf 100067639001142) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 7822338321638029361206) (lf 6376005711) (lf 6376005711)) (node (lf 16712016103) (lf 8781370829800298774536) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 119858311290970) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1144040759659315302) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1117024661466447984) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 7969930265536739541004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233353) (lf 1117010364392734806) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107974297) (lf 1053959972092461142) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 8634103159368411021388) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 8781442897289941483546) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863954585) (lf 954865385785163800) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 981901279079645268) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 9371999951612480929882) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 8781505954281794551846) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 909831590682116158) (lf 1335429)) (node (lf 11476983971) (lf 8043735262827291246616) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1080983769416859738) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127558718603460) (lf 9150639029324633423974) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230564) (lf 1523868) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 62128917192781) (lf 8412697182392592056374) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999))) (node (node (lf 14295441555) (lf 12214919222) (lf 14295441555) (lf 14295441555)) (node (lf 16174686353) (lf 963870387358842934) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 139652204838996) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 1117021361992040554) (lf 4228309039) (lf 4228309039)) (node (lf 105785658223678075989245982) (lf 8634085149367948017748) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260681) (lf 936849888300892192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 1071971072872398928) (lf 4630585349)) (node (lf 125906229436579) (lf 8412724187497681911832) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509461699) (lf 1117019163505655910) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726957799) (lf 6272568599774962565128) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 15436316774) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898653840) (lf 15704997994) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192090799) (lf 7453376393276635529224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519273106) (lf 14362402902) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622757) (lf 136351925502072) (lf 12416622757) (lf 12416622757)) (node (lf 66526963769429) (lf 125359358771296) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 8781442895090918227990) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 1080949682677350424) (lf 2214846487) (lf 2214846487)) (node (lf 9371806279240076607646) (lf 119859251150938) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161194702) (lf 8486484176279750525014) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211543) (lf 8781623044573571514400) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3244383) (lf 8781623061066245931070) (lf 319495)) (node (lf 10847144907794593103878) (lf 1409180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1116994974384062518) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 7305604282303086018568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473613) (lf 116558702215179) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1080981568782991446) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1026938375267713110) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 828753600296828940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 1026932874555457612) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 963886880033259604) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570648) (lf 136355146301546) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1720444884563640382) (lf 6051252716781923729434) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819095703) (lf 102266662223896) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 16107602032) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 8412724223781565628506) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241)))) (node (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 117659825045590) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 9150503894947532996662) (lf 7449731147) (lf 7449731147)) (node (lf 1925227) (lf 7969732104954111623176) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 136350985674872) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 1474732) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16174948529) (lf 5903651740395191353366) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780631) (lf 1008926172627337306) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297241) (lf 1026940573351444570) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410617757850) (lf 9371981929517390020684) (lf 120410617757850) (lf 120410617757850)) (node (lf 2040049) (lf 972878684917268506) (lf 2040049) (lf 2040049))) (node (node (lf 123705863905425) (lf 1116994972370796568) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 1053958873117704276) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 8634103170363527299168) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 8781559997477323096102) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 1044936280029069354) (lf 286725)) (node (lf 1008894837821472912) (lf 123155503644696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276964839556) (lf 1008923976355545174) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772442787) (lf 9150639026026098540640) (lf 15772442787) (lf 15772442787))) (node (node (lf 1400971) (lf 3162479) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 128654941323370) (lf 15637733513) (lf 15637733513)) (node (lf 14966989007) (lf 8486457137089800208438) (lf 14966989007) (lf 14966989007)) (node (lf 1630361895557480490) (lf 7453232278088559411208) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1237139) (lf 1474695) (lf 1237139) (lf 1237139)) (node (lf 8781505959783715651750) (lf 123157383315552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 131955086458956) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 7453178242589612261398) (lf 679987) (lf 679987))) (node (node (lf 10805780617) (lf 1117012563684425818) (lf 10805780617) (lf 10805780617)) (node (lf 1116994424628740248) (lf 1026943871886327904) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825498701915) (lf 9372026965513663807564) (lf 69825498701915) (lf 69825498701915)) (node (lf 3187075) (lf 7969732118148251156512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3244363) (lf 972885284000301124) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8855392002071987912728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1053965470187470944) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 9372063014101892137072) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 123157785837664) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 8634112154473037873206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856897071) (lf 936849886690279432) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147990681) (lf 1116992772475125814) (lf 12147990681) (lf 12147990681)) (node (lf 12550840499) (lf 1080963977670688822) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 128657222615126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8560027923010472411158) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868947) (lf 1144050654123114616) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 954863188640956470) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162959) (lf 9371972926716181774420) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3424599) (lf 1071978769453793374) (lf 1122437)) (node (lf 15369412773) (lf 8855464059666025971736) (lf 15369412773) (lf 15369412773)) (node (lf 8634058124478226456714) (lf 1117024661063794800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 10201686040) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 954875281658249292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 1008918479200059468) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994831) (lf 8191264170624869285896) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 15301959780) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 14631141466) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498008) (lf 139653010145376) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 206716307161192) (lf 1044936278686892054) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596059) (lf 11543969816) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 131953879056496) (lf 1597507) (lf 1597507)) (node (lf 9371950412022486253726) (lf 8486511197877514797142) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490073) (lf 855785095276511268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8781560015069509140550) (lf 1630343)) (node (lf 12282290339) (lf 123156846313568) (lf 12282290339) (lf 12282290339)) (node (lf 936861435992506508) (lf 123157516910646) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642343) (lf 6125039683181291503624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 12483657867) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1035951070067343456) (lf 3154468903) (lf 3154468903)) (node (lf 186922882998340) (lf 1080987068354396256) (lf 186922882998340) (lf 186922882998340)) (node (lf 1657386792662138928) (lf 891813890684928012) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7896026202252887867526) (lf 1117004867103031372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 1053958872580833364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 8634031101774372962380) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17114718431) (lf 8781370839695903424538) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214846489) (lf 1035926880543096856) (lf 2214846489) (lf 2214846489)) (node (lf 55531042086981) (lf 981896881033134156) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 8634103167064992415834) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 8781505959779352690736) (lf 286739)) (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1080981570393604182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727339076) (lf 8634112179761805312100) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880997) (lf 102266796474422) (lf 15637880997) (lf 15637880997)) (node (lf 16040714443) (lf 8043744286519220420662) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 828755799051681800) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 119858848129114) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497424) (lf 131953476337776) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804250415303) (lf 119860995244116) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 1080987065200279648) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 1144037462198173792) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 8855401042256591503444) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1044943977549987910) (lf 1335443)) (node (lf 1315106069256880132) (lf 8265105198911463276568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813212455107) (lf 1035953270701211748) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273252903) (lf 7010393326728413020168) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 96218878664867) (lf 139650460254334) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353741) (lf 13691732044) (lf 132506252353741) (lf 132506252353741)) (node (lf 61030076833839) (lf 1071957875511640072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670937) (lf 126456320581734) (lf 14295670937) (lf 14295670937)) (node (lf 12282388643) (lf 116560716202068) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 123159932829786) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8781397859094644441110) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 10470227992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551833775) (lf 1026920782679015478) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 9371981933915436531796) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 7969885240535582031904) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 7969885257028256448574) (lf 11074117765)) (node (lf 125905692565637) (lf 9371981900930087698456) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 918836590779400246) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 8559964864919107715080) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 1116976279800709144) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1026937273742819412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 963886880972783700) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 8781623031379431981064) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84022336846697872777953286) (lf 15436177510) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 15704883306) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 136354743648356) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130777) (lf 7969885235038023893014) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805829787) (lf 981879286968041496) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 14228553812) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 9150611998930776129622) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 7969885242734605287460) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188959098322862084) (lf 3375461) (lf 8781623065464292442182) (lf 1188959098322862084)) (node (lf 15503646887) (lf 131952939335792) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 131953610063926) (lf 1695823) (lf 1695823)) (node (lf 15638257893) (lf 7674566185375712411656) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715085) (lf 119858310889479) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1144037461124431968) (lf 7449468967) (lf 7449468967)) (node (lf 14564368581) (lf 1080992565912535146) (lf 14564368581) (lf 14564368581)) (node (lf 132507192074417) (lf 1071957875780075532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143619768329) (lf 1117009264881107028) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 981902378054402134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 9150566957436944203852) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 8781397861293667696666) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10625756950164884619280) (lf 7896026202248525037592) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940565911115702276) (lf 1117004869854494796) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859683) (lf 9150621008329054142554) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 999900283486847014) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 8781623053369664536624) (lf 1106053)) (node (lf 11476967587) (lf 8633995044390051610648) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1026940573888315482) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 9150639028225121796196) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637815433) (lf 1035927980323160118) (lf 15637815433) (lf 15637815433)) (node (lf 8781650092566125297862) (lf 8855401025763917086774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857655943338) (lf 8191120055436793167880) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161240211) (lf 136351522545784) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 12215222326) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 128657088397396) (lf 122609976631447) (lf 122609976631447)) (node (lf 135255098540210) (lf 7674566193072293806102) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1270064574955216906) (lf 1144039659006836836) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 102816283967642) (lf 1144039661221429348) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 8634058127770183745620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 7969786161343779700768) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1044946176573243466) (lf 1089541)) (node (lf 12148056227) (lf 8265123213309972791320) (lf 12148056227) (lf 12148056227)) (node (lf 129206375243971) (lf 1144039661758300260) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214755541699262988326) (lf 5682272789415183171592) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 14631010394) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 15033909344) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192090855) (lf 8560145008904202862600) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295670917) (lf 139650460115070) (lf 14295670917) (lf 14295670917)) (node (lf 6863008549520194945170) (lf 126456320852070) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 131956025983066) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 7305703369191469744150) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971467575436) (lf 1026906487148806168) (lf 87971467575436) (lf 87971467575436)) (node (lf 1144019321196298398) (lf 1523892) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699612319) (lf 9372026969911710318676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293455) (lf 7969930276531855818784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 8781587032269226901566) (lf 13221798021)) (node (lf 56628540137507) (lf 12081004700) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104516) (lf 1026922981836488758) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076870068535266394278) (lf 6493947543058389352456) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 1278087) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 1026938373254447190) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 1117009268303659092) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762097385646) (lf 7969669056758351577100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 954875282731991116) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905638552) (lf 136354877866086) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2089087) (lf 8560262110191096102934) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 1080958478770372632) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 15302295652) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 9150666042126304673878) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 8781623046772594769956) (lf 3211553) (lf 3211553)))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 8781650096957661364312) (lf 684626317392527492)) (node (lf 12416508069) (lf 12483723420) (lf 12416508069) (lf 12416508069)) (node (lf 7449747535) (lf 8043699250522946633782) (lf 7449747535) (lf 7449747535)) (node (lf 16175145189) (lf 828752500516749320) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456905) (lf 123156846174304) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1144042958682570858) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1144046259230720112) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 8191327223218675843084) (lf 16175145169) (lf 16175145169))) (node (node (lf 1261056276323049494) (lf 1117010364661170262) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 136901614297269) (lf 1080981569856733270) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489244874) (lf 9150611993433217990732) (lf 122060489244874) (lf 122060489244874)) (node (lf 2089209) (lf 882806692369694746) (lf 2089209) (lf 2089209))) (node (node (lf 88521223381137) (lf 963872585039921176) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377247941) (lf 1008922876843917396) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 9150666044325327929434) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 7969876236634862157862) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 972881985465417790) (lf 1597573)) (node (lf 12013854883) (lf 8265096191712208519192) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575395639430) (lf 1117012566435889242) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127558718603428) (lf 9150666050922397696102) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881714614408) (lf 112162669559884) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192721) (lf 9150566945342316298294) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929895) (lf 8560081958509419560968) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147990675) (lf 918834384642424839) (lf 12147990675) (lf 12147990675)) (node (lf 1080961229026328720) (lf 981884785868357686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068439) (lf 119861129461846) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 8781370837496880168982) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 1144040758518464614) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 1117024660526923888) (lf 4228309023) (lf 4228309023)) (node (lf 123710025195735) (lf 8855446078252865290324) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 972878685319921696) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 999917876880851032) (lf 2483134469)) (node (lf 12148121765) (lf 8855446045267516456984) (lf 12148121765) (lf 12148121765)) (node (lf 129207314800843) (lf 1144040761269928038) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777095) (lf 6493929528659879837704) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 3539327) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 15704752234) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 16107651184) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 7969885227341442498568) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087250788484) (lf 14630838362) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 101167217918116) (lf 139650460385406) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287332377) (lf 126458870415456) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 855785094336987158) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 1116978479696379928) (lf 4228128799) (lf 4228128799)) (node (lf 516145) (lf 123157786034272) (lf 516145) (lf 516145)) (node (lf 8265145767599913156766) (lf 8855419057754612645974) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227927) (lf 8781695102167609573408) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3277151) (lf 8781695118660283990078) (lf 581639)) (node (lf 10847144912192639614982) (lf 112161730035788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 112162400469046) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 7453178234893030866952) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 12081004551) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1144031963566293078) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 1008926175781453914) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856913457) (lf 7969741114352389636108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 1035940073810214988) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 981901278542774356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554264) (lf 139653681234026) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1720444884563509310) (lf 6125039693076896153626) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966579351) (lf 12080840728) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 16644472952) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 8486511200076538052698) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 7969786164642314584102) (lf 3178789) (lf 3178789)))) (node (node (node (lf 352267) (lf 3391851) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 119858848301146) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 7896161326730020814902) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 8560027915313891016712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 136350985707640) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 112162267037772) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 119860458373196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 6125012669280108625942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268893321) (lf 1026940571136852058) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1053962171115716698) (lf 12416622745) (lf 12416622745)) (node (lf 999919527894007962) (lf 8855491109851092566092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2040033) (lf 999900282681540634) (lf 2040033) (lf 2040033))) (node (node (lf 725166411895472272) (lf 112160387203096) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026937276964839618) (lf 1080980470881976404) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772475619) (lf 9150612004428334268512) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7969930279830390702118) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p36232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44da878c08721e143ce04390f2a1c3014c870509b80ce426a850c0f92141110e0448442815b020c05640ab810602aa222c08908891126044844884e7019413942cb810e0b2a161c08705850b1604382c4858f021c16342c9810e0b2220ec0670839058e031816282d3018c0b4416b80c605aa054c0830151029e04180a682cf018c0b3416580c605920d5c085035506a604281a8883f019c20f442180ce108220dc067083543261eb90c8a0fb019483e51b182ea07ba8d7c605006944be0be81d1223b018c8974807808a018488e407181c601c22c8c5930b22201c1d1442380ce108a8d6c0fd097546ae2e185c5235313442be51a78b162dba3e5c8ad0f95469603d80dd007e02328cdc08503b6466a8d1c031003610128d0c1090069467e0e880d4a13b012c84e47b585fe1b6212ec05d04b901de0308076816f1ed405b519d81fe121406a519b81fe121c06a5199862a03528cbc6e1094546562ee8528a283205c3cb41af810a45040d7519380b202043c6918ca3231f3440c47b1816e20943d8518f903220964578824a277021c17980d4888f0224223481b863603523d9c0b7227605423d7c0b70f5e1ecc456889d0f2e206c8c7840c88970224225518f801201ba8c3d1870895024601c8090a31b11c402c83cd081d462e02c840ea31320bc2515187804e03523dcc7b9016d46162778556a30702dc3d788ad0f2e01ba8c0c05902de0542856c5cf215945fe3cd8832a2fb1ebc05b4807900e02da44cc8b111321c228bdc4ef080101ae02c806aa2f31e6c3ff513f81c244b602c807080d700ec035400f82de0384170800e8fdf016401e806c8f87173c253400f80b21f0c43087ef04b6003c003912c8f8701643cf87c3227d201e3da888b100d45de3df87ce8ff321843fc4813913a204a8bac21705ad208640488208f1f1e3c05b51738f6202da898c0b722620652856c0b7094e42b43d7517180b20364046806d22df1e6c3d3516d898e160c2b4516b85ee0ee2154c07f0551451641b88090f591eae3fc88610f550b4604180f105a245128b4c4c30a82444a3c9c7931081459e25e85d4a2cb1c6c3a35163916e214e45888529147229445147b78f6e02da41dc8b110754586392858b0ebd457e0ec83bca2bb199484a511f81de447a459c8b51166442a8adc48901a9456624a85c2a2af018c0ee835502c51fce45687f28fd722743f551558fb21e6e44e879aa2a70f4423647a5915e1e923fdc7fb061d4546842886ea28b013c05342ab80fe0174109914505561fa43fac8af0fe9453e02e9144a27306ec3f3c0b7011e1e3e3d788ad0f451e3641080b70f1e1ee23c3c7e70fde1e1c3c68797103e44e28a6c7b3016d44e689c806ea29702dc20787b32293227440d51478fde218440f5145842609728a1c3cd09f2104a8a0c02f0595435602390d4a27f01ac002814ea27b022424180d48f7f22743df513b8f7e22743d951398012103a88fc083036a447a3ddc8ad0f75448603580b722421e5a3e8c88b0fa144a689487e6a26f070c0a7513586020db2899c8ad0fcd1f3645787cc902f22b440b51318f9a22bc3d841ad810a06b2897c10702c544b60a7806b22571eec894c8ad0f2d431e04490c6a24f1e343f75125916e21fe458887ea247021408781ae8ff702dc3fd9121915a1eba88fc04d014d224e05e80bf07791e463c88892a23b03b403b511b8e361d7488cd0870e89445e04281aea117149c29484910b810ede38d908a876b0edc06783b4a22b087c1108716a2271384888c8410e921e4e3c988a88f2b1e54459510f82ba0db2886c09b08d9442e38d875e8f2b1e5444f8748a20344042ea51098e361d22883d0cb0069441641e84e0a2071c9c3af4801916a2002880c83b1162219a44dc89b0e1120f6452883c8f8f1e4c3e34851916a214287fc839108b22d442250fd87260e5419982c4a1f700bc0188608a1f3026c0fd81b6a1ef1cac29c90f5829613fa879c2fd058543c617d82c4a1df1d14876c5d3097b228c4528868896b12d406084bca1d71c9c1d08346a1d3130426f50e7803600c420042198432085c1cb50e587260e5c871c087042e0bf416250e18676042c09c50a987ae42a286fc08909160f5c22550dd861e1f9c45687faa1b712440ef851d0b7d436606080d10401435e033841d0e76106a86ac06101ea061c03b50d3903a1f0644587c0a1a3107431dc63b0c861c5a867c327067d433606380cd0069432e10c821b0e2d149639d852500ce122c20e50c980ce122c20d50c7891a112a862c72d0e6216f2861c49501a9430608684daa17f1c2c3888526a17b07542df50bb8e5e1d5285cc4710949175e2c385d6a16f062c2af485b915a216a85ac1070275082605d80c90409080e10480bd040542ce24384baa1631284857c817215b22b441750ab85f21b5a854c0890916110a295c52b0e1a1492853c487097602f42e150a5848e1892851c4850b83019c1e7841c8b7b170406885bca143121425d509f80c2121420e509d80c203e403b509b890a106a84cc251047a00d284bc7210a861d2284ac7470c22424e4508871916221c2848c7150e1a0de4137836ca11f109c2b6508d8e36196c32f86610d3a422e3a390898eba421e44f9085916a22ca841c71f0a761d22840c7210e9141fe26684cf006941f610e82fb04e541ee2c184c70acd) (ReplayFast.packedGroup 6 0x4be626185688c2b185497bd0930e8d4b9603192e4a5eb134493e46138be6184a979d2d701aa02141cb52f1a4b21a0a977c6e725db1e4445352eb91424ba641d84e0a5cf20f44405237a46e1032972c0670a554b8e2b28428a5c3014c09f52df8ca209ca96ec0bf040d4b6e3e887a9011d06560e1810503294b668bf84a2a5af021c17e80d4a5ab04541c591170b620ed2969c115222d1e263c487988f67016c3d952d180ae00d2967c20f05514b36300873d0e2d4b2e16f820f05594b2628892c783ae043c0b552c589221082953c48b254d4b0e0ec838d05fa0eca960c683257f0e6c1538390a57b216445e885710f61a8434087010eb54aee842875aa57317c4308486f898214c427048618c6a218443752b789824ada880c4c10a62162c88084e0a56f14c48b084e1107a22e295ac23f067d4ace38d9168a56313442bc4143821206a209ec143003604f2957c6a10eb94ab6388861ca5570bf41dd52a9899613c2953c3d7083921ce33084078c1e21cc44043ff87fe007c20352a581e602aa951c05108be4a861e88400a53f1c4c311529d8b0e175294dc327072d4a6641d88710c1e1c1426f529782ba4a5639f852ca5271cfc1b5529190f61a1a947c7110c3e187402b83d308014a361fb8622a5171cfc0ae836aa5130ae41cb52878a66444a942c6a10d094a0e2fc8692a50310e42bb45d390ce174a93fc73f02ba1534293527d834615e293dc5fd006915ae2c3856aa4f322a43a45105a20a215293bc2fd077149d63f08830a4e7219c434883b114613843818748a4e307ac2ec526f8bfa17ec01a526d8a7a1382935c4cb0aed206e189881aa4d307ec0f980d4a4cf091c19f526585721a52931c5f90c3d498615c8390a4bf0c9c1c8525d842e0b1292dc08100fe493a92cc8a31101495e3b88392a4ab45b4929c85524a3228c3a4524f8be61a1a926c053067d15b6261856ca2bf0bf41c6915ea4971cdc3ba5249810211f44365247810603bc06a5153879e106a7c0c05101513d2e223915308953c2678481c31e953c267848f0303963e02784c1c9038a07347844f4b838e07147a552458f4a2062770c0e501b2038c7705243879a4906207923fa28201ba91ec03d01c601ba91dc5ff0d2548e601e840f246f45040364045808a02a291ac5af246713442bb523183ae043c0d4522f8bfe1b523ebc08d0fae07ba916c5070aed48ae0eb818102c548a6268859f0aed477608481cf036206a28ecc3cf0a3a47720d6c0df0082476208bc1a9035a045c2bb522783a2081a912c0a5036d488e37a84baa35f181c8d752218c8e193438b521f8c121c5a90ec3db07b21c5a90dc1b5243544c603f82e9226144a6894825ca43717ac1015219a316100290bc4850839485626484f0a4270c9419f521188ea21b22f0c5e1040d483e01c8455241b01b48b7808ea417060409c520983be058a903c2f90de60c7a902c7df0455480e2fc861ca37f05f48df519f80c6467a900c0d9007201b28ffc0d3096d47f61dc91fb87760cb41cb51f983c2430a8fbc0f700ed47d609d814302160cfa8f9c6d70daa47c62ff8698a3df174425051ed879210328f5c6bb01a947a6083816a8faf1e943eb51e7a31610128edc49523b5430e18290c2a3cb17e434c51e38bfe196a8f0c5d1225a45568aa81eea3bf0f3c28491dd8922106a8edc7732395476622a808ea3af1e5c03751d58ba207ba8e9c485096d47462be85c6a39f0f3c20051cd8066100a8c4c86d2311472e18286d6a393047c11b8034a38f04d42af51c5a196094a8e1c4930b81470630d82a2a37f06d40ff51bd809201da8ddc3c9081d46e60ee911ca36f17c484a51b5860a1da41dc51b3905e12828cec773060a0eea8cbc3cf0805464e07984610155462e1ea83d30e2d46060e3886ca26f01b48959136a2fb0c143b483baa2e321ac2e9514781fa12da8a1c36f02c944e63cd806ea1a3449c3cf806e86df1cfc1b4436786ce1c3c1b748b584c222c68a3840e80e3016403847e780f61f9a457c0db227122b603390d0914b011c03b489d81d6465a44dc47923251e1e02f87868a4b1494293489781ca12823e1c4750f85225623d9142911b01ec8b8488b80ce4672443c1bd2301003e0de800e910711cc8c5409180f60242155c2e7055501be02c806e80db0164036419580fa065212dc05d04b5025603d8094833301f40cc440f80be103a046c07b011910ae040842a881b017c206441380be104a208c05f0821065e03e819684bf017412f426380ba098a130c05d04c1055e02d815682a3016c0a8415380b6054a0aac05b02a9053e02d814e88530204214408f80f6023a049c07b0125115e24e8456855b01fc156442d810210b243ec8a51135211e4528846900722944014873914a21ca415c8b11055005644e80148fc722743f1486d915a45f23c2c8ad0f09208e4568886901b22b4411480b901a202a3e4c80d0f9121ae436886a90b321b442c484990da2122420c86d108121ee44a888290f3225443d482d912a20b243ac89510e91c2645a870890c722d443e4861916a21e2404c80910c5213e404884e906f202441b48159012205242fc86111191f9643087e4909b222c42f4811911621323edc88b0fb51e2645787888fc322bc408478b915e1f82384c8970e1100563c580148f131e2400a47858f0a005289bc10500b6)) (q (ReplayFast.packedGroup 6 0x3b4022542b808e041c0bf813aa853297c53483e714c1509e15b82d8a84b132c2bc414383b6050aa11c717231650863018034a2331c6c88c875aa83f0f2c2278428a83b0e5c1de541b8c7e264a878c21d21e146fe0e880ef237d506624685730b85505e30284370d254e9600f83d127220c949d246d1842a09ca367c6cf01a61b42a0ac2b905a921862f892b90d4a2182a09c78b0fd1504602880a6a4eb115402080df08e60f2493a91ed103245243f0883307d614fc250527588aa010406f85350a720fac93a84a0a81f14d429c853b1b4150360258076a6f31c742f893790e8d4e9e31893a6a8171e9c3f1822ea813130c26f5407a80622a23cac7950eb549e614a9278a80b15cc0d5531985521fe498c540390d61762a00d3d709754ffe0e584f902a149e6144861e90931c7c27e884924f14ff63d2808ca2ab06f4070915492eb4b944ba53fb80ce019439d865a801f0d14007515582de455403653f98bee18729fbc8a70e95096e106825aa7eb1e4c3a553f380ce018c388870b0a594fc635283a1260d4fbe38a93ed8e1e14b29f5c71f0e91453e173914ea1171cfc84553e9807244da9f3c8b322c91ff6187878b0ff94f961cd93e383464eaa40ec709113d002e40e91490f8245340058150a7c317dc30f53dd8e221c2c29448af80fa22ba4b7c97512de197639d93d48cb3197438586589ebf06f47af53d78dee1bf415153d38aee06aa9e7c71b0eb54f1621c8692a7870294236418f831e4f0a9dfc735277d1ec63d88428a78713bc2af5313879a10a2810c1c32625230e39b93d490cb21ac2ea4209841214bc461816d204224744a193c10baa219484287772483256c9e29102a0430dec3bb93c28027004c00392409187082406680cb0192230c3bb93c30776256c48e88c5074215442e2902091870e1446153cb87da1f843cc53c78f2e205c2064f19a48a023a104d3cf0412032405d80630046005c46293c707020dec10393c1123a3c647dc814b279624f49ea813ea79f08241c293cf207d08269e9806700c601841c293cf032214ac9ee8209025224e29e9d3d30e624f5a9efc73306ee4eea91cc3c924714f764a18531127945e68bc830ea7a723149eb93d527a54f3606680c900ce018c2e293cd0b854f6e7928e7d02de3e1a9ecc06500c601847448f2d02de3e529ebc8c5127a14e44a153d580ce018c2648528a7a724e429f8942a7970334064873127954f463f083eaa45f196c917865ca79f0334064806700c61ddc2e285c30e624f362688528a78f032405d806302da4f1c9e6817302ea081c78853cda78e05b406480bb00c63d0c0b782071f3d4f2e39685c4a78f05b406480bb040e4f1c031806127933aa40b88e40a78f01847354fa182de3e8295dd2bb10c94f161d0895aa2e31d7c8b888bca787032c064806500c60d9c399836d065a0ee2461c38111854f064a181eb11894efe03380650d7e19729dec24d253f4a7c19f53bb80ca018c192836ca773019c03293b78bee196a9dac79d103a1034004806ca7671a3c3488654a763087418c82c48f0f1e1c12e53af8e221c5411353ad85964eae1968392a75308349d3c2ef04b94e96278813ea273128489c8832a747433420e499389261072498c089010e1a7433f8993126224bc9d0c5ff0d354e7e06080bf0ee61b629cec45f27370f442215399817a02fc0b585b107794e5e17280dd22994e562b28198a727070c08281568f6f016c0e587b6a723134c9c7c3df0e2d4e360be8164a71715cc854426385ce098a9c4c05508054e1e17a82cd043a0b129c2c1b302854e0e2189234855719fc1555381a6fa1c5a9bfc1b70212445a9bec48f0d160f7c222537b90f6215a9bcc8a110e2183a9bbc71d0e894dd626493738e7e1c5a9b8c5f30c1d4dbe0ae873f26db13442bb92a70a594dae0e992d6a57b161c95e87050e061a04892875aa57b161c95e935ca6d31c6c3a25367887211aa950c61f0c3a015c95053658e7e148a9b1c43308d14d8623685e509e14d7e35085f3080e1a029aec5870acd4d6e34f85f50d014d6605282d6a3e3022404391f0a6af020c043824d05b144a6894806e9327022404386ab0d2e24c24bdc089010611a24b9c089010e1c2c34c497192e225cc2c3897a93130224042857a92fb264c4be858b1311264e2c1859313254d56842875ca6a7210426f53518d3a1d729a7c083010e0b5a9a6c24305a54d2e0448083095e11a29a4c5f30c214d1e3909168a68b109c34053438a7e4d0626184e0a67f0224042933aa67b130429a84e0a1ff1cac0a5853509fe43fc270533b899615f299cc083010e0b6299bc6390e2d490e23c9242a66b022404284d10b6215fa999c23f05b14cc642088a921014cbe25d8468a65b161c2b4532b811202148d4520d80724832994c083010a07e40db48d591aa44bc993c083010a06da3c6c78d08194c9602880aaa1170574264908b09e14c8e11182250e2d4c86199931f8e2e08941cb531da0f614dc2c1931b90a6219c2ea531980fe0b7c3db531787a6132420053158bba17123c2c05d041a1e12989c1050f654c46040847b10d94c3e106822aa61b0134985c0f1059a02aa984c1d9071a06a2983c7230eb94c1607d930383a60352980c0fb25ff075406a52fd8926108297dc6691aa941e633386651a9922ce459889ea0db41e4801863120d9) (q (ReplayFast.packedGroup 6 0x148aa94c7390ee9549e39a85f70cbd54964208876aa47123c17f951aaa431cd432f551faa3a0b2c069844b07be0f4430e551d844a085c30f551b859600cc22554eb97ea53ac5fe55198e3a51349ad5253a4a6536aa76c66729da52e6a5c88b8aa2f153c291551582ba14aaa89c66726ed5446388870b0a4552f643d839b2979543e3528667223554361b5950b83ae043c0d551138e42444aa84c3e30c45541e39a866f0ca9541633486e6aa07123c36a4c0d8a5e14cc2918c0ca20b536c261853d220953aea758c02a8af515c4405501982e4af461b54ff983e4af462549039206536aa7ec8a10e954b9e97384e0a9f714f484054f9a722112aa7bc3e309c953d61cd8193072553ce33685f729cd53c633c94a8a7f319b49fc54ef90fe458e44886e49873309c6208c4517fa306c61c858729b6458ca76c7230d4a1d6aa75cbff257a2fda344d4db26f61a22a72d4e51b6153a61d3836aa9cf1cbc32a54e58d4a36a2a71c3a11749355635086ab1aa9538635086ab1b55526629f949898771a843558c3aa9bf14dc68654dd90b2536e261935ca9b300d419a94d789aa1c5aa6ad08522c1371e2c98dc6981751fc5468bdf0e361d1488d88a10d56214c605907b1831534e26a815f2529534637b846ca927524c15880d526d607449f68392a9871c3c1c95493896611b2982c44b252300c400f8140a50f12bc7a549038be64a4442b431b92060c6a4bac4c1250d245e88884e6921b14f42734903811210d421880a5120624340db857909b2245c16d821700a6530a48bc91105e603ec165913b003a07c409f490d920610c421a81a1033a0294486891705b52436044890c922f244418b913a9223009406582ca921b085c12094c292070294218843501120ac40d182b525ea06dc2bc810d271a1c3438a839303a64c1400b8065027e07e40c4836d07761ddc4858911122e24344818975266221ba982c035260a524aa67c5d9097a1d2aa66c3bb03120db2a65c69f1b5d520e45987488637520c18d46898bea1aac34454c9a22221baa63c2170c450c6e18d8a76a98b106c32f5437a86e356aa61c2cb019600d2a42c66f0c3d51f6350911aa50f1c7c943431b8af21c541c9839b056a136438892b1086a0a9c212831b28fa52143bf8a87151a2a2494286a110f622ec3ae871b0e4a3042a42c43528fa0e6c2128a87151a2a04a428a7d10f6530645d9160a97f21eca5ec8bb0eb951f604484250ef61ddc1d48a7b150e234c01a94bb150252045418a8b14ea17cca3e9080863715e438a839307360ad415884d9256210c421a80890f021de43be831b14f6234c06a83a7151a2a045458a7d14ea52048b09087210152ee1fd9491849e188aa41d483292229daa5cc8a322c9524615a81a7086210d404488d3291a00d4258809d29210c6e05d809d063600d2a5bc6a5260d52d618482daa9670fec236431b89660c6c236805705b5523e33b861ea907520ca4754b18486188aa57c71b0d5617d4a268688a91f523c53b54aba4b24ddaa54c2430c49523e15a81a7291e10c421a8089295612ec05d94a8a95b2b0c3348ac092eb14bc29e853112e952ae21880890966234ca4654a9a92a00d2a4fc71b2129523ea47949f2939529e121861ea94b22843a254a38e0a1a1aa47c2b5034e11b421a8089291e0fec4698034a91f11b421884350112101400b8057291e5232a50c6770c4926ae0f589aa85f7087417d82caa93f007400d82cb019e06a2a4ec1090281526e29e85311a5552662988a02a92f14dc50d549581fe524e12082daa92311b402b948f862e0b6aa41c4350146520aa46c2b1034a0352a45c87b26b5522661d86ab1891521e17f86d4a907520c0d38a76a90b2a249428a8ca90702244698035056a29daa40c53d0a623042a3fc53d17bd51f692c8686a8f7073c102513981ca44e23ebc0db0fad472612291c8a263071489851e181ca4782a3cc0e5285921863318860a6f319949bc53b581ca4ed29cbc07b272d46c607091b0a117153484552d583c24b521d1c2e9074503e607c88a4913b11dc44e489b81ca226a861c0832185489e07d9226a8ef00fc04753b185f64ec295ec6a125794e560e39394a61f00ec98752fb8cca4bea982c2f7260943fe26090fea62b075498a520f81be483aa3ac2e905511f0e07487c2912b017c44a541f88e2507aa0cc1db283150160ed9404a71b07449c654738cc64ae296fc30325bd51c61d09102a33b07848ce522b821e48aa048c0d9012151be02680a8a8db517ca3480aaa8d7111c222803307ba49f41645469803a007ca33c2c501a61112009c631002551960d1857aa8c7068ca30c5790e2a0e5aa2fc0bf01820b140198444a8bb125417f80d4a8b71c3c1c85459a67a1e4c841545791461d1aa2ac1a32849514e1968368a8a319a43a5544fa6ca44baa26d2590e91512e389865aa8931bac976874aa88f038c00954458e2a0db2a21c32707251e1e24782ff0d1e1b4a009c0130f0d510624a81e10ee6170a131c21304c550fe39b84d10b62148aa1ec5b1256150ee0298140a00f40dc824867f200d184e1f386128e531ca438f87251c4150e6a1b8d590d3e357aa1bc6a50d42354aa1ac73d0bee1952a19ca110cce282aa18c73f0a3a0db2a17c6630cd2355a83ccd4f20f23522446c0391119430e03080ed218550b62e884a6808b) (ReplayFast.packedGroup 6 0x10945408a8706321bfc3308673181553c61cb839103b206aaa75c45d0dfa0b5a469c089035e10d42189461034a069c469881b05aa0b5c05182350069523622d848309e21334265844aa89f513c29553618e6e1c5a5d5c48309751d3e39d865e8adb15b4a468c47056a29e4a5184ef2786120c22583df296215b453c8c47291a0ad405294a309de4f0c241844b07be022483f812926c22eaca6e855d0e9e12ec38b80fd071e06daa6ec77d0ab92eae2b68a79188e523415a80a5294613bc9e184830896022483f93610a5e10942a59435097603f40db838f27221c6439b8bab17b5528e044907f09e20f44a49c121006950d605282b50112311ca46907f0562437ca1a84ef2786120c25980d50336524c0db54958cd22f72a46c01f07f2028ca26c44b090611b2a1ac08909e214ac1fc83d1020e00d298ec66106321bfa943c01f07f2028c22584ad08d94a1606883baa343175425e87449867022427883d1234130c62c58dba97570a9c5d5944d1865300638d925097eb042409c456d899615e45db8431086a02240d188d30ad92f2616782cd053515b60d382b5291a00d404e83f9292a11b218dc0d102c506be18d90df14f20294a1a81af17762f2488b81b703ca30c40fc818b02fa14ac2b6842529d62fdc5fa8bf30eee4c746004c31a5c204fc16d801d05e60b2a5e4c02f00620b2c5dec0d308952eee06780d12a351a260ec83b88ba7214c2e9456d854e1094344877b178a2ef42b68bcb250a2f722b6c0a50ada033c06982f326fe112c16d81f900624b82431c031003e04fa344c6890e86218c3c14bad8986221629e95390e95218e431951f0cc21a24a9182fb21be549c5de84c3177e14f4a9c93771785218e3448743054e10944428bdb1866218c43f84c318622244a9a92bd2a02308a442c6890e86548c17d90df054e10945e28bbd175a1ce43ba82fd059615b4112924f0d0e54842fa8c2e8d13548c86f84250d12547c44295410cf22eaa442c77717911a26a9190df054e10943448bdb1866221442c8bcb2a62536c5df46898eee2f7a0d7d43517760c6c53c94350f021de421281af177a2f2c8828bd4835f1e040d78779054e10945de8bcb250e27a4a8f877d0cd630ac3448c3ca50f493c44294dd177d27a63be8c34835f1de40528425183631143be952f18864a1c4f480d301a206baa1aca79063615aa936c71b22d2283a623c0272a7d2e9e2698034921f1e0469e490b8be65134343487d86320b6a2b5c2b50562437c15384250ad6534443e950312162f6c4878c4717fe300c60092850d421c6c440887b114622ec6208ba70e8e1984333943517f5311e212856d17ba4a145f04c39a5d61d12618cc49220a30a25d5cc4729fe30aa487cc1f183a308494286a10e36220443d88a3117631045d587470cc2199ca1a8c1892175344a8190df084a53cc3bf94eb1872242c2b686850d0e30ec2fa8c3e92171dfc052890f2a7653c243ec2b50ad60ac405282a70eee54dc3bd887d121654ec9e1848308960f7ca58487d884a2f6c3bd952910fa437c261856d0d0e17bc38085f52a0e30f49368c2490fb2fd460f8c15175614f484088a12a7221fca51456b85620a9c212856b10fa2f6c6188863186621fc2b6889117f22ffc6018c012a0319a4a964c338d0e17cc61b92851865218e60b8c1f183a308433492852a5a218c4474c31aa06437c212877f29d654c42b686870be6308ca808c328adb130c0528089084a2204442883d10b215b40c984e507c64f0c241844b004e00c400f8c30aa63305c60e8c210d424a1443d887f117622446208bab2a5a19843319548aa5b1a849af86e507c6545624c93c298831c9c1d0875c93d306dc0fc92b313d121f62b582a7084a1ddc43e8c412a5254b43bd8bad17f22ffc6009515174d2eb65ef84c3175a2ebca9e8c22a4db14f4a9c8748975b17cc3438881114620f49368c29175a19a43908746aa5b305c60f8c1d175654562f986690e42515c3434c4185620294044848f0f0e112c39a80270062007c1ee83df07a24f0c618838f0e2d30c60db813f01fa30360f880d490fb15ac3bb8c3118362ff46208c43098619a443e952917661c843a395392a5921f660d84c31882437c34e848f0f0e112c39a83dd07a230349e184990dca4ba4448456b856a0ac486f82a7084a1df43bc95312a8e21f45fc8bf5180630042f98687110a21ec42c88bb0ad61e045fb456b8b0e15ac885947103260e6c9d68ba690fb1e043be80a5084a552c26189032a6a1c6c8828c230be61a1c4408885107a21f442c83210ada159c0c98593036e0e4c60381d309c24acc1dd852f2a2a278aa9acc37185a17cc34395351101240e61a8c4b120630aaaa5c77d084a305c60f8c15184217cc29e86871102228c9b490810cc219945d59549983209bc32c5547891e112c1e886f1278554c660d953117f955160fb813eaa87066c0db5541aa5e53cc61c54d1814a1e04a6883f32a7654fe066844aa9a302949e194d1090618741ef844aaa5f306ca978bfcaa7b14f4a9c9080aa530ea4a94553b81120fcc1fd844b006a0304068819f036e04641035539914220ec93655378ef21dec052848f0ec61e1c22585f707ba0f4438b93c3071e12ec07e81b6aa6b20f4936553387c64f0aa98c4250efa1e04a97cc43188a309e8828c26aa5b1dec613552b8e62)))) (q (q (ReplayFast.packedGroup 6 0x2a3422483d107ba00c401988732a462a0a439c2a7084a13c429794af15091b0ea96840708920f7c1ee801f006200cc223848f01a2034c62390df035e1094a9482c516121b0ca51852f16264c746138b0a8d8703440698c0a880f1de4a9686c3005e00cc22580d301a2101c15a94fb1815101ea9686c30066112c24784ad01a2034c199801d035e311c86f8089084a295c5de8b1318360f8c20388731615306e1998b130066112c24780d101a6437c236935326421c343888c1b161550d68788390a64302240d990fd26420eec39e8b0a977b2ef45844873aaaa17cc15390f1249e21cc32c44078be6533433284069837197c60d90f129554d4e0448425224a0e6c0d990fc98371c443869558977b00cc22584ad06660fdc5de846d03660e5a361c1af2a5a1e0462386c3250e29e405294a32aae11b4a758129286a5372361c1af2a5a1e046238a5726a6523460d8b0916265584a51852f084a4c7438d85f3188e04cc3618b0a9837120c25986fd0dee112c00f825302520e1c03b82a48d87555c0998c4721be0224212846d024206cc01a83df18361a743618681297a43f260dcc1b298d5236623832d291a531c0cf955caac30284aafc3f908d955760448133006a0f440d9846ca98f0e5c1c982fd05895236241948d08960f7c9ba812929b94d4e62383f7298e54a45de955d08da112c19680a126a555761fb94c72a522ef4236844b072e02840cf90cca98754041dd94c312052ef6a948bbd08b1556e1969374aaab180caaa83910e1a0eecaacc2710cbd555e27794a2aaab00bc199942307221cf41dd55538e361d24297853709e2132469155518b263712aa7c713072155368b38748aa97424c3a25547899613c41e89388aa7b17f411c861e8cd717dc335861caa771cec38b5535865a54c61d28390aa5b06bca2a8a78a9eb014c43e54dba9ea442a892c6ab299a449498354d1865a1ccc38b445988b20b12a63c4832a52112aa55c3bb0721515e38d866528ae5332a40c32d07314d4e04480d301a210bc01a83bb066a0e4297bd2f726e14c76a668665295506be0d78bcea4a753348928312835f1de40d75105a6e221de9a98876988b123c2234c43914220ec4864c27aa020eec1c88c1b8e1e240e3398654835f1df40d748bb87ce34120d7c781035d11662fe94c6835f22ec0d78425188a306c6138c42835f1df43c088bb08b206bc86f95290896123c22484ad2a8e2c4c2128902985b064c5f7c2a7072d240e5828b0729b6161c8828859187a22f4189c6ab0e461d6a0d7c459117606bca968448835f0c4c45d94d1035e029411d82d891a70f9c94c456b84de54f222cc459117610945898b05160e441458844598ad622ec61690df084a111c22480d30906123c1ee9253186a2fbc60f8c2b0986240c22c82a70a5e234ca40525397aa1c6c29e95310be6494c5f383e7263a54d2a98c53d0e36494c60b4c2d862606bca7d456b917610945468c371842312c61684c30a7a11645f8856b29f70c649ac445987ce137c41f8875105a21ec3098459249e08a404582a705b153563988716a9830c841cb4c0b8356302c1ca53edaa6221da9b5c3a725ad45762c5875a91771de445d4bf38be21c748ae48bbaa764fb445d8bf326d629ea5f9c781084a22ec5fe8a7b18062fe45fb81a325ea518c2bc8bf3054e1c54927839310f60e6ca60527b8c4a187c1fd927a91774fb4a9d88bb14ae4daea8f84310346518c2bc87110e2a43941c9862305fa117c1fd82c5036e5514012936a93d30cb4489c73d06d922ee3c0891327da22ec3be8b9c9177244c9f6842513d2295c0d192f528c61df42bc82a70e2a493c1c9887b073622ec6158c1122c2312a489d3ed161a54ec21893ed084a244c3c08b1314ae2beca7d8b0725ea0e8444f94d51605244e489832d11c22c4c52b81a325ea518c1c98b03054e0bf41cd83a7249e4bcc43d90f9117645845834913865a547c54189130346518c1c982fd074e0b14979801d2a8b026caa281b6aa931cfc0ae8526a3330c748cc54fb95f653ec583551b8e3a546a056c04f015954ee9f6953b28c6295a9c7c3dd271d551e335943b2a83196413a86feaa7f14cc29e8dc4a99b17d43558680a8d31f8c1155467a8ce51a4a3690f1011251ac0d192f5036e034c068843b219a15e487e82230e1a04fc9c694ccaa7754ec5e7553d8e7a514aa9dd3ed28ce54ec1538425161a2c2457f8a5707ce493c0d188810af220f425f84e4a8cf00bc0189466aa7751a4a948445219a089410b84010c4554de02780a8a8b70c2416a48d3a6ca234c29183bb28b54c1618c9304aa6b183c8499368aa632104273552f87be1822a96c3df0cee4a82a94c3df07a2549e33b861caa4717dc335861f0c3a093c1e890cd088950ee2fb866b0c3d4fb69f6943b14f1547e26c81a70af1546e33287468ce319c4a73550787ce43a2a80c32d259953fe1eb848b088953ce38a8392a877068c2bc946109b20f7415a84450f02030406890cd013e06dc0928206a7db06bca318312a60b090c16a51fb87a252c2605c1ab23f50c4e3c0831291a7234c0ec81dd27da0e5a469c391072a1c3c0eb852c8627234c18980d126090c4e0d78c0b072a0e5c19683350ef20eec189943b05a9302e3be81af11a6437c0d58031066a112c1c880d30ef20e6c1dd94d314f600c4225848f095a) (ReplayFast.packedGroup 6 0x2c649a389c8905b14f42618427048e138441f8839108220b442888a908ae423c3a583e303261984ae354bd970255dc5b488fd024e275c12390cf06e64d1c59348fd91fa0c9cab78b8c91fb23f4ad88b8291fb23f4ad88b9c91fb0c9cabb88fd2ade2daa47ec8fd024e271a47ed5d3064e04c4ac1853f2b622d6c47e81eb084e1274ad685d9297a219c5bc883b10fe573c9ad8b98abab134c9b055d3ab622e7aae8c73d04de0dcca2955cf8e761c5cae6c4bf09c156c6193956e888f1234223556f8702499aa8ec2470c414f7e2698716847b2d2411e8d5baaee2d0a11ec23d15fa2d1c6ad8b54a0e30c9cad8819f0262560cad6861d0c3e0fcc84c4d5b96a634162c3871b0a7a494442a88b9265a442c0c9839b2885311e6ad8d04847b19e411e49e3864e116211ed0712b3e1df49978c4707e62bf4a8e832724be0e5c0ec819f047a433c93d8377004a278a11ec23d27be4262838cb41169255dc5a390712add4f7e9ef89e2aadf345c68e8427257a1df468c5071aaee113457e83272b9a2d1c098819f2b06049c5aa8587041256b4ae7956f169e155ca4c85bd0b0e113421392a120e1573e20090990c4155be269956e93c70c9cac1803513c6032c1dd925eaadf1cc4ab78716ab9b565ca6390e5003a00cc2008620ab971a8462055c986f61d52623d59f188e56b430e52ab872e4aac1c95585803a5612ae3d5970c414b06448888f10fe42143ad87610e024b02ae2c4c125d1570e1f193f4ab831a84393875aa1fb0eec87e55bf891a111222cc39707260bf422c54c98e3e5322adec8a1107621baaddc4d1264156e61538682a9830574a7542a986f2443a00ac20f002a1fdc154535d854e53022e9c5870ba64d72adbcc430e9144463909111281143b68768748a11f130c847445988b20b14adac01d00661002ad9c04b053d56c6acb90e50c3d4cb6261932cab5f19dc1248624ab5b17f42fd9560ab5716c497a55a987e6188aac0c66f2772560430f559bab362842ad3d47f0e96228441d84df179d569629e8541140d4bc69788746ab471c8438e8c86ab43437c29154b3814252caacfc01f01420feca26559d8d561a0aacdc53f1a89566635083b6a7eb4fd4271556f833e066c0d180850bfa17ec866956f2ac1565e38985fd298d565697a84d1265616cc2be92a3036e42dcaca870f0e7e4aac1cb55958e2e4f34aa955938e3a30faa3fcbd528fe2f3aac8c0c32639563e243843108c5563624685c4a65f020c04480b9018e4cbaac3c6770f05537e04280212ad9526eac3949b29be346aa8ed51d13c5562eaa98390ab13009411382bb01a9503eac3949b2ace28a4a078d90ab0f3444ac38d4493c7278cab055878a663482ac2c02f027d560e042802b298d560611c9560a21b03f48864c478176311a654c71b0e421c746544c47819a311c25d8462aaff17f411c8622aafb067c872557b8a86277aabcc49d179955de09a8afcaaeb17d434f868297531c8438f8ba8aae7199c5ec55718cb6195413686d49827277c29c8bd0980b30146108583182530162c58587180955be2e193f293c7032c16249e193c2278c29d8c0693c3150c29b89e0a0e7161c355842720e555b61c98395010e554aab5c9d90a722de2ab4c085010e0e52ab3c5430a6e280aab2c4c926c1558e05c80c3040e4c9aab0d553006a55760cf94c6aaaf494c0cf9556aab3281c29d8d20aaaf494ca75819b02c9415606085be9f572e0c8b68b789f4f3e9c82a85d11f553e9e2e685cb1f4d55567d490530b9e4162aa9c333066a00d2a96c5fd044d54ae87e8395017e51b4a94c207036d549e86f844706370c6c2964c27984e13c2a26d44d08d5548e38f8721192153ee1f08034a9d70cb41d48739286a0dc2a6ec55d09e1533635093cea98b0ccc2fe8716a987109c95e54bd8b06174c83d4d5b893a356a983c5f50d564b0498354afa57a109c5a0548d8e7a09bc2fb866f0cad515e2fe85f72745508e9779164a6a713242a584f0a643196c32b849308354c7606781e121f9240e399832d07220e4c878819b033e240a95fc551250f19d485d5253865a0ea41c94c9f865a0ea41c84c4b8e5e068c97a9463086a10c42bc90f1290e1c44a624c35806a0ccca1144078992101a618c1b10355307e10a8bda9823058c29642158efa08525dac5871861240e1b8945306fa059242bc3a122c1101e2a5952a842b1e043bc952d042a11241e883df07ba111c247840721be109460f8c2b1896161c9298c3d0cd654044818c35176a1c3c39d8c1120f6215c42c887b117a493c95f91028adb06cc8fe42158ef2101ca968c1f185606bc62390df084a312c2c38c9f250e15b4a758a8b014a4d649e182d90de61be4aab821524a6196461e4c9f880e2c42613c1290ab9306e64f83a11bf5302e39e86030e2d2a1602680f1014d1b0e2c985871b95101e3bc8406897b30dc8928c2e880f1e04a96840708920f7c00f8033088e123c62390df035e109425e86c3294614bc0948be1263a2a144818bbd8e761572542c71b184a30644f388738b0e07acaa646c388920f7c1ee8031088e123c06880d321be10940d58a8d28ae530c54244bdaa5a101c22483d107be007c0198c47035e1b0ca51852f025221cca938c17184627942c381eb0baa12f4aa94873aa4e30da361c1af2a5a101c223844900621b0c06880d31816)) (q (ReplayFast.packedGroup 6 0x119443f92c09147028419381a3024e0e5ca21823d1146278e3b589e291471dc425f81a324a60c9c8728127298e00941cb90f1054e510c1d694bd25ae026c0db80fd01ea03ec14f866111462c6c97392dd16494b9e29e853f13e1228e19381a321ca049c1cb90f1053e531c019801d11462d9c4ea853f09c2210445490971739228e330832703460e5c15388a325ba14f4ab548a383460c9c1cb82a71146272a3b8c1a328860c9c25e877124f94b76a0384e107c620fc232887b2583109492748a39102493c212840508c9220644088a3212e2daa95dc3e71a0d34061f38d008b7f121c2df51a78346132ca7b857d026655ba447d355111d461e05b884d0b2d45b6196943528a502860508b48989700bcaae4c0584f6155c3aa4b778112461a4e9c435024a554a481c20709c514c6298950690b314e498d907a835f07ac29f85d4814308f40d78b09035e08f43bb80a1026a2df45b18127172e161c42c89d2835f06bc481877d161d240e3bb80a10efa06bc5d08b810b0e049c09a89d710b22da20d7cafd180a02840938135168e161c5a181af13aa21660f5853f0ec31754433883b268506be0d78c05026a02840938b470b0e2d0c19387310be61a84960885912061b9c1df8761116e214c43f932d185a1a0a42cc7310a5e21644e3819303d64c6c97c49038cc20e043aa4859872e12f415384bf25ce20f23a6c3850ea906be0d781930efa028448181270e9a2c3c0938c4b160a2164581474d8e9a240e0d781930efa02846028c4b12062ddc5c089d722da07ac29c931a9207312c8d38b4510b31c948b68859117a51c48b0875b07361a844818b24a34f312c4e78b6f16fe07ac29c87250d424aec2ea4d5b8b0e162c6df4c058eee2d520d7cc05035e049c99d4c058eee02840d78c051ab5312e2c391a6980b312c0938c050efa2c342f98b0515f62c3c581872728e21a8426388b710fe22649ae883c9ab706bc3a6c1270e99312e19687330252381a609c327161128b62c3858b145906be0d7832715f91d363bb8b12835f1ddca638397044a1df40d794d1255612f415d80bd063e43c400e90e500ee1d3414f4bfda97e20f20d7c777014216f4a638033005e136c09a84eb0e1a2ff43678c13180a2c3483b81af17b92ff6a638397044a43c40198675264120f62f98682835f30ec34f8c3e81431ddc0d180a1035e1cc499592f509a216cc2d7857d097a53fc2228327065a0cd400f83d121fa4d4c05f813f015615440db820982fa14a20d7c1a32b021c3438a84cb09b2531c1cb948b003a43c409394672b22171495580c106fa02ac1b6938d036d02860d18777035e1cc499592f509a216cc2c0857d041210d425e832d2aa6028487e812525ba06da25ed31f298d06be0d18777047a54a438a84cb09ae531c00e8405035e5644ac785c4835f068c3bb95290e2a132c6ad812707260e6c1cb82a7047a15ec21281af18962c3425e81a30af610949278881107a2ff44378b029ab7068c3bb95290e2a531c00e90e509b2132c6ad813ea8cf068ca33857aab03068c93e857d2b225632a45c1a3072e4394a4589e3219e56441bb92aaaadf10d4aa94bfd98062ff48928bfaaa53068c2be927d086256442e254f7a97a560ca63839707260074012802f05fa4c8c1d680d509965512a5ec5b5086215eaa45d585298d51b624685bea8bf123c9c7844aa6f74dec340540789ca54949b8533b847a2c22939c1a3267549c62609104a4ab272c5ae81eb2113160c2ea4e07a98e0e5c0178e06a0e348742114e078066136c9914d5b8702433a342c5270a5212442e144e3836e013409f44599a1a14e4500423daaee2d0c22c8b0708b208f40d195972aee0c9ca21813121ca531c86780250066049c34290710c461d4c271882d287a5652271c23d03460c9c87290cf0d0a531c01290710ea6561c11e81a3064e4394acb86850c460f8c86794c7004a41c43a98661288600cc098958308b21de43b587650af615e4ac08425097e49542718e071c12380ca45883e905b348429a8a0688b311645868459047a068cacb832721ca531c86780250d0a20b483887531739310e06085c493c715eca35946d28be0344a94445988b22bf2342c23d03461a1222cc23d03461164342d57713c5116611e81a328860c9c87290cf024e531c0198025073604c422c95972aee41c4311875307c6566c273883f10f61a14aca8b5797464adc5bc46858346510c1938397054e531c01981312b06565c3bc876b0eca15ecac084250d0a2e7c34f8b9891fb12749384459aaee2bf422c823c91e342243a4445983460c9c8729597298e009422c882d8a7a41c4311866107c6310c3a5423d9ab608f44168afd16ae34bc19395830eee567c4788b8320e256b429e8661048e495425f84c111f92d5e5a4882d15fa2d5c474907096af08f43bb8b5716a54956ae1862296b31c7c92a4b578cc22eb258cc4c329ee188a416c23d0ef220b24e4c0d1096d23f69b08b6e905b2bf4416957716c220b45bd88fd105a091c867837306fe2c849a389d0905b23f4abb882d17362d9c4e48247219e0dcc1bf8b25268e2752416c8fd2aee52f44168b5f13932d6429e849d048e433c1bf92730bb207ac4e7482da97a23f4abb882d16ae55dc24e8247219e0dcc1bf8b1b1396150c0f59407212d20b6a5e88fd105a091c867837306fe) (q (ReplayFast.packedGroup 6 0x4a4abd43338142238410487b1171d08261938333041123860508327065a2e3c4708ba3160a2c0c29b8afe974723845c780a10f630cb419387b11601238605087152b02028419382090e2a068c93e857d025216dc99f870f11c2469c3b5952a866704a4ab1832d066a0ccc38a9455034615f4ad585b321fa04cc06580bf006a081c21a8b9b815606da5c7c0a1064e4b025c5c73b0e2e228e30094208143228c0508b069713302c01a4b7f897a1cfc42348a3826a02844518b8896bf068c1c948a381422c1c4518b5f01422dfc5c588a301422e3c19f812721ca068c5d14b8f9716228c5af87570142049c5c78b9b1747364c2a08a369737068c26888470726531c1cb835726452e3e92a8d890a76287a5c5cb8b11462d7c0508b7f824e2dfa5c5c8a316be240c0508d2e970f130c5c1c5930ad12dfe4e892b316c1240e38d81a307260e5c1cd82a712052d7e5af80a1026a2c1a5afc0a104262e3a451c0a111452d5e33494b929992ca638d87490ad3228444f8853210a536c2b449e393c62c02050c0a115f92c8638d948295ff2c0c57d8583098e420444f884521ee278e09489c2939f278c308490ba2c2300445c49038e92228444f887f210a493c88584250b0215ea477d2cd18165582423c1a3108e4bd2437c3a90e7245b2423c5b32555028609a80a110de23bc42348f3846e091401a48ef8a7a0c8c6828b4686471c6c0d1839307361d24450889f107642142708323221521ce0d890e4908f211c050886f024e21cc2a189ca90e7049c38d8b5f10e6272a423c0a110de084c5b381a321ca049c8678397054e1c6c423959106e64aaa423c1a325ea15ec4238425121521be1098b5488cb0eec18283010cb102860508465162108260d182130e2a1c3c19683352b0249f42be932b0b5e16cc87e80cb017e240c4e9844529fe007c05581b703160822154c73f05511196050846517191d8626986012a75184e1f393ed0c25119657f80a1042611940938ba313b214fc0f5886f1706161c3b0486f864e02840d19443072e4394a63839b219e08941ab871709a22d5a384c4d32599119657f8213014211945d18b831652161ca3888b71076049c9a189d888cb0c9cac181a328864aac1cd931d25ea2d5a191c581097e49f2109c21306460e7e11e8b8686470c8c109823d16c62c2411e839f0a7a2c8c84088a11076119424fd34116f91196ad5886f16e50e7e1d487390e110c8e109823d01422e52109c213160e127c1cf821308ca56ac39b8b8916f6130c4778b21075253049298c9f13a2064c15387790a820c8c5c588a128a123be1cf821308ca56ac5bd849f0e42049c7d548eda28a128224fc21316c10e7e451821388ca56ac109839f093e23b439b853d160a2c3426188ef15f6494c64f8193054e0c8c450874b0cd21de458748ef8be61c8484088a111320c841c9839103260a9c19148ed87521ec629e8b0515f6130c889449f88ca084c960839f8e56424c1cf8b9b2b561cac849925f28860e7c15381930a7a1cdc24f84c30646228484087090ef22c9a24fc77917010e7ead5925f054e14f43348bad16fe0e7ca6094eb139e05140f5849b8e9622a43e38176873f17cc47788f30cd214f458f88ed0e4242041ce839f077e228497b944910fe0f9c1f2849f09361ec43435097901a1e8a5cdc7791735424e849877916a1424e1d4839b2b5619a45a788ed975a23b24f1c87527ed23b629e8b1f11e61c848408855113e4bdc40083e507d2221438384c5068e1e14106920491034bac3a5472b81422d4a109cbcf15fe119439b80a113c6084a1a4c72b0e95084ead587370426510c92f8193054e2d9c5af8b1b024e272c0f590970a862284454887f064621ac92785630ba90c8e429887f0ad220f42c0869d0ee9084ead5839b16be2d9c4768b1b0be61c8409389cb03d6425c2a18881113e22a4455880110d6202c2ec85d5078a161407583230e0e0d241a381490ac61a1c1098c4a86471c842f988ed03d6425c2a18881114222a4455889910d6202c19185d90baa0f142c4858501d6312c41e86e10ef22da2625c2df26312ea607586e116b30b943fd4aff81422daa4f1c3a90e130dcc8b6446588ca1c24583481d903a4202384c46518964b748498ba913c614f458681a324a62ea42f98afb1606420426088a1113e1c2441d832109be2d641f38afea5bb1194960c0a11621424e1d487392aae0de48b64c4b88ca2f3a5acc1a3297a560c62590e5072e0e4ca6390f1075a007411295452b1121563a2872ba1264d22232c12708ca1cac42a8b592aae548c7d58b7aa4ab15042998a2e9f5745a44e84e078e3e13046e5c66918712d6639588a381422e3242ac72b16c1211e2a194968ee3211444f472b824e1dc423280a12aae228c0c9872b25ce2ca458f8b5916391cae395872113c51cae5c189d9098614fc7d58b7910aa1cac0a58583108e13fa451d55701420c9c703871913c6228c59449e38a7a1d24450883b10de13842618b6e9147276429f81eb1146210c3e4817702962de2451c86f268637023b8c1272aae11940508b6b13962c6c2a19097115221ac92a8b5e88cb0c9c05081a3288643941cb94c7075a00940938771097e228c4f190f1054e52f496b809b036e03f407a80fb053e19845b089d11b9611945c44dcb8a8214d46e54465971a4fd43a583e31142) (ReplayFast.packedGroup 6 0x67cab6559989a60f829efc32d23f5275639f93de8e531ca44ea559797ee502460a559583a64aaaac2c1b7023e5612ac9c325259956462cf92b0ab13109c89255878d6e1a52ac2c0850069560e0e9935d040d56060428087072d55be97c86feaad7445c0db54eb811253aaab3c5c3283255860f08392aabb0e8458a5559a5d64dcaaabc4870b89551638695baaa63196487a90c8aa5706844eb537389a24dca9b2d16126c954a617982f90d29549e2fc86f90de64a8494149c9817a2722a91c1d702c953de0eb810f02c553ae1e88034a9b732dc29e8cb0a9af11242fd83d10c4553066419409193552fe17e82caa97b0f7422154b986da0da4a4cc1dd02c91bbe2fc86eea92f1c442be4563817a158aa45c3050db1520e248841ca8d714bc295949aa8cf10d42315143a2860d9aa30cfb920b20f0480a53cda79a00d296ed0cd006a12dc06592dca8a3485c4c986fea89313640d094492b7e15f2a24c5770af211140d090cca86b06742bc54218d6e4a0a84cc11f2131501e39e92eb0e2d4fde1e79318a7ab559caac537f86da4dae0898716a6bb02fc05e83b8a6ab1cfca6b533b8c3e1c4c19f531f8d321af4161531d8c3e17ec2fe931b823e00d298cc329065600d2975c32f25d5464e0289192a5f302fc06086d88ddf1bbc34a52eb866200d2973c487096d4b7636c86fea583569450085431a2123c638d88f08f2b1c6c3ca51e182ea47826e0c58b1b814a5e0b1852a99e3566c68d4ced99e21aac67652058e7e13541988716a01b403468e51fb8e7e443a8dec0a508d1469e0ae8366a2c73aa44468eeaa2c3157c94b8554a2270e84629500d8a7a351a51dc1f90bd928de80f900d07823e7a516ca2d146e164c5174459a932116251aca3b0b0628d287cc055080204fc192918a98bb0e8462e50f7833a15f2606c16125292e76085810d0e2d2d5e06080d1040d2c060ea85c491bf07dc60646ef8bf2529c2fc8699091e090c16a86ef11bd276e93480d501324dfa4ebc4d90af1275638e8dd491df1d1c8b2959291bf187c16a866f215512c62fc82b90d2a12c40d19461072a0c143b981e123f912c625882b910e70294395c24305b11616a5c93ce897b0e8488d44b1857217e434c8695091e47ec22144ab90e60cfa15dc0a10f0212ac15d813516190aee109852f222612ac25e82bb041212c45aa8b51168a2d1c2c98b56896312c42c244bd85760cb4ac180a109921cfc9ba813309e212f49ea88ef07e21caa258c1350957084c2558b67096215044ea8127161912c6050877f173912ae109820911be12ac2a089d7161e08242588b1293af049c4eb89db09631a843349423077f0efc1db44ab9602049c88542bb865a02840d182bb21f20e5ca638393095600949b542bb83460e5ca6390f7057612c229acd1b142214d4695511381421e0446f8209222604d48b0511391be08248899161961a2c4c5878afb074219a4acc5113824e237c109910b968615044e34a0d9a2e150450649e38052278a4e6d10b0a6615044e6510b96ba14ec4e550fd968614cc5a250f7814256440f985eca1eb1cec32b4b7996d62de429a89d8a12714a490485228427084c57e472b8c12066c0d881b3264654c43954dbf854e36fa588c1a30af916162c28b108e5708f43954fab83e606c49554dbf884a1a1a682c67b053d304e05f80bd077523beac188ee9803113c89c4903879e107a471c5f30d01207615191bd0539084e09a82128b47164c48145a199521d12271c4c3098236fa109c213064e2c344718213065a0c9c19088df09c617cc5828afb09861c8440e44e38426168438a80a10b46138a5bfc14b1e85238e471821384262df63c080a084272bf446f821316fe08245be4ba191e60cfa5becb7d17422e0409392b313ad2df65a7866916fa130c6e5871b16a92df65be8b849747134c9c883e096ff2d9c1048b7e971f1a84977936896ff2da45b6866916fb1a84a3e83bf2845240e26390f48b130f8c9bc4213ab06237c0d1820921ca0e4c1cb833f05fa084c2c4837321f9084e0d18393072e0bf405088e1096216941d3927d0e1a240c5be88a11076084a5bec7490e961c7c3908669192d240e5b3820912062db257fc3e71a111686050877b065a1c540d1927d0afa16942d085e3011211140db90fd003e02fc05544e3865a0c9c19a87150142068c93e857d0b4a022487e80cb13a6178c27149e3803204fa2d1c5a324f9238e1938bce91c3167c97a48df8b0a2d4a3d8c87122c51cae2f685a729f211a22c4c0a101a21694a3594648b0b1dfc05045638182171a258d5830142068ca6390f9004a035421885a128c9111e1d6819b07250e7e1f38cfe847b12c425580d484131dec050c0a104120e7a109d5cd09790826050823d1826028411e8b09026a084c104872b014208f422381a309a22dfa109c0a1047a2c2409a82090e56028411e8213088f2c245be8b631a0a2e5a191d53f0a6e362a109c2090e56028411e8b730a6e2d8c1918b968413028411e8b09026a084a050c20901420c9c5834209814208241938b0c8667111ca93420991c22e3c050820906660cb419387b10ac62c145898afb0742161c590456389ba17cc196832706422c1447188df15f6278c840872103d6228445488ab10fe2264435880b0baa17642c085890b0a158c340869d24960e6c5d483c48f63))))) (q (q (q (ReplayFast.packedGroup 6 0x473600e91ccacdb09349f0566b87ee13c23dfc7bf006959a621c9464aac3076cab056678e6a1b1432b566589a252f278dc1c30376071c78d4e4780b2391a737c0e31cdd3f8617582e705be3f82737c0e701d639ba723c05b00be391a71cc1c3037638e2b31c05901c60b7c05b4025806600ac012801d2b155986264965f8e7e59760ae8528acb7161c9e750ef8e3e160c877520b899213c402a920aa4ff132493f51118a7a4442b2cc5492caf01542785655892a4f22ac3c5ff2b0d4a963f4878b0455117622e804d2549275e08489d6aca70dcc90944af895e118a91dc6b72475515e04382ff28ad004e2408012a79700f41e584532796594606c806ea0cf0bfc1654ffd8cee498a7fcd0671ff218a47fe50678c5e18ac83351e38daa478c36b52eda5da1baaa05c03f281657629e4c3050da93d0e9e4817502de3d0a71fce3f02ea05bc79c4e3f9c7e05c474e564f805e04e2b26c02d0805592e0828150ac9304140cc5647a6460b0ab22c48d0ae64e6ab21c1d9071a045a760cec10aca3af2b20c48d273558fe1ea84029e0706fc781520b820e482ab1ec3cd08f2103a25cc0bd01a212e2089c11302d558ee27b8a02ac6b006cb1a563983be05a2b1bcd6b029631f2b1ac031080555560198031066e462a40ac8150f5926e657381eb1371475607491d49f4f3e9caaa56338bee19b430f5523821e548a211c48b07ae108a577caef03d62702b18c3d12b7d52162fb94848697016c02e834aac5f201c14d562d887215f2b15c1812c53041c0b3562783ba05a28dbc71d236d5896071917900dd1e4e3c993eaac47586c97591faac4311c4251561f80ae094ab0ec381048e4cea485c5371215586e30084170cb55866123953d214a187c1ea80552c2f046c01a4b8d8e2215e42be83df2b7d2d86246844293a32d844e8853d139527665b58b8d0a7e27625b0c5430a822d825bcc9cd16f1585635092f711c6584e22786e4ac2317fc32b45958b2a02dab07c39b04aa0da2b06c5f92909582e2208576ac1313542945151a96e4544a3955e38be621d443d95e30c2153bea778680ab43431cad0560780ae53aab02c5b12465580e2b28f6ca88f0b84a235601857e0ac405055ff836606aa8c1c0592305191632285c0abfb11e41e6840c858f0b1c16182250d2557ee2e681c1236157e63479486abef17e434a524381b2490aafac5810ba957ce1cd95deabe317fc93254f3834653ca9f4c0d927d157aeaf58370a4af1c3c38681a324ae49f20f6c47703da4622af7c3a112453e867a28fa11d55575e240820d2bad57b63478444abd70e6c590554d8a7a5532af4c73700ce018c26895e8a7771cfc9dd55e98b6214b2976d2ed0e8d4eee1b993baabcf1c4c385836c9d473a0c3188ea2a3af038c07083c48f0b00ec3c291d68f131e2403755e590e221fc95c95e3907a08a4af0c2a705a9577e033806500c61cf403a871306e1577693282b92a9d21863918860a76b11cc9da43a3838a0e8aaedc0a508d5430e0f090c2abb30374a3b538d820e4e329d2c3dd2749002e02d800aabaf18c445893a6a46f05bc9da87c1110e00440029236a04301f481040498092441aae9c05521ce04eaae7c0550801515e07e915aa20710c42bb48b391664da2880c587220521f605f80c10da90d5e06780d10da9009e33b8027214a091c99d861f06fe0dcc388870b0bf61e04098818f023e04d4a2b90932ac6440498e4027804e0d5c052824310f90d5e3c08356ab9b020c044846aa9bf0214044857ca8434a9c90b8462a79b057c29494830a4d4d560af836ca60b0dac13b837086af0d5c5db52dd82123702959c0850112030c8d58988a2bf05641b64f7d82ba552438a92928f7f4bac9aa4357804e19dca9e80a10bf218741fb83fb07e64c141ab84390346519458891a90e1a13642aa93cc86af028401386770bf218741f983fb07ee4b741ab893912ae256c46292b3127d0d5e2af93050cee17e430e953d2b36554c01a819f072e0afc0838b9d29be526c2de83570e7a5084951915e86af107c3a0834106ae3d0c7be902d207e065427c87cf0f7e4e4aa6fd355255603440f090d70a554b7601386770bf218741fd83f32a7a4c1448392dca60b021404380c3018a47f4a6f52dd823200d2013c6772a7a009c1218319260a50ec312861f05b6021c389870b0bf617e402880990f02486496e80232925571e39e826f2641570e2fd83f50c3956ee312861f0bf61002583c5d9160d56c613e8370aa4f1c4c385836aa983099c11351cf8cee50ec2fb826f00ea09248e7530b83c20ee2013c027176d4a8602a921891bf120c25b40758e7a196a013c6770f0202842fc861d0c3e092411c802707ea56b44839492804f19dc3c080a10bf218748738dc10f0202842fc867725424a0c35d861f0492009c05580bd251e187434c930b1622170c07680ef08020f3c03a8379065a4584151819106ca486203ac781014217e433b92a1251e1874588947f16260284941869d07c62d4c88487951142227c41d9085188253042c38c64804f1e0405085f90cee4a8434c928305fe1aec30e861f04921004013802d21ce549c3788dc111be06dc0cd80d500ea0402880c95b12724f044a19101127956b60949562ab4b17f411d861e9b83015409f46c38d8637046f246f98df218928afd15f0776074c0db559b806a) (ReplayFast.packedGroup 6 0x1c34042857f12e61cbc3bf932f073113ee0c6813a87331b3c1cc43bd80320ef405c818d00ed0ef633080b900321d541c2807687330e641de895d0cc625921dec089077a26944c789a120e626121dec663132e262c4ca94c312fd0e664cd898d1332267c4c094c312bd01e6043808507525202010c021129e01e44968663126a1df4499407980f2098e196958080f300844c180c5018613ec131862f073216744cc8079077655a203cc0c501860ef403c459d8112021c34b4399818a031c0618087010a1b641738713283a0e644974263818a00ac13980c70186021c04282630db20b9c389941d1d0a0e6448d83a1126d098e062802b04e60224743808704c63a343148697133113ee062802b04e60224043875709f616747408e8704c63a3423c83cd0c520bac35a8895111113ee27d859d8c5e1ddc4ce44fb818a00ac13980c3005213ec71d816303023a0a27dc0c5005609cc3ab84fb1d161dcc0438085072a24aa27dc0851ca6070c0448e87079a11e427c85650b3a21741add14908190b9e04480870d3101e646a80c5005609cc06380870cfa1b6403c82630c5e24ba131ce810cfe3a3203cc0c5005609cc0448eb11c923a1c7fc83451249008606280c3010e021475e802100f21c3c39e941c80f3008475e80c50186021c042866100f2098c17386550e2620a2173cebd00f2031c0628089010e47ca131c0c7018a48ba03cc8cf1162098c0a2802107363af44c1835b0e2214b43be85ff0c4e02240418079010e02144d38987134625dc27b84fb09f23b1c71a8e651d2e11e41e6867f084e070c76889670c924d2c745899105ce1bd48b8435b80423af406186610cb624c41ad846492631984043865b00423af406280c3010a20a2467cebd004203140618089010e0214330857d0e1a1c4438a865b105309bca0e42638c4e260c0448083005a006413188291c5239244588561267e233c2028e44919f0f3423c8453119d22c675e88b0924f13242a485289053008475e866110524cac458c40712b120a606380c3011200a4042816b0b8e0d84a4b807484c7008475e8089010e021433082631caa3a5471e8e970aca22c2131c8290cc23af401080c304c6119404483551d49098e3308ebd004222c44c180c7018a030c0148263084e249c0b5873d06c2196403a91e30bfe1df44d14927924e22c60618465018e031404480850e7a0d8432c807523c61c442bf877d130d098e4c183cd08f2008475e8627119e0f3423c8627018600a40428661124e05ac4588262924f0f3423c8627018602142798413103e449c232826386820d841318e530aca3a2a414c627130602240428e371c9a39242b2847f079a20a4467c429104e22568a4840e9053022472480831c5200b400c889480433af44c18089010600b400c8085119e249c4be89311e12008471b8e291c9a39242b2847f079a20a42148895889a114c2018e449053159441487d1032d1bd602f80df2295101e06380c30efe170a010c661124e00844be8e430c4e02142038e650dea20643e681948deb0224b1e8ec68dbf13bc202440783921cbc3138089005a0064043847f09f21b7c74a82e90dea104c1e48ebb080a4cfc3bf840712e11bd604480871d2a020c718847f00be01e440c91490fea453496780dd1cf60a2474d46df8c4e020c042889510321f3437a86df1c5604149ca46f5810e021472a81051d251b7e3138895229211fc0e4805f018e031403c808505d21b7c8a680dd01be395c730827d0cb21bd48f14e438c4e02240428eb11cb624c472186df1d6925f60438085072a2352498c77f0112031c061808523551b7e0828e5c80431cbc063802d018a030c01080890106006404380850cc21dfc3be91f3235655b4a7386590af62354388852d1c5e09d416b89311d723a6436f88fa926339e449b8089222625f476389311da139e60438e8e9c5f031405c8083010e0a9416c831e924f1cbc330837b1d85233e0438085119e520449a48cfa3223af44d386271306249c1d0891901123ac41e68479010e3a440418e2f124e0214a21837f11aa233c721814b0826206440f878b224e453c74282771cf200fc107822aa3233af44d3866123224a6e39e8ec2a323249c1d08ea09d8709bc32d871306d13b06043808525353af63bb89589d27021c0428e551c7a3a5c72ec89523224e524c1c959010a39740438e9301123af406380c501861ddc3bf877d23e646ac2bd8ec30d2e3b0433f8982a42f4a9c90b8468ad3f00cc018833692230b6416d89112275557e04e82d905b60ad407f955f0069552eaa59370a6bf11b423483e3084a4d7ab4ed69b056a562ab4dc035034e55b2b4cc5f900620ae419a926523ca0e5c24781a708855a5e043808923c952461fe9490ad2b0ae4a0a969385b203c405456918bfa08ec946568f847e0b5212fc20d04bd212e40b884aad1b4504afe568b8a82277a407c817101d5a262308f80ad0f037cafe84511e311fbe07287ee9487114489c4a3f9a2619a468c4a358a7a150451f4315862a09ac1514a2d945a28d452156858e7a0dc2978c5f50d3e199c97856138d3e584c9ad56838d8a1a52b40c1092809516e153945aacff026416d567d8612578ab3dc509219159e61ee856f089559de5ce8034aceb0da41b681dd26fe4dd40b256738afa050c2bb5671a5325292b37c2b5072d)) (q (ReplayFast.packedGroup 6 0x3bca37441fa43a107a784caef04063e7a768d3190e2d3b1e39d826f221e469c0ae93df0e2a1c4c293852926ba12440f0841701aa501c17b807300a60a6a761c69905b2123c9ce4e0d8d8638322d2c5a528690b2601982c305920bfca0b4ebd8082036c96d81989d77063407c4621a4de188275ac2b905b13ac624e86e49d37132426695c69d2b48ecac390a92765056e0ad832d29d13a4e35b95f09d231af48f54e8d87ce183a1bac32506ea4a2a6f1c601082e19526efc32506ea47ea6ecc23f2ca536f614f8229139d36e624c85ec99c700c400f813899bf022424692fe90b3160c42c4cd18b063762663cdbd0b16377a60acde31ab637e25c3c1db28d92e0e34a844a96f71c3438a836a96e318144ea4b29a50658fc3494a2f81fe42ca4a3cf43128d22663bc80268ee31324b354569865a3a421a1c77106861cec2b4812913c115a62b48e8d0e1a1c3c39a873b196e3a4460a8593098e2ca23b8c1350685168e2638b828ad31cec1a18135180d159e01d912889ff110434943438e1a1c3c39d83430e6a28ba1a1c56706863a3439d870f09fe366ca9f91090ad2338a27fc5670b4614cc29d84fe8b473a34884889f210a159c7498e6516f6164ca3845699b362e1c6ee45678e760d0c6e28e6516e10d0e39d8719068622843a485671b1249540938c068acf1c643a48533210613fe74d8a1e86871cd439d8e8d1d26168c3b88d2119a23a343878533098244241a18b7b17062cca1a1c53310763a644298e931d1a1c3c2b38e950686164c0938c14868714cc884889f108a130438c870f164213fc1a188990be615a46f045678982337c66385932812159c6c9c3e3084a576a668c73b0e6a1c3c3868e91024e2efa3b8c7350e763a3474985a30ee21cd439d870f0e1a28be7488cb68ee31cec38c8e97145e45a46dc45a38e3236246688d931d36287c29d90830ee2168a74dc12717ed3346387870d1d22334274cc5332a0d3a5e29995c49d2b57c415c869d07220e6c4784e938e7a319a748d27d16225584ac64e8d8e6a351a745c1e10b893a1e15c86989d0b10e434c4e8188c611ac73dc0f3014d30c60e78109186139e6389870b06d1399612194849cc311d40e6886c9cbb0c149814e5b821257fa721c0e71c85395e07492109cab41e497d942f1ac1394e02894ea9c9b1b3c36b848f0d31392622f93248b37173c2cd4e45807a25f20c2c18502c91e7e106803b12fa08bc3f2879e84bf097c01d90d09c870b948a64e3d88e606f40b884f71c7a00343d94e3d82e206f427b800a9c7711cc8dd4e358bf2188a718c3cf283538be0e09310934f03fc4d34e2b8d1e419a714c7730ac526864d0815099e31db438b4c5d87260b2a4ecc64b0ca61c5a4e8c15721a657f24c7c1c1131d269e17c915a934b03840ba806c8017002c20649a1a25644b24cfd3230595267627c8410933703948c1499983ba05aa4cbc0fb233d265623883cb08552646088936a931f11d4856498d83c21dcc34791d0931706fc171886c930f01fc174914c930b487484d4983a3164b424c0c1df02c925fe01d897d81ca01ba4bbc0eb0dc6129a4b9c48d2cf125c6075885f85de004a41ac85f106925b68ca852c832b4e4c8bb819492d718f499b4967a58233c24b2c33f00a604ea4afc5410a86366a4aec3192d1d255628785050e2d253eaae8b3e8da31b4415249479f3e39ac0b98f10926f317467c493593a22762499d2eb252524c60b0892f8e7e149a496c16f02a924ae239942c924b0364906491b889e5882342c68505b1246607284a722fe01b2482c3d1080924060d2944291ff1adcb0847b38f66002c008840c91d70e5c0ec839083eb07d42f648e78b860e0c06a41a9822a06a2472c3a11899233e01d91368e571324a9d40218042239476088e700431cac010457f818a02e415088cf05450086010857f11d523ee00c802b04a61a149a7402180422554334894691ef12742ec48f5898214cc27048cd8106021c99948cb848e50ea458c8cd0a8225b2414c8cb0a8225aa3a6c3f72b991ad699381388d0b006401586848043008441446858632094a1ccc42726f6159a1c1c0c72565050606280c3010e021413186b48043008400c802d005600a49d188b10042031c01686610e5e106c1cc95630aa204a43aa838302810e66063802d0042106c3978661073215443a64399818e00b4010841b0e5e22c406180290cc223d499f854b09921ddc3aa868524160e640b148f5803200a409d48cf847e0c7a1ccc72f064a0ddc1cc836b0a2242ea0a0c083005200640428141031206da458c77f1051167601c91412ca100862ce8ec1004201a4330882907021df4717823f11cd225604480872741222638787130ca920a62ce8ec112691cae18c934e8b3b167448c46f59f3605bc79f46d9aac604e22cec777120a03140618087010a167435ac3bb07291676043808507325202203c7332b910e6606280c30eee098c1dc40218b3a008406380c301120214203877d0efe1ddc8d5969707320214044857b265e23e447d890111ee52bc47a44078042101c2cec0210d6a167418c88fe8b3b031405c8083010e167235ac0c50172020c043877d0b3b1cac18f457f8106021c395440791fe0e66041808726990086010839912b10ef6387944a87331df43bb8089010a0ef438683990afa101a1ccc3bd0112) (q (ReplayFast.packedGroup 6 0x3c4a781cf031df93c2e7b38f1f03763c2a7b3c1c3037a3d9aaf6c2b905ad517624795eca48b53a492281aca47b021ca2e518180fa46028d9c47101d238bc8d941a983b20e2c0d4517981c645e491e56a181b2004aaa8c0bd01a212ea700d5511c01544e2c385831a591a062278680a10f42048438c40a4b3544c92c9574ad33307c9355611ac2242fab3bc061008e59dab44c4d10a4d410e72a867b208108160e98204a0730ed4aa992aa92ab17fc4aa407f80fe0b7c8a6502d81fe12ea712c4f327aa351429c8a108fd3410c7e49039205a1fa47f64e219c4a38828c7d313231e57f29f6c3e727da3a32b3cd3d51a5559c638787130cad5046234941108c5599e052944cacc70adc30394c0acc30adc113565da322197ab2cd66b0e224a323afc7230b0e1d7ab2ac9df17aa14fc5e7565189921534a349327079e13c2472c8e51985593629e9340ac97122425d563f80325932606c41d181958f6236848329f158e62478442ac43399461f561d8b5624c27bec3b91ef9586e1598696ac23520c9ee5135818a4bac89a447b80fa159423d9186abff08d41208034a26b1cfc89a8932abf303141dc5495a92a2f7aaa2c4d12a8957262fc8679294d5516aa28576ab270a0417d82d285d30bb41748fdaab1b06ec5d4556786220c5c47353c7a78e2ba2aaec9af03d62ae2aa2c4d1256248c42924045808a0a6aa9fd07d04e60c0cafb54a98cee52a2a92c50d24624ac2a86c70f0e2a267a4ccc111133153ee389870f0e2a4c8c17d90670cad13f6263859309f93266390871b193137ee3618dfaa64f04740968034a1e706ec879515d8e464c9a4cec47f133938f60748e3c925b06f4496492b81d224aa392c72522b953c603f9662a8ef036ca3b45e183aa17829e9c02f27a5211e38888468577182c15d531388f24c4a4cac44f1329096607f8258a9d311cc8f652bf870a4afa6f1c73b1bc5533e0c688a4830b07440c254af8ee65952a4bc5ff2ccd51b601c9650a8d31534b30544b8e76586aa24c48f2bf11ca63a187289e8706d47a1544589925962891c1d7224550be33c961c81e703ccb4450f9a1ce43e29d2c73f274901260308048a85b1234ab3537f86624dfa4e9c08913a52ea623b8ba8a7a7006ca24484789ae5512255c327095520b6ad588468e531c6c3944535905a14d2605c32f1815085633e8214a74f347c69d858b1a5d1b4636882a2a54b03bc7c0525d899204a49e94b878ae62e1a883c053220d43ce06d81ee96e3070cb2547f180c6021c10b810700a600d417e90f303ba49741c4911d16e205923f4c7f10fd23baa3f8c20d254a4e9a3f4c20d274e1fc441086311c76409c3f4878b285a40d4a0d860b2bae0024117542d879a575aa0dc05107a2117c20148b585de22d29ffc70d2889107e3858713083d4fde099812111454f1e0f589baa7770f9c29e9670a7430f0ca67539d86161a9c37346eb8bb20f0c37553958612126437553938be214c433195251d19126e0a5849a9ea7052c7a95167a2ce4faa74bce971141161634e8584a6f71ce4929832d07525432977d2ef0e8d4dae24a86d4a6a30f8c2735223a8d21e9a5bfc53b16fd473e8e7866a8c4308e4310512186060a8a180c30120fa0e42712ce251c3e1aac7114e258d421a9470e4e219c42389c34f8e248deb1bd47504413886a0fcc23542598912488a0aac0d9007201b43cb87bb102e01ec02c81cb08fe4ffc27c91210022055412c8412a54b083401f92a4a69b1cec2945337a286058a45ac4810c6222d2999c12b2c2d4c9e2fa86ab0c694c9621c86990d2e1c443b38576a62316cca1a47b18d421ec49b84a038d321a4c17f86d6911f223c372482d905a14ec2a08d0c905b28042998a0288b311644168d108dbf015436f530386f20dcc09e52ff8bee54ea97dc0fb040d4b8e294810721254b861608226a5b7068ca6352d19f1e3cac0b78e8286030c0413952cf860207641dd437786ee484a95dc5b109a24a0240ac04107d6205404752b38bde1c049a88694a4ab3a14388962ca46f39e432b5211a35e1a628f9c50d2a4547ae3348d64a2834aec68c45c7826613bca7d4017860a07843b981b7092a46741dc81a3033e171ca20873f2282005c0318067124e47ac9dd813ea3d70c143b981e1077206dc0d184950b8e45048ce873f00c60cb4032837906d947464ab83b712b5450618281e10ee606dc1dc81a3288245043c091daa2830c140f08773036e0ee40d19441233a12542e3838d033e0cb404291d10bfe1adc9ba869923d608f4236805529d609c411391f306f24502906c473246d482e0de81eea3e71cfc1968773060a12541b6943123c6145c4b551eb8e7e52f49c584432b26218c2a7965ca3a30c140f08773036e0ee40d19441092a1e049e451bb8a1a58e28cfcce30c1243ec00e8138a32b019c9fb5191a43a106a8bfc01d005e04ea8bbc02f006656d493d8404a2e32f5c8adcbcd07ce2f3a8a7c131023e228a8a5c05523cd450619e92e0a26f01448f3484b8d4220f22e6c47f0b9a13d4206884b0a8944b60f58cb6a253120c221512788f64b8a889c97d08e64f1a887c04d036d434e91f95fca1a3074c10280bf07652e9e0868ba6a177169c2f684850a5542b615c9699096253c23dac7b529160e4283cc38125692e261929593171141ce937824d0c453fe608481aa9e87) (ReplayFast.packedGroup 6 0x14bc330874b115221aca0e806700ca1d3c3bd93f3128616049e085d481770184064893d0ce6254c033806512b602ec34e86a10e9e17fc4a840bb8176032603080130a5e019c03286590d3a03249df80cb27f64fcc2c0879512b5032e03280670cb21a744bc88f10736577caf740c98a5e032c39a93b901922512065c06500ce196434e80cd0196478c39e873b1246421c4bc40c98a5e507429f893d12a6256c9fd866927e61d2c2c085a91152250c9e0886480c3004c297806700ca01849f588a70f22032432c869d0a7e256c9df873512a64ee432d89450bde541433483091b79097e0f591668193004c2798743283a1574064877b017719843a180130a5e0194031895b23a212f405d40c9a1e219cc4a984f30e86004ca0e855d0ab6198429793eb113e421403380650ef6256c35080c912a21d642ff908d0e7a0e1c09a88d68193019403193e728e202ee1cd8929123a0cb4b424013a83a43c406680bb0b121974460866112a623144a5828f081e032424c84bb04be24f438f90830a764bb4453830b061a1e4437280130bbe14e212fc40f25ca16142d4895a8027019c031806100263afc27c8e4a8027019c032806300263fec7a78fcf0296097a009c06500c6004c27c8f2c8a73019c03280611d964004009906a881f19d44ab40c9a1e2162446086a3052a507406680cb019202ec03380630e86103c4a5893d269a4b942c284d112b6417c2d48b770a7223122c2c06700c64b949ee85810b091a8e337894a881f103c46090f1052a25441478d0511d1103e460866121e21c7c3a388a110e20a542c4941d00ce019403088c5128a14ec9a492f711921a8c7a683c9081e575c4108e891ffe1e8472248c9918219848788747114221fc14a894511d20a3caf0883c918319742c4941d00ce019403180611272196434e88c120be1cd49dc865b27ba23244628953127a25444a2853b0e3e19a442a8f5720063b34977814b01c6097a464c9390cba23043bb89569183427c4ab941d21e2427c065806700ca196406691e30e7a0e1c39d893f127a507429d8533119204d4460493f8a7e256a49cc589129519762c489390cba4efc4a549398ce6252a32ec77d12b61624a0e8957118a252c29f85410a7624e432e893c8a7f019403386590d3a421c47895f3123914e6064941d0176081c4a1858903d624fc2a1853f0a7225ba49fc06700c24f647388faf1f663e5c23c94468b13162487888c392ae0e0448345898b12230c4a9894520a224fc12188e8927f199c032806124c60a7c49f8950a0a343c414a828f0e3a199c3a388e9114221fc16a82a72aea2544682d415125124fe18494d891871624a0e893f1186231249fc6771289230e3c0941d019202ec033806512864f0410385431f2a3ebc3178fba8b13230c483858912a643c41b9951b113e421448e8c410ef2256a2c4d0f12a36230c682889f210a16241b9871d123a254c83689390a8241440a5893d22d24b9449f85812bd24902836c0c9255213c438a81351ff224a43bc92aa9a0b507446248c3aa362284438860b0e86189c03280610db651cc11488c306123412828c06700ca018c8288f2c91871b6ca8d88a70f22199430587430c4e5074a82869d0d4a231433d906d12b6150429d8939118624f2a6cc71d0d3e4bbaa0ed0f106fe241a998c0a505b5497629e9331121948be1938b5ea1e3241c87890cf125143c6483823f11d1427e06680cb00ce0194397922ea0db019c032906ca0df1a7c372505f80ce01942ff86c52a4141463188f4e9eb341bc27c8f588b0b019c03293fb0e9e19842c250238be2198c30750098e2a5a8c16083969f4f0ae494483950e260cb40f0917d24c933ce38b838f2c8d240e710905e91f30bf4a8647b3895a12cc47346818d3e1a04372467fa0be414433f90088d375314a6c40238062008c8e496528ca71144048452185b643c2143c2fb05a9087e141821f0ca6012c1e78903083a148428c80d3018201dc0ae911504e5087e02583cf050e09e403087b304fe59dc329907d1206520c20e909f254e470ca2880c701a60344139802f043e08848bb925d0d3613242a693610a4e50743988393030e42ec47c83f71caa41148119049200e1d6467948f9a39a5694599894f1f4d194eb3b827f00960f3c143827900c2552432980c704d24c9a329c3cf2a92194c328841b0992047488a803529d6021c0418021112a0b4c80388f8acef012c1e780770172030486b841d0c9609a4b3b5549a7c210123d9c04b0f6601dc0258267079e09bc9d1890309aa520c0c695488f670f3c025806101720304975841d083609c432587be80171ecc006800a8adf15bc24694bca367173c8d9514581863b041dc4835a18220d4359448189021042359c47705ca1b8435950698e7e14a49ee87150f7d3d3683486e12021326638f8c989e7711c422884a113ab451404747bf93aa1efa402cf1d1e9a0f0479d43a3838a0e8c40287cd032d5a9638b96a389b2135c01a4f65828a06f478d81cb1ec94bc69fe8818a18311dc37084a69ecf13b486043998bea1a7c1cc4f638e3a4bc27afce87091e499278fc5f929613c562a191669e1b1dec2ae4eff8376070c78a4e519ca206ec0e18f0c9ca33d7c77f4e379c7239440de8e369e27181c15b8694934305cc4d04f039e06070c0de81c91ec53c0e78181bb038a)))) (q (q (ReplayFast.packedGroup 6 0x453e009914e9d8f004c76351f98026588a768c0131da12e260098b889d23004c748513d802644f2729c0131ca5260e0098982a3c7004cb0349a78026269a72ec0131cb924ce0098932a3a3004cb4e51c98026501a8dbc0132d3546be009926e91cf004c473519b8026557a8b3c01328ad4506009958aa277004cb0c512d8026585a882c0132b3543c6009931ca13f004ca75509980265562846c0132b0941fe0099098a0db004ca49506b80264c6211ec0130479418600992ea93b7004c4ed49d38026274a479c01311e5417e0099552a0a3004cab64c35802630d2800c01324f530ce0098c329fff004ca514ffb802644ea7d9c0132601381e00992d69b97004c979481b8026206a683c013248d3416009926899ff004c8e44cfd8026466a06ac01301a900d6009803499f7004c83f4ba192ea2d1243bc22912a514c64b78a5c881f1de4298877b15661ddc43b8d13081e049c5e7440f9a32346c3348d1112ce28040f5874b114222a4438886b11ee33ec5a180a5156e345c4838eb5081e345255bd37126920f8c1148ba08dd71bac52e45318eee14c2448c1a324a5220630295d48dd70c9c83c45318dd62b0c3758ac10dd6297453c85311bb22a42298c0130dd61dec55c853d2102229c390887714f20c9c46c888114ba33f4334853111222afc6e58d05069212fc261869d0d3e08a455b8abd0b62547ca1e924b17164c2405182d899fb1bac55d48818dd61dec55d8881158525be193837f256922065608ab90a7a25bc55846eb8dd61dec440932f0a6233f443b95ab0e6e2f7c7038d0699fb1bac3bd8881265e14c467e8cfe9a0f350c15d4cff90ee56ac39b8bdd19fe2d4267ec66910ee56ac39b8cfd0576341c6a1c3270262479caed93912ccd33f633495ab19fa341e5ea8bad17a533f633495ab19fa2d245d68b468dd71dec3754cff864e04c40528cfd23ce58f423548818ef614c437588811a0e33fc4b34d079ff6157c67fc12717bd2206440947f024e259a440c8772b56220468391411a8634dc888870118de39545ee83a92ba12206ad5866912de33fc261888092f324a493246eb8a6221dcad58d4f1a621bac0508bd71183049c6ec8a09268e31a2375c87717ae2d2c193823f088e4a2472d8eb48a6314c455a85311586130429886eb0ef6526c38f8dcb1581224619382b925124c943c9c8eb1ff11bae55d85318ef6526c43b8fb30a624cbc3c98d2b1a5234843348b4517a233f469386eb0e06130c3a2954b10aa347c1f1822912f24f0c51793308f2713043bd853110ee4cbc7d9949b0f2635846a28bdf1c0e0aec6ae811f0dd6004c09880a5064e395411f873511460b6446087168dd74ba4882886711220f8c9e184990dd5381e5a98cfd82620ae408f925f125221063b492648f27130438f87931b96350ca9c8ffe8f272f7433487452a722f52298cfb30aaa526c7fd8cfd0f26381c6838d430a6221044548fff824e420c5074ffb896a0ffc7a7cd611a1224fc7a78d449f67526c6918d3d2992353a67ecd2912de33f23c9cbcd17be1e4ca834117822e15ea7d7c2a706124d624bcc0a5114254e44389299097e1c141f185770c224f0c2188229205a0b6a4b7c66912f121de3bb877912dd1c061f393bb0e021c0c43b860e9e9f12748304f4d91a652924b7cbb7197233047538cb112de1deca6d8a9d196e049c4f9912d0e962284454929910d62cac786c3e32a2a17624b7ccb1195e25bc783cdd9165525be6608ea70ef625ba75fd4db19813a9e65c8669197d36f605282d89a0b1e44b3e86e697fb31bc3348c7097434f0caed933101fe2eaa5bbc5090cb126463bf855692f3234ca7e496f997233046268cb70e424eea04bc0132c5a069c9408439071a484434b91f90966025c234495b8572553c7434957a9e62c424a9c37f219d252e4a5838d2c59254624a91aa929710e474286970bfe476a4a1d2812cd21c444a149458026068c93e81312011250e21c8e852c8615ea49fcd1b15fe353a49ec0132d46582c01a49398e2e24a600991ae9247046c46b491d848e498a483c6c52be123a6098886491af004c5d048c9802608dc47986052d49231604c95ec91873894b3c462180261882460c2b5014a23041e983dd08d52306009810d00692196009946324fa0ad4b5141cf839e06c40ff482187e213c23d5c03f041e02343d594748e9f13e492246a3802604c498d465d820e059232dc99102c9162617796a08b0b0f241f5453f8792575a24dc53b093514e6126933a897b093416d440f845246da066ce6b1d56173c75340cb8d562ff2031c10500c50326239840c80cf0c2c032c66729b1018e2b0819880c3020403e8f068027235c8788907070201844a58013283a0324032806700c602ea033d41d0f02157a032c01321e201844a5890701920e044ab852f06e62474840889f210a50744a993f112b6032c031877b0abd018e0338063124e0192065d0f106e624741c089570a5e420444f908512a64fc44ad941d1e190326878838112ae14bc1b9891d2102227c842941d0192254c9f8895b0e6e04d42ad40c9a83a1e048e340bb8f021572032c9570a5e1c743a488a910d650740338063128615749e084c92bea14b2030d0f11186189c009852f21e2032433082950d461d2c45380bb20be018434e8951128a578c474406180c2032449e80bb0026) (ReplayFast.packedGroup 6 0x59c455d85011a9a4ee439e8725126348dc3bc8be08e4b2aec2808073108a1d0c2af8d4d04de198432c841921ea1c444ef8bd503d64ee4010877912621c948cc91090dfe22a424c9402a7732aec2808d4d00e621149d74d4d80e61de46a653afaaf62f529a3c71b0b0e43b2936d4450a92100c90a52378b021474af551f98e22146403a4f09a4424d9275fc0572b6501ce137873d004219841bc91f900e6014c1504d4d84de1cf43308d4c8a032aec3bc87810a0121163c08aba8a0309bc39e87430cc221142ae93d50e4a14046a6c32506e63afa280d3d50cc22f442808bd48e4b2f849368724908b09bc1bc8d4d17c22f445ea8661246d1c961b98f088a03442444f8845210a1c6c48587250b160e6c34e96710cb21024b4281450a013afe75f836906da4d740ee916b103935361bc826f0e7a457c01086611a993b1e0f080d495771d0c55d8e549d4f0de47634abb95761d0ca4a83731d7e3a9a6a6c3250256228c6a6425f8b16097a977c1fd1cb913f62c9871f210a21149e7862909f949f60918034957749f455d4b898e7a09bc1bc915f02562e228afc33122bd49f63a18e5517ae49b639e8127064a0084330802306e6594c1378cff06d20db4a259498a46f1cf44858d350d3a0e6c91b522f826641b28f5c2e31cc11bae39c83a90dd64dea75fd0cf048a0cb401086610e7a09bc1b6810711ae228c90e80749a9b01d490e95c69a974dfca5c4d4384ce08dc1504d37a0c21efa69ac58b0a6e1e52657d0610e2d2d3e5d2889f210a22eca388bd30b0e2f525a5cba72a752d1e4798ac189a62e2a51fc58728aa2d1a460c109027519a621b8e8089cb54cc94c43bf89ca2aeca5689f3077e13943348ac107420edc34e86a50d42297455e95f1157d19a6272840f1589139627288c11d7e0efc33489f29177227c84288a110fe068c0a094710b0249f4a3194650e2a0a9c2128b5f2556493c0e9910f00262f6a334d49517ba459444f908518821a741d0872127e24abc57e8bd92be22f6a272c8c113e6103c0a0832709ca068c09a92ee89cb04d44608ebf09ca28fc33488bb1a6d13964f988c11d7e0efc8b284e51a6e22ec68c4979864e04c44bc48bb824e49b2272c89f210a310434e83a10e424fc495784e51a6634d4af88b4689cb1c841d0889f210a4abc9f88c410d3a51c4450883b081e05042c9832709ca2d345a78b450bfe1cec38b84d30d2a0b0435144e5864e04c44bc8d171aa6130c2728d2711761cec6a14979a512067c4bc48c197ae04d44f983271d7e0efc6a6840f0282344c4608d31034648bc41692ab195e078484389450d42352a460c8c116953afe20789f31aa247ac75f813517c13afe5f08d1d275e22840a083271d7e34ec0d192efa45e348441692ab195e07844a282129d7f130c9748541024e284a690c1a3064e48bc4748bfd83c24aaa1dfc9f3081e31cc6378c6917fa1c6c58b8d21077e4bba690c69d0d4a1a8463595f118d927ce65a8cc08a6314c44f94cbd8a92485265bc59f2d1132d66268a9c99674e9c2c385931a4131366268cb1826a2eda626cc4d081e239465887811d7e32dc590890b0b02161c6598cb509a24ac49198cb9024e2eda65cc55f29ee14962958525082e4a9a626ca9d176e04d46264cb1881e330a626cc4d176d32be0938534989b2a746608ea7268e103c65c8cb1189a150409389f2989b31343908cc3197e4da47a688a1195e4a641f18cc311ca2caca3e80a526ce32f29cacc610a8227aa9a3ca9d1d4e4d1a8f5c40f1aa247ac6b15347a68e049c9ca53af8e8e45943908c72a72b32c44f9854119814d1e6588cc10e96228441d934119694cce0f180d48d931b1c36480d4a2ab00ec8aa4ab7865a076c1c948d9aa160dc22b3d21d115914c629d8cb2881f1de455b8a790a6204bc20745318eee2adc3bd85311576080c56094ad2aba23647cf8fbb0cf60a3c14282950532189c7c38f951f2e39c4170820d061a159a558c4c91715236656189af0a862ae2375c8c922d914c62988ab726661bac53c4531a6662adc46c853114f1236655b8ac30a5e4d1ca56874b115221ac450887115822364999840f0ef62ae42ae955d11ee13245588a790bb20c9c09b849926c217bc30783e30246118c5c58929084a2af4a8c8abea68f2adc55d5333956e2a7281dc311062e0352776c71728be13a4231474fa05e3bb4822903b1e8e1d3c8145327818203440ff53258b72035255bc777156d4c76aa39272956f103c0948ab72aee103a98dc9df0a762f42979ca090a76348a55bc40f156e04d45ee52eba72a4f0a55bd2f3081e4c6c3bd813517be277ca4a8bd50a8607ac3a588a1115221c443588f7179a029455b8bdb1d6a241c11492eaa637103c09a8bd6a633512c613530984d24eba979d2f3176d47de15091f705394c06a06829aa5e704d42074ea79d4e3302890c2f922414bae5ef8bf317b13a6e3888e9aa5cb1c4438a965ca013028452e439fa6820e7a009c013201148f6009923ca0d3004c83447b380261eca96bc0132d4949ee00996a28f7f004c3df469b80261a6a937c0132ca1441e0099106a4d3004caff524b8026559a923c013264d44d60099134a073004c81c524180264fda908c0132665466600991988b8f004c2e35073802641ca66fc01319bd45de0099176974f004c5d348a38026228a5c5c0131715)) (q (ReplayFast.packedGroup 6 0xa341b64f55820e260212fc3f520d901ce12f884900e53c563338b509def548c9824c37a866283a124c0c1063d01ce12480730ef22d62124c25f0bee01cc39c824904de198461b861c9b3f57dc8f286cb088536565ce813a986f17dc9db83cf2641092661b824904be21245ac4d3d854a0d4c14f4d378b624db266ec4d50a6d30de3bc807286ab0d54152497587ea25d2124c24904bd2d66ab98bdc80e7097c424807316b22e8412f407384be21240398bdc9743399457e4b598cce097c5ec8373048e433c65d4a35946a367c2a18a26849319842fb826f289648145ac4239849208e401a4b5980421984a42953d049200d255dc10d1b8127e62fd85fd108927961f98d368c3f17dc330861e92eb17dc1fe9136929321f4b2540738f0201ca0acc01b07fa056433095c300421874388870b220d24360138a5690d307842e144ad81e612b23b8c947145a1dc2424c2472ca51dc677b8ecb1eaa4fa47c144ad9f0203c4ab742d1814e0b44ab7407384be01cc25686612a7a008412390a50c3e17ec42295ce895b1d0c256825e8a6f1cfc9e6452185b6295a256c02714f10daeadf8c1e84ff54dc16b415980421984312861f07fa46ba039c74304be009c330807304fe4c0c12f86610e86009c0ac807304fe0dac123813c86d7097c330933b04be19840ac8743004e01cc09e827f87ee4ab4b35420587e618720e9c62507e64002039c15900e61d0c12f802700421984297855f0aba570c1fb873f0c4a1874a10805321c217f48d7884502be534c2c0930507362c845f0415984be0564121874300421984013913b14ad056612f81d307f60fcc01086612a7a00d40ac83790e8612b429b8555004e187c385952722be081413f839b0cc2498c29b836b0dfe1a742908d2d12ea3472290c743293623c21b5c4610a420b4c5d08b42840b0a940c8831d0409074e3a184ad04be14dc2aa80210cc2189430e87130e1652a4ad78379235e457c0ac826b04f206441b5911f03a61946138846c8a6f008433095c307ee18742fe9246895b097c25684fd8a9a1dc2256c25f00e605743a180270042198425685010c3a0fcc1fd953d09fa41a2280c5fb2c2112b612f80730e7e1d0c01380210cc212b41f983fb20c254f41548379006a09ac94584d509fa458498581e104e2140424a948b0bf21a6a280c0210cc21bfc18e919906321234a0844fda54e428ca28831d06325042256c15d0e7e01cc12f874300421984312861d24061c4438985fb05524c14135827528a245840f082710dfe1254a454271896612b406a407384be0084330873d0cd650ec2fb805700e609c412f91cf00e6140412f40738e86097c335943b00ae17dc01086610a6e01cc27e95c30992472229bc66b2876015c01083f320c2015c2fb802104721efa138d5c3264209c489b45018cd617dc33083f32b8d13f639e8401251e157ca258de3082e194429144aba1f62e7212fcabb0f022aec3bc825e864743ec902425f8a6e12ac12f8323026a308a255c25f0a6e12ac5788135186d12ae12f853700422d644a48323095604d460489e50b1607ac78a44aba3ae2f5a191c53715063764534425f8a6e34f4486853709fa097c5258da71ba256f4841425f89fa14dc48683230956288412f8d8a89571d0c29b8501121a0c8c27e85590e3a00844348849146230240f583731bb255347cf8ad70b022ed44a284aa90d333742c5925110d206bc4fc44fd8a6e13f46ca8127186d365629b8af089fb4ee429b890d064614049df8d8b159e4fac485889f073613f46ca53bf8a6e4efc280853710922b5a9dcc53727724efe0938bd6a77314dc5e08d359bb2296a424c58b0982212469a536f824e296a4a6cc432821243629b8d3d0a6e2d64486895f1299243629b8d5116b22524280871d0a6e008448691d713ca2fe40f5954d0b02161c97a8c16a3af0cb41b990cf1bb2091411b8cff2257028430287be921b2b3c19684f3068228240f587492a9a2284454858f10761f1c43585d915060dcc4b2817702f624340818157225639126cad3e31b292d6629b8bd71bb228f60938a5c941728f44a6c53d1441252629b8bc11bb22cd2280c5370a0230bc6ec8b908b4704d452d458d9786376459b45378a0219944a68abb0db634fc6ac89490e3614dc505854303d6442465d8abd113e22a4455832d210a1f1c435880b253a34cc5af839b02f605dc3ae8b21078a475c0e5858d16b114de28086651a7e4ee419685a30a6e14f46928d150e7e49fca34921d2905168e9dc832d06f214043328d3f22124dbc692890b07362af45af85a31a654dbe945839b164216042c3936f1a654ee628086651975212631488489c0313242964ddd9c023772988c4d126210b1e1638696a69b132cb39527d8cba0db20f1c16103c548de05e80c10b85310e05e8c42a3f3132c38b513799f6472287ac3e321d13c2615a82d49a9b013416d4c33874a0e9c06a4931acae30ca422c13724f91e5627883f1248d1c96231913708d119463288649269a05841af937322b1140655d850100e61984137873d11fe1d0c6a693b913be21145ea87250d3a1afc5f088f10f2a2edc1cd8581065a5a1487a91f91e111c9655d85011a9a21145ea807313be4ee4330873d04de23fcb3886590e4a24c487ac1eb0ef22f8488488a9176e21acb4c929d17a51c9613786610cb2) (q (ReplayFast.packedGroup 6 0x228c38b873502b21d2c44f90851bb2399427189f714162b9454a8ad710ae2bc2505cec1047e0c9c09b81231146291c38b87190e86552c1f194dc93ef2a6456d8af710ae2ba2271c15927ba138c4d6ca5b141626b44fb4a0b8e7a0c94137837306d20db408f949893ef296c62981350e8a228459795c51661138e9ee84e3139a27d609a8a5c89c727dc9ee89f50f022a0c51d8a0b0576298c55184e29647130461c4aa396464b3c3bd8b96950704d4505d3dd14da1e0453789f714b24b3c3bd8a7293eb4f744fb89f514162a0c51dc66f14752a0e1098b6316462dcc74b908094c72c945ba8b9316ce420433785f71142547441d90f4941705645368a6314d219bc2fb917f2a3a282c5414a638c16298ca14927114c127de193873d04de0dcca29836d074e19724fac13527ba29724d6c9ad026a27d4299854113ed27d64fa853b199d26b64d6853b1545314e38f872118a54fa654f8f4d154131363a18c4ca7c71c3497253dd9cca1e046ec93d98e860efa65cc4d10b62581465c943ca3a304ec5a58109020e4aacab090bf8abe42fa5fec73b064e3b043c18bfd23a24f3e00f80a300aa51328e8c73b02762d2c0188109020e4aac06885ab29f242fc2f286df08c52ff6268859f2b222ff438b94f70146015485f85e508d92ff609d80310212275c5fe91d0a5172d2c9458b8aa79b23aca554ef985b63be416c52239b7a4cc477cc3110595025622680a51df200fc9118094a78339946ec9082a77f015420253338ece1da499953b98a6a156c82053af8e2e462c27695cea6db1324a22812317154dae0918ab0a6771804aea5145818a4512696cd2d0a663472990d32b09a22e2a984c3250e7a0dcc137836d02be1c244794f158062105c78a4dcbac563d5a1d5c3ad0756372a896c37f20d644b2575c42f2ae128d65698aeb146a56da5b6cb67259e2db26d1c2691b4536ee2c08864860f0ac41834c1186ae4dac6084d8b83d617540bb8581029623a46c593411b754c0e0508b34a59f1a8484352b197b6572c61f512da25a00bc46b52af8c025662956c6ab210d3736a448bda92470dfc4914da3856a089a523d28b19f5138e6d18a4728b2373226fc4e309bd4a3e0838190a5170ad4984517d9e7e05cc75041d983b245f26e1d34111ea370a92fd44324be066cb0080d4a4a3027ca7a5231834a475c2bd87152ac1475e0d2857c850f0a1c14f51cf85ca45e26e3d56125552d3e38e8b4e9b5f04848d74cc7998e161c6e34da796fa2caa525cda70a82292a527cdaf0a82293a505c3350212531a168c327260d013e02782d092bf257c505519989a24ac42bb923129fe14aa67fccff1069458698884d12a5630428afcb2b223f084c5844f1589a6424a61bc12702622e9c9714b598e2a0cac8494835867e04c4835466783c20774295464f81422caa30fc0eb106914e6029803482b31d0c010866102b2199c5ac8e550c9e1c8478a95a50a72529c852837f0bf60f8c61b88450c3e150448b4f1582b22d6478a8b4c96b31e0488f81590cce2d6403987430042198405090f1189944ee3a18b7d1132313288fc66702b22d6452e50f1848e400609890f096b301cc330829d92ba08fc18c907d05b60a7c14e837f100d2d3e38f8721192912b618c94a904860b6c3bc84ac8ccf05645ac815914f21d0c5ec866511322f5a13fc27f05a9193e0398c6b0cce31ba30fcd150cce34620acc61f02b204d40ac90010c3e01cc3a186612cda32d41938137077e1e04010915f0632257411f82db056a048c4038cfb1562228c14f855d0e2e193c37f80f309e1056680080730e8605643c08e65077d056630f900114f22edc0ac840f00e62e943908bd717c22d3c3a490fb82524eba0acc0210cc256940ac95c320d9400630f957714b93a661c892cf072d1a6e2fb873b09921524a22921507ea1a6a6f5c3f5065221126e8c807053d1e562a684c90f29348e6f585831ba119260ed85c48c3f1924732861e9507015409d461f95fa1924123861e9477091c9f0490f87424aba486c581093228ea485d4091839192e3a187791219192620780730e860efc32487430c9622ee3c0949a8c9701cc324864b1aa2348c63483a11216243a325c64b0c9201cc54188bb1a3a34341d0890b0f02344245dc0730c92192c64c88bb1a5a0c643a488a117c220ec11f8e99158a4cc468548bb804201cc324864b15061d0c65a8c9911761d2444f9085200234843c08cb328e140063a4889f210a2ad442b8781157122ee0398a830e8632d464c8749113e421453c947111761e046594a838e8632d46308c63174a25bca2c89ea8c9743ec88f8b348c93103c89d8a8320021cec0398743004219841df8cb5064e08fc18c895d05b60ad40268807174e2d2c14f864b0c924b8c37f85e50abd44ee541913b2001457e11f896f06fe2574a7d833ea27701cc3a1896f196944de16d8807070e0a92541cbe1150601cc3a183bf0f0251fa541c0730e860efc89b913b2212227c84283a128e216043c08bc115062f5497a9101182d44ee0398baea26f01cc3a183bf196a44243c08b4f969e29e2800d001221601cc3a190fb166a0efc88fcb7d14d109b605f826d103943ee0398743196a084c52e500180422bf4800807321071d0c65a500186fe0c9c8678237048a046c4518b4a9f07228c32b46c18d82106432c4f8184f2) (ReplayFast.packedGroup 6 0x2702189d3d904bb097452e913b04bb09740a39081053a19dc18987e3913e4214450887f081e420c56282d115790c4e12e8147053a19dc46681692102228441d840f2106348447a93411a3d097605d87430ab605641c390410cee04f48af80bb0e86156c0ac8387208219dc928825d0dee4f0c48291bc84bb1d0c1c3855b07fe45c4813416981761d0c2ad8159103e051c4fc8313061a052c4de8dcb051e0a6414a828516865a3c153825d02ce05a49639627022200bc0678c5c84bb3c9479c8f2d1c960834170930f01c61f7c3f191330ffe09747b1830e93f302ec4fc8a6113f202ec5be8b2e93f3207c0a39081113e421405d829d0cee1e046868d1110ae272e2078d1c903f02ec5e747e58e86084c4f946ad91ea2c7224dc8550be6552c205c22907c6138a17ac2f504e508ae11587e5103d0c4e6c78d8d1ec6019412b8b5c861b288c5138f6300ca272c12bc2a706125a3a0f3d081114e21e439085f506263d8c34f80650c6a0c3402e82571896079c24d434981422ce2189c5f50d5a102c31940bb869202ec5a781590e8a227c84288a710f21d0c4fc8c6318d631b41898135070e2c5c3a182431132162e1698c6e862731b420793d918e61e04189858b18cd286e1218a158c4655fc2fd922e93f30d24abb834901762d3c0ac87450e861ff44fc8135070e1e042ae962913be2dfc5e849f9914e21e45a781590e864f641218135070e27065ec82d317b926f6b148b7e93733d8c7d7806493670b5416d907d2c5d1ff609a8bda8e9b4a343a689f886930d2452e479f8f024f621a4c7430ffa0e1c3cf82030aba0d247cf479f8f021e7a3fec79f063202ec5a781590e8a228443f8743047e2574153907d05b6201c3fe8781040615744d98a9713721de44de49b99f0e3e5c7ca8e7105c24c3ca09825a93671e7c11f83190e861e0405d895d20fa1ff41538b4f02b21d144dc89b2937b17d4ace8aee937317d40ac8745114221fc34186ab0ef22bbc4e0849b15bd26ce3bc889f210a2b9c57a885715b11ff616d88070db61e04101855d278e3e1c7cb8f951ce20b8498780e30ff91e7e3a1879f070e4f6405d8b4f150e2a2412181590e8a229c43c8abd05a717d47b1869f00ca0a9c31a830905a60954b17479fa7b2090c30580bb169e05643a2874326ae27ec4d982030aba596425a879f278e282c1fa83fd108a41ac19f82952d1e0a9c15a88a110fe26e4aba89bd03d6339a3cfcf871f6e3e7c14282991f2a1e7c73849b393f64d5c3bd874114160fd41fe861720d647e44d987169417048c09b878893f74d5cae195a5108927de3278a5692470c9c49145018bee14024f7c3a7156d25e6760897893db0dcc6a14865931221924a2c98912891c0629e870081d703ac860459b88ea166a41ac0e9106926de070920c936b13b455d49b387a63d9a2f0c0fd0bc126c601893d29333103c6a842058bf6081247cc38911f1171e1ae899889d713ac2e347af80be1eba4d6cec30d2926ae05c919a931b00c49d24965864a25924c5c495131925a601e90d281cf039c4c548e98382395a2cdc1c10b35234eab491b6906b11cc8f74789a6ae41ca3c2d5692281188683f8834817718843a18211070e056433980bb20811c7e3a1911f196918861088ba127b1138e6de8dbf2bb50e764db81eb15c90d264d58a808423084451e87431cca37644b789f2842306bc1a4864f04210d260d78349042204d48854349835e05641ce8b3909c608a412383491669138e0d7839d14b6138ca428b3489c7594c3058c4c873b06bc0a381591d820c9c9b6821104260e7412290e5033e2d1a1cec3271d821cec098914f023e1d2c38b8b4b114212fc41d84e116c619bc8bb8620842329740d7d3c1028e1d0c10893dd12ce051c9ee81590e861d2c45088a90f8e21ac41d839d04220c9c732873b09c62b9456789b709c212fc0d7871689c720ec108839d22fe0c9c7608dd91cca1cec55988d32682138425f87170e3e06bc4d884e3136906be0d781eb0b0205dc0a290be8e3f08441ce917f064e3b046ec8e6515922b84271ccb923a22ff405194f4873b08fc1938ec10262453c08f928a84230c9c760813726d5051e0ac8147135a051c271900882f305646728cd313f61c0494c81eb1e1a332a0a3ce651bb2420c27193d51bb226cc09a81590e9622a443587c7114220ec73284e3028e05e447a8a211b36282c64241799d8228c46e28d8b1925051e11f8ec113660c9c8a78da30d46138c3a18dd9026a15640988159219e1d2c454886b114220ec4389629028e1c7c47a821126e205e464189ed03d64684844858111d232020bcc3e30e96228441d88f5113e42144298179143e215c515873525ae1c5c50e83dd21de41ecaed844f142905e63a588a90f8e052c24d81791eae0f0c03482951c7d08460ac8d9d1912282c51241479d8226cc6ec8135026205643a588a910d6228441d84e31a4e051c6488c7f13de59340d78dbb191d051e11f874b114221c49b8887f24b64d247608327229e368c35183c71bb204d441d814725d24d0425f87170e6a348468f41478e42010c3a588a910d61f1c44f88011b1225a450d81eb234217640bb817b01ca11d40a4814713361e143c4839d04220d1a4d9c1590e9622846ec84e313ee20ec55a88f5159a2a4c4d98a0b83d6126a4fbc3271d8208fc09b8a470246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc4184864f25da1264272464f99de23849a08df28c67385470793f11c3105e66bf8d7927e2360a0a3cdb1028e36a20a4c21102b21c843a288a910d622842798743029205e404ac23f2662433c14a855f012905260ac87210e8a22a443586330292291470a8dfd11fa35d20a4c1590e421d14455880b115221ac3e388a70f2221e47a68a1712c235fc6bc89631ae24e742f881488c6728946d88d6711fa3672255c3c922250c3609a8066841b010c1068a6d008608343c0834885a719dc878425d80862c32106c043041a2afa115c4ab0275083618c934f02b21c840218745115221ac450883b0e8605ec033823f266204d43bc8781041a08ac6748f4d199508ae6909341045505e60bc8ce8845705646f08de70e0235b2106ca2519a636746da8d2103d64a746cb406797b6010e39080bb09e60564106822b042209743a288a1114e20ec43c879100ce010c5308a6f14d617d4a8c906f0d3e0b4c22786332682463a021c06702b21c8412e8745113e42144538791114221fc021822b048e0844106874d14de29ac52f82d120de1dec24e8a6680cf0564390825d0e8a010c11580bb1142193c466887f107608441068067061a529c852871307c6015448b91af15a62a843d78ad0861b084418693bd052a5a3c153877b138e4b3caba8af4861b08441f1877b138e4b3c2738ad480cf1c843a288ab101622a443587c7114e21e427989bd294e42942f783e3146a245c1868ad111ba236c5668067029126f64668745114220ec12387430abe2acc4de9351052a188c25e8501020e01348d747af82122fbc92c464f808608ac46680bb02b21c8412e8745113e4214123820d0e8613243a68a0b13f60ff41fa81230c2e41ac42288d709de4d8414a84bd2d1e1e0c95280f3056a17b42c09471155d0976390820d0456010c12394a107c6084414e825d05a7245c530425d848e523c33b953d0bf6296c76088448457083452b81590e421d144538879041a010c3a182431cca095c1c38abd05a62a22106c0430e4202ec0ac822b0e8a228441d820d04221ebc4e581350422097432788e114364b3c5b693411709286e5b493411701272e0ac80bb008608ac10682110f5e1dec32747af8e421d14450887f10761d0c3f2824713f204d439087af259e34744de82952d1e0a9caba8d588f5f047c12389f9026a1c844e589bd052a12f404f8637a6a21e22106c22b041a18dc3d749cb9b6e4ab46d547af961e4b3c58946378f5e08363a1838702b21c841158745113e42144538879008602ec1218e65041a1c840ac86371b9a3104624463785a64ac2106c743070e090c73289b306121c843a288a70f2221e4305877b0c6e157c8208fc9052e0a047548fed0076083411787df22661c845ee82d327521b9a31bc77b2ac61cdc3a183871cca090c3a288a710f218dc5e382d3178524163c187e5919a091c4fc81350e6e1dec2af87e5052a4a7c310833f079e2d623f2c11f119a04d412384bd2662027c3c495b508020f3c61b47af8ef627da31bc4c9143653142eac3fd04bd08ae3a180431b4e05ee33b82431cca27e412b404382f6175453481590e4208ac3a288a70f2221e445088710baa05ec05d84f30be64dc49a4815914ae29bc108804314d517560bd85d522be08442078636845708ac0bd815914ae084452b8721081e1d1444f9085114221fc168ca5b14d60b44539422b82f608ac10887790baa18de5c892ad172d17560bd87e484bb2cdc9568b3e8457457c0bdc25d042205ec4cc92ad1a9105ee84080bb02f605642ea82110fc61c84aa588551e9a17cc84088a110fe229c279849b081e08ac18c95e31a161aac681422b845635f49678d7a84574204453879110f21c849568d870087010c34f8f6320de18cc107822b29d1175653c87211e9a4204450887f09362f3212bc38704ad05ee4828a1d0422345495689ca829307ac0bb817b0bb217540a480e508ea1ebc31b8633068a2ea41e24a1d920a056410887210e8a04d43f149c795f24ab4579490584ba457c52b425d82b22f5c3908745114221c43a18387269208a4482825c938316ec992425da69208a412e4905a7b21ab618c8673226d09769ec8257863226ca0f3c78b02d31e640374147a7e236d205dc1691a4e02ec0b481e7028e345c0ac8b4f1645079e5ed8169817605640b481e7028e2d3c3a288a11076095c3568c6084af09740ac81e7028e2d3c3a288a110fe20ec0b480bb053a318447a8c9704ae325240fc2952661162e6358c6f04af019412b9574853b19dc14e425d82b2079c0a38b4f0e8a22840b493d90b160974548458b86320c4e635840f18d257943558c7283cf05a405d8743070e079c58b87430ab60564820866f0cee090c0ac874b114e21e45a7858b18d5079e05d816903ce04f412ed083042631a20f3c159017605a49ec87430ab60e1c820867306322d3c4d9822910aa2eba0b4c15904ba207c0a38169169a271c5a281e716a105a6189881f02d21c844e08905214927060b4825d103e051c18989c12102228441d8a1d048e0a5416a82a711ea2b747b18ad893831c844e04a1da6a24ef24e0c24713f226f414a89c093f34d5c80049c1823e12f404f89050f1126f69de890587c6245a04acfd52662025413e820d2005207e57e80bb0e86156c0ac838720820c4c337825d2102090c45388790e42) (ReplayFast.packedGroup 6 0x1a160d782510c661ab43bd872102b21d1c44f90850dca2384342872102b21d1c44f9085114221fc38f8c412b9639946e6471f98923084213935b2c411b965e595cb178d1ab631993d88d0b2fc4ae58bec8c6f021c041868505ad13062cf84c1219e4662319c78104a11306ac892290b3e53fc915852a895b1dec546449b913e421445387910d42570448686e4869304a4175c12f14f1094612882eb14b90c4e597853d166509461a482eb04a2010c260831312de2a9a189c53d06250d2653c82eb8086049c128804302520b463a1947e84a306bc39090811142227c8428349093627dc43f883b0086056452f8a5b11a20c9c0978a611e9a4d045348a6505d6134412890e5034e46bc5c5936105a1126e021812713ee0d2684088a110761c84021849b0c660d24097824d0d5a12b454f82eb158d12b6097824d02b218dc2568aad05d62b4a356cacd05d62a9a1a4c63309360d22319ca790937010c093872102b2126c3568be917da55e431946ad89361c840ac8bd50c6e2f7224dc49b008604a4356449b808604a40ac871f09361c847a68bd68937126c5f5471f82522f3a34dc64f14b51a0699c881b2cfe03521a4c04302b20d24390812f12de4fa20d7c681008628f40d74681808606bc093896f1539193e123895285d73b04095811b09ce46bca844015a4b6238c92782eb002906be0d780430c9e16865e7853317a1083605f8c5c835f29e40d7820d09ca1dec5ee92cf17c1083653c86810b421a6c0d7815913ee0834380c9b91cca2f62106cc29181e08345ff468193ee168434d81af02b2399439087010e8e228441d871f21d22f345ee86810bea1e4a340c747114e1e44450887f0d021e4e31b8c248e3f301c5f28637181d1c065fb8be30c6e2ffa256ce650cee12b2356c2430cee4944add469b8086193e0948a788c6f127431945a182b216840d784e58e8622620d7c159035e139431b8c090a662fe231bc7210e8e228443f88710be64bdc84a83e304522f3c2998e8d17ca18dc2718b0289371c840ac8747114221fc38f954b093645c2272c1af02b2139431bc7210e8e228441d8a7b11ea29f2272c637035e30242728bf88c6f06bc39081590e8e228442a82292a960f8c43f85f322be138c8b841af835e4f62319d3a125d906be3c081af02b216863908747113e42145408a7d10ae162e3bc8a8c89cb05643908533164513060978042869325bc554431392de2a82186c793072d0976019831924d23c2212bc12713ed08362608884835f04a4021417b804e1e0a021c17b008628340bd81af0ffa26ea0d7c1af02f62afa0d7c17b0086150468b87fd02f706bc0bd8a90835f010c0bd939502f604d45d2417b835e05ec885804282f705ec0d789a9026a270a0bdc1af0e42010c0ac87430a8605ec3a3889f210a2d241068a5d0ef604d40138bb71212095a106c043035e14ec52e8135160505ee0bd813514ba06be0d7825d135d06be0d780430a82097455941af861a083439081590e8e227c8428313049a4d5c4fd877b141637ac1fa833f108a06bc3c0829505aa0ad465f8cc327e232ea189c79f061b010c2a18ab904bb1c840ac87430e8e227c842830d04ba0c4c44c877b141e243c509425d80860974106430d8e4205643a3889f210a1d0c021820d026a150418683130ef6226468c890f1a390c4e106879f061b010c12ec135258108364ef8043041a15045e7420d80861c840ac8747113e42140bd8bb7041a1dec3c081412636095e34d8be118763102106c54317a905ee0ac80430f3e150c3908747114221c429789e1099213c41f193711845051e2af90928177431c60f4095a51a019e0998dae80cb4f0c84f91bc8087010c0328a990086019404a81590e96228441d80670422329c05d8b25026a05e464440bb8e3a32ac0ac874b114e1e444508871194a51cc811822907c604d46448f4d18f62c949759330812b010c0328743012a2c941218e65053a095a04ac04300ca3294592804300ca2a6418c804300ca05640338211047e1e04653933119421c7463d93bb026a3222033c04317660196021806500ce2962032c04301760254108823f00ce2a5c54d925928b6019205dc0950422019c0ac829d0fc61d2a04ac04314ea019e02180bb02b2019c1088095028e1dec2d088a110762c5409a88e102932c6c9a08b1e828f051c03380950422010c0ac877b0b42228443f858a828f1e0404ac043028e05ec0a4804300ce084405d81590e86241404a8c5718a2315462c8c5b0e0226e462740958e8624141938095105a1d2c45088a7107621fc3c8820d2682138464d8c9d18ee1c0c9dd420d9916568c6438c8518ea584caa5417b8086051c02180670422056414e83190ef2168418988a0829304d4033414781422c52033c04315f6056402180670e860e1c0a382431cca26cc1848c6f00ca31aa0a3c15900864f64033c74302f62ebc2f98743139e08a435682568087019c0218abe80cf010c10681590e421d1444f9085114220ec05d80670292084409a83490ef6051c12e8b3911c24d046fa93f11bd909760ac87210e8a228441d864e82930974033c043041a05643908745113e4214450883b01761d0c1868067042205243f2814702f3047c09886368293019c11f8211061a02ec021820d02b21c843a2889f210a228441d81490ef6051c3198f4d02f2)) (q (ReplayFast.packedGroup 6 0x22467f8357067e091c4f983d115210d5e500870f06ae2d6409a8a6486af28040448cff026a4df45578641091e15642e285bd0efa11041ab46418e1e28040448cff026a0f74018848f028e29d432086d70d9e033c22091588c831c3c0448cff091e19d4ab8844122b248dc19d8a4f114a1902557ca01026a155c3878a01011233fc1ee801f006214b4a7b912f02c602f45cd49999ab235943328998955736dca658db48eb71d743ad8c1b0b0e31046514a918e622e8a505ca911415190632082a495533b947508fc72036407401f9242954f19ec72a8e210d9e4192552d69305a9240e33d8e5512052a8e2aa949b0b7a1b0c82c4aa18b3e551217ac60121be2baa150c2a505ea0a8217fc69905fe1a4a54fd17d203d2a6e82084c3207d2a661cd8a9794d229cc537915114d51836306839c952b1c441738cfa95270efc5614a91877e31c41d08d64951f24dc7109024934f1dfc4f944b981e612e44d382da951b37ac9334a89876a126c4729024950f00545a940cb8e46032a541c72f177909ce05f827294ff19d43c14a0194ba4ad41938a9c93ff12d41da88e50dea27fc50088db14120f9c8254a7d914a201c53dc0f705b5105697183d7082a105c5014a758efa157a536c73125c5299e4a389ae94cb1164531c3b511ca407a163c41d13264a9c06982c694bf02fc523466987e219a252cd31f0d25293e06780bd063d28a6a7b91b90725285e5198a41145229245268a192726294a261ca170985291e16187c6948b072c7bf4a35a81e156450fc5bd143d28c617387be945b18143cf90cd0dad28ae21b8698944328847044a2797e6293a512c1b508d5288e4389472887710ec6c04a219b4235cc6ff840b1c05287e361903e887f10fc91a4877943621da50ecdef268236b24b4c0e112d1286e7568fa302de3d1a50bca171436198c5da8d229437331c6f885831ba9285e50b86631bb9285e6638e048d871b0c7068dfb0b06376a21dcdb31c3a102c70b442f885e10ec19948599bae382442c8df694174f646b08d571aca45446a749fba43a14a24b1d1f112c527863028711225a24a42af8536898b31bc2628c5e921f520c20e890f0a4d274e29681830a45272e89790b70a55271e02a9194937b28145098587140d26ee7e29013202200ec86949b988c25544ab549a9823e04c419c91af0e2d266e86f909300625682199c333006211224b1c5ff169523d61ff88f492c34e6c50149538bfe1caa487c0d12239241625a8904921b04d41ff4905942234ac63888dd1ea523f625a90c9090a11ac04d84ba91eb4f64471c4b51e9d23766b08d09093a351246dca0f13fe127450348d1899a2112455d52306cd1906320829a898b1274633449b898a126a442c5bd10ef28b482248578e1a0f823d7c5bd0f5d1ff67f681731e5518be4cd918301b23ba2315d3d9142118a6314862b0c5e40c2314cfe70c523fca3f2cd591a4a164c69947e39c6a427c8f247c79c9a1a523d7c4fd207d0bfe17f82c28f3f1a5434b808912511e4e7dd8ecd02de3d5a38fc0551b291c0606c80e11db11b9614890408d5b00c400f813a8c87190c8c8469b87e64a7a342cec1064e4b5a335c4852059192e192873d24f913f665993a72a26351a262d43909f9130e26184c48c671c4c1f0414b9b22052c646458b98d6198c63444fd9aaa358a262cdc91c16164c60a44c39ab6334460a44ad867e014c85a449ba86e357a205c6630be24fb21f4d1af20c24dd21f2d2cd114647221a5d3311b7a095e179899e842b5814a1e8435034200d20d7c40f17c1010e18c826f0ce6374416d4015808600540d7812714b225bc54741af974a00560d78015042a29b20d7c015035e0854021896f155509460d18b8c842b010c09381af97b6005600a8043042a06bc34d8015035e295a00ac043024e09443bd81af002a1c840ac849a84a3010c12b81af84a2010c10a834b14f2010c0938251008606bc10a84fd002a0f942568bb687cb1c840ac8747113e42141f2877b17ba572c5f043e5979e1c046148bad183908569ec8015802a08543a188991539085600a8043042a193c32542158e86010c0d78251002a22640ac896f07ca1e04540853d042a29fc88883e30cd62af4956858a87cb25bc27e8a7a802b010c00a908302b22df452b8a690e42131200ac7810c66056402181af04a2102c53b812f15421c843a388a10ef2227c40084c315522a9c97b853d07c60fa41f2801489871c845528aa7098614f461c4633808625bc0ac8043035e094453c840b8e42102c3198127178118ce3c08129095a049c5fc8c23175a305a262c747114221c443b934886974d5c095811b0f120fcc8964015a70613449958a9d10e24d24114887f25d21c1c262834b002a1094235857723ae0274473881b05620b52205c747114221fc438840a8983153490a440b8be64bdc2059348895b134458889d3105908562688779151a12b488c8581042a15da256c6ab1cca2af2128c043095a28f4256825114ad126e3a3889f210a2c4cae58b0e84a3010c0d78251095a18cc3bd854f0e4205645898b0f09361d1a256c1af0086094435684ad024e18cc39081590e8e2284126854f0982227c842887f0ef61a143728aca8d0b572c34246e595f22b8c2138e6526b62bd2342c96f155912b639081590e8e227c84282510c661a1454495cb0959) (q (ReplayFast.packedGroup 6 0x51439d871505160cac6f1841728960c0c608891d134d0bd6a6f92290b3e33fc1eb951722c10a2e3378249934e051200cc3290e2a33fc00c808311aa25b48464145940205147608327026a433c67f92b5024e091408f80a10c0a0924a0b828b0f3e1a4cb00843d271e0bd41ea877d0e810f560a28327140204d47608cff024e28a495a80a10c0a09241458693093e50b41eb8a750a550bd61eb86731bc619c4aa086590ab2503c4e4914704ea0eec51b428b940205147608cff064e4ad405090cf048e049c09a828b05ea0f54249849f0b7a116454d449f8346135c220857c89270bd45008145064e049c09a83d5250e503c95a80a11d8233fc1249417219e091c47a43d585ea280409381350aad0bd617a8145064e28047608cff256a028430283d9026a433c12382490516049c4b38de320850bd60a2832714023b0467f92b50142181409a83d9024e157a145c14514020c9c95a80a11d8233fc3028127219e04d414582f507b2155c22c83d5085e3a2c4a287ae885f034c94243d989a6535217ac145219e280419392b501423b0467f8249282e091c093813505e90f561c981b1146d0d3624f8b62863b0c9c760839324be06cc0d8810085eb157c4b388f4849328040a28ec119fe0c9c95a80a10c0a433c1228237024e04d417a877d063a0d3436888a504910d369438b4b0aad0c76500814505ea1df419392b501423b0433a86d1069a0e4c92f831d036612249b1434da3960c14942431d9402051409a82f50efa433c12383ff0cea1b441458ec119fe0c9c95a80a10c0a049c1c9839124be06c4a2484930c82566452742f5828a280419392b5014204d476081271452157c4b387830d761a7417a839b182639744528947142223c450942f5828a0c9c5008127026a259c2af8ec10726497c0d8831d146d09b60108089010e0ed44d189370cfd0516500834d140209b40a2422d99da33e20a2c145045a505c500803307aa0bd41ec83b507ba40921efcaab29c253921ecca01028a08b4a0b8033129e0f5611f922285eb051453f8de3045a28ec50089f30c02215c17a83cf11fa118a116c22d07aa22e2116c22d07b60f3c1ea951d14020f644f943d5940208b40a282f504660f5454443dd96762ce434f8b3687ab0f6c34942338cea1312116c3b514021d4400a814504660f541ef83dd026a50bc09389371c4208b21eec3dd14010f7e42b878287bb2434119c3dd04664ad459542338e2a18ca116c55f12ce4172003c22d000e08ca1eec14507be1c0c42b8a0100660f74595823f024e29f415043dd828a0f7c3818857285e280409a8751076a2cac95a823f024e1c3c53e83dd08b2155c472849b20b90f761ee83d1066610bc9889161223a492c14d9593036a27fa381c3d107be1d440a28015126e0ed425a87031c42237482b4751828a18143498751028a181440188571173280445c8b2b047e049c53e48b9806628b41504751828a1814401885707a211041ee83c7006628043a888b90522049c4528a7d14bd22e625a8a01026a0ed447289eb117128b611f8b2a93d7049c53684589173414c759904f209a00f488984f30b7a13f482c47518ea2200a42bc67529cd200e1e8864913e51c0e26286d7aa3a27ca262c66f13e505165008145069b33fc17fc1272ac50516500814504db1df41a64145828a280424982ff098a1b3c36a863f05f2049c13644c587b60bd42498a0307b304d420b9287024e155a17fca01028a04d41ec82f5076a0bfc00a86cf126e105c2628aa285ff05141e782ff0c93091c71a42ff9402049c17f8a01028a04d401992df07b2007c2af896723ee410c19d922085ff051431f867a85eb02241eb8cfe828b28040a282f505fe1df437686f108d2020c67f820513e50bfe17a814514021e0ca1782ff0d9e19d439781350c9201542028a01028a0bd43c182ff0d9e19d43978649250e04d401883d307aa55c406981271822155a324c6cf2b9a118c67f84890c0255c217fd42f0c92015409a8405006600c41ea82ff047e019412c93308c935734aed82c999fe18141648a2a85eb051417a877d1402051417a834d804e27ca17aca01011233fc21b84350d9e1e0c33a872f05e905161a6877d028913162bb857d092a19220a2ca01024e0d34a17814514021314486956319fe00cc018801f0dae4a1c3aa85d310ad1b5e09a8641255e155a262c34d285e051450086750d9e2cac95a890d09891b4605f80c10dad190636781350aae131419f8237048a047c2e982e7152233fa2e9c6cf12521a340628a2c898b1c5438984c4869b2804093834c898b0f841738cfe86af181452c434d94020d3409a896714c50d368e38a008493448436b82490da105165008127140204d41ab92b50e1e0d345ac845902890d36297814586ae28040448cff006638ac4ae823f091e051485589b2828b0d5c500808919fe00cc715895d256a1c3c11f8a7d0c820c841e893bd026a123c9be84250d3a19d4ab883bd05b2110412a81b513fe05141a68cc30e061c9c63384c50ba631921a6c8e5069a1d74661434d91722994401834d13d5299645b88b91076200c1a68c6718c24d0c632464186ae28040448cff07a24ef44f94357940204d424783b506ae0cfc12386410aae27cc3be92870dae42ac05f80cf040e293e22c8a368c274c0c5978b390c262cb2320d37d1402) (ReplayFast.packedGroup 6 0x1b5c4b1938f193205e2150c203082a2bbc7de8f971ce2473c7d6414980320e041bf80070ce61adc91d85ff2a6209f43c09587058209dc14589670dfe12641418255057e3a4c18183270e36052436a81310dae258c9c78179868613f487641498abe259c36d8415029223c483190171d9e0b8c8bc4149882a080c4b39109113e2004450871b0abe1bfc22e814907361d641c9968128c105262af896702924d9c0bc4149907605241a3870706ad0a2e1938ec112a6048c09b88d10aba427c278417993920eec17c82a0800f00641c083bf002a001c67a83d300320e041df8015000e389c6568e231c42387c62085f5116e21fc5cf95b90e05001e00c8381077e05e42498179076a0a2c123801907020efc00a89370e3238843678fcd0cfe182c3a889f9000e198414a828505321f7c3c5900f1fea3ae4899879905c2096c01d872712fa223a38cc28b00320e041df801502f2399459e4179877e005400c83811aca0efc00a8019070219fc1e98e210516091c0988ec1023e46bc09a83270c461c7c3818d21080249e415386a3097a0f3c8c581b30e321d0495583930736199c3ae852f116e20ec43f8179143a55d46d9471f80320efc33846f59aba34242138d388cff0efc232c0150afe0062200c2b50e050f4e51d828a877f00641c0867f077e0f4c67a42278bf2089c3f143d3877e19fc67b80190516091c9318661077e19fc32482950dea0edc34e9283155a04d495182db16750efe33f80190702119467c8019070219fc232828b060619242fc824724c60a54b4b837f07a604d41df43d387c624dc2fc862b2d2e1c7c59e84bd023e4cc4951809f08024a0c50183d30d3a034424a816313521c643a0875d0a5622dc297883b09ce346a38fc3e3126e17e459e84bd25464a0c501869d01a24c9c38f911d0f061c643a090bb0eba14bc45b883b09ce335a232c67f05160c0c32485f90032091c93182950cc232a43a388a1107611943d78135167e12f499892a3013e10049418a0319b20f4c24a8577163234ea3d7c01907020a2c181867f2d2e17e4324837f077e119400c828b060632a412392630cc21d1c450883b0cfe0a542fc864914b612f49519283140633640688495022e2c64670446580320e0414583031952091c93186610e8e227c842867f052a19241bf8465026a200c25e92a30f5d200e4a794b7166d1196b4b85f908ca0efe1fe8deb07ea0fdc3158123077d1196931866111ca0edc34e9283254611923d7d2830d3a23941db43bf89da13bc1df87170e821e0c2958aa10b4e258233fc01907021a6c3d78b9f0f5e0a2c181801906fe32a433f8a5515f21b5409a8df922d236da33fc28b0c92091c2fc83270cfe1ebc1818ca924c619843a3889f210a1a6c02a8b2718821a745379283023e427a3d7c01907020a2c18186490d36091c2fc83270cfe498c3308b5316aa32a43a3889f210a1ebc6208b168f5f015434e86a52506427c08f8a6a8ea3005459e4703847e0c9c9e6831105a91bd61d08c5a8daf0c9c7608019067a04c408f86a3125219fa36ac3270346371c4a246ad92be0d3234dc327047e0ae4a0a8311279919fe97082c104ca4f32319c8a114de29a45118a6a8c1b53dc95581dd0725164e3018da28927005467c42699d821a8c2ff826886af138453042f9840641347d4860d1f950a2e2c9801907020be414583270926005471086cf1caa19ec1ab85c906fe0cf40988fab14523f647df8f5b22aa3b4c14980772032304c1e0890285f3124c00c83810b260cf4098811f27b227cc4ac863312f2505415c892905f23932320c4ef082918ae95391c30d25174e15d8d4e8b2700641c089f30926006432085d3002a04c419c823f026a0dfc1c08ec11a42453c6d18b4b0c5635946388d1b1a7234ac2c990fe8ba70e042e989f28ce30e04543464180320e04319d3d916a509a613492e08ba70c9c76085ff047e505493282b9062e23ac364457f87022b0a262c0151585124e00c83811525119616d8a5a86af00641c08782858f4a9c163803306ad105635693be87ab14bc90a88c2877f53dc46a911d2412509449480d112c105163038144877b4e3c01a428b8d9e00541da828a863753dc8dd94248607091cb0642f5aaae2532173cbab08d50a862af896720b50a2e49b8902828b24a42e980870f3d00660a28781003109ce4c4927b0af109268208fa302e23d1a00cc249219e00640a2824704521dfc5054249828a1dfc00c82490d9e00541da8a8e849305143bf8249051509b62cf893c8493280409381450efe280409a82490a6a156c531424994020cec0938a01028a1c5438782f50efe006438982e719fe007c1958329046619ec71a869b079e258420a85db063508ce15091f704e6229200cc14500320c9c3bf92b504662d4a055cc1308ca02acaa1423380320c9c93381450efe0efa00cc01924ce092200cca01024e08cc0a2877f1402006467f91f1018e031400a86d504d900661198713028a1dfc00c83cf0dad00661198889077a0c0c1ea9503140205143bf887d06760cac00c8167114a005449b83b50c4e27f437a81b515510f56119833b028a1dfc93189f28033280400c8ec1064e433c67f8245023e2b0200cc1450efe0064145d26713e5006650081271402051439d828b06521dfc1ea8cff003202e4452857f25be225400a826c87ab)))) (q (q (ReplayFast.packedGroup 6 0xd942628135152a02b42f88ec1108a1e04091820308824f542ae860d074e1b9427f460d91560e4a27fc65d1ff213fa2f8c5a3098b0d0c1a683bf07760b1c1b28a3d00e61d0c29a855b208213141a1834d077e0eec1638365147a084c14885f0898b1d0c1a1834d077e0eec1638365147a14d459587290452084c039878107a61d1445088711076131435645f18e86156c19284ad0f02080c5334365848a08dc192873f14620db41b4860502be451447942c7947a0eec1228237077e084c1a68073064a0d0c13d8279058e04d454a85f11d821e044228123040618149ba871706ca286c442844188ba24f422091d70d7617122f8c5a3058f0eec13d834d147a091411b821300e60c941a18743058e3b049dc8a310f022782163c3bb048a0d3419282370be228c451e821306861d0c163860d12ca24a43c095628c1b0c94518860500523374a6985db13c117c61dd827b147a0d3403983430e864ee21bac11b06e914ce61983928a330e9c48044ff8b7a1dc21bac12b064a0dd46ef914504ce24a43df44e18d124c2c2bc445d8f3e021c49484ff00690efe3bc82128777594c1a6c2c5042500b6016860926e9084e4fa821305a60c941a183bb0e7a09bc489821106d217fc38b937f069a352c38485190cbe1b148a288d6869b0844137873d0bfe4dfc19283690736244c0ee852f00e61d0c093812b23f60efc8a2834d11e6232490e949b1a5a117432f871b0d3a1b1c3648e2925de36e4447434d864a0da4867916b06990efe3bd949a8777084c1698073064a0d0c3a183bf07761b3c51e89cd0e7e138476090cf22da0c8c46b90e3272219ec8038a0c89c30b4c1a18213077628f44e6873f077e0c9419f8229046e13842f88a27167614cc59b45f194961c6c6988a0922d2344a299d1512c1e2182270d3732a5e48a41894465a43a597a22ecd190a6634a21ddc3bf05a60d0c43782d3064a0d0c92683bb04260b4c192834314b60cfc11489cd08ba22c45f9882888bb0b4c109832506860cfc11b87390a5e33fc3df921d2a2216a418943bb85a60d0c093812b02360eec9b743bf842614bc169832506860efc76090cf046e091451e89cd14622e9c302853712510f4e760849f19fd0efe109936f165e15044e2434d86da50ac14d421385a60c941a18213069a1cf413782110bfe04bcb3a434d86860d3410990cf04520b4c09a8073077d0d362d1821385a60c941a183d3024e0cfc109873d04de244c108836903ba19742ff87f126125a0c8a2421385a60c941a183d3067e08dc1148131023e049c22e8ec10d46124c03984e104264b6c23288a110760d32270c0731252127c3df87290e8a228441d834d10e2131630892b90e0a20ec2708b6489271ce443792530752220477b4465a6d24ddc709445d85a60c941a1833f045201cc22e4215a66a085222ed4fd10e22cec59a9473166d0f4e169832506860f4c22e826f095a244a22ec2d300e60d0c52d90cf04520efe1df871d14d510562f8863487a70b4c0398325068604ac52d8ec11246046c1dd83d30e7a09bc2b588a3243a0e6c32f869d223629ca1e9c34305a604ac52d811b0776433c11b82291d82248c0398325082a0a2c30287bf07a51056169812b14b63b041a190cf046e49ec08d83bb0452248c039832507a61cfc1ba815d243a0e6c94a84018b0222cc53943d38e520efe31987448777433c76083250dd50b2617f82c886af132419c8123026e0d5a1cfc7371a6d0d5e4949360868f0dcc3bd800686870dcc003877906e64f6217ccec10262047c494833d064e1cd43628269243a5484142865485a7001c3bc93d8858b1de400342bf8c0a1cd4362921d2a4209ec32a429da4ae068c009871681973b0409b8669108902ae1478277292d001e00c8381000e02ac06582471ffa005459e80cb000e232c14e417983d62bb2065c01901560e044f940ab800e02ac0bc829d00320e0405581790d36005476082bf1a4208fc003831926620c9c16d81b307260e6c162895d054e35946ae80cb1aad0b1670b8d771c22386cac48de8857f05e400c83810d3613120bccec1000e2974169800714ba2df452e8135000e1e0400c837f0702259c0bc42a1a682139c1f38d6e82f30b1400c838114ba0a8436a80070f0202ac1bf83270abe0ffc0bc869d0d7a2dac9e6907d172a2bfc7fb84e7173220fc41c85f110ea421430789990c5a1d6a150c2bf05410b1600c838114ba001c3c080ab0daa0dfc2af8179057e32a43a488a110761ab45a1839f122d0afe19380070d7a4f34347801907020dfc3c0855f0156183476086f108c611a48a591c301361d0474895610a5505e652e80070f021b54055801906fe0c9c3068ec1070204c408f86d712521a4c0bc8741271d0a86a0b86d6844b0c34112828ba98e05247fc4179a85a4a9c29540ab80320dfc1938ec1000e0e04055801502f20a2c11f831924a21e042008d21026a0b6c8a781b516961564a0785bd0d863ee41e19014851705e400380ab16f905e605584648293033c16288ea8157052400c838106fe001c33986b7247617fca98827d0f02561c160828b0abe259c37f84831d260c9c53886d502621b5ca168963282e0f5c3619147015651820a4c01907020dfc00386730d6e48ec2ff953104fa1e04ac382c10516157c4b386ff09320a0c18183270db6052415086d50262) (ReplayFast.packedGroup 6 0x4c41638ec1068e0bb417a81b902ee1de4a078a17144207ac0a54177a4ae068c1cb8b8d056a4b5a0a5d40f1442285c169814b1b0a37dc711842710b1052e21d814b0542210c41d87c910ce05dc47b963685eb0dcc0038779058e089c1a3800f070200b419e82ed026a0dfca07821384262e7a176d26313f202820a5cd99029635a46d684270cc61a7c7a88c451eb50b4e6d28d771b9e292470b8e111bd2109c99e85f5107e20e443d88510d0e30b484742c7867a089c016821113f20dcc15ec40f000d0a665298a19149a28cc51c8a4114a2131c2c18398805b0dcc0038339005a089c1c081350262047c3bc82990e6e19ec90c878885330e0433d83732c56089c1c0837f026a001c00786770ef6156c29a8904805b00b41b98670805b0a3c0168295282a0e04027c00f198100b6142828f06e6001c1088ec1064e089c0988135023e24a497086a3009e00b49c782990d721a4a14cc3810cf5084e5ad8b9904262daa027c373000e1de41c0828f04220c9c1138373000e0a5414c8ec1050a04c408f892925c21a8c027867a8427102c5ca404f9d8204c408f89290c923ff41e8877b009e4a0c25a82128463003c5614227801e15fa108c38103eb003c59e402da4321922007c00f047e3764016948505a500b6016800f1bb20b120f3c035174e041c293402d801e376401693d883734a240d98eb4815b16dca1a404f887a1b2c3494045ad2a013475a402d801e376400a88cd000e08fc32492630bf200b43a683f307f644b483592b5052a12f4998845f009e3652016c00f047e376400a92630cc217e4324862b07c63ff4466800700aa02b4867833f151a1c543878329065654fc84f92830d3a1b2c0dc812709720114184903b2ce600b42dd89d2805b1d0c5a7802d0a5e526c2d681f4805b1d1445088a710761e440164045847e011425e41b9801e376400a80070c9208fc056833f06520154195909f25061b2c34e870f0e2a233454690cf24c619842fc862b07c63ff43a189b323ea0c2481d877b12ce051c5a787451142229c41d879121ee00b6373802c815b003c6ec80150bf208fc9318649119a001c14a8339097a5a3c9d782b7015a4a8c027c763250500b626f8cd4801f00b400783030421003e0168849005a091c00380152d2e192493185f9009e0fcc1fd906b001e433c14292e1006a04245ce81558eca0e4a007c02d002a5a5c324804f07e60fec83582470e9a498c33085f90c560f8c7fe80070c161d0c52d8621024e1dec14a82850532259c2af86a3023e089c10582bd001e13cc95d9361097e4fd40aa809b232606d40d98e4925061b2c3b4876701aa06e411881e71fa23f4c7b485651a1d08c67cb8e9d01c226ea0f3ce6f03ce3a247648e631d963acc7628e7100ba0bb42e7847a83cf00ec0f3823082ab4aec31582c70f0e1d9c23489cb1371003e01680150c92013c1f99697048e0fec83586a3023e498c3108285044e0af409380072c52003c04d81b50366392494186cb2665003e0168247024e0054b4b8649009e0fcc1fd906b2c521a8c105811f24c6188414282270cc2001c3a1874d0ef6259c7fe874b0abe0a6414a844d0bf218ac1f1860b058e1a7436587870ed21d9c3b184691da212648d684bf27ea003c17a8fc31fa63c9473e8fcf27b6055217ac8a70f22502c3748b68801f3b6c7718e331dbe3b5c0078ef0858f1134349845b058e0bd4a058fd71f8639f42c48fce85eb405c74e90111fbe3b8442f42c79df63b8c7198ef51de625c476f404f805a091c00a8ffd0bf2498c3249697000e013c19390cf0c9e0a54142829900aa4b8405690e72ba6486484f877b250612d436582138ede0c72056c3f51089013e0168247002a19240038a5b026a56d487381310fc6427c16186cd250500b61a18213005a19cc108877900321cf413788fe805b013c1a6873f068600b48678325015a43940848ec1048a08dc01a939104262df4145922922da0e6c4c1877900e61d0c163812f24d60f5420042c7815a0d340168343009e1cfc8b6839b219e0c9487281091d82091411b8035243a2e9c109877900e62304b2f89d30a5e1002027c0ad069a0c940168343219e08dc0a490e502123b04122803504261de4027878116fa0a2c21a927b014f0bd42bb404f86860d34109802d0ef21ca405690cf046e3b04122822900e6013c09a812f19f6029c29792f309e20f8c30a40a794d21d14450887110aa4ae46a9404f815a00b41098b7d06860d34109802d0ef202b4867822900e61e04394874329360c4c534402d815a0d34192821306860b1c1d38315009e00ac016404f825e04d439f8325026e048c02780f91cf6029c1f8939108d5029e01a88f304ce0d944f6404f824604dc3bc81350e7e0c941dd83f108da594c053804f04f64d741b443bb864a235a18ac2130f020d341d3873f04260b1c192834314b6049c3bc811f067e04c4ab188d7046e2e9c53a87bf243a27ec1dd86f72a22058407c83150f650eee9c88724874f168c1098743117602b41a68343077e0c9419f822900e62cd43948745114221c49a492b919d50d9637d829a858f168c16343138e8a228441d887110aa4ae46e98d792a0e36a2163c3bb045202b41098a5b0f020c4c30940ad877608dc05685f1098a04d406540ad947a0eec1228237077e084c1a68073064a0d041a18743058e)) (q (ReplayFast.packedGroup 6 0xc1408d92e51711046e19289130e7a046a016c02d0031046e08d836882930c0c207411b83ba192a053c01906e6001c016c1f500473994207401980460e04016877f00320bfc67f80a7064e0f6483c8298814f3c1c0534019804600b4398838104663b0419390cf046e09145d380a70032248c2a884648033008c1198777005a1cc41938ec10702433c11b8245174e1c5c08d9079285e0064150822b118209ec1cb87550d221904740411b80460e04016877d0efe00642a584c90246208499788d6805b008c1c0811b064e433c053802d026a049c08f82108237008c1c0942f003200b40538dd9064a1df4399812706ee04c408f82370efe52e417f82c904f633fc3bb86cf03c60f742de90490986411a016c023070250bc00c80a71bb20c94399823d057a0554095811b02921d540c6914b13da00b20a4c14900461ccc09583251bb20e04a17801924260da411b91452422452c9c78e8082ab029c15e823d048e055401142bd80461ccc1928dd9070200640918137025e52e4133837704f61d54277802c848f1dfc011423d8eee008a119cd35014d055639983810aae0a84203814984f6594a053c0230eee001a011c019001e013c760832702aa37644249653046e091405387bf0462008c49485d2827709c437f40cb847a11a2053c04f02aa0dcc6ec83271d8200641198781014e33fc0509417086e1aec37884690366026c29940a782aa0dcc0278dd904661de400c87812ca6091411b83271d82032c14590e5029249ec08488d7086a029a065c155009e08cc3bc80190f02594c12282371d8204ec49194170d76032c28c927b0b8a4a02065c2330032013c0aa965306e61e046ec82370196526c3bc800f0b7a1b0c2aa903e827705541b982330032013c3c08dd92ca608dc065949b001e1de4122813b0ab22304086962d143d08ce02781552ca609141b988491bb20c9c7608019001e08c40938135004633fc24985d31252505c21b878314061254244855b26c606d42f6421389a24d820adc0a51d69055615e804f048e433c00c80070ef6055411882ed103e02820aac04f048e433c00c8ec102b6193c00383270c92498c2fc83f307f60a1497086a3118205546ca41e3a4f610d42be857721ee06ccaab846882b7091c3a6414781aa27041d881e2805b3a04ae683bc803300b40ad81471d820c9c867813519fe4ad40938237048a047c1098233003208443bf912a8533181405042338eee084e0ad802d028e433c1228247046e0c9c95a8ec119fe04d400782330032084c3df860516fa0bd2109c02d001e051c19392b5219e091c0ad8127026a0a64050878104250a66016823302b6051c09a90cf048e003c19392b5024e0f4c1098781146908ce0ad802d028e047c8678245046e0c9c09392b51d8233fc223849302c608cc39b8ba71102487405085a90a5908ce0ad8147064e049c01692b51d8233fc8678493001e091c09a82c504272de41094147805a051c783801884231ccc3bf8c052971052e18284e0828f1ddc0ad802d046604c495a832b06521c3c38a823f026a1de40938dd90422003c53e814b277a4d5c4e3909f0ef63be40a3855f1e8606ccb1489470afa0a62108c15b005a084416382d300320dd419296530262047c11b8a312ac624a2169c77904221cdc0ad802d0466376411f92b5024e04c4466877702b600b409a82c70422052c19587150c92271c0a342338eee07d2108c15b005a003c10882c705a600646ec83251092049cb29811f04661df459e423387fe11642ab88e30e6608cc20342d38ef2103c163821102b6003ca178849024e503c2ae962912090b1e016800f0ef600646ec877f167908ce13d94b8842304d40adc02d001e08447608327219e4ad411b8247048a056c93d82d3003208cc39f87bf058e4394304921d06262304b2f855115850c4e108802d05a60064119873f064e433c7608237048e0b1c1918983001e4d4c56142c784220c9c01682d30032433c1228ec1046e08cc3df873f02b623240d383970d2246a2119c00f058e084401690cf064e4ad411982d30032091c114800f15861ccc54c916c85eb0ffc49f8aa6858f1df45614233858e00b416980190422433c1228ec102b60c9c11887331192046c11942c7805a08448678245046e003c1638ac282b700b41088327256a433c1228247046e08a4760828b02b60b4c00c8a311252057c949839b04621df454b415b842200b48678327256a091c114823105a600643be873305ea056c7fc8a9907250bd6169802d0422433c1188237048a0c9c95a828b058e00643bf85bd0e661df412384ad0542080c13c827b10ee130c7d089ae85a71ddc11842c7864e3b040918cfb12521c5ca68872d000d084601682111a6a0062150c019064a12b41b642338e660c94256836d04f626442034227948e034c4b042259b3e0f448f242118eee013a0a5c325065219ec119402d86e60e041bf800702961cdc016823f058e3b041938a29044e04c409a877b04221a8c5d3855f13f5084615a839703660b620bcc179137d06e6a7f9160805b0844193814b06e600b44168226805b0844193814b06e6001c1bf802d041205de112956522fe0a2a016c373000e1de4007837307020dfc003802d02960844760833d06ae1dec93189350425052e0168373000e0dfc1c0800f044e0cf419c962b026a) (q (ReplayFast.packedGroup 6 0x126c7d281b91a3a4d0469d41b9876e0f04a11417783462e341cb8623056a08f402a927a82632cac0a48027024a43f408b8007065a0b12092c125022e1cfc013829d000e2cac0dc86230c4a1c4438985fd0bf605dc77c89e3013e00d40af85370bb6534c20e80d301a204c41dc82d505020dc20dcd5b521ce37040fc815d0a9e4ca485d85c11df2027c8344125822e1cfc1138027053a05241968141024a078c297849b2542188c38885fb02ee14dc0dc8155235e027ca5a942283c70a744708027024a535c0a08117065a1cfc113800702921d2c45088a7107621fc3c882cb0c4617bc2fe85fb05ea0b4c1768035220a067c1cd8397054e078c17c8bdb17e2584c61f42f99bf24d046db42f58c4617ec38886250c1617a429b91af013e0b6c14a82971d523bac81a93cb204d0bb631185fb0bfa089c0a4829d0282045c01382d3220a0e6c24d83b685a7189404f910f05b20b6c1c6823f852a08fa165c11705930cb49504125853a050408b832d0e7e009c0038149058a442c0bb87170552099c0928ba6858b2c4c3a5822b913e4214450887f161a4c1c5ec422789ca0a72013c77b1c6a17e4b4b829d004e0b141158226858b045c14e802716560afeb4b8e3507ea0ff483085f9057e1752013c0071c6a009c119d0e71b81009e3bd8743053a17e401381171c6a07e411982c502520b1e00385a0858b0a7471a87430bf2009c08b81f9046604a4003814907c62edc3a588a1107612c45898bcf161e2f64a0490e92a1e4f945b742338e7e05742a78cb7046508260268208848b153412242c184ce598215fc26725c10af61d488d326f50a8607288ce853b001c53c42998bf216c4268862b26c909ee8ed856f0d2509a617d950d059600bc8a1426589920fd429b825f87fa091e1fa83e8848b132493f946929060fd4278423f8c4618941408e78847b15f4b188578846f1324b2b8ce30a6e04e20bbc15d0a9e140208bc1170029049e0038afa822f001c5db8127022e001c2588afa824f049c00a4131859656d4abf4127846e045cb4b8e350bf208f40938131044d049e11b8117047a1d0c0bb84cb1c6a2264b4b8783015a08fc09395f6847f17e4b4b82b7044d08f671a83e3022e05dc390800702921d0c11e8899048a1d1a11bc015022e5a5c71a8237047e089412383fd07ea2cac160906c848f38d411f81490e421d0c0bb8ffd0e8e0f8c0038245a8fe084211fc2371c6a17e4b4b8117047a04cc1fa8b2b20be0a7211ec2371c6a5a5cada90e700aa00b211bc177022e05ee3a1817a8423228441d9597047a084411f417782ee0052113d49104bd05de0bb8117096206060038bb682ef00543bd81170bf238d41238245000e1d0c0bb9485046e258411380d3018256d418f8129070e4c020bbc117048a17e471a824704ca14bc003827b290a439c4b080d301820c7c2d08e350bf252143158961046e169c0bb852b02fe060414d4247848e0052132c01504d2045c3bd8245096205243908745113e42140038bc7290a0992134c26900290a2e60e934117fd09a63bd8117048a09a4595827b9c6a0ff41fa969720be41b42fc92e1290a08da134c2471c6a0f8c0a487210e8a228441d8007160a50245e74247822e38d4b4b8247165509965e593f11785091e0d1849f0ef6015482880130b4a40e2122c4e5022d08fe4858bfe8423229c3c888a11056084211ecbe328122f9a11bc5f920fa54fc13287c682ef17e44b080d102c605dc29584952505045e00a94851ffa08dc52e85f9047a08fc21c93c51d0e280c24a80d1022d08fe00a85f91c6a08fc52e423d802a17e471a823707e62974a5d9697047a08fe54e82b9135908f621c93c51d0a0adc01a927b0afa4a0408a8cf0815303040544237802a38d452e8a9d2d2a014475a421188ae3ac42128210846742ec4b042318bda125c682422b856e1bba108c69d25050826552946f017e0b2a0fac8d90725078e3a588a1107621fc27383df0d060edc6da41b9941e150468c417792c25904068929682ab34742a08a12829319849318158826f4e3caed4131856e26b2095d18b014d049e02782d501e20b6208fc0bd20a9046e51c8427143102ae95389930d2d029e865921e809f1b3436580d4805b24f43b3845c80471cdcb0285b10371006621c962d0af61c443b393c4801f3e24793816f1cfd001e0078019005a3b04193800706e61cf413789132ca6041c98494b9024e060c9438ac2800f001c3bb8007005a0c9c7608019009e4cec0538023015608fc2c986a2815700640168327000e013c99d80a7004602ac1348208815700b47608cff064e006447980ab2af9029e003804f287a001c08d804f005a0c9c26893610b62006476094f7034e1dec05390be80470064003804f004600b41938019023605240bb411b80321cd401683271d820dfc4b78923024e04ac86780330c020afc342828a809f00640038735005a0c9c7608231229e04c4027829d25ae08dc2c98208809f00b400c80070e6a0c9c7608231229e1c5c08f813509b6008c02782090059013e016832700320be415f90ce805b0064016804f07021dfc95f92870eee152c003832504de244c1bb84ad2ac64c22053c137156100b600c802d07021cbc9438777000e0c941378913020e060ca5c402d8032029c0168007064a1cf4137891306d207748a283b901a6) (ReplayFast.packedGroup 6 0x56c4a93443d82ca42640b1443b8e2e432c08a91e287c3355c6b286ab1ab905be0b787ee84b70b8412d4323820e462c883431fa4263702131c51102cd0876305807502b201cc8418e9305fd01d610e80150e7a01d212cc263064501d610e80150e8619cc18f83e100ea096409991c90f0209bc98c42598ce6087474d801480eb087400a826f0ce6096418f86570ce6087400a826f063e01d430591970de63afa1f0c21d002a09bc339831f0cae1afc003860b11f64ce40a08b2a863f001c38992410c1623ec99c9581165509663a1860b043a005412c9241269656b212cc67304de0c7c32b83f907e23a6c09491c9000e02e49a5897b11f601dc12c829e863f19cc74d81330ce609bc03a95cd23920f5c25783f107c2105c613421d863e182c3a189f3000e19cc10e87430f020bb4094923b2b0e0e1c8208a830aba3a549d9850925e90876339852f0bfe1adc91d958702663ffc10e953082e705c40b98e72886f1df444c44338a2a22b2129c217000e094a213d2890e263a1a20fc0a508265a44917440b8a361454865440188aa42c471d43ff8c7e4bf206ec0dd00fd0fee238844f112d0f7e1c5833687bb0e2c96943d9807a01b43f780e11f250f4e15982d8877f56541c943bd900a0f040b78e9e87772d5c8d643b7817e47fa013c02707ee18921b2c70d06c90ec67f3847f1fdd0eae93b916b05ad0e9e26995990a5a12342e143438f060d0c2aa43999c6a3be21c0d5a5006a093c0e943138bfa08ec3114235846a090c73283131df2028c8d795a9006908d611a85f91e3e52ec4f243738e7e0dca1a1c7390c2e0d0a03cd2a900f20992181c28106050c4e00d803102be1354189893286ff1ccc33693f927c217dc13793b726fe0f3c11c437787e60fec830434387fa13a41fa8cae86571cf419540c78efe031c06280c3011202142a887772356098c7be43178f62364ca7742e785ce12d208bc32d24c20d0c94483a506ea045c18b88c486eb18140cf892924d2027c75a437386624d521b3d38f089108d6197823486cb1c4438a8d4a86bf27a4489836727fe052cb384357886e576a19cc331020e0ce21a8c32d24c10c7e39e826f063d0d36302961086071ce41814347a6462a921a1c32d07524982015c02b006908d611a9662867b154c943433984de244a195c913020e52e2194d40918310c8e19683e4863f19cc47f431d8dfa11a218ac80f0b090c4e89a83b926160344606430784de1cfc2a7815d234e4f7c84885272c3a16a4afc8ea686070ea4a29429b85aa0bec14d42ed85fe0bb414e8015014a0c64af6860b21050bfe0038afc85f3029496e81b685eb0adc6de42c5886e00d2160d16f28d9006600c82c50e220b02176c60b27b100660d1801883c754ac0f142d3899616d488142cb8596291478042cb8386071c7a242c990c63704a2642c588722c42160c439278a59a40d1923112a1013e02795dc857f0ae475a80a3013a08cc041905f0f0a23ac1d5804f08661a5a0edc439070613449c191a92502076c15f8469013a239c748961a857f1bc4b0d827085330ae49e6428b8706025a13dc69d2be1025e21c8e8712b61c4404b420984123be2134c26f0c11099e2078d0a84bb17fc8e4424d800e2f62123d68b179d00ae015825c847f00c466e423d849a27e2119c605145508c62668820845747e47764227824213aa108c007238903a6074898e83c7262449e4097812e252c4a141b983763af20bdc8910ad105de264944e824b3a1c7af8442822f0ae493288eb0d921f1a03cd33f09964aa46058974805b5214013c117053a0494013802d2b5a28541fe95ad07ea418439c906d0bfa4eba016c29d005a049408b800702ee2edc31185fb2afe18941d48079220a027c11f82da82ef049408b8007176e1ce4164402d805a009c00389f6805b045c09287392d2e38d42fc8177005a0ff41fa90610e2e0b0467d402d824a38d408b873921f238d487395b502ee1d0c08b829d024a1de42fc862b004e0de401681b90a5e05eca4d41b99c6a1de41f18007029208443a5417b82ba597c295827b16f500b61bc816d1c6a5a5c14c802d0aaa526c04f804b22c505de14e8027024a2cac08b8e350e860f8c2fc8739000e052419682bf0e2e12fcad34125804e05ec14e40278ef6045c14e8027044e0494094800702ee06e40f18a15045608c45e58007178e14c40a487290e8e227c8428007178a53345c7830905aa0a9c92c87e48463045c0138125053a04a40bb81b903c628541fe83f520c226c426585a5047a46bc01a82672a5a0abc93b826924f206cc16d422b87ea0ff426485490a6e091a0f1c02b01063be20dcc32d028228541fe83f520da17f415a94c082ef2cac08b80270372052400381768373045c14e8227024a04a439f8cbd288a0fd40908247005602e406293a300ee0c7c49381b926ea185c14f8359054906e61a8835f053505de3948747065a08ac589413181be3cea092c007176e049400385a10262009c14e8117065a05040bb94d7024a089c36787430372156c1188623083e08cc0f981fb0bd6178c24b81e2846704c41188027053a045c196814102ee052409287290e8e228441d800705da370c6014231800e06e411941e3846230cc81d826b060d06e6003829d004e089c092872902921d1c450883b0262045c196814102ee07e414583790d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fac23a80d7040a21b48c3882f0ac21284226845103e108160f280fd1276250428885ec83e342a47f4402781ee3f7402f80fd1fd611cc07a8f8f01da3b7403d82050f46039c7f187ad106e20343f9804b01ae08ac0138fef03e23fa41e693130856158433e9441295e172436d90b883e303dc7ee80f51f1e03b476e807b01ce3f8c1e882971fb60a440f8402781ee3f740768edd009603f47f580f51f1e08143d187f304561eb441b847301ae173c0e084a50db6009a14bc68f11f225cc4b5939e852300fc3f9807b01fa3fac06082df259622bc474867d1eda3fbc2b9844a845703f47f580c1089a11447f4820d87a2517422284031fb619f430d92cb1f81081602581f303f711342288fe903f30f448bd41f3abb207c61488fc0804f03f47f5847300be009c7f4804b01da3b7403d80f51f1e03dc7ee82911f8207c43d191a483e30f4407e80d701ce21b47f182df1fb65174347878711f218f431c866f0456479a013c04b01da3b7403d80f51f1e03dc7ee80fd1fd611cc02f80d7018202fc22883cd05223f0401f95d90f461f9c40680e705be10ac7f18fdb0cfa521c36988f90ede19bc4b5918b004d074e305840e81fb03fc7ee80fd07863e3a0d0c3c11fc506760b692d10a1a3d520c8ce83240205b4968865d09e614442088fe683134ff43cc4119a23a4b42065c5f3014a4d7c24c8316815b068c15c83bc805b090c01640a184de4e0c2868511250219649e4929a803300640504095803e4f0c8de83d1277d0196830836e803f21cc08c801f244a04240568085014a019411d83f30826576c9c7838f17764b4a032c437003e489408480ad010a4cc404a81d30196567c8d7862307e60a5c01a82b500c9032e99882f3003e4894042810903a6025408c80ad014a068c0ce899f09a215d414b80cb052a001c33c82f90aaa526c0b691628233007c91280850e1a21cc121933105e604640ce8189086240ea0c4d1bd19fa15da08cc43710e6007c912808502121c2ca5d82430c460fcc01a82b52662074c14b8095015a019688b9123017a03445dd8007052a46f420282f90bca064200fc01f0bf202b45ce80650dde1d8c34a4065803e02b4032811916ae10dc20a868f0486007c21b8065015a04645ab841502424cc471a92632b92399414a82810b82116c85b89670fd102b605685f929765a5c11d82f5006902b61f9835680cb007cb4b80a50ef617ac37793630566341200fc01f02fa062c0fb80a5015a11a49e183f312f6046411d8dbd296601941578cdf03e24cc47fd848b091e0e041fb81f9073251ac0fd40ad803e068405682430cf24ce410240ad803e06240c380ac8313062400f40ad803e07e444c932f034207dc0b680a5041a07cc0569331012a0a04173837723f60d0ca4d9162841b007c0fc8899265e081608c8380815b005400f81f911324cbc0d081f102da029422681f31b7a4cc4179888b050239941829167015a3abc4928eee815b3a8c49280ac83e7046411d41a187e617eca5840ad9dce18c476e401f815a06840198031003e17ac03241a1800e02b42f5824303e600bc0528469015a52cc4bd81a10916123424793c307ee1dec21b8ef91cca1dfc82f819f077e17a411f81070a6a126c1c28f5920ed07ee14a82810fd107ce0528469015a52cc4bd81a108624f0c1fb82c8834307ec0f98f4b0bc654ac432823b122102b621b932f16ae105410287770626112c20f83bb2966259c2af83112b4a0e0493d81a12a5602b43b592fb040e042c106935886234f0c052861b26620c4414a82811cca1b4c90b87e8862702940198031003e0fcc032910d05cd081621b8783086e2d5c20a8679040a0c4a20ad1bd01fa1012189c437265e0e645ab831308950e6633c838086272d5c26c952b160217840ea810b0e624f0c97d87170c324cc217cd2250212029417c82c90626068c1cc4405897646f21decfa728c50d3e15882d6860b001c61e42998532498418289788653538c5f043218ae62d82141c3cb08a6449c84b808e84fb121c7634255831a091e2778dc082932f643318bd6804f13a4202400f800e2f840038277001e2f6400381490cca2f5a007c00704fa0a0c13b828504aa0c841bc8353069e0d6401380070e361d1c453887922ba2f6c00789dd06a2270a007c0070e361d1c453887922ba2f6c454886b001e091c20a869d0d4a0ca45e386ff0f0212645df85430bb10ca6352869d0e361d1c454886b06a2001c14e8b0f000e1bfc3c0849908ae2c1a123d26317820d4458440278e36001c3a388a1107624544f3858d001e0ef4617802d004e0e4c31281d3048e2fec1f181a706510ef6003871b0e8e22a443588a110fe0ef45ed847b184a0e44153883d0f0230ea23dc543253a30645af8abc877b0d44585400f83ca0ef40f5800f100a455475b43218e361d1c44f880104aa41f423d8bb121d62f0c1908e9888f70054931907d0e361d1c44f8801210a095423d8baf188243ac34e8bc106421a54303830088f7005412a871b0e8e229c43c907d082a1a7434a82d50e26181c1808b2a88d70074b274017a186005a232c6af0855117636e84a288b303840728f16882347b4208902b0c623f9222bc74321f651fa224c4c90a961cc49a983f5121e4b8a223c00717b90e160038bd0867b0564a4f424f870a0cf211dc24f047600d2220c70b0e26) (ReplayFast.packedGroup 6 0x3fac7f785cf1f1e341c76e80f51d0600e407d8fdd00b63fa406e849d00ae3fcc172962481bb02f405f80c101fa3fac2e78f8f1a0e3b7407a8e8301230b04048405b81fa3fac2e78f8f017a02fc0608d071dba03d47418475079a114432987a70f46452440695fd0b0610a2006cfef00b63f9c0068edd01d23e3c07a806f02623fa2037c0f51d0600e403780fd1fd611d489c805781f63f7407a8e8300f6017c07e8feb08ea035c06080bd0172113422a821326fa3f947ed83d127360b7c222867d01ba1fdc3fa87f90f3645cc3db920100e2071c795816d00ae3db4087843c81bb0b7c02f82ad2596082c7e091e3055e03740e381cb1eda043c79540e980de01ec02f80fd1fd611d406b80c1038205ac07488e9229a45cc41781910fea1284741844d08a2115407b8fe91fca3f7402586e3041a3fc20b5c06f01fa3fac23a81f91d0603dc7ee82e305be3f8c7ed816b106620c48a488250f4a085c7f483cd08a257f4893842909f23db42b08f2b071a448a10bc0fd1fd6035c0498213889a1154a2e83d11fc905ae07e8feb01ae12842538977089a114436d8ff102d63fa20fcc0d7007206443d3808c832300e403481e501fa3fac05e80b922921e6c90089a502da4b4408c8fed020e1974279873f0a0e53a40648fe5078e13bc883831e80df017c07e8feb08ea035c7f9806f1fba03ec07b8f8f1d0606447f483cd08a212848d98833106207e4412846483233fcc0378fdd01ee3a0c07d8f8f00be03f47f580bd0322084c3e18833105e1e6c0fc885b24021ac42cd816d25a213cc32e421380de3f7407d8f8f038203dc74180fd1fd611d406b80c10d4e1aa42008fe503f220cc42e84a10b3211342b0939a83f302f48a4879b0902267490084f31e5605b432e41919d0600e47c781c100f603f47f5847501ae02f4474914d0f2e20bc8a489a509423fb4226819100aa07e2037c07b00be03f47f5847501ae030405e82e50dc203ac0748833106220bc7c7879b0f4a21b4730918101ea01c40e58fe31eda3a0c0988f2b007248047f4810f011e05b4226845502c6548c7f283632cca432c8f1400d80b63f9c02f8fef01fa3fac07880ef1fba3e3c0068fe9010201bc7f982e50dc203a2037cfe901da3a0c07e8feb1fde084c0378fe4842711d401e8c0080df3fa404080ef1f1e07040788fdd01da3a0c02f80fd1fd6030405f806f1fb60b7c44d80e90c4e1b6c36886d323ca103a037c0511fd203bc7c780f11fba03b407e8feb00de01c416791c104a501c6741897f1f8101be02f80fd1fd611d406b87970f4238bc41b830b094d00360778f8f038203c47ee805f01fa3fac23a80d7001a1e5c3d0879b102e20dc03f8071094203ac7ed83c7089a51747f9400d81de3e3c0e080f11fba017c07e8feb08ea035c03784a1094e25dc075844d0db63fc47f9816b1fb60b7c03f800d229201c20b5d45d0f0e18f49c7400d81e23f7402f80d7018200341e491731fca1fd4028820c80e303f47f580f11fba03ac7f9847501ae1284226937d094e1b6c0778f8f038203b474180c1017a103444184f309f2189c79587870da23f6c3ab94f1109a16642b094bd08861c5c018873902d501be0778f8f01da3a0c02f80fd1fd611d406b8833105e452403788e904264604006816d25a23db420684f32a4501be0788fdd01da3a0c07e8feb01820b8c17282df1fc63fcc7ed868f00de111401983c7271e38ac441876f0c4e1ed2037c0ed1d0603f410b8fea80b703f47f58fef08ea08ac0388fe907ae01bc76e80ed01e23a0c7ee82e505be016c7f98fdb106651743cd821788be0a42037cfef045601c47f480fd1fd611d403787a70f5a1e6c41b805b1fba03ec07b81f11d0501be7f7822b00e23fa41eb80b900de3a0c07b8fdd05ca0b7c7f98fdb28ba1a3c22690df2bb23f044eb82170a7101be0388fe901fa3fac23a82c91fba03ec03742c980b620cc157c79b28d901be0388fe9016203f47f5847501ae03040f887970f42216c41b84a1089a1154854806f1fc907c67c7803900d202f4157407181fa3fac23a80bd03e220cc418879b0f4a01c47ee80f101f603dc76e8f8f1d0600e4157d201134a05b49688fed0a221972038c0fd1fd60b8c17282df1fc63fcc7ed80711dba1144aec8fc1042e06b47f28057018202e41e78035083a435c3238b9c80e33f6c07e8feb01da03bc741807112fe05b49688fc1059e1fc2148ce451fc907c607e8feb01ae1284228844f1dba3f940788fdd05ca07c2115c0fd1fd63fbc23a80011dba03b407880ef1d063f7411580eb12ee016c7f98ff11fd238c41fd8fe484573a0c02c8f8f01fa3fac23a80d7105e084c8c0816d02ea4b447b68fed0a22548a02dc0fd1fd6035c250844d00b5084e02c8833105e1e6c474800300d9016e85480fd1fd6035c25380eb12ee1b6c7f98ff10c7e4df421182130da1000607e8feb1fde11d406b80c100f60004795805b039621b43dc882f10121284226845508a23f947f490a900df15842cb84f322a5000607e8feb1fde11d406b80c1017e02e40008f8f01ea265c7418fdd007201bc89c87a108aa20dc7f280eb03e325dc7f98e311fe104c6741803901fa3fac23a8a42800301ec07e8feb1fde11d40f884f3045623a400090c902623fa2115c0fd1fd6035c41784a108a208168648fe883e33fbc0e0807b01fa)) (q (ReplayFast.packedGroup 6 0x1b840758e3d123220bc79580030076039c43691e91f823f8c0dd810706c63db48c591070ae2396a009c0b71dba009c7f680091d0603bc7c78175227e03f47f5814d1fce11cc05b8edd01d23f9402880271fda002474180ef1f1e17440788fdd001a1e8441b897728f23fc436d81a1018202f405c87731c52472ca57896b236a15c4009414d81d23f94060915281d3009c7f680091d0602dc76e80ef1f1e05d407e8feb0ba203c47ee800d01160f643d0883701d60fec7f98fe907823f8c3b98c132862432205bc0091d06009c7f6800d01fa3fac05e80b71fca03a40b687fd24ea3f9c28e865c81d303a400489251d0502de07480091d06249407480b90182003405f80b71f1e3ecc0048e83004e03f47f580bd02da1ff432e81070a3e145c8c5910700e103a600680091d0603f47f5844d08a211547f48fe507a258c4b20888d00123a0c01380b902da1ff402a80e9020e24a2074c0bd01720154083843c816f00247418039004e3fb400680fd1fd617444d281750f321e743d287db21e63db405b8fe501d21134228814c816f002474180271fda00e44d287990f4a016e07e81ad1fd500260768edd01fa3fac02d8fe508aa00247f380271fda03d47c785d101ee3f7400680d7035a1ea43d687db106e1284254889d01661b8c7f991d51fe205c41ff851d1e55016e0048fe701ee3f7400680fd1fd603041e79483083610cc28a8ff124421b8c37f8446801303b476e807b01ea3e3c07b8fdd004e3fb400680fd1fd6035c05c805b1fca012c004844d08a23fa41e8856f2c62590419085611eda06ec05b81990206041449c8f2b0a3e05fc4c040b788e6017c3e987d1106e02dc185892a801303f47f5847301ea3e3c0138fed017a20d4419883122921e9406e8009081a13cc27b8f2b02fe197206ec0ed01d23b7202dc0f51f1e03b476e80fd1fd6035c22a804113aa20d2013c00d00b63f9c06e8edd02d6009c7f280fd1fd6115407b8fdd03223fcc370889d088e20c437f87a503e5064602f80fd1fd611cc22a81b91fc6035c0c894411c52172427984a1215e53a20dcc0f51f1e03dc7ee807b01fa3fac06b82e3037e039c8c487a30dc607cc7f84191808203f47f58455079211cc02f856103223db42b98fe9283e463c41384f3102607a40e983ec8323010407e8feb08aa03d47c780f71fba035c45781b9102a0b8c08184dd1fc6005c02384fa804f05ac06e8edd01fa3fac02581fb02d603dc7ee80dd1dba03f47f5805b1fce11cc06b81911f8257643d68837113a128c7f986e3004e3fc20c8c16b01ee3f7406e8edd00b63f9c00680fd1fd606440f4840f0c363fc437181c283d303d407e8feb08e6035c62185630b92158425088310f9a20943d280e9262600147f48573031a3d547b68e5103310646285850323161c5c30c86de82d7037476e8e8302d60242038cfdd1f8201c48b795d882d703747418edd055e113400680dd1dba03f47f584511fd211547f283d106423db4b18856f0172030405f805b1fce044c7c78fb31fba11cc02f883302d612740c8931503871de422341918a16143438b8f2b0d16070c9cb8ff282d7113406e8edd01fa3fac00684511fd215bc02d8fe708e6035c05f8977094e03ac7f886db1fe64df4109896b0e2e1db472641139dba3a0c01c80fd1fd611cc06b81e50322043c0ce87a70f9e1f64419920f1fca044c25090f3089a11447b6814dac8a3fa2089c0fd1fd6172408f856101d211447f485731eda06ec0cb40e981ae023a06ec00d01da03bc7418f8f033a44fc07e8feb001a016c7f380ed1d0603bc7c7810f033a022c7f280f11fba11cc06b80c10f2e1e84411883701ba128c253844d0b9203a47f883c11fc63a2c3ab87731fe618a4359410f89e614344db8f2a81d3172440b87f300a203bc7c780f11fba035c22383c11fc603a47f9810f1fd219dca0d410f85ca017c0f4924881d3030410687731fd2310c27995fc81bb205c006805b01da03bc0ce808b1fca3e3c0788fdd1d0603f47f58fe70db61b843718ff31fe20f047f191db0c4e25ac8c684e925463fa2045c0ef1f1e03c47ee80ed1d0603f47f58fe708e6017c06b80c1017e00f406e923900da189c3cb87a10f36203441b808b0db61b847f991db0da63f8c33e81bf130e26547ed868f1fd1022e07e8feb102e53a427980ef1f1e03c47ee847300be035c48d84a71fd217245c38f6d00fa06ec0738e4300fe3f8c7f982971fb5016e00680c100b6022c76e80dd81da03c4151408b8182003402d8ff123be3f9428480fd1fd6035c22a80dd1fba03ec07b8f8f1d06043c0748ff30116108c8388fe90eda246c36d90aa81d311dc22e408b9fca03f47f5845501163fc400680d7017a488432680e91fd2119c23884a10b92310c08f87770d8a1dcc2b0857102b20da47b68d6b022631f40dc814d1e55043e419879b03e103a6236856e81bb003407e8feb0182016c7f8850906121b8c9629191088e193437f405b8a12190c962400d81fa3fac06080bd017e3fbc23a800d0b9e172c7c78fed01ea341c07d8e831dba3f7402b8fe700b6037407483ff08424f8c31d40e98a1e14142b340dd81fa3fac06b8ff128da1b8c96c405b801a015c7f380bd017e030407e8feb1fde173c7c78d071dba172c7f6844d08a211547f48fe529fe454c4aa92a680af02f405f80c101fa) (q (ReplayFast.packedGroup 6 0x6647f181050091002e01f8fe501fa009c028804b1d060f643cb880d002e00147f580bd022a06aca02800a80a300fc7f280fd1fd603b476e845501ee3f7400b80050012009c7c780b5035a1e8c3d687cb106e22747f980510b8e06a47148f2b00c63db2028c0f7004e016a00bc03f1fca009c7c780fd1fd6005c0288f6d007e3f940028009004e3e3c05a80fd1fd6035c741804b07b2483c3cb879d1dba1f2c3ed80f103de3f742e483c1023e3f8c2b085c7033204147954051807e3f940028009004e3e3c05a87130e1e1c5407e8feb01ae02fc0288e83009601641ec920f0f363b74078808b0132026c7ee8cf327163f6c7f4847100fd014601f8fe5004e3e3c07e8feb002f03dc0768fdd1dba11540d687ad106e22747f98017034100fe00280511d0600fc074405b9fba06847c7403f80b6014474180ed1dba001400480271f1e02d407e8feb23aa1f7441b80b9007e0f3c1e88fe71fd2114441a40b981fa3fac02d80271f1e001400480b50ba2014474180ed0fae3b7205ac1bf037a3f8c024c5c71e5500fe0768edd000a1c3c38a80b9007e3f04085804880b7009c7c78009000a1c4c38780bd02da05c432d8f2a80a3009c7c7800901fa3fac06080511e56016c7f680910167454c7f3409189ee26da02dc0271f1e014479581bd00d2012c02c800501fa3fac06b91df1fce11cc08980f11fba44fc3cd807f1fb6088c02d808100fa3fa47b681151ca5016e0028069004e3e3c8ef8fe7022603c47ee805900a23cac0de80fd1fd611cc06b804b227e1e6c03f8fdb00121c5405e805b1fc6390c7f988f907124e144c5405b80d2009c7c791df1fce044c0788fdd01fa3fac239804b00b2039c3cb801280a3001400481110b8e3f8c4c080271f1e060c7f681bf01fa47847f5404b804e002400287130e1e02f40b6865b25a1009e00480050e261c3c05e80f51d06009c7f2804b02da196c3fe85dd2309012e0138fe50172030405f8fb31fba02f46838edd01ea3a0c002870f0e2a03f47f592010f2e1fcc492844d08a23fa41e895bf0cfa042c02a8035220e088c7e092cb1fb5009e05e80bf0182341c76e80f51d0603f47f5800d88aa0242005c5610095002607e8feb09e600247f2800b001a3a0c3f787970f3a205c3dd880d0fb653a47f385090a3a3fb479580c916e23f8c7b681c9004e3e3c61885610ae6012ea0f8fe8804f17448d8400d801600247f280fd1fd6035c07680f5001a3b747c78fe70a1214747f68f2b0ba2016c3d487db2415002e00580f51f1e00347f385090a3a3fb40b88f2a801b00247f280ed1dba010407e8feb08aa13cca7488190f4a0372005c4f300123f9407e8feb1d06002c7f3803d0955002e284851d0ff9002607e8feb001202d4059847708e63fcc7f38e3123be14747f6800b001a3a0c3fe8026801b3f8c07b80f50019009e7f880fd1fd6030405e80bf01723a0c0138f8f1a0e3ecc76e8fdd00721b8cb1240279d0603f47f585d1004e004e89f8e82801703f47f5800908e63f9c28e8f2b23be3fb423b8ff31c623fc4279804b1d061ff402880c91f1e1f142e8884f0a8e01cc8ce400989e6001407e8feb017a004c0b58fed0a1214347f38f2b0322002c7418009276a3e3c3e085dd16e23db40d4838b07ba07dc2d89582801706447f3800501ae02f407b80f51fba3e3c0de800b05ca0b7c7f98fdb0ee60e2493b419182da001405e80bf02160154277813f064e0c941d9416b80260014297804b1d0605ac0ba87fd1f1e0d74897404b8a5e0014387871501fa3fac05c80f701ea012c7ee8f8f0ba2064429483cf20be4184a4188930c4e1d5c3b9861f1fe50646002870f0e2a0d74088851d02fe424a0b5c52f002613cc00280fd1fd602f474180511f1e05ac795835d022214747f393b50fb647540dd8f6d07164e641ee416b8a5e01447c780c9029b1f04087c79d227d032629780511f1e13cc002892d16e20d0496a8f6c80a313cc00280c1017a02fc6838edd24021e5c40b87bb00a23cac5b88f6d07160f742d8868880a313cc002871301fa3fac060835d022214749048fe703fa07dc06495fd21a2304c8ce83c71fd20e24a1f8b82802713cc00287130e1e1c5407e8feb018202fc05c8fe300263b740288f8f01ea3ecc7418fdd05c603ac0e281c91eda3cac28e8fe7021e48043cb8817019257f41e38fe9064210ec2268070821f05b4a7b832d23b903ae741803900f6035c8c1405180a23f8a074cfed000e042c12a405180a23a0c07b80b787823f72028c1bf00263b7407e8feb007200247f685d1134a009e3ce87db2361004e07880ef001b3f741e08f8e801314240878fe6800b03f47f5800d016e3b7407880ef1fba3e3c0748fe50026002400281a0801311dc23984711fe63f9c7f485150a36117c9c04005802602dc76e80e91fca01440138fed00123a0c0778f8f02ea03f47f585d101e23f7400680d7000a269448c87a10db61b8437188371fe63fc425091db089a4c5c4b54005802613cc0748fe5016e3b740778f8f00123a0c00680fd1fd602e4002803b1f8203ac7f389b71e56147c28b832281d7004c27980b71dba03bc7c780091d06009c7f6800d01ae147479581bd1341004e0748fe5004e3fb40048e83016e3b740778f8f02ea03f47f585d101e23f7402c800d01ae02f405c814d1fce11cc0098ff305ca) (ReplayFast.packedGroup 6 0x120c01b404b8bce13bc53a83ba809300347f580051f1e05b490d400d82da000402480051f1e012c0ff800d02da201c0028f8f03a23a0c2f487fc809701240028f8f02da080a024c00d000a06d47c7403f80aa0dcc39f81d1006a019417b9227000e073c4da877b264647f200bc4f3131a0f3c7f496871fcd004e04480550a46441c49c8071089a58c2006c00d1fca05b4000940d1dba037c7418039031225f2006cedd001200347414005800a3a0c004c16d00022292002c1e502da01a40ba92d11fda041c00280090a22098c0b2832b01a21082004c00500d207940ba8fed033a3fbc968810701c205b47f380171eda0124004800b09ba13bca128fe5007a0f24003813919c6013476e8283102a11547f4844d22523faa005c0070279002600381dd019e030c7f781c1020e03841238fe50012059c1a083690e66156c7b683b11fde07940db84dd03ba3f8c7f381c101c20164009800b007a077407081691fc61f842c2844d261a02da009cfe7007a038401f40099fca3f8c7b683b11fce041c02c84f30a0e144c0048edd009a004c49c932318b9012603481e502ea3fb40ce83b11fce4b4408380e102da05942798007048e3f9401e803fa47e47b201bc2831fd1005e03481e502ea3fb40ce83b1000a3fbc0e092d1020e03840b6800103ae53dca919337004e005c76e4027810a4e140d98e5b18664e0ca374017aa46141c27994f71fce041c01c80171fd2009c1238fe52bfa114c78c402789e61cfc0428fe7067e432c4c18fe525e247b200bd5230a0e53dc39f8085020e4e3c883833f00f6548c27981d7020e016400082471fca47b440c91490f4a45340d682dd227a3faa002c06903ca05d47f6819d1fde0704968810701c201640b680010e1e1c4c0028edd00f600e4013834106ba0cb41978325048e3f9401b8fe7076200fc00b8f6d2246075ca919233227a13cc9228fea802f00e47f781c101c20a0c00b8fe8807f033c16e865b229a13cc8a491ec802f02240c98fe300723fbc02c8017007e002e7ed82e9001500fe03d8e2b1fe60234178878e806f1444a918f6d05060812013c0051dba01a40f281751fda0674968810701c205b408c91b929ee58a413180c3019e13cc7f383b1002f3db47f18fef00123f9402a84ef027e0cec193906b1f820f1c1e887ab081a3fa47ed88190aca5434412867d085900261e4859d0819001603481e502ea3fb40ce8fef03824b4408380e100b205b400281dd03ae3db4004962904c60ec47f384f300fa3f8c02680830002004c1118035078e10348a4914d05c60bc47ee8ff3059a481a009cfe71fb644c44c3801106b500260eb8f6d00fa07747f180cf009a020c7f781c106820cb4197906102c20f1c13980091fb60ba40058cdb0aca3fa41eb8fe707621e32005c07d0b2201f40cb83a30fa21652004cbc90585001602680830e261c3c0ce92d1020e05b408c865b06ba0cb4197832500ca13cc2888fe3270a04e409f83c71fce0ec47b6822700fa10348a48987229a3f6c1788e2b1fe500060008edd01e23f740768e8300123fbc0098f8f038203f47f585cf08ea035c00b87d90fba1f6c3cd883729e225dc7ed8ff1000a0f64035806d1fca3f0401b861b059e094a002c00500023b740768e8301e23f7407e8feb00123fbc23a80131f1e070400b87db29e23f6c111800b022202f405f816d02320cb4192804d0586026409c401780023b7400580f11fba03b40048fef00263e3c0e080fd1fd6173c00280d7017a07bc1e0816d1fc60d7408c400180123fbc0098f8f01fa3fac2e7847501ae000425088310f4a024a000c0fd1fd611547f2800101fa3fac060844d08a24e6c7f44013800200247f78c311eda071c05e80bf0182341c76e807b01ea3a0c01c80fb1fba03f47f580091fde11d406b946d0c5e1e6417282df0f4a3fcc7ed8653011e084c7f440018ac203f47f580091fde001406b80171dba01ec0098f8f01ea03ec7418fdd00b200e400085cb00ae3fb47f38027007e3cac02596491eda01240468fe323d61e8a025c2af0f9d012600281b1035100fe08885110309009e00480571fce3fbc07e8feb0b963fb400281c7039607347b68f2b1fc60d74964400180263e3c07a80171dba00247f78027016200040988fe700de3fa2013c0d701fa3fac0048fef08ea005c76e80131f1e03d474180fb1fba009c01f8fe5000a165c27980491e56171c7f182e301d5009e157885c8027005c76e80fd1fd600247f78475000a035c05e81e50b9e07040138fe300263cac01f8fe50092165c40487dd03de4b440b880e8809300247f780c109e613e4059403f88aa23b40d6402780123fbc0e080fd1fd6173c0f280171dba001406b80bd004e07bc0b683c11fba03dc74192d12bf604440b28fed0a2207e47f3402780123fbc0e080fd1fd6173c03d847501ae1f543ee885b106e16643e184a10eae1d6436d84511fe621f47f4868f05d20004436805f1fcd005e07e8feb00123fbc23a800501ae02f407880ef1fba3e3c2e7800b0342004e08881c10b8e0d7427981630b2e05b440487dd03dd002e07e8feb00123fbc0778f8f0b9e03b406b8f2b25a2482c3ec879b0025002600280fd1fd6035c00480271f1e02d401f8fe500a23a0c02583d90f2e1e643ce87cb0f4a1f6c0058f6d035a07bc76e85c901e2047c7ee85610782)))) (q (q (ReplayFast.packedGroup 6 0x14ec1c24095800e2f52049c00717f502460038386811f4d4c1328448803300641b5408d822a0f7a045c5ff0699020e1be80c680ff4cac136407187aa259a037c5ff028901ae0038bd680d317d49a24063ab96310413d8bda80bf132c1699253193e54040d381a5056226ac06a405b86f60dfa02cc055009a1be416d4057ad3e2202028d32305b1012e0398cc08033006405d4049800e277a023d55527110106265857900a62fd201fc6250c3a17ec11c403982362942015c32d03e90066003802b0f02006452b403798665202016d52323e648b2015c007007a00b43bc8781070600dc918802b00720a2c3be80a5013a1e043bc88e72a6a0054545403986321de43c08383005a00dc0518039014a00ac01e82d52b1e001c0d3926907e24a4201ec02d0ef21e041c18037014600e40d380a524620ad4158803504e2519c1f88007293900e62be87152cde49ea016c319005a10d4044926905b60b5405182b5006900b60168439005625cc21a84310ae60224017801b066a234cab083971c0e206c158809d09660b6c32887790f0240e401c8e8b21321cfc0af81010c32029c146827913d100e63c083352ac2006c01788d30ef240e41018b01023a426439f8619229500b60158435086215cc044922503aa206c99893590432014c158803504e2048404a402b931200b4a8f89890aee135c01b80a3005500de9188469063a0d3c138402d812e001c60f40218d42032a00bc01f0059004e0268109036604e2008c00717ed003624a8773291500261c694be800b001c09c4001800a0004503812f02522a02000c00d1fce00841e784ed00123fac00b8e8301ca00447f680131e56001400085d10b963e3c7f7849103aa520c20d90d709e600dc7b68b710f821e74900806b1dba3f0404181b50816491c100403780aa02140d88109186a050a010c0171d0600247f580111fda00347f380131e5613740028fe525521fbc3cb87bb0042174401e8f8f09e60142010c0050fde1e8441b879d102215141fd84f30409005e0238001069201da009c0111fda00247f5800d1fce00847f785cb000a281c094817f002e3a0c00990c88043476495490da802f3fa47f7926b1a5e542cb01401380223fb40048feb001a3f9c26e800509e614747f785cb140e15140be8811021e3e3a006c0111fda00247f584dd000a0004204802109e613240208107009217442e58f8f1fde43540ea91bf02fa44bc28f8e831dba231c1008037007200340998fe5002e3fa4830803f00250106025802109e600447f680091fd6000479580571d06435402380771f1e04bc0204057800a4ed404887c11f1e01465b88c311ed9012e01084f300223fb40048feb08e610240028001267e012c795852b0b6616bc06a82dd1c7a3e3c86a8e8301ca40847b681b128f5012e0088fed00123fac00080490ba2172c7c78fef03aa05f41034049804213cc0088fed00123fac26e8005140e15140bf8811276a3a0a010c0111fda00247f5838509ee0084795812f271a3e3c020c5d117a900f62e885cb1f1e3fbc24890bc806f53a402084550629008627a84f71fde3d54795401180123fac008844d0042153401b401180123fac2778fe509ba0014008854d031a3a0c01e87ef0f321f842c283eb1fce0f2c102401180123fac2778fe509ba00140008a07114a3a0c01e87ef0f2e1e643dd87e10b0a0fac1f78fe700220f2c3058fe9081e4324b3d8a1309e614447f7858f02a23caa01bc4ef1fca001400084551dba51bc09a89de804313bc7f280091fd61374002800100423f9ca6790c91d063fa401e87ef089e0f2c01b402189de3f940048feb09ba00041e480210252060c0c5818d28de3cac7c78e831dba00f40b78455006f4f443cc4021800a15743be88da80130014000800900423f9401b8fe90796474c25a92e71fce3fbc935804900960e1427e84f90eee3cac0c1855c809715343bc89bc80933fbc7f384dd000a3fb427a85cd070a05dc7c740378012000446f4021801200048e9805513920edc25a84b7227a122459486f71fe21df432c862902b20c12006d68d2401002622680090042062c0068f8e804300247f6823100421304954909b1fce0e1427b84f51e563fbc0ef85be804308c47f68009023a04b422684dd08c213b422d83f71fd200dc0c3817f1f1e012424290a12146435c37b86f11fe200847c140499e563fb47f384f7079a001420785cd070a463c7f7965f0a521584243870f218a170cab089f2806f3b7400280011d06012c7f383cd08f2103c9008797102e2034206931309e613d42b085bd1fdd002622684dd000200247c7800d1fda00dc84e846108b63a0c76e8fe9007201247f3804b890a5002024c00500020f3423c89a50b9a1e5c7f78817216610343be8e24806f13c43868715099204341b281671e563fb400289852c763f9a006c4dd1d7613bc7418fe501c200f4002806d0f2e1e643dd87e10b0a0fac7f383c70022121420d84f30a22221c7954009800a002422d8fe90bc213b42bb8fef18623db42b28a04801303e400493d7235900262418a2521b10016000816d000a3e3c0048e83006e1ff40e88207000a3e3c00685eb1fd500de0028f8f02da00347f585e7040600147c7800d1fd6179c004816d03623db40258fe527ae012476e80091d0600e406c800d1fd6000485984bb1fde) (q (ReplayFast.packedGroup 6 0x4ce400d800f0032484c2358139233e013416c82b105b632f40b0933900ca003c26484f10a1a00ac7fc937b275a1e0c1b086c1103500aea1280090ad50066044937502be006c007873f09920d648ab802b27560e44954802d264614449c7952f108a006432c945d00be5122033c059197a057c99c801b00ca022400784c9026a13c409985110a1a019c04183e501520b6c18c807881670b6c9d880788153057c04591bf002602a4059839707260b341aa40b389e602cc81790291d5a40dc4b48fa28153455c1c980a900f102ce0548e5481070224007873f010602941b3408382be006c007873f09920b6416d82572ab6096415a952e80cf04cc0b0815f00360224007873f0992020a02cccbd02c2057c00d8089001e1cfc264829d09e204cc286806700b2020e8fc8865264215dca12952f270a0142033d3c32bb64cc424186fb2059016614e813301161324278850d0a2232f402c829502be32f414e8133099213c4288850d011601648ab813501120b6c0098393196101660b0815f2672006c0328089001e1cfc26483e506ce19ec37b86ed0632125c16a829b2c021a0200dc08926ea17ec00d8243267201640af83e904be1894026829505b5016604493750a021524121801b00ca003c39f84c9031e189414294a1052a0dc43c182d5075e0ea44cf403f913204e40298058803702249ba85fd00ca003c121933900ce006c1fe94452b5e00fc0268ef905b60c0c3c140678112132497f93750bf6090c99c83e9047e15241b98245011601940078067050213bc3124039ac0a00e4819406784864ce42fd85fd054a0a6c0338677057a1e0a032c0890e7e1324032815d01060df41b6911524dd01961bd80890e7e4d4c8c593750a961324b2b8007016204843bf87770096558c10d93230442019416a82d92bce0bdc009816123f902c60058138803b00741a340a98632022c1434089800e0222053c59f13b5003e003800f01130cb45db408781121a6404380350f2a338c1f895da8113022416240a38d2a58e434c408b900e29ec03b406fa576076c3c1406d81c60b8486e825a80971b6401a400f8e7e001c9ba86070c0a003c025806d0632022c01a806f26721dec14482752b5a47ec09c408b826629da025c4c9269e491c49c81330095003e9ba815f011604840058cbd0e7e001c9ba86070c0a01b400780a70ed6028a053d3750c0a254ca6980a70155003e003895326ea04840af873f252611041b88285001d029e39f800726ea181c302806d014e0acc4a994d3083a0344054815f0e7e0ee4220930505b502a69ba85f9081d029e090800b00364dd43028953014e534c20e94210151029e090800b197a1cfc00393750c0e18140368691269a17e4053840f246d029e1668121001632f49ba86910566021c4a98007099251bc2788463216609f437b800e814707843028607077249dc1d5935d22d60314069804d270a21a401a9255024209fa036c4c92b024a2415c92470212004c88382d8801f1cfc264854d0096057c671854b0a921c4c98282d50d1a01b400794d280974d3c67191071a9a04e2007c54d0e26028c39f877906a21524101854b09e614340a1837125263c0c13b82db05aa013434881390206012c1018341001e3ec478e89d11f69003e0078178814713bc901854b0a9201e6207878280db1424a2887750f0500ee2dc8782806f0c643c1400b807600dc277800a806f029c0af873f2c1208fc01b828900d900de39f80310052006c01781e7014e01e401d80370bc6080a03cc15f06621cfc98240378076029c0af873f2c1208fc00d8007005200c426a802f03ce1244084833100f2201c036828f080e4bfc1089635013a0b3c01b89dd0096028a03cc73f006200a400d802f03ce07840af9609092208fc053803b066204f405880b300f21e043bc8868816719cc26a8029005e587cb1a82d724420bf409d40b1803600a401884d502be1cfcb04823f04ba00bc0f38331295e02cc31d80b08167006c018823f291a100a058c73f006200a400d802f03ce07840af960909220fdcb0f8339080e0b5c146876b1c0e04042ef8782814f00ec003813d09de08dc19c80a70526201c29040a78662001c09e823702be1cfcb0484d5006200a400d802f03ce1244137837103c218ec14f903b14ad028e3c98173014501b626a833113b20dca01dc02f005200c492390e7234601b401d816d02be040c1a084f3290a0de411f8f23031606340a98f85029a39da036c01b005200bc053403b86f208a401d833102be4a4c1b98031003644d401780290e7e58240f384910c8a087c0f0928f01aa03ec152403b8662057c9498229005e00a4018924702da042426a8103068213cc2a786df0aa2062c0c690e7089a481430b8d3d0076390473581530f7a1e94a3b8e2d01e6117c54282cd0afa0e5c05a876b046900ee226815f02060d04279803b01621c0403687970f321eec3d281531e2251dc76a40b18452481430b833102be4a4c014802f1a7a182c0848103068203cc54282cd072e02c411a876b041e0b2c05940b59d5a3a9475580cd1cb201cc2b28de4816700ec11787df0f161eec3cc814f08b201b2058c341200a3dc474782a11e61029e1bb86190f7d01062d89335000e014c3ca82150081028e72781751e39026e3318446812f025c1638129012e0bac16340978092) (ReplayFast.packedGroup 6 0x58cc04740018252000c264808529ee04cc09081b30002152c39893530a520f3c01a910700a100060908133010a0024001800d0002228c395800f002a3302007c08502660484451873b025253dc0d1819b20be3c5420b854909de0e9a000c00f197a0004009c0090f05003e0078001036204a400194f709de004c33d8e5504920122009c4ef001e06c409081330252000ca7b808507ea08ec04589470091003e09480030121003600080090f06048404281331252000409a81b10252000ca7b80090a9232f485d800d05720adc19b8035010e01fc3b08960801b04a400194f70a9206c485d8121010a04cc49481b309920b5c34c879f2a523ffc29281d9004a16ac05340018632048409a81b30266021409480090006003416b803525861e043be803f01220004a0c8013183e003a000c1350366048400682d700061df4094803f00120004009c2b913e50006094877d01221e0496181330242021401a8135036206cca7b800f071e1d84180800100264be4376881c8027005404886db0026006c7a48fa5068a006200dc01507c100664f881eb1945004e02e8f3f1dca40748058f9b204a06f403d80db05c211f43fd400f802a5a7c83389370ec208b4812400980120074094877b001e558c001801900361cdc00384c902660484009804b220e509a004c01d02521dec00795630006006400d8737000e1324099943d0242012c88382f50011007600c8a9c8037001c02b4019801e0ae448387770ef61cdc00184c9003201bc15f82330ef2432c029878501564cbc3ca906d0ed600747004019801e0ae400c9289072a1c4c4204019801e0064ad5800b0ef61de425a8777120e12c472a867b000604a40489563000e53dc0cd801b0e26023409292651d0e013c1e88767215202643a7401b8032003c094877b2ac613241ba93608033003c4838003008a00642a6801b21c242b4207401d8572542c9448395066a0eb40b1401b8a9a0c6c1cf40198e6e1324007804521960064a1e89312c09006600782b9099213c4186822527121c4c1e88e86801f1ddc00180150e6e000c2648ac30252003c01195ab02660d2c8658214801f2b0c3bc81290ef61cdc00184c90122003c5ab83bb0032237419986f520650066052846927860fc4225400f801e2b0c00c801b0ef21dec39b84c92aa212d4912935926620484883911707e20e3c09b401b95861de43bd87370992006425a8a2f0cd603fc052852309de0b9a00ccac30ef204a43bd87370006132400c88dd0e6e0ccc00380911f3a00e40f58c2a803304a400184c9014a11a49e184ef1335003e56181290ef6558a006d17505b5002e01980098c0e0adc0514005806a417cb374003800a000c00d8089001e1cfc264812b0112019400d80030012001c65e807104524dd42f7806b17be01cc4e740058006090413780890e7e000c0328005003200a40af83731f020484005828f197a003420c86c10076534a006c73f0112057c1b88373001232f410180030992006c14484f126ea0a3c08480290bde4b34865822900ca003c1a0801d0f06003401382cf297e00f4a2640278212040c3138397004e275c0a58b76804f1b6c27994f910d2118c37880271e363d9477e4027804e39d47338e6d055639a2013c0271f163e447c68fe122f1009e01382610fda1fac3e087ff02ae3c3c071830e804f0b841778f98803b000c0078041075e513404e8146803300140448009156225ec9a786fd265e17ac00386b4800b132404492cd0e7e000c004801b00ca49b420180710032441cab180048033006c04493750bde000c1148065024604845458073139e2f5a006c179073a0cf457740098112422ca3484c913b20aa2001c0090982000a004c0090006006c8e6963f24dd0026001815d09820fe400e40038006006c026944500ca53d403c400380360224007873f09924dd40018009222a09a2004c00300124ce401a81210539002600480190e7e02241b893750006006c26486032646107416c80d301820344013840f23f9002600c873f01120dc49ba8003003a32f400d8065001e132470081e10ed61e0c004802f26460b6416a82f70ada0012004c0430c11000e04493750032022c00e800f0e7e00cc01883c70c020f6c9c78e0100560dc40f0876b000a000ca5f916b05a9000e39f808906e20e9465e80651c021dac3c186db001e00340f08e47068213cc340846f090e2d5c18c82d5001200b40ca8055006e020405780032c4a397a02acf751ed622d47b940379cde00dc3fd82e105ca3dba01bce511c6e06f40368f5c805b391c03080371cde00b47858e5100aa22d478240559c72217c77f40379e7a3cd479b8f210a7e3ca2016ce6f0ff60b841728f2e8057022400c873f01164dd41ed8e471c024e3c019801d197a006c032800f068213cc0038ce32bb600ac4f7803724e6396c04c81b5005a0e5c9d592e7247a01f40ca938706a63d247888f332b1a3d0201bc0b305b100b627991a92756494c2e1835316ae3dec72c8f791eee25a47b0402b84d64ce477c82fb01320b544e08036803b4ce4044873f099213bc294892f079e520c005c4c926ea0f94920800a80334ce400d80890e7e13240af801900aa462c2018035264636f400380b08033019c0af800f0e7e132400c801d09e254949e78004803b0074104401981124dd4033805902be))) (q (ReplayFast.packedGroup 5 0x26c0104005800a003e001800717c1001617f8003000e00141cd8bb706a20ca2002c00700020bfcae48627001a111c0a4806b000a17243528723111e45440058a790452056c5db40058002001c002400d8efa0002001c777000300340008003113e4214450887105fe001c0078757053a004c0068bb702820ae4258806b00020d4400a839b1d6a4acc11480730c21000614e801305fe001c5db84b1001a00049ec40158132027c1a8832d18664a247af819f1251004e003800f002629e2007c00f0c16001c0d74013801a003c00a8003114221fc4388159002217cc9b8934907c608a40c0801309c60aea009c00d000e060400780150006227c84288a110fe0044196930717b221c40ac93710e36229c3c88bcd22b6585403a84468023001c5ed400b80162f52007c06b000e2bf40038a79002e0032000c06b0f020002006c00717bd000e039874b012e0034003800315f90036039874b001a001c168400d8ef6003c039874b22ca00340aa8379060d003e039800711dd0036039874b22ca4032005d57917b900262178e8a800b1dfc5ea40018c161d0c14e801505da00140008b49000a049c14e860b0012103c9ec8b55043a0e845a6866527cd00262c0829d0c16074c8418a3f16a9000600095ad0012309cb1a91cd13e6002ca0d91e31d69002e15c895b084e076434b4009899e132c266800b026600d2002c2ed000a004468080150c164de45a493d91a7e3a4c8414005802a182c006800507ce4de49ec9083000e2bf47498008800b003429e82ed002a0a74305840f27b2099c8418b4118be0e8474980ad1642001427e400d85da003c00a860b27b2420c5a1800d1d263452007c00717c500369bc83e7000e2f3a004c0950012001c5d84009a4ba024a002c2ed002a0a7429e91091142227c4548853210a21ac0028c79123e24840048c770b0e596c9969347253a1d7ca7686b1038a07b2004c0ad189d001629e9109113e421414e82ed002a0e84843947122021a742c08f13000a4c4421f80ad03c633245dc809f2a1e092c1e98681199900165f38cc5064e0a62000c29d001a000409981290012000c09a800f0026001447283b501223a8480f89dd153e05d48978f9a800b132400984f10242000409981290012000c0a08005079e424c38783930cce4aaa009c1350242003400081330252000c00c8013113218dc002801b0c0a3a1c15c92891f4e0f5c1ca91b927dd006e09a800d000600545ef40138a92003400940198a92003400480030f0622644f9400fa1aa01dc07681b6801b4d4c094800309921cc42a592e3079e048409a800102661dfcab1804b000a441c9918dbd008e) (q (ReplayFast.packedGroup 4 0x2edc53c80030efa045a001c00714f200043be8009000e2f6c0018bd30b0e0bfc002840f0002111c35094c3257a2f3421291bd214e25241bd9046800b00141268009000e0004484805a8007000c004800106f60024000877d000e00145ec8a7904de19d4943884706be0604a68817b01420bfc05682508013001c004800317c1002604a8009001a003c000800715fa2edc53c8e650efa01ac02481eb0742111c03188b7117e22f443f880b10d60f141848011179a002c47b85d70a5e595498e8bd2802302949ac95ed054e212c5ed400f801a0e840008009000e4afc1278385256e2f3a006c007174900261268005853a00043be8001000a1dfc0038009001e12d2004c0030c4e001400480070d9e126c000837b207a0034007c01317b5003600380010efe002a004c00d000a00240098010801300043bf801500060014313800d093600240078005188222dc43f800717b62f340348bd28013003425a8005002e00246238d40802f000400180050c4e003424d86cf207a1d4c00b907480130054001800f074244940038425176e255ca328b1109a2002200bc2ff001a001404d806b047a529c1288bb6802b000c0028627001a126c367844705fe0004636801318be1dfc63384b5093a40f43a990750b1608f45d24013888e003c17f801f00d6) (ReplayFast.packedGroup 0 0x21dfc0038bd5000e00142078be105fe002400380011212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36232 : (runProg 6 (evenMask 217) (s36232,get4 s36232 0) p36232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s36232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7627,(R u1 Z3 1)⟩,⟨Z806,(R (R Z4839 u36 36) u100 100),Z806,Z806⟩,⟨(R Z1760 u100 100),(R Z5380 u26 26),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z5842,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4945 u14 14) u26 26),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1996 7),Z5465,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6806,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z386,(R Z4252 u22 22),Z386,Z386⟩,⟨(R u71 Z1172 71),(R (R Z5198 u22 22) u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2214,(R (R Z5656 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u57 Z2939 57),(R Z7178 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z575 74),Z4632,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u84 Z1435 84),(R Z5289 u22 22),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7367,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7738 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4862,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u100 100),(R Z5396 u26 26),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2610 u122 122),Z5868,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,⟨(R u84 Z1020 84),(R (R Z4969 u14 14) u29 29),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2052 u36 36),Z5490,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2827,(R Z6839 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z473 74),Z4327,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1235,(R Z5215 u22 22),Z1235,Z1235⟩,⟨Z2235,(R (R Z5673 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,Z4712,Z632,Z632⟩,⟨(R u32 Z1560 32),(R Z5311 u22 22),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2429,Z5772,Z2429,Z2429⟩,⟨Z3359,(R Z7450 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7764 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z4887,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,(R Z5412 u26 26),Z1914,Z1914⟩,⟨Z2646,(R Z6754 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),(R Z3974 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R (R (R Z4999 u14 14) u36 36) u100 100),Z1067,Z1067⟩,⟨(R u57 Z2086 57),(R (R (R Z5530 u29 29) u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,Z6866,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4485 u36 36) u100 100),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1341,(R (R (R Z5247 u22 22) u36 36) u100 100),Z1341,Z1341⟩,⟨Z2258,(R (R Z5689 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3069,(R Z7252 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u7 Z714 7),(R Z4750 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1614 32),(R (R Z5334 u26 26) u29 29),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2450,Z5794,Z2450,Z2450⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z7808,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4927 u14 14) u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R (R Z5444 u36 36) u100 100),Z1963,Z1963⟩,⟨Z2666,Z6774,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4190 u22 22) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5029 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5565 u29 29),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z2888,Z6987,Z2888,Z2888⟩⟩,⟨⟨Z538,Z4537,Z538,Z538⟩,⟨Z1384,(R Z5270 u22 22),Z1384,Z1384⟩,⟨Z2295,(R (R Z5705 u36 36) u100 100),Z2295,Z2295⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7297 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4790 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R (R (R Z5362 u26 26) u36 36) u100 100),Z1706,Z1706⟩,⟨Z2489,Z5819,Z2489,Z2489⟩,⟨Z3489,Z7587,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7658,(R u1 Z7 1)⟩,⟨(R Z810 u96 96),(R (R Z4843 u36 36) u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1765,(R Z5384 u26 26),Z1765,Z1765⟩,⟨Z2556,Z5850,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4949 u14 14) u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2013 71),Z5469,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2745 u61 61),Z6814,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4268 u26 26) u36 36) u100 100),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1182,(R (R Z5202 u22 22) u26 26),Z1182,Z1182⟩,⟨Z2220,(R (R Z5661 u36 36) u100 100),Z2220,Z2220⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7185,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z584 74),Z4648,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1484,(R Z5294 u22 22),Z1484,Z1484⟩,⟨Z2405,Z5754,Z2405,Z2405⟩,⟨Z3319,Z7409,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7746 u28 28),(R u65 Z28 65)⟩,⟨Z864,Z4866,Z864,Z864⟩,⟨Z1893,(R Z5400 u26 26),Z1893,Z1893⟩,⟨Z2619,Z6714,Z2619,Z2619⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4973 u14 14) u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2056 u36 36),Z5502,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2834,(R Z6844 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z479 74),(R (R (R Z4374 u29 29) u36 36) u100 100),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u121 Z1270 121),(R Z5220 u22 22),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R (R Z5677 u36 36) u100 100),Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7216,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R (R Z4734 u14 14) u22 22),Z646,Z646⟩,⟨Z1592,(R Z5318 u26 26),Z1592,Z1592⟩,⟨Z2433,Z5779,Z2433,Z2433⟩,⟨Z3376,Z7457,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7768 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z4892,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1922,(R Z5416 u26 26),Z1922,Z1922⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,(R Z5005 u14 14),Z1074,Z1074⟩,⟨(R u121 Z2112 121),(R Z5537 u29 29),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2864,Z6874,Z2864,Z2864⟩⟩,⟨⟨Z499,(R (R Z4493 u36 36) u100 100),Z499,Z499⟩,⟨(R Z1364 u28 28),(R (R (R Z5251 u22 22) u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2269,(R (R Z5693 u36 36) u100 100),Z2269,Z2269⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5338 u26 26) u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5799,Z2454,Z2454⟩,⟨Z3439,(R Z7527 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7823,Z141⟩,⟨(R u84 Z947 84),(R (R Z4931 u14 14) u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5448 u36 36) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2677,Z6781,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4206 u22 22) u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R Z5038 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5573 u29 29),Z2164,Z2164⟩,⟨(R Z2903 u64 64),(R Z6996 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z544,Z4553,Z544,Z544⟩,⟨Z1389,(R Z5274 u22 22),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 Z3246 128),Z7316,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4795 u26 26),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1732,(R Z5366 u26 26),Z1732,Z1732⟩,⟨(R u128 Z2499 128),Z5826,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7714,(R u1 Z16 1)⟩,⟨(R u1 Z819 1),(R (R Z4847 u36 36) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u36 36),(R Z5388 u26 26),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5855,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u22 22),Z3827,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1012 84),(R (R (R Z4954 u14 14) u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2021 71),Z5474,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,Z6820,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z427 65),(R Z4286 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R Z5206 u22 22) u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2224,(R (R Z5665 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z597,Z4668,Z597,Z597⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5298 u22 22),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2412,Z5759,Z2412,Z2412⟩,⟨Z3335,Z7415,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7753 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4870,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1899,(R Z5404 u26 26),Z1899,Z1899⟩,⟨Z2632,Z6725,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R (R (R Z4991 u14 14) u36 36) u100 100),Z1051,Z1051⟩,⟨Z2071,(R (R (R Z5522 u29 29) u36 36) u100 100),Z2071,Z2071⟩,⟨Z2843,Z6850,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z483 74),(R Z4408 u29 29),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1277 121),(R (R Z5226 u22 22) u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R (R Z5681 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R Z7228 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4740 u14 14),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1598,(R Z5322 u26 26),Z1598,Z1598⟩,⟨Z2439,Z5783,Z2439,Z2439⟩,⟨Z3384,Z7472,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7785,(R u65 Z68 65)⟩,⟨Z910,Z4899,Z910,Z910⟩,⟨Z1928,(R Z5421 u29 29),Z1928,Z1928⟩,⟨Z2658,Z6764,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4056 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5016 u14 14),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z5544 u29 29),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2873,Z6882,Z2873,Z2873⟩⟩,⟨⟨Z515,(R (R Z4498 u36 36) u100 100),Z515,Z515⟩,⟨Z1370,(R (R (R Z5255 u22 22) u36 36) u100 100),Z1370,Z1370⟩,⟨Z2278,(R (R Z5697 u36 36) u100 100),Z2278,Z2278⟩,⟨(R u128 Z3114 128),Z7281,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4777 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5354 u26 26) u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z5806,Z2472,Z2472⟩,⟨Z3446,Z7553,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3776,Z7837,(R (R Z166 u20 20) u36 36)⟩,⟨Z958,(R (R Z4935 u14 14) u22 22),Z958,Z958⟩,⟨(R u7 Z1981 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2697,Z6789,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),(R Z4222 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5046 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5582 u29 29),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u128 Z2912 128),Z7005,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z553,Z4592,Z553,Z553⟩,⟨Z1393,(R Z5278 u22 22),Z1393,Z1393⟩,⟨Z2334,Z5734,Z2334,Z2334⟩,⟨Z3256,(R Z7333 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z785,Z4811,Z785,Z785⟩,⟨Z1743,(R Z5372 u26 26),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z5831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7595 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7732,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R Z5392 u26 26),Z1808,Z1808⟩,⟨Z2596,Z5859,Z2596,Z2596⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R u84 Z1016 84),(R Z4962 u14 14),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2030,Z5480,Z2030,Z2030⟩,⟨(R (R Z2770 u118 118) u125 125),Z6830,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4308 u26 26),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u84 Z1221 84),(R Z5211 u22 22),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2230,(R (R Z5669 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3018,Z7198,Z3018,Z3018⟩⟩,⟨⟨(R Z625 u29 29),Z4696,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1499 u125 125),(R Z5305 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2425,Z5766,Z2425,Z2425⟩,⟨Z3352,Z7443,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7759 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z4881,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1905,(R Z5408 u26 26),Z1905,Z1905⟩,⟨Z2640,Z6749,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,(R (R (R Z4995 u14 14) u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2079 u100 100),(R (R (R Z5526 u29 29) u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2853,Z6855,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z4474 u36 36) u100 100),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u74 Z1317 74),(R (R Z5231 u22 22) u29 29),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2249,(R (R Z5685 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u121 Z3057 121),Z7244,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,(R Z4746 u14 14),Z705,Z705⟩,⟨(R Z1603 u96 96),(R (R Z5329 u26 26) u29 29),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2444,Z5789,Z2444,Z2444⟩,⟨Z3390,Z7483,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,Z7791,(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R Z4922 u14 14) u22 22),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5426 u29 29),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2662,(R Z6769 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4076 u14 14) u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5024 u14 14),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z5550 u29 29),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2877,(R Z6936 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z522,(R (R Z4508 u36 36) u100 100),Z522,Z522⟩,⟨Z1375,(R Z5260 u22 22),Z1375,Z1375⟩,⟨Z2291,(R (R Z5701 u36 36) u100 100),Z2291,Z2291⟩,⟨Z3231,Z7289,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z745 71),(R Z4782 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5358 u26 26) u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5815,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,Z7566,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z194,Z3784,Z7851,Z194⟩,⟨(R u84 Z999 84),(R (R (R (R Z4940 u14 14) u26 26) u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z5459,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u84 Z2707 84),Z6797,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4240 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5055 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z5586 u29 29),Z2207,Z2207⟩,⟨(R u128 Z2922 128),Z7032,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4618,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u84 Z1428 84),(R Z5283 u22 22),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5743,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7355 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z797,(R Z4820 u29 29),Z797,Z797⟩,⟨Z1756,(R Z5376 u26 26),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z5836,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7612,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7628,(R u1 Z4 1)⟩,⟨(R Z807 u96 96),(R (R Z4840 u36 36) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1761 u100 100),(R Z5381 u26 26),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2548 121),Z5845,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4946 u14 14) u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z5466,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6808 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4254 u26 26),Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R Z5199 u22 22) u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2216,(R (R Z5658 u36 36) u100 100),Z2216,Z2216⟩,⟨(R u57 Z2940 57),Z7179,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z576 74),Z4636,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1436,(R Z5290 u22 22),Z1436,Z1436⟩,⟨Z2402,Z5749,Z2402,Z2402⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7392,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7739 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4863,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R Z5397 u26 26),Z1817,Z1817⟩,⟨(R (R Z2611 u118 118) u122 122),Z5869,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u84 Z1021 84),(R (R Z4970 u14 14) u29 29),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2053 u36 36),Z5492,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2828,(R Z6841 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u74 Z476 74),Z4334,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1250 57),(R Z5216 u22 22),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2236,(R (R Z5674 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z635,Z4716,Z635,Z635⟩,⟨(R Z1579 u29 29),(R Z5312 u22 22),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2430,Z5776,Z2430,Z2430⟩,⟨Z3372,(R Z7451 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7765 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z4888,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,(R Z5413 u26 26),Z1919,Z1919⟩,⟨Z2647,Z6755,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z324 71),(R Z3986 u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R (R Z5000 u14 14) u36 36) u100 100),Z1070,Z1070⟩,⟨(R u57 Z2089 57),(R (R (R Z5531 u29 29) u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2858,Z6868,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4486 u36 36) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1353,(R (R (R Z5248 u22 22) u36 36) u100 100),Z1353,Z1353⟩,⟨Z2261,(R (R Z5690 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3071,(R Z7253 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4768 u22 22) u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5335 u26 26) u29 29),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2451,Z5795,Z2451,Z2451⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z7814,(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z4928 u14 14) u22 22),Z943,Z943⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5445 u36 36) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2667,Z6775,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4191 u22 22) u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z5035 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z5566 u29 29),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z2897,Z6988,Z2897,Z2897⟩⟩,⟨⟨Z540,Z4539,Z540,Z540⟩,⟨Z1386,(R Z5271 u22 22),Z1386,Z1386⟩,⟨Z2306,(R (R Z5706 u36 36) u100 100),Z2306,Z2306⟩,⟨(R u128 Z3242 128),Z7298,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z754,(R Z4792 u26 26),Z754,Z754⟩,⟨Z1712,(R Z5363 u26 26),Z1712,Z1712⟩,⟨(R u128 Z2490 128),Z5820,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3491,(R Z7588 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7688 u28 28),(R u1 Z12 1)⟩,⟨Z811,(R (R Z4844 u36 36) u100 100),Z811,Z811⟩,⟨Z1782,(R Z5385 u26 26),Z1782,Z1782⟩,⟨Z2560,Z5851,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u84 Z1009 84),(R (R Z4950 u14 14) u26 26),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2016 71),Z5470,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4274 u26 26),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u32 Z1191 32),(R (R Z5203 u22 22) u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2221,(R (R Z5662 u36 36) u100 100),Z2221,Z2221⟩,⟨(R u121 Z2955 121),Z7187,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z585 74),Z4652,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1485,(R Z5295 u22 22),Z1485,Z1485⟩,⟨Z2407,Z5755,Z2407,Z2407⟩,⟨Z3321,Z7411,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7747 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4867,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1894,(R Z5401 u26 26),Z1894,Z1894⟩,⟨Z2620,Z6715,Z2620,Z2620⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R Z1046 u22 22),(R (R Z4975 u14 14) u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2058,Z5503,Z2058,Z2058⟩,⟨Z2836,(R Z6845 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z480 74),(R (R (R Z4376 u29 29) u36 36) u100 100),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5223 u22 22) u29 29) u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,(R (R Z5678 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u57 Z3034 57),(R Z7217 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R (R Z4735 u14 14) u26 26),Z647,Z647⟩,⟨Z1594,(R Z5319 u26 26),Z1594,Z1594⟩,⟨Z2434,Z5780,Z2434,Z2434⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,Z7771,(R u65 Z65 65)⟩,⟨Z907,Z4893,Z907,Z907⟩,⟨Z1923,(R Z5417 u26 26),Z1923,Z1923⟩,⟨Z2655,Z6760,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4028,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,(R Z5011 u14 14),Z1075,Z1075⟩,⟨(R u121 Z2115 121),(R Z5538 u29 29),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,Z6878,Z2865,Z2865⟩⟩,⟨⟨Z503,(R (R Z4494 u36 36) u100 100),Z503,Z503⟩,⟨(R Z1365 u28 28),(R (R (R Z5252 u22 22) u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,(R (R Z5694 u36 36) u100 100),Z2271,Z2271⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7262,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5339 u26 26) u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z5800,Z2459,Z2459⟩,⟨Z3441,Z7535,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,Z7827,(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z4932 u14 14) u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5449 u36 36) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2693,(R Z6783 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4208 u22 22) u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5039 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2166 74),(R Z5577 u29 29),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6997 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4568,Z545,Z545⟩,⟨Z1390,(R Z5275 u22 22),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),Z5723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 Z3247 128),Z7321,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4801 u36 36) u100 100),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1734 u36 36),(R Z5367 u26 26),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u128 Z2500 128),Z5827,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,Z7719,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4848 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5389 u26 26),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z5856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3829,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1013 84),(R Z4956 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2022 71),Z5475,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6822,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4290 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5207 u22 22) u26 26),Z1212,Z1212⟩,⟨Z2225,(R (R Z5666 u36 36) u100 100),Z2225,Z2225⟩,⟨(R u121 Z2962 121),Z7193,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5299 u22 22),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2413,Z5761,Z2413,Z2413⟩,⟨Z3337,Z7418,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7754 u28 28),(R u65 Z33 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),Z4874,(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z1900,(R Z5405 u26 26),Z1900,Z1900⟩,⟨Z2634,Z6727,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R (R Z4992 u14 14) u36 36) u100 100),Z1053,Z1053⟩,⟨Z2072,(R (R (R Z5523 u29 29) u36 36) u100 100),Z2072,Z2072⟩,⟨Z2850,Z6852,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z484 74),(R Z4412 u29 29),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u121 Z1279 121),(R (R Z5228 u22 22) u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R (R Z5682 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z7238 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4741 u14 14),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1600 u96 96),(R Z5323 u26 26),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2440,Z5784,Z2440,Z2440⟩,⟨Z3385,Z7475,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3735,Z7787,(R u74 (R u65 Z69 65) 74)⟩,⟨Z915,Z4901,Z915,Z915⟩,⟨Z1931,(R Z5422 u29 29),Z1931,Z1931⟩,⟨Z2659,Z6766,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4058 u14 14) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R Z5018 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5547 u29 29),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2874,Z6883,Z2874,Z2874⟩⟩,⟨⟨Z517,(R (R Z4502 u36 36) u100 100),Z517,Z517⟩,⟨Z1372,(R (R (R Z5256 u22 22) u36 36) u100 100),Z1372,Z1372⟩,⟨Z2284,(R (R Z5698 u36 36) u100 100),Z2284,Z2284⟩,⟨(R u128 Z3115 128),Z7283,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4778 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5355 u26 26) u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5807,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3449,Z7561,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3778,Z7841,(R u84 Z181 84)⟩,⟨Z969,(R (R Z4936 u14 14) u22 22),Z969,Z969⟩,⟨(R u7 Z1984 7),(R (R Z5453 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2699 84),Z6791,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4223 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5048 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z5583 u29 29),Z2189,Z2189⟩,⟨(R u128 Z2913 128),Z7018,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z555,Z4596,Z555,Z555⟩,⟨(R u84 Z1422 84),(R Z5279 u22 22),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,Z5736,Z2336,Z2336⟩,⟨Z3257,Z7346,Z3257,Z3257⟩⟩,⟨⟨Z788,(R (R (R Z4814 u29 29) u36 36) u100 100),Z788,Z788⟩,⟨Z1744,(R Z5373 u26 26),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z5832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4859,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u100 100),(R Z5393 u26 26),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2602,Z5862,Z2602,Z2602⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u84 Z1017 84),(R Z4963 u14 14),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2038,Z5481,Z2038,Z2038⟩,⟨(R Z2771 u125 125),Z6833,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4316 u29 29),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1224,(R Z5212 u22 22),Z1224,Z1224⟩,⟨Z2232,(R (R Z5670 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u57 Z3019 57),Z7199,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z628,Z4700,Z628,Z628⟩,⟨Z1553,(R Z5307 u22 22),Z1553,Z1553⟩,⟨Z2426,Z5768,Z2426,Z2426⟩,⟨Z3353,(R Z7444 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7761 u28 28),(R u1 Z38 1)⟩,⟨Z897,Z4882,Z897,Z897⟩,⟨Z1908,(R Z5409 u26 26),Z1908,Z1908⟩,⟨Z2642,Z6751,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R (R Z4996 u14 14) u36 36) u100 100),Z1060,Z1060⟩,⟨(R Z2081 u100 100),(R (R (R Z5527 u29 29) u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4477 u36 36) u100 100),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1322 74),(R (R Z5232 u22 22) u29 29),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2252,(R (R Z5686 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u121 Z3058 121),Z7246,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4747 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u96 96),(R (R Z5330 u26 26) u29 29),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2446,Z5790,Z2446,Z2446⟩,⟨Z3422,Z7484,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,Z7792,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z4923 u14 14) u22 22) u29 29),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R Z5428 u29 29),Z1951,Z1951⟩,⟨Z2663,Z6770,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z336 7),(R Z4081 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5025 u14 14),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2131,(R Z5551 u29 29),Z2131,Z2131⟩,⟨Z2878,Z6942,Z2878,Z2878⟩⟩,⟨⟨Z525,(R (R Z4510 u36 36) u100 100),Z525,Z525⟩,⟨Z1378,(R Z5266 u22 22),Z1378,Z1378⟩,⟨(R Z2292 u100 100),(R (R Z5702 u36 36) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7292,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4783 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5359 u26 26) u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u128 Z2486 128),Z5816,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z4942 u14 14) u26 26),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),Z5460,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2713 u100 100),Z6800,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4244 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5193 u22 22) u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,(R (R Z5653 u36 36) u100 100),Z2209,Z2209⟩,⟨Z2923,Z7033,Z2923,Z2923⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4620,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u84 Z1429 84),(R Z5285 u22 22),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5744,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7356 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z799,(R Z4822 u29 29),Z799,Z799⟩,⟨Z1757,(R Z5377 u26 26),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z5837,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7614,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R Z7647 u28 28),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),(R (R Z4841 u36 36) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1762 u100 100),(R Z5382 u26 26),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2550 121),Z5846,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z4947 u14 14) u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2010 71),Z5467,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6809,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4260 u26 26) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5200 u22 22) u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,(R (R Z5659 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u57 Z2945 57),Z7181,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨(R u84 Z1440 84),(R Z5291 u22 22),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2403,Z5750,Z2403,Z2403⟩,⟨Z3317,(R Z7401 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7740 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4864,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5398 u26 26),Z1871,Z1871⟩,⟨(R (R Z2612 u118 118) u122 122),Z5871,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R u84 Z1022 84),(R (R Z4971 u14 14) u29 29),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2054,Z5495,Z2054,Z2054⟩,⟨Z2830,(R Z6842 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z477 74),Z4352,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u121 Z1265 121),(R Z5218 u22 22),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2237,(R (R Z5675 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u57 Z3030 57),Z7211,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z641,Z4728,Z641,Z641⟩,⟨Z1590,(R (R (R Z5315 u26 26) u36 36) u100 100),Z1590,Z1590⟩,⟨Z2431,Z5777,Z2431,Z2431⟩,⟨Z3373,(R Z7452 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7766 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z4890,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1920,(R Z5414 u26 26),Z1920,Z1920⟩,⟨Z2649,Z6756,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4002 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R (R (R Z5001 u14 14) u36 36) u100 100),Z1072,Z1072⟩,⟨(R u57 Z2093 57),(R Z5534 u29 29),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2862,Z6870,Z2862,Z2862⟩⟩,⟨⟨Z493,(R (R Z4490 u36 36) u100 100),Z493,Z493⟩,⟨Z1358,(R (R (R Z5249 u22 22) u36 36) u100 100),Z1358,Z1358⟩,⟨(R Z2264 u36 36),(R (R Z5691 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7254 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4770 u22 22) u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5336 u26 26) u29 29),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2452,Z5796,Z2452,Z2452⟩,⟨Z3430,Z7518,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7817,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z4929 u14 14) u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1972 u110 110),(R (R Z5446 u36 36) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2668,Z6776,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4192 u22 22) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R Z5036 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5568 u29 29),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6992 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z541,Z4544,Z541,Z541⟩,⟨Z1387,(R Z5272 u22 22),Z1387,Z1387⟩,⟨Z2310,(R (R Z5707 u36 36) u100 100),Z2310,Z2310⟩,⟨(R u128 Z3244 128),Z7304,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z758,(R Z4793 u26 26),Z758,Z758⟩,⟨Z1720,(R Z5364 u26 26),Z1720,Z1720⟩,⟨(R u128 Z2497 128),Z5821,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3495,(R Z7589 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7693 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4845 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),(R Z5386 u26 26),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2576,Z5852,Z2576,Z2576⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3824,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1010 84),(R (R Z4951 u14 14) u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2018 71),Z5471,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,Z6817,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4278 u26 26),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u32 Z1202 32),(R (R Z5204 u22 22) u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2222,(R (R Z5663 u36 36) u100 100),Z2222,Z2222⟩,⟨(R u121 Z2956 121),Z7189,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z587 74),Z4656,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1487,(R Z5296 u22 22),Z1487,Z1487⟩,⟨Z2409,Z5756,Z2409,Z2409⟩,⟨Z3326,Z7412,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7750 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4868,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1897,(R Z5402 u26 26),Z1897,Z1897⟩,⟨Z2622,(R Z6721 u28 28),Z2622,Z2622⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨(R Z1049 u29 29),(R (R Z4976 u14 14) u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2059,Z5506,Z2059,Z2059⟩,⟨Z2837,(R Z6846 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z481 74),(R Z4400 u29 29),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1274 121),(R (R Z5224 u22 22) u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,(R (R Z5679 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u121 Z3045 121),Z7223,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z649,(R (R Z4737 u14 14) u29 29),Z649,Z649⟩,⟨Z1595,(R Z5320 u26 26),Z1595,Z1595⟩,⟨Z2437,Z5781,Z2437,Z2437⟩,⟨Z3380,Z7464,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3729,Z7772,(R u74 (R u65 Z66 65) 74)⟩,⟨Z908,Z4896,Z908,Z908⟩,⟨Z1924,(R (R (R Z5419 u29 29) u36 36) u100 100),Z1924,Z1924⟩,⟨Z2656,Z6761,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4032,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5014 u14 14),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z5539 u29 29),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z6879,Z2866,Z2866⟩⟩,⟨⟨Z509,(R (R Z4495 u36 36) u100 100),Z509,Z509⟩,⟨Z1367,(R (R (R Z5253 u22 22) u36 36) u100 100),Z1367,Z1367⟩,⟨Z2272,(R (R Z5695 u36 36) u100 100),Z2272,Z2272⟩,⟨(R u128 Z3102 128),Z7263,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4775 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5352 u26 26) u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z5804,Z2461,Z2461⟩,⟨Z3443,Z7538,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,Z7828,(R Z163 u36 36)⟩,⟨(R u84 Z950 84),(R (R Z4933 u14 14) u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5450 u36 36) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2694,Z6787,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),(R Z4213 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5040 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2171 74),(R Z5579 u29 29),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u128 Z2909 128),(R Z6999 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z546,Z4572,Z546,Z546⟩,⟨Z1391,(R Z5276 u22 22),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z5728,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3254,(R Z7322 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u32 Z778 32),Z4803,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1735 u36 36),(R Z5370 u26 26),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2502 u110 110),Z5828,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7727,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4849,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R Z5390 u26 26),Z1802,Z1802⟩,⟨(R (R Z2586 u54 54) u58 58),Z5857,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3830,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1014 84),(R Z4960 u14 14),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2023 71),Z5476,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6823,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5208 u22 22) u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2226,(R (R Z5667 u36 36) u100 100),Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4680,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5301 u22 22),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2418,Z5762,Z2418,Z2418⟩,⟨Z3341,Z7419,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R Z7755 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z4875,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,(R Z5406 u26 26),Z1902,Z1902⟩,⟨Z2635,Z6728,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R (R (R Z4993 u14 14) u36 36) u100 100),Z1054,Z1054⟩,⟨(R Z2077 u100 100),(R (R (R Z5524 u29 29) u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2851,Z6853,Z2851,Z2851⟩⟩,⟨⟨(R u74 Z485 74),(R Z4416 u29 29),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u121 Z1280 121),(R (R Z5229 u22 22) u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,(R (R Z5683 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u121 Z3055 121),Z7240,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4743 u14 14),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1601 u96 96),(R Z5325 u26 26),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2441,Z5785,Z2441,Z2441⟩,⟨Z3386,Z7477,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3737,Z7788,(R u74 (R u65 Z70 65) 74)⟩,⟨Z917,Z4902,Z917,Z917⟩,⟨Z1937,(R Z5424 u29 29),Z1937,Z1937⟩,⟨Z2660,Z6767,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4068 u14 14) u29 29),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5020 u14 14),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z5548 u29 29),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2875,(R Z6907 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z518,(R (R Z4504 u36 36) u100 100),Z518,Z518⟩,⟨Z1373,(R (R (R Z5257 u22 22) u36 36) u100 100),Z1373,Z1373⟩,⟨(R Z2289 u100 100),(R (R Z5699 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3121 u122 122),Z7287,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4780 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5356 u26 26) u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,Z7562,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3780,Z7848,(R u84 Z184 84)⟩,⟨(R u84 Z997 84),(R (R Z4937 u14 14) u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z5454,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u84 Z2701 84),Z6792,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4224 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5050 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z5584 u29 29),Z2194,Z2194⟩,⟨Z2914,Z7027,Z2914,Z2914⟩⟩,⟨⟨Z564,Z4614,Z564,Z564⟩,⟨Z1423,(R Z5281 u22 22),Z1423,Z1423⟩,⟨Z2339,Z5739,Z2339,Z2339⟩,⟨(R Z3263 u125 125),Z7352,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z791,(R Z4816 u29 29),Z791,Z791⟩,⟨Z1746,(R Z5374 u26 26),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z5834,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,Z7604,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4860,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),(R Z5394 u26 26),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5864,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u84 Z1018 84),(R (R (R (R Z4967 u14 14) u29 29) u36 36) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2044,Z5482,Z2044,Z2044⟩,⟨Z2825,Z6835,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4322 u36 36) u100 100),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u84 Z1227 84),(R Z5213 u22 22),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,(R (R Z5671 u36 36) u100 100),Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨(R u32 Z1558 32),(R Z5308 u22 22),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2427,Z5770,Z2427,Z2427⟩,⟨Z3355,(R Z7448 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R Z7762 u28 28),(R u1 Z39 1)⟩,⟨Z899,Z4883,Z899,Z899⟩,⟨Z1909,(R Z5410 u26 26),Z1909,Z1909⟩,⟨Z2644,Z6752,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R (R (R Z4997 u14 14) u36 36) u100 100),Z1062,Z1062⟩,⟨(R Z2082 u100 100),(R (R (R Z5528 u29 29) u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2855,Z6863,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4478 u36 36) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1328 74),(R (R Z5233 u22 22) u29 29),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2254,(R (R Z5687 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u121 Z3059 121),Z7247,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4748 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1605,(R (R Z5332 u26 26) u29 29),Z1605,Z1605⟩,⟨Z2448,Z5791,Z2448,Z2448⟩,⟨Z3424,Z7485,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,Z7793,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,(R Z5429 u29 29),Z1954,Z1954⟩,⟨Z2664,Z6772,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z337 7),(R Z4083 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5026 u14 14),Z1129,Z1129⟩,⟨Z2136,(R Z5553 u29 29),Z2136,Z2136⟩,⟨Z2884,(R Z6961 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z529,Z4532,Z529,Z529⟩,⟨Z1379,(R Z5268 u22 22),Z1379,Z1379⟩,⟨(R Z2293 u100 100),(R (R Z5703 u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7293,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u26 26) u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5360 u26 26) u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z5817,Z2487,Z2487⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4943 u14 14) u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z5462,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2719,Z6802,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z369 71),(R Z4246 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5196 u22 22) u26 26) u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R (R Z5654 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u128 Z2924 128),Z7173,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u74 Z573 74),Z4624,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1430,(R Z5286 u22 22),Z1430,Z1430⟩,⟨(R (R Z2346 u110 110) u125 125),Z5746,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7358 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z802,(R Z4824 u29 29),Z802,Z802⟩,⟨Z1758,(R Z5378 u26 26),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z5839,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7622,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7650 u28 28),(R u1 Z6 1)⟩,⟨(R Z809 u96 96),(R (R Z4842 u36 36) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1764 u100 100),(R Z5383 u26 26),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2551 121),Z5848,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z4948 u14 14) u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2012 71),Z5468,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6812,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4266 u26 26) u36 36) u100 100),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1177,(R (R Z5201 u22 22) u26 26),Z1177,Z1177⟩,⟨Z2219,(R (R Z5660 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z583 74),Z4644,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1443 u96 96),(R Z5292 u22 22),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2404,Z5751,Z2404,Z2404⟩,⟨Z3318,Z7407,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7744 u28 28),(R u65 Z27 65)⟩,⟨Z859,Z4865,Z859,Z859⟩,⟨Z1879,(R Z5399 u26 26),Z1879,Z1879⟩,⟨Z2613,Z5872,Z2613,Z2613⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨Z1023,(R (R Z4972 u14 14) u29 29),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z5499,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2832,(R Z6843 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u74 Z478 74),Z4364,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1268 121),(R Z5219 u22 22),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,(R (R Z5676 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u57 Z3031 57),Z7213,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z644,Z4732,Z644,Z644⟩,⟨Z1591,(R Z5317 u26 26),Z1591,Z1591⟩,⟨Z2432,Z5778,Z2432,Z2432⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3719,(R Z7767 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z905 84),Z4891,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1921,(R Z5415 u26 26),Z1921,Z1921⟩,⟨Z2651,Z6757,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4004 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R Z5002 u14 14),Z1073,Z1073⟩,⟨(R u57 Z2095 57),(R Z5535 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2863,Z6871,Z2863,Z2863⟩⟩,⟨⟨Z496,(R (R Z4492 u36 36) u100 100),Z496,Z496⟩,⟨(R Z1363 u28 28),(R (R (R Z5250 u22 22) u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u36 36),(R (R Z5692 u36 36) u100 100),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7255 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4772 u22 22) u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5337 u26 26) u29 29),Z1659,Z1659⟩,⟨Z2453,Z5797,Z2453,Z2453⟩,⟨Z3437,(R Z7522 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7822,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z4930 u14 14) u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1973 u118 118),(R (R Z5447 u36 36) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2671,Z6780,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4200 u22 22) u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5037 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5569 u29 29),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6994 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z543,Z4548,Z543,Z543⟩,⟨Z1388,(R Z5273 u22 22),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z5713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 Z3245 128),Z7306,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4794 u26 26),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1729,(R Z5365 u26 26),Z1729,Z1729⟩,⟨Z2498,Z5824,Z2498,Z2498⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7704,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4846 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R Z5387 u26 26),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5853,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u14 14),Z3826,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1011 84),(R (R Z4952 u14 14) u29 29),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2019 71),Z5473,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,(R Z6819 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5205 u22 22) u26 26),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2223,(R (R Z5664 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u121 Z2957 121),Z7191,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z588 74),Z4664,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1490,(R Z5297 u22 22),Z1490,Z1490⟩,⟨Z2411,Z5758,Z2411,Z2411⟩,⟨Z3328,(R Z7413 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R Z7752 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4869,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1898,(R Z5403 u26 26),Z1898,Z1898⟩,⟨Z2623,Z6722,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1050,(R (R Z4978 u14 14) u29 29),Z1050,Z1050⟩,⟨Z2070,(R (R (R Z5521 u29 29) u36 36) u100 100),Z2070,Z2070⟩,⟨Z2838,(R Z6847 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u74 Z482 74),(R Z4404 u29 29),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1276 121),(R (R Z5225 u22 22) u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5680 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7226,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,(R (R (R Z4739 u14 14) u36 36) u100 100),Z651,Z651⟩,⟨Z1597,(R Z5321 u26 26),Z1597,Z1597⟩,⟨Z2438,Z5782,Z2438,Z2438⟩,⟨Z3382,Z7470,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,Z7778,(R u65 Z67 65)⟩,⟨Z909,Z4897,Z909,Z909⟩,⟨Z1925,(R Z5420 u29 29),Z1925,Z1925⟩,⟨Z2657,Z6762,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5015 u14 14),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5542 u29 29),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2872,Z6880,Z2872,Z2872⟩⟩,⟨⟨Z514,(R (R Z4496 u36 36) u100 100),Z514,Z514⟩,⟨Z1369,(R (R (R Z5254 u22 22) u36 36) u100 100),Z1369,Z1369⟩,⟨Z2275,(R (R Z5696 u36 36) u100 100),Z2275,Z2275⟩,⟨(R u128 Z3103 128),Z7274,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4776 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5353 u26 26) u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z5805,Z2463,Z2463⟩,⟨Z3445,Z7548,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3775,Z7829,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R (R Z4934 u14 14) u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R (R Z5451 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u84 Z2696 84),Z6788,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4221 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5041 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2177 74),(R Z5581 u29 29),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2911,(R Z7000 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨Z1392,(R Z5277 u22 22),Z1392,Z1392⟩,⟨Z2332,Z5730,Z2332,Z2332⟩,⟨Z3255,Z7331,Z3255,Z3255⟩⟩,⟨⟨(R Z780 u14 14),Z4804,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1738 u36 36),(R Z5371 u26 26),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2507,Z5830,Z2507,Z2507⟩,⟨Z3505,(R Z7594 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7729,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4855,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5391 u26 26),Z1805,Z1805⟩,⟨Z2589,Z5858,Z2589,Z2589⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨(R u84 Z1015 84),(R Z4961 u14 14),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2024,Z5478,Z2024,Z2024⟩,⟨(R (R Z2769 u118 118) u125 125),Z6826,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R (R Z5210 u22 22) u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2228,(R (R Z5668 u36 36) u100 100),Z2228,Z2228⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7197,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4692,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5302 u22 22),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2423,Z5764,Z2423,Z2423⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7757 u28 28),Z35⟩,⟨(R u84 Z892 84),Z4876,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1903,(R Z5407 u26 26),Z1903,Z1903⟩,⟨Z2637,Z6748,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R (R (R Z4994 u14 14) u36 36) u100 100),Z1056,Z1056⟩,⟨(R Z2078 u100 100),(R (R (R Z5525 u29 29) u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2852,Z6854,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z486 74),(R Z4420 u29 29),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1282,(R (R Z5230 u22 22) u29 29),Z1282,Z1282⟩,⟨Z2248,(R (R Z5684 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u121 Z3056 121),Z7241,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4745 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1602 u96 96),(R (R (R (R Z5328 u26 26) u29 29) u36 36) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2443,Z5787,Z2443,Z2443⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,Z7790,(R u65 Z71 65)⟩,⟨Z932,(R (R (R Z4921 u14 14) u22 22) u26 26),Z932,Z932⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5425 u29 29),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2661,Z6768,Z2661,Z2661⟩⟩,⟨⟨Z334,(R (R (R Z4074 u14 14) u36 36) u100 100),Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5023 u14 14),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z5549 u29 29),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2876,Z6913,Z2876,Z2876⟩⟩,⟨⟨Z519,(R (R Z4506 u36 36) u100 100),Z519,Z519⟩,⟨Z1374,(R Z5258 u22 22),Z1374,Z1374⟩,⟨(R Z2290 u100 100),(R (R Z5700 u36 36) u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3211,Z7288,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z742 71),(R Z4781 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5357 u26 26) u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5814,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3470,Z7563,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,Z7850,(R Z189 u100 100)⟩,⟨(R u84 Z998 84),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),Z5456,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u84 Z2705 84),(R Z6796 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4228 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5053 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z5585 u29 29),Z2198,Z2198⟩,⟨(R u128 Z2921 128),Z7031,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4616,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1424,(R Z5282 u22 22),Z1424,Z1424⟩,⟨(R (R Z2342 u110 110) u125 125),Z5741,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7354 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z795,(R Z4817 u29 29),Z795,Z795⟩,⟨Z1755,(R Z5375 u26 26),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z5835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7608,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7737 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4861,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u100 100),(R Z5395 u26 26),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5866,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,⟨(R u84 Z1019 84),(R (R Z4968 u14 14) u29 29),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2050,Z5486,Z2050,Z2050⟩,⟨Z2826,Z6837,Z2826,Z2826⟩⟩,⟨⟨(R u74 Z472 74),Z4325,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1232 u96 96),(R Z5214 u22 22),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2234,(R (R Z5672 u36 36) u100 100),Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z7201,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,Z4708,Z631,Z631⟩,⟨(R u32 Z1559 32),(R Z5310 u22 22),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2428,Z5771,Z2428,Z2428⟩,⟨Z3357,(R Z7449 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7763 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z4886,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1911,(R Z5411 u26 26),Z1911,Z1911⟩,⟨Z2645,Z6753,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),Z3886,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R (R (R Z4998 u14 14) u36 36) u100 100),Z1064,Z1064⟩,⟨Z2083,(R (R (R Z5529 u29 29) u36 36) u100 100),Z2083,Z2083⟩,⟨Z2856,Z6865,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4482 u36 36) u100 100),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5234 u22 22) u29 29),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2255,(R (R Z5688 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u121 Z3060 121),(R Z7248 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4749 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5333 u26 26) u29 29),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2449,Z5793,Z2449,Z2449⟩,⟨Z3425,Z7488,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,Z7796,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z4926 u14 14) u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R (R Z5443 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2665,Z6773,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4189 u22 22) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5028 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5559 u29 29),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2885,Z6967,Z2885,Z2885⟩⟩,⟨⟨Z535,Z4536,Z535,Z535⟩,⟨Z1381,(R Z5269 u22 22),Z1381,Z1381⟩,⟨(R Z2294 u100 100),(R (R Z5704 u36 36) u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7294,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4787 u26 26) u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5361 u26 26) u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u128 Z2488 128),Z5818,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4944 u14 14) u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),Z5464,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z6804,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),(R Z4248 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5197 u22 22) u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R (R Z5655 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z2927 u118 118),Z7175,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u74 Z574 74),Z4628,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1434 84),(R Z5288 u22 22),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2347 u125 125),Z5747,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7359 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4838 u36 36) u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1759 u100 100),(R Z5379 u26 26),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2544 121),Z5841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7623,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36232 ok36232)
