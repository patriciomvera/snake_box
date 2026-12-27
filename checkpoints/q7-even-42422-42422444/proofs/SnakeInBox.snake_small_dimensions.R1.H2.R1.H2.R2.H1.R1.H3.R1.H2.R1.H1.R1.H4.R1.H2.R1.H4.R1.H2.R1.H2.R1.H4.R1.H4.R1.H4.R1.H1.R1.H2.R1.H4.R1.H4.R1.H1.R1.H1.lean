import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s40121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 8781650069469870669862) (lf 90117)) (node (lf 6375596055) (lf 1053958870366240852) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 126456051843126) (lf 13758931077) (lf 13758931077)) (node (lf 13134604257418382426180) (lf 5903633718300100444168) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10268778629) (lf 3539291) (lf 10268778629) (lf 10268778629)) (node (lf 88859811120682653817520134) (lf 1080947480969183256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 131957099724906) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7674539165976971395084) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 92368036757515) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 981877083783626780) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 9150639015030982262860) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 7453277320681902964756) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768329) (lf 131950724382764) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120508441) (lf 8265096200508301541416) (lf 8120508441) (lf 8120508441)) (node (lf 122060489179290) (lf 9150639026026098540640) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260675) (lf 7453340374375221149722) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597573) (lf 3522875) (lf 8781560002974881234992) (lf 1597573)) (node (lf 10625473221738958618640) (lf 139647305891926) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503843527) (lf 116561923440716) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 7969732104954111623176) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3359079) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786663461) (lf 8633895965198249279512) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 8486484158687564480566) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 7674638245168773726220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 1143997877296545816) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 15435874332) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 6125039690877872898070) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 14630871130) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 704556) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 9372063010803357253738) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 7010510433512864399392) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 1613961) (lf 136353669906516) (lf 1613961) (lf 1613961)) (node (lf 15504023721) (lf 7969903241739952013320) (lf 15504023721) (lf 15504023721))) (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 8486457120597125791768) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192783) (lf 119852807929914) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735727) (lf 6272568606372032331796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981046450943836164) (lf 139647305891868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 11274649640) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1080983764853276758) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 7969759134248457289750) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 16644137080) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 1008918473160097836) (lf 1450145) (lf 1450145)) (node (lf 53332690018337) (lf 936833392740794394) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 7674593222366639472676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 92369177608216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314784459) (lf 139652607492186) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 128654538793098) (lf 9371927857734559154200) (lf 128654538793098) (lf 128654538793098)) (node (lf 16175079633) (lf 954875276960628812) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 7010483405318030360596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84023517546404981246148614) (lf 1053934678895296523) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 136350717116456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 1144050653250650198) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544365527102) (lf 6051252716781923729434) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 119856096297018) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1117015860944044076) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 999910175803162698) (lf 6913040483) (lf 6913040483)) (node (lf 3293473) (lf 7453250308979743342630) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286727) (lf 3260721) (lf 7453367404769078444074) (lf 286727)) (node (lf 12819112095) (lf 119855827861590) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 139650191573046) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 8191029983444245594120) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 10201022488) (lf 127004935774371) (lf 127004935774371)) (node (lf 936861435992506508) (lf 139654083887216) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742765) (lf 6125039685380314759180) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 10201653272) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 360476) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 1008922871206690900) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 12214255627) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058061467672) (lf 1026913080728797224) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690034775) (lf 9372063005305799114848) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 8191246166121964421146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3277119) (lf 7969903271426765963326) (lf 1204363)) (node (lf 10805829785) (lf 1117012562409111559) (lf 10805829785) (lf 10805829785)) (node (lf 13356277897) (lf 126457528238156) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 981868287690752024) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 8634103147273783115830) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324303) (lf 7453367388276404027404) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 2953019399) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 17046683676) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 9150611997831264501844) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800663) (lf 6125057705276382412822) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307280507017) (lf 15301640203) (lf 119307280507017) (lf 119307280507017)) (node (lf 96114251522628260181950494) (lf 15435874348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 999873891919446024) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 7453340377673756033056) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 1144042957541720170) (lf 15235063971) (lf 15235063971)) (node (lf 1777801) (lf 15301640278) (lf 1777801) (lf 1777801)) (node (lf 2040039) (lf 8191327221019652587528) (lf 2040039) (lf 2040039))) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 792726454291169416) (lf 9371900836136794882072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12396716465226540220432) (lf 1117012562409111610) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485231) (lf 7969669061156398088212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954846693886673028) (lf 11275427880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388627) (lf 1116985074618040360) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1035951066443415638) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712122584) (lf 8191210135125922136086) (lf 16712122584) (lf 16712122584))) (node (node (lf 50031738740763) (lf 17046790270) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1117004865827602476) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 936836691275677728) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 125355601207458) (lf 8264898033328603856920) (lf 125355601207458) (lf 125355601207458)) (node (lf 8634004080183119200394) (lf 131956428636256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609034) (lf 8781316788803793485836) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 59926672416811) (lf 8486529178191163850776) (lf 59926672416811) (lf 59926672416811)) (node (lf 8855446076609906966672) (lf 9150539935839179931724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194321) (lf 8191075026037589147668) (lf 16175194321) (lf 16175194321))) (node (node (lf 100615582834835) (lf 1144006673389568040) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 819747496929968168) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 8486529214475047567450) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 7453205266386399789082) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279039888305635340) (lf 981896878281670732) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505150531) (lf 1144040757645852716) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913024035) (lf 1071978764957499486) (lf 6913024035) (lf 6913024035)) (node (lf 3211559) (lf 7453340380972290916390) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 8191264189316566958122) (lf 286739)) (node (lf 14966579355) (lf 126452897726550) (lf 14966579355) (lf 14966579355)) (node (lf 47834057990211) (lf 14630469690) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 119856968712216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 8486421108292781178934) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 7969714092754625363980) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 83571944112152) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 123151745122332) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1080980466318360660) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763))) (node (node (lf 1677893641) (lf 1138746) (lf 1677893641) (lf 1677893641)) (node (lf 32439015923739) (lf 8412724196293774934056) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 8855491123045232099428) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 8781559990880253329434) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457347) (lf 8781650085962545086532) (lf 1597587)) (node (lf 123705863905425) (lf 1144034161448697946) (lf 123705863905425) (lf 123705863905425)) (node (lf 1777863) (lf 139651667968076) (lf 1777863) (lf 1777863)) (node (lf 127008828350631) (lf 7453277314084833198088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112159850864778) (lf 3162479) (lf 112159850864778) (lf 112159850864778)) (node (lf 2751766537) (lf 8412634115505134338072) (lf 2751766537) (lf 2751766537)) (node (lf 14966972619) (lf 9150666024534118629430) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 7969903243938975268876) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 229387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795094032) (lf 1008922871206674460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511405016791359471638) (lf 9150621005030519259220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 15436177510) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114325167) (lf 17046683692) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479630) (lf 972854493581082636) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424531) (lf 7969903254934091546656) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 10200776728) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 16643981398) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 5903624713299868942348) (lf 1974501) (lf 1974501))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 1035911484024733720) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 1053967664244621370) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017710) (lf 6272586620770541846548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116558434312324) (lf 954855489308098600) (lf 116558434312324) (lf 116558434312324)) (node (lf 3691405335) (lf 116559507521576) (lf 3691405335) (lf 3691405335)) (node (lf 15101272277) (lf 1035953265466703958) (lf 15101272277) (lf 15101272277)) (node (lf 1007675) (lf 7453376400973216923670) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 100064886964278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97322144410151951708749891) (lf 1053958868151468076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179297) (lf 999895882152001584) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 8191147092427720228900) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 125355601207428) (lf 9371702677753190219800) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388921925) (lf 128658162139236) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7453160222693544607756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416781) (lf 9150620972045170425880) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933443) (lf 8412724216084984234060) (lf 5704933443) (lf 5704933443)) (node (lf 132507124760752) (lf 7453223277486374420500) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 711652314142883974) (lf 112159514787884) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855784546461073558) (lf 1026913080728567848) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844702937114) (lf 9150639022727563657306) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203706269886) (lf 8191093043734633545754) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846491) (lf 1117004865827602443) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 1144050653250650156) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789603) (lf 5534689829625983565832) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 7674728331454972461094) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 7453376415266868084784) (lf 1106053)) (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 15704342586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400238163494748198) (lf 6125057697579801018376) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 3424613) (lf 1400971) (lf 1400971)) (node (lf 8486322021408760414342) (lf 128653061865496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 7010528436916257636364) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422740499) (lf 1035911486239457304) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 14227767324) (lf 11745452199) (lf 11745452199)) (node (lf 117112082825364) (lf 8486484175180238897236) (lf 117112082825364) (lf 117112082825364)) (node (lf 958565) (lf 7010456384819777716246) (lf 958565) (lf 958565))) (node (node (lf 5972959257) (lf 704519) (lf 5972959257) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 12214255660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 9150639029324633423974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 6493992592248802672672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8191291228506517274698) (lf 872488965)) (node (lf 1335331) (lf 1144037459983581280) (lf 1335331) (lf 1335331)) (node (lf 1712325) (lf 125358553464916) (lf 1712325) (lf 1712325)) (node (lf 135805189808295) (lf 7453376393276635529224) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 3309935) (lf 385041) (lf 385041)) (node (lf 11342766245) (lf 954846689658306584) (lf 11342766245) (lf 11342766245)) (node (lf 16040845519) (lf 1117004865827602490) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 5682272796012252938260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509573) (lf 123154631229468) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686377) (lf 1117021358502264860) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 9371999948313946046548) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 8781397859094644441110) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134344) (lf 16107266160) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019320927797406) (lf 1026920777309929516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621381278) (lf 765696606900404250) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 1035911484024258584) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416455883) (lf 126458467762266) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 6493920523659648335884) (lf 16712081577) (lf 16712081577))) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 1143997876692238360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432081) (lf 1117021358502264890) (lf 14027432081) (lf 14027432081)) (node (lf 9372022478413690945710) (lf 6051252713483388846100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447000599) (lf 1008898684568207400) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 125355600674856) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 1144040757645852758) (lf 14564368537) (lf 14564368537)) (node (lf 69826438225983) (lf 8191264178321450680342) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857371897994) (lf 1026920779927552054) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 136347495612460) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 936857581996605510) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178785) (lf 7969903257133114802212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 1008889885857513496) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386436) (lf 128658296356966) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857656139978) (lf 6125012663782550487052) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 11068532859376786243596) (lf 92361929850908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698586323) (lf 8634103159368411021388) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 7453232284685629177876) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 123154631229484) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 8855355982071061905448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 8855464099248444571744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 8191102050933888303130) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 12214517814) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 7969903258232626429990) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 7453277332776530870314) (lf 155653)) (node (lf 6375858207) (lf 1080980468130512980) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 128655075131446) (lf 15369674949) (lf 15369674949)) (node (lf 13134604257418382426148) (lf 7453160220494521352200) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120685952419553286) (lf 1116976278525018136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 136355146301546) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194667) (lf 7969687071156861091852) (lf 7584194667) (lf 7584194667))) (node (node (lf 10805715081) (lf 100064886702087) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 1008898681950502940) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 9150666036628746534988) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811091) (lf 7969786154746709934100) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 136348770959404) (lf 2214797335) (lf 2214797335)) (node (lf 171527438139416) (lf 9150539916047970631720) (lf 171527438139416) (lf 171527438139416)) (node (lf 120410617757850) (lf 9371999954911015813216) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293443) (lf 7453367395972985421850) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3162431) (lf 7453367415764194721854) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 1008926172627337306) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 13690912844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 8191093033839028895752) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782949) (lf 9150404799263056248856) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 9150566945342316298294) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 7969786150348663422988) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 1143997877564981272) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 15704342556) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 9371954912317672259668) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 6272613643467817746454) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507029) (lf 15033491552) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732412989545260630046) (lf 14630469676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 9372063014101892137072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 7453232291282698944544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1080992562758418538) (lf 11208532131) (lf 11208532131)) (node (lf 1777873) (lf 139652204838996) (lf 1777873) (lf 1777873)) (node (lf 16712081639) (lf 8191264170624869285896) (lf 16712081639) (lf 16712081639))) (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (node (lf 11879653541) (lf 8634031073187070640152) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 123151745466426) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485287) (lf 7231799298206673846292) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108257235091) (lf 11274616839) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 918826688060948520) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 1117012562409111638) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147481) (lf 7453277321781414592534) (lf 8121147481) (lf 8121147481))) (node (node (lf 32437539397651) (lf 17046683655) (lf 32437539397651) (lf 32437539397651)) (node (lf 12752126112) (lf 1026932871938015276) (lf 12752126112) (lf 12752126112)) (node (lf 53332689952801) (lf 999883787524096026) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 756688304174596120) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314800843) (lf 125359358771296) (lf 129207314800843) (lf 129207314800843)) (node (lf 59930564976683) (lf 7674512144379207122956) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 128654337392778) (lf 8412724187497681911832) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206673) (lf 8265096220299510841420) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662171696) (lf 7453205263087864905748) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 84023517546408279848181766) (lf 1053934681110429736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 139649252048936) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 8486511200076538052698) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388959) (lf 6125039693076896153626) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 123154631229498) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1053967664244621356) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 972891876976427088) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7453277330577507614758) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7453376411968333201450) (lf 155659)) (node (lf 14966595743) (lf 119856096297046) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 13690830906) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909249589412) (lf 7453178234893030866952) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 100617059377319) (lf 112160387203096) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 139654620758136) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194661) (lf 6272613637970259607564) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 10201686040) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 100059182366748) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 1026937269984608340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 7674755343157132083220) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 12214951990) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 1116985074618384424) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034767) (lf 8634112179761805312100) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 7674755346455666966554) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3309887) (lf 8191264200311683235902) (lf 1335435)) (node (lf 123705863954585) (lf 1117012563684425818) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564335815) (lf 128656551526476) (lf 14564335815) (lf 14564335815)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3391851) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751782921) (lf 1026904284635545624) (lf 2751782921) (lf 2751782921)) (node (lf 14966989007) (lf 9150611981338590085174) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291535) (lf 7453376395475658784780) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 2953019403) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 1117004865827602460) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 9371972926716181774420) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 7010501420816051503126) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954912905) (lf 15301959780) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292335) (lf 15704342572) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862815) (lf 666609718516678668) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 7453367399271520305184) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 1117024658312331376) (lf 11476983971) (lf 11476983971)) (node (lf 972891882010476680) (lf 15435874390) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16711999657) (lf 8781650052977196253192) (lf 16711999657) (lf 16711999657))) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 981868287690981400) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1144034160575987770) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452495) (lf 8191029990041315360788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116558434312338) (lf 918826692020633640) (lf 116558434312338) (lf 116558434312338)) (node (lf 100067571941522) (lf 100066832859176) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210438565912) (lf 1080987063388209238) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1040507) (lf 8781505945485701529622) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 918834388870463542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 116554004594732) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457250336) (lf 999887086058979360) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 8191120070829955956772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (node (lf 1026913085091496068) (lf 8486258962213521129496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058123378647646346) (lf 136354475212896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 5682272791614206427148) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 8855464059666025971736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1008918473160179788) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 6125057704176870785044) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985504407) (lf 1105964) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 954855485616898088) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 8634103167064992415834) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243271902) (lf 7969714100451206758426) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279038238836817932) (lf 1026932874555457612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 1080992560946429996) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 7969849215037097885734) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 8781559999676346351658) (lf 548883)) (node (lf 12819095703) (lf 126453166162006) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 15033172026) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427854647335) (lf 6493974564656153624584) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 8633995060882726027318) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 7453223273088327909388) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 981868290979348504) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 12214255644) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708356) (lf 1117009263874195540) (lf 118761551708356) (lf 118761551708356)) (node (lf 1728691) (lf 6051225692985136201750) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 14227767303) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 9150593959243499175976) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 9150639028225121796196) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 8191291202118238208026) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3178821) (lf 7674755370644922777670) (lf 1597603)) (node (lf 15100813465) (lf 1026943869671735392) (lf 15100813465) (lf 15100813465)) (node (lf 14564253833) (lf 14227783764) (lf 14564253833) (lf 14564253833)) (node (lf 135805726941383) (lf 7969786148149640167432) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112159649513604) (lf 3244399) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670217) (lf 8486421091800106762264) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 9372026953419035902006) (lf 16040714443) (lf 16040714443)) (node (lf 110621361574202983892762670) (lf 8191264172823892541452) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1138716) (lf 1220629) (lf 1220629)) (node (lf 11879702697) (lf 119852807929884) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038389123694614) (lf 9371981933915436531796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 7453232285785140805654) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969714099905612644488) (lf 15704580202) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 954863182198259756) (lf 17114325151) (lf 17114325151)) (node (lf 1008928926708908190) (lf 999876090942701580) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178773) (lf 8191264183819008819232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 918817891967795224) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 17046683734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040037) (lf 6051198665889813790732) (lf 2040037) (lf 2040037))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 1053925882802651160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174948559) (lf 1080989262411497530) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 7010456383720266088468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 92368037134376) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 11274993704) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 1080989262411497558) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 7674737329858134196246) (lf 1007725) (lf 1007725))) (node (node (lf 120407194820755) (lf 981884780365135879) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1080980466318344236) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 936853183950094398) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375389) (lf 7453340379872779288612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 10200907800) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 131956697071716) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 7674521151578461880332) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 11068532859376786292772) (lf 9150638986443679940632) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 8634085144969901506636) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 7674584206371291693076) (lf 974965) (lf 974965))) (node (node (lf 819738705199775878) (lf 116557561364524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220161190) (lf 1053934678895444008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696388194831515674) (lf 9372026973210245202010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148553160883421374) (lf 6272640667264605274138) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 2214846487) (lf 2214846487)) (node (lf 11953940561512599404548) (lf 12214288438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772475619) (lf 5903624711100845686792) (lf 15772475619) (lf 15772475619)) (node (lf 3408169) (lf 7453376409769309945894) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7674755358550294872112) (lf 1138821)) (node (lf 53328528793629) (lf 136348770959446) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106338197510) (lf 16107044922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911075) (lf 6493992579054663139336) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 3457381) (lf 1663115) (lf 1663115)) (node (lf 8486322024707362447494) (lf 131951596797976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302214727) (lf 1026920777310191670) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 7453250294686092181516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570256915) (lf 1053925885017407512) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 704540) (lf 12819226795) (lf 12819226795)) (node (lf 118761551593620) (lf 9150566961834990714964) (lf 118761551593620) (lf 118761551593620)) (node (lf 958549) (lf 7453178242589612261398) (lf 958549) (lf 958549))) (node (node (lf 5972893705) (lf 1106006) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 475180) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 9150666050922397696102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 7453223284083444187168) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8781587038866296668234) (lf 1409359877)) (node (lf 2617548835) (lf 1053967666459263076) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 126458065109076) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 8043735262827291246616) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 116554004594746) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 5903633724897170210836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182728842672787832836) (lf 128649974218759) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030800529) (lf 1117024657037197340) (lf 132503030800529) (lf 132503030800529)) (node (lf 48934106603545) (lf 9150666041026793046100) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783927) (lf 7010528442413815775254) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490711117960) (lf 16643981319) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564849) (lf 1053942375476805676) (lf 1564849) (lf 1564849)) (node (lf 1144036915530023070) (lf 792718204664676378) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162391) (lf 7010510435711887654948) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 1080947480969052184) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509478091) (lf 128657491050586) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974441) (lf 7010429357724455305228) (lf 1974441) (lf 1974441))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 8265123213309972791320) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353741) (lf 1117024657037197370) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 6125039689778361270292) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 1026913083077722152) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 126455112319016) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026649) (lf 1117021358502264918) (lf 136903762026649) (lf 136903762026649)) (node (lf 14093884496544902529118) (lf 8191291199919214952470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119857170497674) (lf 1053942377691824182) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1117012562409111596) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 999907976779907142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211553) (lf 8191264186018032074788) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740061023700435124228) (lf 3440987) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 1026904284635430936) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 131956831289446) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857656139946) (lf 6272586616372495335436) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 11274616860) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8855464088253328293964) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 7969741118750436147220) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 125353654517804) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691323417) (lf 9150503887250951602216) (lf 3691323417) (lf 3691323417)) (node (lf 120410684874907) (lf 8855473106447699329120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7010528444612839030810) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 1008922874092453972) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 119858981978166) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 7674512142180183867400) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260715) (lf 8191264187117543702566) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 7969786166841337839658) (lf 286725)) (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 131953610063926) (lf 14295801989) (lf 14295801989)) (node (lf 13134604257418382180388) (lf 7674521149379438624776) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 1143997876691894296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 139653681234026) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 8191048000041778364428) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456905) (lf 756688309341978648) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1053934678895296540) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7453340371076686266388) (lf 679987) (lf 679987))) (node (node (lf 48930482233367) (lf 139647305891884) (lf 48930482233367) (lf 48930482233367)) (node (lf 171531867439144) (lf 981877083784003624) (lf 171531867439144) (lf 171531867439144)) (node (lf 999919527894007962) (lf 9150666047623862812768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3211583) (lf 7453376422963449479230) (lf 1335431)) (node (lf 10625756950164884619280) (lf 1026940571136852058) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253893) (lf 123158993305676) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 954846689523875864) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 9150593966940080570422) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 7231979437793722482700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 92361661317127) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 16107044892) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 8486529211176512684116) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929289) (lf 15033524320) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070832476190) (lf 15033172012) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862875) (lf 909801899371872264) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 7453250305681208459296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1117021358502264843) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 14630469718) (lf 14564335753) (lf 14564335753)) (node (lf 1974503) (lf 8781559980984648679432) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11342749833) (lf 8855392002071987912728) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192721) (lf 125351037157434) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407411994831) (lf 7453160227091591118868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108257235077) (lf 11275395112) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840787) (lf 92364748455976) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332377) (lf 1144034160575987798) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583256) (lf 7305766419586253045782) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 17046757502) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1053954470104891436) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 909815093511405600) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 8191102056431446442020) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 125905424130181) (lf 7822176175558769311768) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314768067) (lf 126458870415456) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 8486457149184428113996) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 7674566191972782178324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546408279781031942) (lf 1080956278606266408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 819747495050919976) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554264) (lf 8855446081551400173658) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204310388927) (lf 6272613645666841002010) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 128652189450298) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1080989262411497516) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 999913474338046032) (lf 7181492323) (lf 7181492323)) (node (lf 3227941) (lf 7969786164642314584102) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 7674755355251759988778) (lf 286731)) (node (lf 10671579287) (lf 123151745466379) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 14227767354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713499443340) (lf 981884780365168694) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194637) (lf 7010483400919983849484) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 819738704125280280) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 3892674588) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 1035944469373567060) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 8191327227616722354196) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 1105978) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115739) (lf 8265123222106065813544) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 8855473108646722584676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7969903251635556663322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8781560010671462629438) (lf 1597579)) (node (lf 15100813471) (lf 1144034160575987719) (lf 15100813471) (lf 15100813471)) (node (lf 1712327) (lf 131955086458956) (lf 1712327) (lf 1712327)) (node (lf 131407143526599) (lf 8191102041038283653128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79174300680324) (lf 3441003) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288670245) (lf 7822338305145354944536) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 9150620988537844842550) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 7674737324360576057356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 9328492572) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 116554004594716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 8634112170965712289876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 7231862349700968775702) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307817394325) (lf 15436144742) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819292319) (lf 16107044908) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612367) (lf 666609718919331852) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 7453376406470775062560) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 1144050653854679160) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 15704342614) (lf 1663051) (lf 1663051)) (node (lf 1892521) (lf 5534689831825006821388) (lf 1892521) (lf 1892521))) (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 1008889885857857560) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448525) (lf 1026943867054456890) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954846693886673028) (lf 918826688060915723) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 11274764328) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457816) (lf 1117015860944044118) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1007723) (lf 7453367393773962166294) (lf 1007723) (lf 1007723))) (node (node (lf 85232590831888008332066826) (lf 954863185889493046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1008922871206674476) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 909820591069544490) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 7453277329477995986980) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 1026913085091496068) (lf 8633832914803465977880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 139653010145376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261412394) (lf 6272568601973985820684) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 59926403964941) (lf 9150611964845915668504) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1117004865827684428) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 6493992585651732906004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 1138732) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 92364748570664) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002698) (lf 9150612001129799385178) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204243271870) (lf 6125057707475405668378) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279039888305586188) (lf 1053954472319729740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 1117021358502264876) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 8191210143922015158310) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 7453340386469849055280) (lf 548899)) (node (lf 14966579351) (lf 128652189450326) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 15301640250) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012121219142) (lf 7453205256490795139080) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 6715398561535624495238) (lf 125354526933016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 1008889888475185176) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 475164) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708308) (lf 1144030862041071700) (lf 118761551708308) (lf 118761551708308)) (node (lf 135255098540210) (lf 6125012669280108625942) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214797321) (lf 14228185172) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751532957909018) (lf 9371954888128416448552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938767) (lf 9150666049822886068324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8191327255104513048646) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1117015862219309152) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 119860995244116) (lf 1630345) (lf 1630345)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 3260783) (lf 139275) (lf 139275)) (node (lf 10920688686960707141640) (lf 8855355973274968883224) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14966972615) (lf 9372062982216054931510) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 8781559983183671934988) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190509587) (lf 100064886702108) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686383) (lf 123151745466396) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 8855491114249139077204) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134356) (lf 15704612970) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551833775) (lf 981884780365135916) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479582) (lf 972858891627593748) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195157) (lf 8781559994178788212768) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1008889885857382424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 123159932829786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876137) (lf 6124985642184786214924) (lf 1876137) (lf 1876137))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 1080947480969527320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206733) (lf 1117018059967332410) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762365821102) (lf 7453178241490100633620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 30238650343447) (lf 981877083783626763) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309015) (lf 119858042454056) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 1117018059967332438) (lf 123709622493337) (lf 123709622493337)) (node (lf 208915397509228) (lf 8191246163922941165590) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 86871821664394) (lf 981884783653765174) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 1117009263874179116) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 1071961173174108222) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490077) (lf 7453367401470543560740) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164741) (lf 3342681) (lf 22541666164741) (lf 22541666164741)) (node (lf 56627600613411) (lf 954846689523761176) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 136354743648356) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 5903651734897633214476) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786292748) (lf 9150666008041444212760) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839151171) (lf 9150593979034708475980) (lf 5839151171) (lf 5839151171)) (node (lf 958563) (lf 7969732111551181389844) (lf 958563) (lf 958563))) (node (node (lf 819742003801809030) (lf 9328836652) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1107989974220161174) (lf 8412634124301227360296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066955) (lf 9372063002007264231514) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 7010510430214329516058) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 116557561380948) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 112162400469046) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 8191246172719034187814) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7969903263730184568880) (lf 1204357)) (node (lf 53328528777241) (lf 139647037456470) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 16643981370) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007367) (lf 7453223270889304653832) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 136349643374616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1035927976699150390) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 7969759128750899150860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 82814444134824463330082835) (lf 1080947482513244184) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452267) (lf 15033171996) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 8412724220483030745172) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 7674539171474529533974) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 1138774) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 69823216705591) (lf 13690830892) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 9372063008604333998182) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 8191093047033168429088) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 8781650092559614853200) (lf 2483101701)) (node (lf 2885984291) (lf 1080989264223535204) (lf 2885984291) (lf 2885984291)) (node (lf 1777861) (lf 128657088397396) (lf 1777861) (lf 1777861)) (node (lf 16175128805) (lf 8191246156226359771144) (lf 16175128805) (lf 16175128805))) (node (node (lf 385035) (lf 3375473) (lf 385035) (lf 385035)) (node (lf 11879653543) (lf 8265096191712208519192) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 1008922871206674490) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 6051207677487115059220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 128652189450268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 1144046255204073500) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 9372026969911710318676) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 7453250300183650320406) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 16644104312) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1080963973643681836) (lf 1564833) (lf 1564833)) (node (lf 1843297) (lf 909811794976522266) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7231871364596804927524) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 1116976278524887064) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410282221763) (lf 131956025983066) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039977) (lf 7231790286609372577804) (lf 2039977) (lf 2039977))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 95668988559498) (lf 8412697165899917639704) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556881) (lf 1144046255204073530) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 6272613642368306118676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 1035920282332479528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 128654135607336) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1117024657037197398) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 8191327228716233981974) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981871590588432522) (lf 1116992772475125814) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 1053965465221333036) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 1071965570817966150) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244321) (lf 8781559996377811468324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061028098481635332) (lf 3473755) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88858040197222780681601030) (lf 1035911484024389656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124496039062568972) (lf 136354877866086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857655943338) (lf 7010456379322219577356) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 819747494782369820) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 7453250299084138692628) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 126453166161964) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623145) (lf 954855485751328808) (lf 8120623145) (lf 8120623145)) (node (lf 122060489244874) (lf 9150621011627589025888) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 123157516910646) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 8781559997477323096102) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 7453340383171314171946) (lf 548869)) (node (lf 10805829783) (lf 1144030862913814612) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 136351656640566) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 7969669054559328321544) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11342651529) (lf 3342687) (lf 11342651529) (lf 11342651529)) (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260804) (lf 136355548954736) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315742797) (lf 6051252709085342334988) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940553) (lf 83572212203544) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 1116985074618007580) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 981901273039814740) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 7969849205141493235732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910025) (lf 12214919222) (lf 1677910025) (lf 1677910025)) (node (lf 171531867439128) (lf 1008898681950879784) (lf 171531867439128) (lf 171531867439128)) (node (lf 1826911) (lf 9372026976508780085344) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7674737332057157451802) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3244351) (lf 7674755366246876266558) (lf 1597575)) (node (lf 10625756950164750401552) (lf 1053962168901124186) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630405) (lf 125358016593996) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 7453232278088559411208) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670247) (lf 83568655548440) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 8486529194683838267446) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 7453340366678639755276) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 92368305192988) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 16643981340) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 8634103163766457532500) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 7453205264187376533526) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307817394327) (lf 15301927012) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719070564040734) (lf 15301640236) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 909801899774525448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 7453277327278972731424) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1117021359777448042) (lf 12013838499) (lf 12013838499)) (node (lf 1712265) (lf 15033172054) (lf 1712265) (lf 1712265)) (node (lf 16175128745) (lf 8191291192222633558024) (lf 16175128745) (lf 16175128745))) (node (node (lf 1187979) (lf 3506545) (lf 1187979) (lf 1187979)) (node (lf 11879653513) (lf 9150539907251877609496) (lf 11879653513) (lf 11879653513)) (node (lf 12396644407632502292496) (lf 136347495612474) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485263) (lf 7674521155976508391444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83572884127876) (lf 11274616843) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388643) (lf 1080956277062205480) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1026943867054456918) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130777) (lf 7453340372176197894166) (lf 16712130777) (lf 16712130777))) (node (node (lf 32437673615379) (lf 17046683659) (lf 32437673615379) (lf 32437673615379)) (node (lf 4765294659) (lf 1080976068271767596) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 909815093914058784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 7453250307880231714852) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 92370051022980) (lf 756688306053644312) (lf 92370051022980) (lf 92370051022980)) (node (lf 8043708269824413548682) (lf 128657893703776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 58830516477995) (lf 8191020978444014092300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 3391869) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 9371954879332323426328) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 8634031101774372962380) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792527724592) (lf 7969714097152671875092) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 87421443301523) (lf 1116985075893731368) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 7822239234749645635624) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 7010483408616565243930) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1279039888305635348) (lf 954875280517398604) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412128323) (lf 1117018059967332396) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 1071971068376105040) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 7305766428382346068006) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 7969903260431649685546) (lf 548875)) (node (lf 12819095707) (lf 123154631229526) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 704570) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 6051252706886319079432) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 3473761) (lf 221195) (lf 221195)) (node (lf 100617059360931) (lf 10201251864) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968211596) (lf 1053942375476838454) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584194605) (lf 7453205258689818394636) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252833928) (lf 954846692946640920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 5771722780) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 1053958868151484500) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 8781623037976501747732) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 475147) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 9150566937645734903848) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 9150621013826612281444) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178761) (lf 8191264180520473935898) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7674737355146901635140) (lf 1335443)) (node (lf 10805780625) (lf 1144034161180262490) (lf 10805780625) (lf 10805780625)) (node (lf 14027382921) (lf 136353133035596) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 7453250292487068925960) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918813498284261508) (lf 3457387) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26940786647049) (lf 918817892639277080) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 9150639002936354357302) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332567638062) (lf 7674755338759085572108) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1105948) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 981901273039798300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 8855473099850629562452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7453223278585886048278) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280490633) (lf 15435874315) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325175) (lf 16643981356) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612319) (lf 882782501033508876) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 7674755349754201849888) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1144050654123114616) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 16107044950) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081637) (lf 5682263784414951669772) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 1026904284635775000) (lf 32438613270563) (lf 32438613270563)) (node (lf 123709085573325) (lf 1117015860944044090) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 6125012668180596998164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558232961156) (lf 954855489039663144) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691405351) (lf 112161460944936) (lf 3691405351) (lf 3691405351)) (node (lf 12691900407449987498008) (lf 1144037459110920278) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007707) (lf 7674728322658879438870) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897477251082) (lf 100064618528822) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644359235) (lf 1026937269984591916) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179345) (lf 909820591472197674) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 125355399856260) (lf 8855193843688383250456) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 7231799293808627335180) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8855473066865280729112) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9150566957436944203852) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 7305649324896429572116) (lf 16174948529) (lf 16174948529))) (node (node (lf 6715326495144419672198) (lf 100064886702124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 1008898681950650408) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002650) (lf 9371972930014716657754) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204243140798) (lf 7453223280784909303834) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302559) (lf 1080976070084001868) (lf 1302559) (lf 1302559)) (node (lf 11953940565911115702338) (lf 1117024657037197356) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15369789635) (lf 8190984947447971807240) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 8781505954281794551846) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7453367408067613327408) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 131950455947350) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 15435874362) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 8191075019440519381000) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 8486285992611741450374) (lf 126454038577176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 8486457137089800208438) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1026904286984699928) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 13690830876) (lf 16040468655) (lf 16040468655)) (node (lf 972894631594852500) (lf 8412697198885266473044) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991349) (lf 6493947550754970746902) (lf 991349) (lf 991349))) (node (node (lf 48930482233353) (lf 14228217940) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957843482) (lf 9150611973642008690728) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 9372063007504822370404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 6125057710773940551712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3227973) (lf 7969930299621600002122) (lf 1089541)) (node (lf 1008894837821472912) (lf 1144037459715145824) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564335813) (lf 123159530176596) (lf 14564335813) (lf 14564335813)) (node (lf 131407143297191) (lf 7453367386077380771848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 9150503878454858579992) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1026932871938015290) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 8191291194421656813580) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 9328836636) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653521) (lf 136347495612444) (lf 11879653521) (lf 11879653521)) (node (lf 53332287348821) (lf 9150639019429028773972) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 8191102048734865047574) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 16107233392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 1008906378532012076) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161129118) (lf 936831193717538838) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227925) (lf 6272640672762163413028) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1026904284635299864) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040049) (lf 6272559594774731063308) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 1116976278525362200) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174948557) (lf 1144039658134208570) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 7969687075554907602964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47830836387863) (lf 981877087072370728) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691307031) (lf 123156577386536) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 1117019159478976598) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 7674755344256643710998) (lf 2089087) (lf 2089087))) (node (node (lf 981871590588432522) (lf 1008906381418037302) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 123151745466412) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 1071964471306338372) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522845) (lf 7674755351953225105444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 83568655433752) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 139653278580836) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 6051225687487578062860) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 11068532857727317475340) (lf 9372062965723380514840) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 8486529206778466173004) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 8191093040436098662420) (lf 958547) (lf 958547))) (node (node (lf 819742003734659206) (lf 119856096297004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986125593821334) (lf 8633995053186144632872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 981901273039798279) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 116560447045686) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 6124985639985762959368) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 7674755353052736733222) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8191264192615101841456) (lf 1335429)) (node (lf 53328528777233) (lf 139646433148939) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768159698950) (lf 17046683706) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 7674584199774221926408) (lf 15504007335) (lf 15504007335))) (node (node (lf 24740957888517) (lf 3539301) (lf 24740957888517) (lf 24740957888517)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 1116992771199778870) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 7453277316283856453644) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 1116976279532273688) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 15301640220) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 8855446078252865290324) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 8191048005539336503318) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929301) (lf 14630838362) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705583) (lf 14227767340) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 9150666053121420951658) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 6494001599448057430048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 131955623329876) (lf 14564237449) (lf 14564237449)) (node (lf 1892581) (lf 7674755336560062316552) (lf 1892581) (lf 1892581))) (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (node (lf 11342766217) (lf 8412670144302153367576) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434573) (lf 1117009263874179130) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 6124994653782087483412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981044251920580612) (lf 136348770959388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1080961229026295952) (lf 1144050653250650140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348761) (lf 1035947767908483158) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050661371723958) (lf 7674611229068567592982) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 17044376608787) (lf 16643981323) (lf 17044376608787) (lf 17044376608787)) (node (lf 12819243169) (lf 954875276826345516) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018385) (lf 909811795379175450) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 7453232293481722200100) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773096719422698307588) (lf 756688303235072024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129206375243971) (lf 136354072559706) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664420122792) (lf 7305577262904345001996) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 1053937981793255562) (lf 8486484142194890063896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132505178579089) (lf 1144050653250650170) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 6493974571253223391252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 1035920282600914984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65425170161703) (lf 131952670539816) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272217) (lf 1144046255204073558) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 8781650060673777647638) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 1144014370239397942) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1080987063388209196) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 936859781019861066) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 7010528451209908797478) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061028098951421958) (lf 3490139) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811084653856798556166) (lf 1053925882802307096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 139653412798566) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 129207784521898) (lf 7453178237092054122508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456909) (lf 83571943604235) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 92362869375004) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 8855491109851092566092) (lf 14698569923) (lf 14698569923)) (node (lf 1007715) (lf 7969759133148945661972) (lf 1007715) (lf 1007715))) (node (node (lf 1677910037) (lf 128652189450284) (lf 1677910037) (lf 1677910037)) (node (lf 8120623129) (lf 8043735271623384268840) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244826) (lf 9371981940512506298464) (lf 122060489244826) (lf 122060489244826)) (node (lf 3252619) (lf 7453277323980437848090) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1035944471856726100) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 125356540198966) (lf 15369609413) (lf 15369609413)) (node (lf 59930162520133) (lf 8191020976244990836744) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 8191327237512327004198) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p40121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e3d280c4a3bb1e4c46988070661476e031807ea3b303143d288e10f1e01ea8ebd0e104fd475641391cea3a7061c87851bda37a0312465c8e911961c1a8e8c063054a00f403b51cf871e0e8a8e6d163100d472e0c080ef05520bfc87851c980c601e28e3c7db04414716031803f00f1470e2e184caa38307bc8e050f180c644c444287ef04fa004400290f0a263018c3cb87c32261447e88f8282a3831d641d351bf818a0e9c8dec7ab105322dc41451bb8dde0cfa8dcc5c3236f031487cd0f9044946d608b81f901220e3c1ae81cb234246ce89187cca3630f1c24a9107802e03148838778a35f22143fe51ad80da08540b851ab83f6023c8d5483791a620da421c82d108546ae1d181cb105622143e851a9892a46123d3c7a70189419e0629067098d469e06284cb20cf419c3d251a5a2ca08828d1c0590486099a8d0c11702b90b4e1c782d2a33f13cc2c4856ea1a701bc869519d81220b4a8cdc8f7103323a440c5199a2461f728cbc8b70ff5465616a9193814a46463fe88850f45463e04a80ff229d46361898294a3171d5446b88e911cd44ae06580d722551e363c68866a1a70c4c869518991ee21e64748878a30f448c3fc48d991b623628c2c7ad0189460e438889311f921864748860a3030a2c1b9517f851a0dca3afc7290b221d7a8bec20f077145ee1a0839d072942f607e911891e723d447990bca2f313bc82e5177820606940445175895a038a8b9c0fb2235435e06580d121ad45c603387ab0fda03143558284a2df0b548b6c0c5220e1fda8b5c8e10fe945a611f86110509459e46987eaa2cb1f748b1c8d30f25457603382a922b9458603280c52242059240bc8f5102d1dde16a87f50eee443a8afc7f7225a0cba8aec03b00ed1e76471879ca0bb1c1c3aa905d1191456e8ab875ea2b31c5c85e91578eaa41744795155a08e22528a9c60321d31c1c8748894a2a304048a7c055015944f60488067047e44f416a87e9229b238c3fb511fa23e1faa8a5c067227945260f881e1018a029c3d288e10f35446e04a804d01591e2642180c50f121eba3c2c7e70fde1ddc3c2878f1082446a8a3c7a901891dfe06287a50f521ddc3bf878f107a446e88d807aa28b0f1c8a1c0c508361ea48a0c8d3107944fe3f78885108144f611f827ea2770f3420d5139879a14ac20f5137830e445289ac117223944ce03280f10566061c06287a50f521ddc3bf878f0f7e44c603b800302b944be052832d0f3a44b64718804a257013c04451298136449e25380e2a24b4484062511da23a0312891c8d30f7d44863df911f91a61ea288ec7ab20f60572405c7851015446e003841aa233025486b47bb91c21eea3bdc0650ef5445e032803d01de060488ac07721b3031486c878ea22722dc3e750eda1da1f9a888c1f902b9443e401832ca21b23843f3510b80d60222884c8e30f9520e64708838a20f238c3d3510581220bf407a90fca1cf439c3d6510380ce0a9c13e910184421f9c47087d8a1ff038c24890fd844243ee06290f9a1b21f620ecc09703b11dee08b80c50f4a1e9c3d487770ef61dfc3ec87cb0f7e088c0e6858902bd43de08f816ea1eb1dfc3c9807ea1e71f0445b87eca1e3057403b90ef8f7643b6470878ea1d7238c3da50e991ea2322138c09904e141c604d9070a1cf09f4872c7850fdd438e47b88ab91d222aa870c7ef018a1e143d6427186360b82134c269003e09c20eec09703b9437e11f827c83bb049c0ee50dd865a436e062880321b323843d250d780a602b286ac06f063e434e1218294a1a323ec461c6e30f171e2c46150cf8e3e1d74824d0490e894336010803304cd432e1538616a193025c0ee50c7896a16ea862c6bd0ed9430e1fe8512a183093412787148f1b1e3446f50bf843a17220f3c1c503cd42f638f90b0a1671d542e590b311cd42ee39b8748a173091c01a50b78e561d7a406c8f5101942d643090b391d2222a858c74b0ebd23364668706a15f137c378486391b6218a856c7330ed942ae43f8893103d21de47a8876a153217c435c8f510d5429e8518714a14b0cf419a80e2a14700bc01885faa1431cc429f81590a5d427e18d82dca13b0c6416f509b8812121a84cc3f1002e20cc4708774a12f118424350958e961d6c37088f311ea22f2849c7452123171c847c8d911b62232846c24505b9422e035810505820222830c3db20c1422604d84af07b611b2843c19f210b047c0a350838fce2384401508191c2208a83fc0cf01be08da83ec83f20f722dc3e046278c3a189c38a507981aa036c01a50778d1641d638c860520e71d5444c88db11d5091e12382490e2941c6258846ca0df12e40714f09895641b2765cf0d1d96148c784506d841616ca835c103040e069411b50698e661d22833c8e110a9419618b86d6a0c3026c25784668b6b026c1ea90608b6316d406f85b0a0c7082c2e984ab0b6d418624084a708cd417e2b6875510ee417647a88e4a0b70c74170505984960b72336c74f0d0e1144336505791ae225e4748896a0ab1d3c34a905385e641463aa87ff118a23b2827c74f08a215ca826c6372081412e26884e301c5412646a904791ea23ca0ebc12f03ad347e8238d1f0a72352a823c53d0a863442822c4fb09fa00d2821cbad0d123202820c24b06320a7281fc74f0b1213cc2b644798d1a11e23a2c7170e89) (ReplayFast.packedGroup 6 0x8fc9308179033e499c46987f905b20e3c7058ed524ca43b486f526786021fae3f590df80ce0d4c92690dea4cb03c48ae51f180ce47c2931c0fd0602446c0448e271eee018c078838f24c205e40cf8ef9056600ec03b878f11c21fd42ca5261840e48de036816f01fa48da92fc0fd015948de00e80ad812a02b288dd11b1efe48dc7f1523980da081c0d2816ea46f400c8d0c30b0fef023c11f838f05b21fdc471882503f648da88dc089223646847be83c3011e0c040368207034a05bc00e811f22ee3bf414f87bf1d3603ac02081e3225e0bbc3f7c2c51f8d1eb607581fb011e0c043f787e70fd6221447088d30f5a1e8c3e88803104e031405381cd06620e9c2cc84bf0ace1d5c8089063201946868d083c2a46b03ac17381e10ff94806088811f226247d68fa81e103be39828face8f03c63b8a3fec091071e0b643fe88850f4644c400180a4a37b0c048de51cf8ff2234c3f58067060248028dec0f50659468611f8091060201b410381a502de00748bb829f0f7e468473f80eb05ce1dda8d0c29f23270d4c9275131812207ec1c791cf0395446e1808fe11eee02440fd838f22363e8c07a91731d2e0b9c0f082d70ffa22143d187d124c11f2e04887df0fb622dc47187fb0f9647d2896d12d0fed446e048806d040e06940b7811f1df21efc74b80eb05ce01040f187c1a3260b5a3dfc103223502263df80891fd240547c090071e8e0bfc0fc823f0f823ea407a91731d4e07841ab818322051f0611f811703f2023c17f80670f823a9c17382d50ff2234c3f5835722611f0617f806706ae0a9c86f87ed116e1f040ae817f217a3c12044c0891efe3f8c8018f43011e07ec1c7830b047e0d7491a4089860245cc92f91a11efa3cf474d808f03f6045c1ae80eb01523f1c0448fa503c2060c208c1fb21f24664110408980a201ac081841102f20b14044441186ba48e2054c0eb00ce08ec15082ef008609f43f787e7110a23843d687830f461f0c40180c5002e02a40b2832f082212fc805842f201946861808091047e46f48d08f1aa4c3029400181caa37b08fc048806706020d74930835d047e02440338301071e46f416c52619cfe0b9c16a91bda37a1fe292fc30100d63f847bb8f331d2e02440fd838f022e03ac17382d70fee1ff44718885100a1f440e581e103c63e8c77c8103009e06ac044829f0659497625092579fee10bc7f95239a1f21f0445b87ed00ce0c04153827d047208ec7e391d5858a099a8dec8d30fd644c28d0c38f05b21fe446987eb00ce0c049259131854e437a87cc1fb00ce0d748d04f098ba63c223dfc7bf24ae3e0203fc0f100fd43c6019803104de426c0a747cda472170c87c47bfa26243c47f18fe11c4e3ddc799924b02f91656048809505b208f48a78fbe82fb045c0fd80f100c60e3c048830102fa07442ca8ffb0f7e06047d180fd0f991efe0fd8063060246848ea87be8f9b05e40c4925b1ff116562ca916102ca16643e1882b075116562cb8595237a0ea20bec0630f9a234c3df91a1030205f47d19249a17a3be2878d13124960c2c9248e0b1efe3c6c07882a903fe472c8788f6902fa42f476a52498616023c0fd9249071e08fc91ac2d90fee238c91a5249a492400a92dc20b0ba208da211c0710845496610585baa4930c2c0fd8f3d1c5e474e15491d2a39f1f3c16c51978d6e1dc23e7d1970f9d44c6924925703f6492c92c8fe31fc2389c7998301056603c40c391cf226220ae442882aa4b307ec185924d24b238c47a18e9f030e039c8785259861607ec9278f3d1c5e474e07891d2a49f0c2c03381fb239e493c86f524d854e493292bcfe9202a38d47a382ff01e20aa40c3925583f2494e1ab90f0a4a30c2c0fd838f21be0ea4927c7eb11a6209a926c2ab1c61492e1a983551e6549267bb8f811c163dfc78d830b05520d74078818703fe43c2426c82d1099422e028908aa44f013c913524791c21f22922c11302f60572921c097042248ba920c20701c548fe019840ca47b090c135516da2da0b6282dc09920b548ee2b5905ca47303e424b80c48f571eac062523786a6473a91ac825239d46d603391b4a3ab234c8ea52338abe1772918c10d0952038a917c10d245b12ac071522b89c21772913c1a101111ee645b87b88f53018c06280630f4a1ea447088d30f1e1efc03b922702b948a636f84c8a44f0a7c1a68294a44b02448b052238a52149482e522190721e3a3c4c06301261e2489d508380c6420a90fd199044948761e691e4a437018c0ca82ab00ee001413e511fa23e031290cc30521bd485e0869212a42b20ec423c8e3108d484e04c831101c54846155920f80c603143d288e10f1e01ec00291d6a41b042411b51218eb2168241ec0c52242057a03cc0c50f4a1ea447088d30f1e20f403c80070831482e1b483b8a41303fc903446d813611b2903c06f0626038a902c07f22ca08928fcc1fb011e47e2901c5bd098d48061a990dea3ff16f426551fd895616ea8fdc35d21e147e608b91f786ba45828fac2d90022072a8f9c4d901c547c603d91efa2c61fe2841c2a90662420c86f513b8926018c89d51ed80c6106a8f5c0c50f4a238442a84c8a1cf439c06251c78f96238c8e351e980c6001c03c47af8f5e03128f3c0630302057a8f2c66508ad469e2e191a6a3c7458c42c477f80c61dfa8f0c2e50659)) (q (ReplayFast.packedGroup 6 0x42f476a915d8322499289fd0151efe400c183838f03f608fc878d17705b10de608a913086e30dc43868378874744fc20d417d81120d347bb8fe91fc23f8c1c7830702fa3a5c17382d70ff620a4896417d9eee3fa40fd8fe1060e0e3c7f18089069a02548b98e2701e205f4799806d22f23e8c1d1915d104a3be48a68053023e0b6411c823d006a3efc2ca80b3020243c28bccf7703f60e3c07e83070b2a45de3fd8829074545c68b1807aa2d304548d5407f80c601fa3d4c06f0f511f3607c87cca2bb07c4934510381ea440a3bdc1fd0ef543d603190f48eef0bf43bb47fd860e1ff2878c02121e144be046912ea2b7019c8eb511f80ce447a8acc74b22b545461869170a29303a48a4514f81de486a3c4c49b0f11420e17f90828f0b01a43c2511783e6445a898c307226144f6033925085a70244169513981e6131a890c4972385433e1808330a16f024c8f248f581264872478c4a5224123be18591f891db01a48b448eb893a44e2474c74b22b1239e0f9924491c701c491848e183e6479a46dc1f32395234e24a91ec91a30c1489e48cd8ea245ea462c74b219d22ee3a590b680f7018c03d407780c601da03ec06300f919be3a6866e8cd71d3433546698e9a19a22b8c74f0ae115b63a7856c8397023c0e5427d80ce09f216ac09105a9073604781cc83a3023c0e8441b80d2106a052c08d014911560498454883301a420c441f80d2107a20ec0690839073e04781ce8503019c140428580ce0a1213fc06704fd0a0e033828282cb01940b2415f80ca057a0b0c06502c1058e032816282bb01940ae44538126114a053c08d014d11e626184788a1b1c6c286450b8e36142a16cc09105b1115e04984568eb71d2c3ad43938ea20e4a2b9c74f0ae515be3a7856e87331d441cc43978ea20e5a1cac7510729142638d85088ebb1d2c3ae47618e961d8216bc09105ad181638c86048c031c6430046038e32180a45cc06d244d22de46d88cc823b236c08e48a591b62292437c8db10dd226646d8898916323a4468484f91d2213a3bec8d30ef91f9646987e48f6f234c3db489391c2477a3bac8e10ee9211647088b0905f23844224821905e2082400c82f10011f5e41787d68f8f20bc3e348919126224243fc89310fd21c6449887090cf224c43348539126214a3eac8930fa90f4646283d0915f231445748a7918a229a428c8c510a1226e462889a8f0f23d43c348a991ea22a2450c8f5114120b641688ba910f20b44434875905a21d242ec82d10b9221644288b8902b221440a4883916e220a439c8b710e5204e45b88128fbf22dc3ef477991c61de241ac8e310691f8e47187e28eab23c43aa48e591de1d52468c8e70ea9233e4728754919323b43aa483191d61d52383c8d10e0d1ec646787068f0f232438343d190620f4208ec7b10239005e3c380168f071e0c00b47818f02005a3bec77d002d1de63bc80168eeb1dd400b47c181de018c3e0512d871e07ec18383a2a237019c90c5111822e019488847eb83e21faa84fc0fb009a442a84ec06f231942363a7919e8ebf1d2c3af505980d645da826c0992139410604c909e9047026484644678136119a059c09501651fd6037904c852b01bc14a4469813611a2235c09b08d50a76037829c853301bc14c429780de0a5a14dc06f05350b7604c82dc85bf026416f42e181320b823f3c09920b10b8e04c82e282df01b40b7417780da05da057c095015d02c604a80b082e701b40b9417180da05c20ebc09703ad075604b81d483b7025c0ed47c980de41023dac32322e91eb6035849101c60c8c7fe84990946495a120c2fd01221dda044c08904821eb47f4418d83e206323d6c3c3200e08fc7c0808f202a0bfc87b8f050f5a3a9c07582e70082078c8ca47ad9f0243dc7829007047e023c80a82ff012a03f43df8e3501e249840bc915d0f1e23843fa82d505ca453c7e942418112446c3f39151060209043d68f771c1639fc7be8f6905520234173823f05aa44b48de47ad83f61eb403387b51c5e3a6c7d280f1055200e40f081950f83469403b47b5811e0c041c7823f05b21ed415491ce8f6b0c0470a92351bd91eb604783011fc2389c7d18e97071e03c40f0803905ce1f02120c30121ee47c477e8f7d1b9a3f847178dcf1d36045401d808f03f6019c07882a903c649b40bc915d0f1e1e441a9912f11c2238c3d6828323560bc43e488230f6a09f41c681cd074e04f4120872722f149b6103817580da05d2933c23b1f8e4816137865504cd47c687b83010122481476a8f771c1639fc01d823f01e20aa417391f105a9481604890f7060207ec1c79205047e0b643fc88d324cd49ae6fc81e31bd948160488e971df20b9c08a81e305ae1f3c0e550f7840e01b40cf90f68fcf446c3f391519efe3f8c3d2d003011e0e3c185823f0f491fae047811503be072a3f3d11b01121fac71787e7078543d62e29204a1bf17dc01a418d81e206340ef91a522b91f9e7f082a901e2019c180809501fa49840bc819f1dfa0d4c8ae878f11c21f9c13e823b229e3f1a3ffc8c50ffd1fae86f83c28f4b0b643fc88d30fd51e4e03190f50ff103160fa82a901e208fc0338091060202540c6915d0f1e1e4c47088d30f4a1fd43ee8807018a0b54112833105ca13047b791511f1549a60c681df24c71f2c11050df81220c0488d808924c6) (q (ReplayFast.packedGroup 6 0x73290dc2fd0fc2202c19847b9878e04f43dc8780a40b19fc2f685f904dd38de00482a704810ba61e984228483002411f82fd00fe090407882e91c6e3a3c173803905aa1fe48b191c300ed47be30683c50922104c2118eaa9c6f0ef403f42e9848201fc71b82e9238706447718179030e3c9c6e3c21323290ba671b824101e2002411f82fd00fe0ba41ec8f270426047c8ed878f221a09f41a681769b8b183421147cf83961f3c16c42e99c6e09043d18f9b00aa371c6e280f1001208fc03382fd012201fc771811524ca00ec3c78791221a45ac3ba90eb04fa452c16a82d90bce0d3439782e90722470c09e84f120b9470e0e080ad11260334065810107723f667d78499092e3ed43b48fb29c6f0904004807f1c6e42f40c88fd8a2f7091c1374fd981e2097c8ae8ef09fab43943cb91da9c6f38dc8ae87a307b23cbc0d3819f1fb23bc408a926500761e44875925f00ae3f54283813e9c6f45743d18209047e0bf485e8e371de249943c7910d04fa0d3491b47a381e20bf417291c28483002411f80910f4609048bd8e8f05ce03ac3bb517ba2f603e407591eea2f708fc048917b240a37b28bdc179020645ec918520585ce1dda120c2412409486624a8fac91a340543fc4241848248648ae80f9217a2342120c7a30482486685e8df902fa457470e510f8dbe0cc2120c00922ba112412082e5217a3bc40c98fd88f471e8c07c80eb221e47be75784471bd9443e3d180f9221e38542238faea21f00248b9915d047e0bf470e82e505aa1fe48b3827d069a443c6fc90f72431443e0be8e1ca10f0f647ab4e3787b23cbc0be8ec491a3111c785817d1fad1e8e004823f05fa01fc8f788d11d1e385417382d50ff246bc8b387a304fa0d3471b921b07b23c9c109811f02dd38de74791f5243a3b8a468c23f00ce0bf404890871bda0b9c46882d50c1a1fe48d7912322ce1e8c13e834d221e43dc70181f9022e057c8c28417092238e421183c507a61e0c0228e36a21f37b4935921d1bf1421e887804f047e02443bb82e7210e491291ac7ed10260e0a887d231221e069492282e7246949161ec8e70a46b08fc17e82d5235e1e8c1ec8ec51ce201040f180a4a21f0144081910ea46308fc913c09104be1ddc1738e92a43b010405251ef801247bc85e8e152436427c12f82c51f35486e0d091f0a4330f6470151efa3de48168b98e14a2bf0bf48af82d4a3f31a2c45851f187b23c9a8f7c0fd22e637e40be8e1d23cf0154056512fa2ce21621ecc357223643cc8884241847e0902004c07f00123e8c89783d9088e3fdc8f3819908923fe28f3c0f503e20bf404891e71d2e078411087db0f3a453417391ed814a001416a51e7812a03ec3d68449086a3fe47f985c500d246da3d0c7a10fbe08828d5c8770b1615b2897c0091f4603d48d58e27225e018c07a81f105fa02440ca825f1f7e015405681011fee476c8f2c78f0f2a1e5c44987df101608942608330a3bf1f748ebd16323b5473e0f881df00761f028e5c485015d470e11e803d05aa47bc03b51ab80123e8c07a9173225f3a5c0f082e705fa024489780050eed4646021823d014a464416a47ad8f5a085c7fd849724b9097e04882e52355002617e807f04be3a5c17380eb00120f6414f8103234a3be40f18115008202943cf879b0f6e45ac16a823d1f7e014488581790275002674b80eb05ce0bf40048ef903c601048974805832201da004ce970012389c01c80eb05ce0bf416bc32d22e2201a004d1c31f7e06ac081805901d60b9c10482fd01220cb43bb8805001200148a6912f05ae070486e87ad0052051a8e1c0eb05ce02448d5c23d0eed0f661598e2687af0f641eb8714a27f01dc877911084bf45cc71382b304be45747df425fa49205f617e82e5008e022611e82d504be1f943fc407f81120d340be807f227d469608181ab009e442a8c6c1e306f101fe03f83c28f4b239444885c6897f0bfc15080eb00860bbc897407f82fa0a9c044817d0f4a3df403f8e9b06e203ac1a6918d1c5e00e406290071d360dc471782ff069a09f41418239002208ec7e3919f097e3bf402c9204897f03ac0fd808f05fe019c0c884bf21b249928cfc20703c63bf40cf9195823e05c22ccc85311c912fe01c80eb05fe44bc17881fb00f61e3c3c88797248e42043ce880b039a0e9c05383310e4e1aac2cc84bf2129463608181a521ae3f1c8bdc051221f0b1488550d781d60bfc11d82ef04fa443488747a582fa0bfc03f8089069a08fc3d28e7f05ce435c16a47a5847e0bfc3d290d78ff2459c153827ca02b459c88d47a585b20b541c782e71d4d01fe0be917300fe40543d28f7e904b0604888407fa2e605f4044834d00fe3df48038e2f03f60aa407888251f4a236c0c68f3d1dfa014c86b81790346403c87a900d22f3040405650d7869a236c86b8f3c904b0d34412823b1f8e457602a925e904b42f477e803b01e20aa417f827d018b43943cb807a80ff05f48b98089069a45740628e351f520aa488d90e50f2e065403f40c5847e0bfc1a680c50552382c1c7912d05b2453441240c5847e0bfc1a6911b0fd243948a6879705b20e3c7058f6901e2031446d8ed51e36435c8bbc17923b5435e08f90d702e145761a691771c6a0aa488d90e50f2e42f48ae8f04a2ef0d34926823f05fe446c3f490e5229a1e5c16c838f1c16) (ReplayFast.packedGroup 6 0x404480c87db0c22224c81081fd0eee407a808c115011e10c42168427203a406c80b92490a0e224c0e0813c82fb00247f19003060a019c7bf817d1f4e111c80d80f703e2023c21a84492032407424a85c511261f6411181e122e63a7a6e7c0f7097d1f6e24884a3246d05f60048fe3200608fc7bf808f00ce05f414f82a3234a3f34780844100a2045480b905900923d0c21a926f20321ef43dfc3c70ef105f6004817d0f7e1e8e74f80ed097f111c80d408985d602220bec00920063f8c7bf83d91e860c143df8e9f069e05f20dfc2c51fc608fc047830500ce3f3402182eb232210d422082d5037e406480b91af078e1e0a1a7c04f00a23c047e6822783c646420bec23f060a41640be834d22361fa48a6813b85aa0bac09d417d860a43dc78081e3232204ee1628fcc8153011c09d400980fe05f40048179015238bc0ca818703223e9479e8efd031b08248ca40a9877a3e940cc8449201d0026004817d054e3df403f80a91f4a07c41138e2f031a3a6c178c03903c21f020c6c06705fe023c15380f503e2495479e818d1dfa0bc4806813f22f10bc608f90f5201e068c8d69011092e46e2113cfa51efa07c407a82ff07361e8c9378f3d0426067c11381e1097e3f1c178910304724752178cf7d1f4a03d417f82a70f4649bc79e81f103c208843ee87b70fb644243f0880b065a0bc481d834d069e373a81dc1e103423bf4020926c9b9f3df47d281e103e237346e7816f0222072c3f7d26107251e8e0f880f50f761f6411081e1033f45cc74d40a982fa02a407580f11d361efc71740a980fe0824004817d054e3df417f80a91c5e495479e87a31d3600e403b879121d6067c3f75039802a106a71bc4b924e51fbe1538e2f05fe495479e87ef003a05c23f7c2a71c5e00e403b878f221a0bfc92a8f3d1c6e09f411c9266833f067c77e81150fdd3c262b38f089c6f38bc01c80770f2243ac1a6816f21ee044477e87ef83c604ea3d1c17d00123df405487a28fc70db41b287148f9b12d421147a3854e38bc09f925e8eef0c8c83742618bda19fa09fc08f00ce00dc029805500ae01dc77e8fc720121e4408a823b21d61f8c3bc813f04830fac13040a9801205f41538f7d0f7e3a6c11380a903f23cf482c87cd1efa3a6c113824120b1089e01b804f00a23bf47e3811503c60bbc052813b0f6e1e7a054c17d0f7e3a6c00482a71efa023c17f8777034a06ac79e8efd022e0d5c888822701521f0c7e390e504fa08e41334777888e040c885817d0f7e3a6c03f8009054e3df480687770f461f3687b834d21ae1fba3d1c2a7011e0bfc0338f3d06ae44443e1907b21ca1eac141849124621254306802d0846402a3bbc103221609061628f7d1d363bf40f184bf1f8d089e08a808f05fe0d5c05487ee82fb002411f817d05ce03ac04882a70eed05f600487a31cfe0a9c0be87cd048206540cc82268f9b42f476a81910326089e70584491f1905f600487a3054e39fc03f817d01ea097c7b780550f9a03040f981f71e363e3c8b98e0b1c6e02b40808f8b044e086c059846f23b63ad68f184c6844f047c8d681a31f1a17148ef82269c6f1f340fb8f8f03de0a9c07a825f1ede0bfc76a92650f1e1e5c886880b22360cc41a691e7019a04041dc8f8b0ed21b7c7c847cd81ea0a9c12f8f6f00aa02448b98e0b0f9a3b5488c810120723e2a3e6c0f505fe019c932878f0f2a1e5c44987df101602b41128331020213047c5417d8f4639fc7b48009217a0a9c76a817d22ba3dba3d1c00900fe38dc3d187cd02f2060c0c78e711b8e39823e6c2a7047e03d4048922703e20bfc03392450f9a37b40c68e6100b242140d18eb123b61e3c3ca8797221a224c3ef880b2296124411283310c1a170436d869f1d6649cc75a47cd854e491411f80f5244e07c410c80510f9a47d481bc1a121091f36153823f01ea489c17f8067220a088424887dd0fc2459c405914b0662183436d869f1d6a0c8c90286d28f4738dc004807f22e61f340ca82a903e203d43d180532436446406680cb020240dc81cd1e523b540de7ab9039206e068c8425039855203d48ed80f501220bfc033878f0f2a1e5c88688930fbe202c88d914b044a0cc41a685c10d3e0ee481c8769207545962e291db22ca088a90dc2a907b1479607a809105fe019c8f247a385521e8c0f880f501220bfc033818d1de2015405681011e16479492e47cd8f9a05e40c1818f1c06371c6fc47cd81ea0a9c12f8e1d00aa02440f882ff00ce0f64701806d042648740ef80ad1bf2033c0808e3f0f9a390c84281a31c82171411287dd2436459c36d86df229639143069272a4ef48d488d527590261fb290ec2a7012a03d417f8067220a088424887dd0fc2459c405914b0662183434f86db1c8a0c8c90e80e30ed2040472184971c7d49ce3b4921ca4e3448c937c357222145260228477092a45228c8c2eb232149b608a813aa4d3110421a8ea923623aaa3dcc5070f7100267bb80091fc14926924849500e24062918d231092a01c48055261902e233a92ec0e523b5495e44987af0f1e210c92b424184823da292bc07b000e10628ccc5c10a42088c8cc815ea493125c9248217203d49462958164a493124424c923781c60c8c8105231892e48c410b9010a463124424c80e30646404a90ec3230dad46ce3ec82208b1f163c2c5815f2366)))) (q (q (ReplayFast.packedGroup 6 0x72e0f881f91e4d01fe0218305047e0244033800900fe041407f8109021a382c71a8e151bda1eb471f838f03c21f2c3e782d90396088c001914d0f361e9c25e80a680ff010c182823f0122019c004807f1f02382c0e78f6903ea45cc73f83d11e3613c41a982210fba1f843ec87df22ce20ac4498285074e1244306875722a23e44375906489e3079476a8413809e40da1e8d1731cfe073c7b481f51b7e36f4182823f0122019c1ae87a11daa01040f288e702261ef43e1907b0f021e74875914d21ca1eac8f680a7027a0a1417683e709e2179c20983d111911e861ae91731cfe073c7b481f5060a024403384171ede422c0d78f8d088e10d47c58f850b8a12548db44bfa2361fb483d87df1026058c112853d0711105e182823f0122019c17582d50ff2453489191670f4e058c1428417097d073e182823f22e639fc3d08f1b034a422c7b782eb039d1e86182823f06ba07fc3d08ed5234a0a7c160911b1ede1fa4175914d05a91e86182823f0122019c020811302ba1ef43e1907b0ef243943d58285082612fe21a8f84839f0a8c16a835311a101fe0218305047e0244033800900fe24ec3d68aff097e36946d38e351c2a0e3c89887fd0f960b6408d82ed04461fec8a691130f4e233c8d581ce897f0c148c887ad097e3ea47e982c121161f0445c8f0500821e840538441088e408c23b90268f833ea43d68fa7035e40a43e087bb0fb2088c22385c5204d12fe1829191047e46348da8f431efe068484584bf1f352bfe04e8305047e07848fa8e151f52013c1c782d90ff2448c87c8f27240206840a3493b860a08fc0d5893b1c6a0e3c8c68dcf05b124ee18291911f9a3f4c1608051234a41647828f4712762bfc8168fe3862e1bac19f4fcd860a08fc1c79131231a46d416c81110ff2459c7e681a52472422c1a68ef122360a7c8d241ab813a0c1411f81e3035638d4935818d871e0b640c687fa83574684782804f234a06ac14f83d9210a3d1a7e6cec5234a0a7c925911a9f4f11240da4f7f897e3b8a7a1c4bf1e4d373e3fd8df9031b20a40c64aff860a024403381f9228e126457cc447204d24ee08a87b7224602a43e08fd3058241623f5c35322351f6e03692408f8349bc7a3407f80fe010a3d6c1fb03e23ea2166d173015a385402981df1bf101fe0048305047e01fc7538249871e07ec1a990f080ff463c8b98e1d1c6a0a8c8c9404380123ddc0218e2700fe3a5c12487ad1f4607c416680e7007208843ee916323911eb600483bf04911656073803923910b360f083bf1f4509260218e2700fe3a5c07380391fc23ddc7f4824903961e3c8e442499eee3f840218e2700fe3a5c0738039239207847d181e31df23fa43c79081031b44b41a690f7249501fe0218e2700fe00248c782b11f7d01fe00480431c4e3ddc0c68fa304920b3401e807e859b07c43e041cb871e0c1c923916b0396004416c424981fe077c88c8ef883970e3c0fd81ca831b00240218fe11eee2494713918f1f7e00f407f8307071e16543fc916300f9010e7f08f77001201ac082818d053e45cc74b87db1f4607c40f080e9097e3fa40218fbf00a2422c12481a1035e3ccc7fc811723323fec10b87ad06123ff416687768f5b03a408281f103c212fc7f480431f7e422c0d08f3300a20a7c6e787ad059b00ac133424980123f840c691731d2e3ddc3ed8fa303e2078414f80e9097e3fa40218fbf011e3be402082490f42029416691c70fd5092602880e9020a08843ef8267005609243d6867f12761eaa021c0e9008512fe183838f097d1f6e74b829f1fc2469477c87db124b0efc7f447dba31a08e411e8fbf00a2099a0c6c0091fc23ddc0c68fa322e63a5c0f08f431f7e1f6c1608af9059a2bfa3edcf771fc206347d191731d2e00247a18fbf05821f6c7f48fa31d2e03a47bb81e103e204140478927124a1eb487e4f4381d207840f8804380860bac780c7a101493a7e18a8217245d38c610b87769b9f07c4047806521f92d962e284c68fb70c1c1c791731d2e078407484be8f47492c89644bf83e2498a1a7c3c70831063600483bf031902260208088837f1ae4071418d9fc23ddc0048fe9071e45cc74b817d1f7e0b04028905906e2492c5b2417d847a463477c813b858e469203fd18f1f7d002603f80091efe05f40bc813b1c6206540c381911f4e3d0c0c68f00827705e47f1813b053e0a8c7e680510892442c80e810303323e9a09dc13b037e373c7d341bfa03e1e8a09dd00320763a7c3ed8fe3060a0d3c0bc82090206442c80c8f43097e3f8c04781bf0275406e41687f0827708fc1828067230a46bc09d44bf897e49240148170a033023c182806703f2062c1ab901d2236111421990e5203646a480c503ba03e1f6e7d381990fb5407e85e8f0103261f6e224901c82fb00247bf90031fc601fc0be8e31249a0f647a187db203e3e9a810c78f23b5407e077821323b61e3c886911b069a473c7809017823e05da3edd00307b23d0c3ed80e501e6039c80d8e9f012a10b480c87b52042184480b47b5842601b43da5017860a452c87280ad0f2e00dc03e47db87b23d0c109806d047e023c182806723b61e3c3c8910d22d61e74875911b22960b641a690f71e02045401d8775078a1f6c74f81e3232204f40538fcd0a0a11bc1f3901720230174304840c8fb7023c033809501fa) (q (ReplayFast.packedGroup 6 0x2bf2110c0411d36010c0048f7d062e404c803835303f60c2c04780670666072c7e3805104463e940f082210fba1f843ec91671056224c14186ab074d088e82c91a506e23bf40f18afc83970d4c185823b246a09f20e3d1731c5d01168c78fc68083010c0048041008a071c0e58e7f055600e46df8dbd07360c1411f80770f1e44348b5911b05b20b541a0839505da49820e5c2ab038e072c11180ff012a0c54182910d2236452c1df83571ed23c6c0fb83d11f1e12e425a8f910c223e120e5c0ff012a0c5481083050122019c8868893223612441ab83d11e35071e15583d903fa07c40f78315060a08fc048806703960efc7478fb3007201dc3c7910d22d6446c8a582d9069a18340e383b90eea1da41e28fb50c221f347d641cb87b20efc07f809503fa07c406081ef062a0c140e58fb300da0f443bb84b51f6a3eb4308878522950f6615584bd062a0c140488067077e13c4065810d07b21dec01c803b1d1e3abc73090f5023e3ac40d191ad23b63acc3c7849711251dee11f83050f260b64048806700ee1e3c3ca910d11261f7c88d914b069a0ee47ec82f10442070c8f7877489e30c5418291db0f1e443488d834d07b2084c0338091112612441e884bf805205da1ecc305248a0bc41ec44bd877e0aac18a809501fe0c140338091039e1e3c449849107a21eec1ec83e7239e13c21f3c0ff22310f6692a8f2687a301b410980e2839f0aac8ed4045808201140048043039e3e041558e7f007201dc3c7910d0fd5088e3c791d1231e3dba0e7cf81055603fc1a9911b21ca1e5c03b8037015901160208043060a02440338009008a03fc084810d0f5a073c7538fa9204e00e40f082ab07b2473c8b280771e8e3c14814878f023e068c8d68893092e40aa0e7c305047e0e3c16c82ab0f25011602080430556011209ec79910ba132a04fce93231a3bc203fce71231a3b12022c04100860c1411f809100ce0024022807f03f61eb404f8ea7007201dc3c78791221a45ac3ce90eb22360b6416a834d0382071c17590f7014e1dd47e98f0508de0f1409e850507ce4044811409f83f61eb4182823f217a3c1408a803b00ee1e3c3c8916b21d60b640e080a9231e3f4a03fc009008601041e0807f23263a9c1788fa880ff01fc7d491cf22323c1203fc305047e0e3c3c982d8808b0c1411f807f1e8e0e3c16c87f922c6474403b8f2f0072011203fc30524a901168c78e708083010c004807f0082382c082809f1e36073c14f82a311723dbc76a8441088e01448c78f831f16112421a90591cfe011423b8f8d1f0a3da40f280a70a0e0f1c3cf883707e1073e04f8f1b0446073a166c6c70ed5088e0608213020a01ac18a8305077e3da40fb8f8f058e22e416680e30eee12d47c88f850c22452c3f88223067d073e109810500d60c541df8f69039e22e476a82cd07a2079420bd1731cfd0b3676a8f69012a39fc0f28926839f0414109806b062a0c1411f809100ce0b047b781cf01c612443d39173229a39fc17582d4839f025473f82eb0112241c0d08ed4813f073c04f83050122019c1df8f6905463dbc2208447231e3e0c7c58435089239fc23b8f851f1a12542e29066813f027c0e7c1f3035f0efc7b4409f813e0efc7b4822106ae40543ee409fa2e639fc1df8f6903ca0d5c76a84bf1f1a105c0d7908b1edd0106020810501fe04246f68e1503c207c4082810d1c7e042470a80cf060a0244033833d04421f644498499092a125c7228e391c86188c3b4906480830c54182806700820efc70a81f1039e0a7c1518e1d231e37b40f0822101221f6404f8892839f01041df8e1503e20c140e78e03042601b418a82cd1bda07848c883d11c3a0b0c49342cd83e2025416683d0844720b436d86ac839f0c54182809100ce07e493783d920f60a7c3d5809f867e1bac3778e45093238fa020c315060a08fc0488067039e0efc04f82130446464425e829f11721dec0f88ee31f360454020908b0352110421a8fb11f561ee47d6477b853e0c148c8806b00ce1dec028879b23660244449849101c600ac49e826104d51e6e182823f0122019c77181150082110422384351f563ebc8d88fac8ef70a7c182809100ce3e6c19f86eb0dde3f747eb8221093243ea25ec213062a163c7cd81f10979163e03582c1124e038c582833f0d7219f225ec21300d60c5425e8f9a84470274111409f877e019c18281cb013e02442c78f270882111c21a8f4d1eae45247a8458f8b1e1f04110458f860a0244033926f20f61eac223843524323eba04fc305047e024403381e11e4e045c93787bd229a0b542208435013e3eac3df8fac89e349bc76241cf860a08fc0488067077e073c8b98e8f03e213c414f88b91cc2045422084471d523abc024926889e30efc8b98e8f03e2084c0358315044612f61e884bd010e249a25ec029042605bc1a691012235104e35b867c8447104c8fa41cf860a024403381cb039e39c4937907b0f56111c21a8eaf092a3aaa0e7c1cb039e0b34111918f0979088e3cd809500d60c54182809109e2085c3d0877b022e163c11187c1a4e21f723d0c2a3231e3f6a3cdd18f0f030a8c7cd44f1860a024403380e3092249c48a344bd85463cba0e7c095039601ac18a83050122019c16683d91e4e0f4487e8217039d0f46182809100ce43fa0e7cf590942125c7a8842f210d) (ReplayFast.packedGroup 6 0x4722026c04d015d063618b86ed095a1b4a0a0c127247104ee106812703a904562bb81d681db0b0c8dd40a786aa0572052c55f0bb5027e0ff835d02b90226304840d087a1452027c121008f08140ea404383aa0764097857c80830b9411e915e80130024020804f1fc2010c71783c1032a3e92021c10500863e940c1818f1e7a088c77e404382f2111c806804701da010c74d404782f2422c7e3823b00ce3df480682a3008e04ec77e407f811e019c18581fb21cd011e0bc908b1f8e023c08a8193008e403c21f900900863a6c0f18477014e1e7c3db87e50efa09040a0404f808205e4004807f031a013c07783c11ed2089c0c3813f1e4e371c7d4404f831a0104044804f1c163da407b83dd1f15013e044807f008205e404f80a5009e121470a404f831a03940208179009e0022052c4470821027e044818d013e385407b8e3e813f45cc1104089831a022404f8e0b217a0b0204fc1af011301fc182804102f2002404f8e0b1daa422c044409f80fe01040048379077e13c41828179014a422c8b981ab013e0f7c0e344f1877e1114052437980120efc0c68009008201fc1bc80ed060a05e4052908b09e23a4c15181aa89e301fc8b980a4835f01fc00483bf027602920c6c041031a06bc27881951ed113c60d7818d008213c4020807f031a06bc0ca813f1f51163e2fc90de89e306548e144bd8c5a18cc38a422783220654771413f855604fa0c6c07f008205e40c682271c1638542088485814a060c6e38e02882f0d7489644119c2a063c6fc43dd888a06647c642278012041403f804102f2089c027c04f058e442a09fc305027d089e1138f69031e3b52113c17921160c148b991f5044e4644778818f1f35089e730818f1d1d063603f8305047e010400483dd044e111c0c64227844e382c1df80a4844f089c76a844503263e321efc19320510f76004807f060a08fc1ee83df031b063470540a5860a08fc052418d877e063471a43df827600221eec00900fe08fc033804102f20de41ee8e0b1bf2064c720810924b6390c1df81fd092e067c71a43dd8012010403f830502f2422c1ee8ed501133dbc1518089082d0f76004804100fe089e0bc908b22e60efc18281ab038e027c75382271fa5027e11f82a3013d0de618281791c7e3c2c8458fd7054602248b98eae80ff010403f8e2706f206547d143d987be0f7438a4379808205e403f8e27030e3ccc0c88ef9023e05f6103817080ff010403f817d1f4603dc7fb844503323fe203fc009008205e48458fbf047a3ddc03f817d1f4607c40cc81831ff23ccc2198445023e3fcc7fb8069092a067c7f48249842605c20cfc091060e0e3c8b6417d801201040bc807f21163efc7bb90bd1d2e05f4492407f80823be403f818f1f4501fe004804102f2422c7df8ef91eee08f403f8e97231a249203fc17900870b1c84f404180120104021807f1c5e03bc1e08fa4816b43b413f407f808601040d78fa501d2067a021c041001201fc077804307823da2021c04100fe039c07780b90086002405a82491d1d0bc6155911a849309241df8ea684930aac09f40b58082039488c804100fe010c004824905560c5404a80f301de08fc05a80b901ca019c1df8ee31f5e045401d91f104261ed44718fb51f5a18448a587e90ef20f1c7d5805723950926020807f01de010c11f80b9001206bc7d48ee3071e00ec16c87f922c6463c7cd82a500f906be1e0800880ff0104021800900fe382c1248f8122e639fc07481ae84930924160ce7f01da111c7c54249a31e3dbc1a982a324ed01fe00483bb00fd088611080e901ee3aba110ce8f01da3eba054c445036901fe054807f008608fc02080b9014a08847d480f715f1088e16388b8844308fc05c80e5071e0b643fc87fb22ce20a43f5829f11721e8a054c07f0012010c11f8041017204ec052c2491c6901fe021823f008202d405c80e500120294110807f04461fdc7828fa9022a03dc813918f1fa6013411f8067008e02a43d980af0eea1214811842f078e4092111c223022a44c475380e91f51088e77180e91cc101fe021823f0012010405c80a5044245cc03f81a5211606ac0e3811522620a8c7e941ab827e3c1475380891fa504fe11f813e80ff06ac03f80ed15f1088671a83791bf101fe11f91b500fd06ae75391b51ce1029605281ab23ea463c0e381df0f01071e1518ef08357029414f823f0356071c1108ded1d4e41641518051013d088614f918f04420a8c70e4221809a41620e3c23f044245cc75381c71ce1088611f8e351c06071e1c790f9230e0b62052c1c7047e04fc05241c7838e06ac8b991931d4d071e11f8e35027f0e3c1a988d105b1029678281df1f51011635f876a808301040048043038e01147be82ab014a3a6c1df8fa503e20bc2052c2ab1efa03fc09f80ac808b071c0208f7d1b9a010c0048325200e0c2c0fd82ab06a649540e58f3d008a3a6c01c80770f1e1e44923910d0f3a09f40088221014a073482a80a6844307848cf8fa4808b0c2c1558353008a072e11d91d121da09f20e3c009077600240208e2f020a3df4047804300ce401c18581fb038e0a7c22084472012403421a900b078e12548a39141083618447f19012838f010471781c7001201040218f7d200e08840e58fc7211601441608e9b06a604141118fa503c2104479e858f02d6))) (q (ReplayFast.packedGroup 6 0x3f322b5c7250e2e034c04d8095013200ac04b82610cfe177c2f9829d001227a434a80a31062417482a88990ad627e451283ed0c0127a64f589e720ba13bc4f450559cd60d5c73c503b86aa1fba7d5c8670a111c1e433870692a324cc4b687170ea23eac4a889d9139a233c7fe887713aa071484689d092a33eac4a8899692af161c474495192da3eac38b875112a21a4c3aa882106823ff44ab8395038a26824abcffd12da3eac38b875112a21a4c45888d70e4a255c0e2903a92af3ff44b68fab0e2e1d444a886931162235c39289572077282c81bc53d0e89255e1ce839b1ffa25b47d589570e2e1d444a88693119e21dc2de80d501a2026c04c908d144216cc3b7902d8e1219fa4abc7170ea2254434988cf10ee0d0439285bd12ae3ff48168a271fae423450a502d8ea21a4c46788a90682035406882d10bc61fbc7fc866b0736071434b8fdd205716cc3b849578ea21a4c467809b012e280416885e31ff21e1c0e284eb0b0627e24a8c34106fa40a451d89570caa25424abcffd136a0df41a0868905a23fe40e2865512ad28ee4fe8a3b1ffa1a241688a25038a3fe2814c09b013209844d550278d2e1d727d5c96d0a8612fc7d590269e831d4434492611e81409e38b8751131626ac39286930d55409646b87449f57150c38b87511f561d54410898b0136026413085bd0e2e03440638095136a3d061a082d10fde0e641aa8e6d1e8207840f18f231d8206b411b4fab813602641308faaa047021c0dc4f1189aa122a4bdc09b01321a44343897b04c225fa769ce8b1da60e3c78850219db207847294f11812a025c7888ed2a03f252412d89aaa03b026c04a901989b6122a80ac5e30c053b4674582d11da1404e04d80970b4a1602768c0d301a2026c04b8a270b0216941dc89db1da53a2e04c8ed11d1607840f18edc9d173b4404a80991cae077c7454fd79fae24f24f5c09b01321a2434989eaa02313bc2854ffd8136025c7fe500f9266242c09b8996a01b13b429d850aa0171cc40ac853b026e14bc854850a9ffb13e42c14f119ffa0d7475c8f1103ca39aa804c5870edd401e30d8714a007161c45d4ffd812a025c7b18ecf03ca39e27fdc8c90f161b82740ca4b146a03540638095012e27cc2748e809ff31d4404c8097073236e49304ff78d120b441cc866b1fe722bc40e48c391862322740c4c301463a027f4c8c91ecb226c3004ed1812a026404b8e7b1eca07947684fe1915e19aa4edc9db073a29227eeca31073a2752160c49b05811e4e3c9866a9fb7455c3ae4fd981360264341868d0d1627ae4f6826113d53f5e0e28a269f5725b434489b49ecf026c04c84129dc33b84521868f12fd3b86341868913011fbe3a887ee947b28f43458685148528f651d868314793b4e04a80971d1b3a3476944bf81a212fa746cfab1dc2078c7464ed39da63d9a7e9c68d11c93f36410839493b3026c04c86890d2627644ed4fc78b0e0e744744fbf8b1a15ba4ecc26113b11e363c6850a9f6b1e2c46447cf8f9e14227d9c74f11613ec635b86f09f5f1c5c3a288d71f5b225c45886ff0c053b4e76981e51cf93eae0ef81e11cb53a460f18e909f530c6412582969f4b43bc0ae4fa38626090c15b82968fdf1a2416887ee84a3094412987149f37024417e91849f23090c15c82969f1f16e406584e89f1b126c1e6841f1f0b485422b4f838ba216e27c0c10d09d13dfe24f83cd0c22107a7bec61108393dde08b883c9edf024c24e88929ed30c2c1019146831306240b14f598b7e167a7a8c7270eb93d360848f478412038a7a1c1091e67082c0714f2f8622208a793c10300a2442a78dc68b1c8123ce47988d49e0b1c943a24efd88e611c472e4ef98f1623720d5c1ab08313bc673281891c993b8e8c4856e9dab042c07e8e62844f1254113841c9d6722444724eb181320c6c0714eaf8226045c727483d80ca20f2755c05d00693aa639e87149d4f033c06687690da93a8617e823d05ca0b5274dc20d024e05da74bc1f3224a058a749c31305760cfa747c55f0bad39c610c85c89c8b0d5479a4e418bc2180a71fc4ed0a6e142a71cc6171c6b228444a4e1589da3852717c5e122a5389e2e48e1d912223f270ac5370ebe142c43188f882a304840ea414b82a200740a54e0b8d361d72701c3fd0a3537e627c90c29bdb13e42894dcf8c02371e44c88ac9b7f23243c586e69b7b16342e44da789f214526d2c71f0e892c1626a8aff8466177223ec59908f92bf61fe851895f3218444b86010e06142249dc5510a29249e27c8518924b13e4204851891a3100c28d48b9810e06ea453c8c9115e19ba3fec5510a251fde204860a8fcb142c3e7c86711c91f2e2f686788f8311842be47bf8faa23923dcc58d0ae11ede26187b38d1a11ea3d8c5f10bde00d23d6c4f90af91e8e85286f08f43083c0ea479f89ce1762360c6c101c51e7636086bf046a038a3cdc20f00851e4e45788c88f0312ec3bdc5510ba91dde09681d48d57462c3a2463381260234261847a8c5b13bc2b94577863645f2278c067108245048729147001a09fa242c093093e224a208c09501fa038a1efc01d04cd0f7630b88a70f610ea61c783a886f303cc07380f11d410b061e682418836089e910807a8447081408a42218416042c91641d780ca14ac475907d02c9071e2f98678835f00fc20d81aba442) (q (ReplayFast.packedGroup 6 0x5261aa8fba811721ac297402d9e960d4c79c4009897e022c00482cf0c9600b44ba81490e92248c244897e829324b404d80290036025c2a98561029225cc48384ed026e05648058eb91d8a161c2b4858112ed122633084bf01aa034c06887350e6625f436c83b9130a1a9c1ce8f4b06ae3fba016c64b097e034c0688099005a24fc49e82d10aba1d2439983b912820e74244402d8c9612fc06a80d301a2025c0168567038a15743a4873312460ee42dd8933102a0b4450a85971491205604c80971ee60d4c7bd402d897e00b440a82d1122624fe4c589238136026481649138136025c5138a151ffa16042c18a010b0e13ac385900b0e92158448d402d873a244c016809b012e404c2c085831442281c2c384eb0e16402c3a485611245244e7fe855320d23f72016c39b0c9600b40148fdd0a061ccc4b787490ba21dba40ac64b068212fc06980d101320e4c40d886309120ee439990130e92282c2a9856113f2244c2b5c137201912267ef83571e750b3e004808b0ad6260c49f8f11097e034c068809b012a0264015809713e6028c16782d1148e09842448a2b038a4154735829d06aa17cc73e86810d860ee2244ca3f13e6034c0688095005a006c7fe9013140a10341dc8a4f07da0e7475242cf897e034c06880950132025c73d8e6d038a0d545158e9920260ee2004c08b068215ac25f809b01320b3c4c180091ffa28ac24489f3102a291c16884511e7a373481d48158ad60b3c045800909123ff45158983127e27cc25f80d301a2025404b80a3038a39ac74083551ece0ee473e4489813602541fe848c801315ac167898301160d043a88a050e3620540048a4b0d1e23244578967148e0b4424487ef149e0e6c4b88a410e721db434b866b0bc618fc51f49718e5e179482e49678136026433f85df0be641743978a408013002449bc09b012a135c24549358e72431240ac09b012e13ac27785831455122638d847386820e743f740098ad60b3c04584bf01aa034c063802b001213a4322865b0ca20a742394009897e15ac04582cf130628d449a80091496196c328847392ce27cc5028983005a006c0158a3f081a09ac1f6825b091100264f98a050e36026c04a802d0036026404b84c3102a291c0048261147e10341f68472902b0d0440a493581a600ac14a864d0539205616887ef06aa3cfa239c47306ae3fc2244cf2d06ae3ef2167c8150912192c04584bf059e3ff449a8936859f122449b88150912192c04584bf059e24d606a80d1012e282c2d98934859f12fc16748158912022c25f89711ffa0b3e167881492e3122404584bf12e21d242ab8815902a25d24bdc27907b925e62f0871920b925c63998a0b141e163451047838ac61d22239c4731ce611c4737447388e611d47a74489811612fc06a80d301a200ac04b84890b661e0c39a8733053a0ee44b8893312f20e747ee81c5128125e67a483571fd925c64b88a230b2228c24b8c5890b2e28e24b7c02900363b4c0a781470ab606e422085128f071d242ab878292a30f348834935838a24ce78f83571ef11e0e25f808b091220543c1464b81a600ac14a864b05391e0e06a80d10b660d0404b8979125a25cc4bb81c509de16242b78f1f06aa3f34440448981161d4425f809b012e3ff416787490a6a16042c38489102a25e44b989710f061c6c4bd890389861e9240ac74901a600a400d802b0cba158c329829504d60524807901f1dd60d5c75e448981360254221843d09111e0e32b8980859f0354068809b012e1c2c39985b90b09022e2b5809b012e25bc49989d712a227547fe89cd13a2022c2c3858081171d444ec871b11ca219c481809b012a022c04b853709da269410c85090a1601240998935043a04d40f281df1d1639fc1c382cf079220543c1495192a224d24d2ceb30b9125460e289d70ace25bc4ec875101aa034404b85b313a242342c4887f1b862392499c56b13ba25bc499893512de25444d0c733131715743a4495193be07142b380d501a2025404b89d10b76165c74280a31e22272a499c93501aa034404d80290036026404b89d51ffa404c2c085830e161c3c3a485611f06052433f8ed08ad7262c25f896d0ad63ff449989511341255e11981b492a30d0438b875101a602540158097038a255c3aa8ff9104227a41ca82e705d60d4c1aa8f151e26254478b49578a0a026c04a86950d2627ac814848d081228ea4a8c2b7052915ae4b68951097e24cc38b856b12ae27ec168868906821fbc7fc839d038a281c80989f892af0b4434483410e2e0254014801b01321fbc7fc895706aa39b40f081e31e463b04119814892af1c5c06880c7012a026450785391e8115ae4a889a512da12fc49987170ea2026c04a8099012e15ac50082611e2227f44f3869301461d5441089e9038a27e480985811f8e281a2b5c96d097e24cc38b87510136025404b856b160a27b434a80a30eaa20844f48fd72026160452489db12ad2c163928717203a3b8445888d70e8a14d42a38b05123515ae4b684bf12663c442b549e9868239ac1aa83948ad70d0439287170ea2034c04d8095013200ac04b867d0cfe1a5c38785df0be6160c4f4829d0ad61a5405190550d6e233c0e28fdd1462411c3ae4f11813602547884a258b0e1a5c3b8456b86821c5c3a88095012e15ac4f68fd71dc2028c735875506aa) (ReplayFast.packedGroup 6 0x1944734e8b8c3e3a2a08ac21102291f9e18c87e69fdb0f5428c4fdf834e41fa7eec61113f93f5e38185729f9b130c2e34fc78e9623227ded05105e93eee39187449f370ebc4ec4f7b917e1b8a7bcc25b0d2639027bbc31305353dae017801d04d901e603c8001001e06aa482c2ab030e2412486c357142a2432796c241050120161e3803f05560d5c796878f1072443420d80c3050500ee1ab81870556044c01d880502ba02fc05b828321da01da402c03b05561f0c83d90e50f2a0a0c05c88049e9f43bc8e44f4b8e260dda7a0c2b721a53cfe0ba901703753cf608080b09e770b948de4f3989660c7433a86d293fb09044fe4f2d830e01f2791c23b054609f22dbc4b9042e1da42db49d1847e2742748c059029d36467488d910d1a1a2c67c4d919d2236443488cfe9d231a0c343868519f538f671e8e911ed53c7e39687230e5236726f8c1931be12ad65758ab507da2b1278bc5c5099503ee11d830b04f9013607d804c9e2b0b0c304824504d53c4e27c857e9e0308440a84ed38e2a0f5c2fa80349da31c7c824875a9d8b0f2423884529d83092c8264ebb86160d4c88f457b825e15ec8644eb9832a03bc03b4eb3896215e42db4ea58bee117c33c4e9995f62c2412d8b1e8da3026c036836f06ce430438a83e300691b3e36780e10da138e62f08f1b0d3a38e2745c7090e1e0af48608313052d015e02b80ac9bfb37f40c38ec89d0b14ec29f85411a413a0e34886009d0313a422549f38c2227ca73fc4ef0a1139f675985cc9cf7173c2b385b29cdf15e48644e6d83e603d441e4e6ba33a46bc7cd40e983ca03a47804e498a061c5271ec1e503be3a0a70bc2011c0314ac0af4df7812208fc3bc4dcd81ae008c0ea4b058e1e1462523c35d11b528ee11f915a94230c148a541cb854a072a4bec013083d25a641f914120f6451c005815e92cb178c342860292bb211c3f4494f8bc2180248ec30b23f500e601c911492331eec0ae49178e3e1d6a48ac4610cf1243e1e6845291ff07e47bb4241802a001412048739c7e1724099854d843206c2030c54d0aae153403080230032158c0a64061929e153429a806f00d623fc2b1865d0cae194c3248911121e246448e891709da1784345850b10ca226c78d8601009601844398df691ff15344ae803b0ac601864a7865d120a0aac48789150a9a25a447f80f30a6a018432e86570ca619248e48911120a247448b89190f1e13b415884c10bc21cb478d8895113a21ac45088910a5e185c2e486a103e6224a4aec54d01b6035c037806b0ac61974329864910e638b451885b890e7253c48280db01ae01ac00c802512fa0a8c50a85b910e5256e036806b1609253e01181790032253c4ad814d142a036c06b80c90b7208dc0368a4b148d256e2ab854c92b31e3c41c841892a71a2c4d2494f8cba05e4515454d8cba38042a6494b89da14222a6c54d12d201c4037806d00d639247ae8fff206a0aac25d807100d625644a985270896195c329864907ca25944ad895d09861a2c2f0894b0c020ff444e8fab129d15364b484bb00e201ac2a6865d12b2254c29b894f0896195c1fe89650986252a2a6ce011b9a25a43a0807100de01b40358023003228440db814f0a0a28ec7168ff51e6e03cc24a854c94770a7c0358019004a194c15582a310e709b471141af878e06ba2a6c5230a9a21cc5034a1785420a947194a119336242429f89a292fb24144be890c939f01c4036806b1c9238242918e3c92d328ec038806f00da01ac70089691c9238247168e3d06ae148c85d89ce92d328ec3a48a3b1c021ccc39a806d00e2036c06c806f0cae25a436b82ab1ffe3fd479b90010a46284450e869d142d25a639987350e3a197432b865312d225944ae895b0d3a1a2c84a4e0181b6035c7004dcd9b9a036c06b806d030e066c7ae8e018e921ccc2dc4dcd81b6035c036806b0e921ccc2dc8e4903163822582ca4b160a063c6e1c1831be12c160368a4b00d6293e700817f1be5292e0ca8191030e3aea524c28521e60592523c06d00d638240c18e169483035c06482369477290406b8a3b01b616e4036806b08863d6c0c38e46948328ec06d80d901ae290430686570886158c36b891d0b72248434e903c9483158c3248918947f01c4037806d1eaa0d5c7fa497d84f224624bbc97d121125ae4bb896a9477158c32e8a31942a28ae4c3890906f62512513c06f144e0acc1588fb8944f01bc0358e25055a3862444c86b11112856037806d075e0dc2505c2bb2216007c14a4a078f2a20fc8f484189403061c92949fd8f0a09fa4fcc23b13e70c3413f49ed898e27ae8b8885893d317cc34049e78c563e424efc31f241527761ea846693b707d487e49d98e761db2075c30301d6451a4ebc56903a1045e0fc811702c927561f1871493a30c1414249cd846a13742ec49cb896619c41f18468932316944994985919222bc3344983915e21f24bfca95163e04dc61c497d925e04dc4ca4977934e096c4a2497580da05c401480e292e701bc14b802b01c525c646b88970c0125be35e89678e721daa4a0c7210e8924fe2ab90c2927b178c30049338e760ebc3b7492d88c21232491c6950146244e464885108fd241e2c6856c8b33166423c481587ee101c01a464b8aaa369a25fc0570165122644c88c0859f156c3a440b5816a01ea004c0091321))))) (q (q (q (ReplayFast.packedGroup 6 0x355a967c5e30cd14b363a5874d1a714b2e2af922aa4fb49f446752c98e52460c3ad5297a52e0be2963c7290e56327a771c7290b2e13cc771875aa58b033c2dd52c38ac21d228abd1571ea14b0647b875ca57f16a43b8523389aa48ca95ec4ef09e6344a95dc69923154ae626e84cf01c5260e4c1904ea3d347a45ff52b78a7a342a95ac1330a294ace42684548ae319a44c185709a9f14e46a75183a30614ba958c7050add45468a88b62a55f0dfc54d52ad8a7a150c5e552ab81162352954c3e50a354a9e0c785c8a54b1a6c8c54bed8d261a145f6518b8d261c6445888cf231622fc45486e305ca4a62735c2fd1cd54a8e2a3853915994876279921d0add166e3d588830b354a8639484f30b2e3b8c858529f91323c6a713ce272161405634d875b22aa405273ec4c31cf935062c685911a814a766b9908d1abd4a6e2c6859115954a662f1866aa52f200444f529584b629827f0c8c90bc63f82949c56320d14a4613c8616a51f42b425c9084a43b487429751f3899a47ca946c9830cd146a6019850297c746a45f1528b87b2108a944c71923154a1e06785b8a50b038418e902a82e704ac0b95283918e171a940c7390ed905ee0bd85c8a4ff0ca4371527d90ee15ba93dc591221d231e44888c6a4f31a74371527787fe121a923c8b111ee1d6a8d5c74b0e9a3682673c4b108d12f4691a8ef9128120ce25d85870b8d1dd63ba883307e52efe5df86950d0e2f425dfcce70d122efa7dfd1ab248e2eaa3e7c6fd0f9d3aa62f58ea899e713bc7df4bdd97ba1a1c3448bc097bb33cc34a8bdca4e71a3c355527186520bca936c72118fd49ae2558459090d49a625885b8a4cf05c41b852658bca1a6433552638e9e1d3462d52618e4a1c8c5fc525d8d1e2eaa92ad25518c2162462952558b221634622525387360f0a926d24d15261504623524d8a9214f4547524b8432492619283c2a48f1a546155245897241b2920c0cf0b6545968b2848ca46f0f542344bc5978a1a1c3448683178d44d6032913499ff33fc344868317dd340668086870d122f22680cbed0d2a34028bfc73d22fd48d634e86e0a463164429e8ed0a44f091c133447b8986028c23d4cff9b3e1a3c5f64beb8b2242fa5e2cbc519fe1a545f55221843a26925e2c68d0d1e2f1290ec86f10f5486e279856ca43313e449f52158e7a482e2fa8714a40b03fc05651b18b2e16346a64dcf8bc6373c8d85057a0ae1d12355c7170d553b4e39e8ed2915b0d4c45688a50c2d480627c805d23eb016428c5091a1223692871d1b121c647928f8c69311613eae7d5889ca3df13bc8f6c4ed1a8540fe81f8744a3d30dfc54a51e78432176a8f2c6a70e4e1d6a8f1c3ed15f1477e5ac837d17fd276e07b89daa3a7028c0f651d1826e2a7a505c1051415464e8c9889ca39f16443ad51cb8d0a1a245d351c78a8631928e1c73d06ed1f3e38d87cea37b0ce4378508189b61762055c0ab210146e6399876aa36f015405951b58466175a4eac3e113a946ce0de857e9a8f14e42a18d46a3531a148d451b18bca1a9c33451ab8d121a1c5ce4cf98966038a5f1cbe30d261a445e24be397c61a5467c51a98d121a1c5e151a18eaa028c3eb81eca33f414417b519d814611f28cdc4a70ba9466682b8da4a327219c2865191894e12cc378518d8b22269259ac5391669462e3a685e30d0a46268398602930b1d342f186851309461e24084a70a2613ec27c846ca07f235c43c903ea2fb156428951718e52165c8ac516d953e0dfc604516588da129c2474fed813600d40a38feca2bf1724847d08f0e89454e38b871918e9013e02785d6a2a30e0454f514b887a17528a4c2a30c2d3f5e433889c914f229c37a86f70cde15ce4c18572914f233c45388771fad44c639d8372a24b1ce431d51218d3a23120eec20d03b9447e2f0868b1fd1446645588bf0dc1443e393869d0eb534d678d86e30542185a696cd2d1a69441634e864918f134b634e8d2ca2070c2c5004d2f8d361a9c69751018d361a9c63d50ff86fa2ff26a4c5971a913cfe79f81b8a1fb2d341be8bf2a1f30e045ae50f78d3234ca87ac8b7115a19ba878cda50e8a1c8c62950ed90ce237c6d250eb82a614ba873c4d50aba175286fc3d10369435e38b871b18813d4634e8f50a1a70ffc3054e9780ca3a5a453c74d114d433e3a588b111ae3692862c68b0ea942f63418d94a16f0df454350a984320f0a843c42d0c76197a842c7330edd420e1ce8e14957314f455c508189b21004247506f873a2334833d19b0eb9413682681d4a0ab367c3458d92a09b08141e150498ea21d3460c503d8a8614dc628503b8e961d34642502d8a86151454e5029a05231c43418c72a0531a2c3428c8093db03cc4f6408980ba02220cfc1fb033d281e0798a0694030aac50040eb811a03aa80fc0f9221d3da60338f689f1f12ac7c74f59892e3d62113c0f3044d075e10081d687530c1c1d4500f85fe474a3c4c0f30f11402e07890829bef019c6fb4a0b8626282a4ebc1fd13ad3df62518f7c9e9b0c547a6500189da402a7c1c20b1f0503b608680ec814f07fc05346338d1a18ca169c30705a53fe607b91209fe303d48674fef893e42da47ac49b11e923c610188f091db0c2447648eb80d223aa78ac05d1e293b162498ec49d6708447594e6f842239ba4efc21313bd3a4e0828e9291cf) (q (ReplayFast.packedGroup 6 0x12544cdc523069d2656083806b042e48b24c6c0990632038a4c3c49b079a1062129c2e105ba094c33c492f824e39ba490c20124a1120e08084a7090602bc0108466923f17b433d403b8d6e19ea016c02d132a266c49089870e62244401d89a300da01ac2ac81b920d208644de853d06fa251432d89b700e201ac32686550e8a26b44d388d711be1a2c2f0889711222904300402d9242261c4cd8911007600b44d1891f0a6e1cc4037806d00d60df43a2894511ae237c32686550cb6225c4308891135a269c4db8e3f1e3604cc12b81b1059208641df90090b91248650a803a923f4a4c4de49118076244450a8986922300ec518890906fe19744de435b81e201ea0a6c7952391018610c915e8077266c030803b01b6035c2dc89a3138a16441ad89c50a6a05321adc06f00da3cda0a6c59111e50186030835b02f22872030c35b02f200ec4d1802300320534030855714990d6e1ad806180c226f21adc35b0076268c2b18a4c86b7247c4d1403b81b6035c2dc802d134601b4035835b036e00ec4888921123f247c9ad8060924314fc6fe49118e92286201dc06d00d606dc01d89110a9237f201dc06d00d606dc038806f0a7a37f4490935b139e40d47ff8f5d1d964d7c01d45998d1a16621adc0230032053c4cd835b1412036c06b85b900c2268c4de853d125e267c06b802321923e540e2898c86b713e406d80d70b720d6a520ca410b993d2608984f70a5d3d16251823b11c13cd622686789e631c2c2bf4dd5838a423251fc5591b4d21ce33086d2805b268c385899b005a161c2c4899f06b737342bf402da6c21cec4c3935d134601c4037806d005a0d6c7fa8fe71e610d6e4d1935d26c200b439d8987133614f41ad806f00da13b4293899526ae3cd21add35d1346266c29e93610e7226b439d89871282237c44888d510d6235c430806d00d64284484835b10e626521adc99b0e3a4d744d1853d26c21ce44d6873b130e250446a886b21422424297802d00de15647ff876706aa3faa016c73b130e1ce44d6899b0a7a1c5c38e806d147e18443a288d5005a0d5c7af876506a63d22016c739135a183c308873b130e1c743b18767005a149c1ae835b1baa1e1a016c7670ec61ce44d686110e76261c037806d005928fe39d898700e201b451f876706ae0d4c7a253619346266c4e2859101b6035c2dc935d0a7a01bc03688f31e6f0e6c79b8371130d4d5e2ac9356a6bf1844768535d934626f44cd80610e6616444e24fe78ece0d547f34a4187ca12ec2254a1d9482256a504c9a3143a16442c68a08a6b724842c88910949b29342c88a189e6f01bc036835506a63cda9acc5e10d2241cc741535786fe24229a6c55926994d56388870906ed186671a8618a6a710f428c478d8f1a1d129a8c86112954d3e2b190ba9a6b178434588f711f223ec44b88a50f1634d29a6c4031bd94d2e10b83b884a30c7412882dea69318dc6a14e398e4e38e280fc303203d0ea60fd83a8a01f0d5c80752cf8d0a4b3a94cc685253124f6342893c99971d2c66553478e6e4b0a91dc74f2475470618791c092a71c644a9511d80ca44724b4c06512d1281e1a980fa91c318441d189f283570604503907b11c2004c00181aaa3e31c648f84e1d8b8e38748584fad8e323eb29a2d3310edd4d0e2a885d6a6831ce4366876ca67f1ccc961533d8b56176299dc10b22e94ce611a9330a66f155428a46c18d7e1b0299ac4590af94cce18b8f42a6630ecc1d880e2a65f15548da532d8b4a1762479c8f31b494cae546838116a14ca62c688baa64f037406f86d4a64b19ec3f3863aa6474c2419f5321812a026c246531f812e026c2c1531d82d20dda386c70b0e1a04c298dcea30b054c66388870906e94b4638f92d0a62f18d438a53158b0e175a78fc4f909fa432251bd1b1146e359a55dcf1f15754c4e2c887a499c7152467142f385a20bca988c409091d4bfe3a88c1e99971d3c3a88ccaa00b0fec27d85189f931ad433d4ea381364bfa74ece9d200a3a8c1758fce9d3b3f2417282ef1d393f2674a82e71f914c3e25585b8a61b0c44170530b8b721602984c311062e19ea983c31105b94c161688392a60708340b85301848a0b8a703c37b180d37f66fe819102fe381a1efc02f07bd4bfe1ea8034a5fb4ba45d752fb87c2119a124c37704920dca97cc70f0c154b1606592c4a5ef1a5c33d52d19e3e4b428b4c30722d14bd618f8296a4d349a42c15169871e45a2979c3230db123fe29588fea57b0e3c53151ed99ce160a68dd2bd23da346a978c73d25c61c52663cccf0b22331a977c37725db04ac38a52eba5c60dca974cc1d05a2320a973c67f0d760b72971c34725c54b9610a81b8a5c70d2401a4d4386420a5a51bc5911a8528be3af8d42943b28dc517858914394a6e389837295b72a442cb8a8e959b4a6c56d859715992b86570858915b14b661a5871480f301a403c45b78b6e4b62970c73725bd048e09181250e294b1e38f92c6a5bf0d241b952dd841616e296dcc0906fa2d8a96cc21506e14b5e11f819e9a1f14042bf4acb8d1a1aaa55dc7211ab1103655d85390a8e2b2a013c019004e01ac038840d08952b4e27f846895872b0c29c854715a5341e2a08ac495772aec2a08d0697972f2c29c854714ed2f2e5e5854114e92b0e687854115854b56277927ca5a71c2c86152d18e4e) (ReplayFast.packedGroup 6 0x12548f588b3108a450442a841b139e0f1400a83c708de010472e51eb8962026c03781ef06061b7c07c84950d5a1ac4330875723d6106c8a08859139e132c23785bd19ce3acc0188e4f03f607c40fc8e5b1ca2393418f836901c608bc0b751eb878a41c42bc8e4f03f607c480dce5b077a3942357c7570b710106258809b06061b7c24a937919ce15e42ba86611c9e02240fd81f103f2394c72d8e511c9a010472a861105421ab480d827e808301b40f786df01f20c7c1b480e3020637ac15991dd00824d6c72b447d879a39841e38e5d000e003c1e283030dbe03e424a80690f5e46148f5885d105a46bc237847d0d5a1abc30686111caa508c73393790aea022472994279d4250963f38e56a84703e436f84cb060616fc3ac8e651cb610fc18f8deb1f2227141578e5288fb0f341e38dab1b5a1a1c23e54219cb2477618180f9053e3f7472a86df0572394c01e91dd00f5507e14f82bf058a39547a28e52a6c71f6407b908b02f206a473285c504490e8e2208e5d086a111c72f93630c220f1c1d18091061a184447684a3053e0d3491c8e51088239741e38067088e11247318e65083603dc8a08859228e2d940fb81f11e165076733892f1c9d506e30883c70946107a803c49901e60acc36f813d23b518863109006a833054428a541781c61b0402284ab0de150561a087eea82729cc5848137173d3c2e2388f0b08ea398a238c47708e23982a08c301138927ae07989eb20114d2625b93490c6e00cc211540f83e6148c0b14f17892a3c5a089c11322395036029814ea81711c480486652813215c4238454a80f0d34476540580b6053a804c4712011500e2529116a80320f44b480130831474611585d69dc747445944dc3838a3b8a527c7191161292e5258dc3149d4ff611983c2932f4ff44cb4a0f8ea21d344f249fb93f614e42a18a0e93f727d429e89fa8b9b130c2e653ff8b6624ca9fec539133939d60e28e749db738f476d53fb8aa248aa9fcc40926414c2e2a888d093c31d3c3a889e0a51b006c015826ea0431144343928d0ad93d8606a80d10136025c98549858e3226124f4c09b013227a2743d0211d99078e7438f6103c63b624a8c49b12a1070e279856e838307040e19106a7ef0ffc9904e8983c63a229fac0d3018e0cfa9f9c09b013219fa9f8d14108354fbe019803106952c162048b050fed482e39c920aa7db00c427f93eb8b064da42be53e98132026c13053e78a6a41a29f2cfa91d1619ea9f1c37d17f54f8634586e2a7bf170c0fb8224a7b34f6462053dd8b0e3b428e6d1cd203d4f6e259857ca7b30fb461753d797ee0df45a853d58af241b2140c23b054a0a029e9cb5718c6096c5d250e9a1d218027f4c5e11fd14f4607991c4a1b705bc017829c95cf151c5674ae189c608c42ee4acd959a2b84573466d81f2436a2b9c57108a219b438185728ae31a1c2288570a79f0b441cc53cd8e561d2c1ce8fdaa79717cc33d52918e5e4a429e4c5f30d8619ea9e3c25b12c94f161f0857508d94f0e1b9837704264bbc0b853c1875e0dca9dfc4f90a2a4ef62c18f010af92be657c9024a777014c05953b98ea21aaa9dbc6c31f354ed62048512a66712e499953b3897212c40e34ed3a5c63b4a9d8cba9182e0b4463c432da6ea0abc19649d99e6e0ebc4ec83c3045e1b0248bc58d122d424e39185892125460e394918321614ebe27687290ebe164429b9182a75b016c28953ab873a0d041c94fc98be63f229d4c6eb1e714e9e09081250afd4e9634e872721294e8e26d8486a7431ad40e3539f81320c7499d539d83ca077c73c539b9aae2bc429d8d30a5371c2c94d5399863e0a527eec4a31fb94e5e36786d309721dba9cac31d05bd229e3a688a6a727175408585d6a7231c6c4584ecf9d9e395276dce651dae07847734ecf9d9e078476d538f9cba395472f84a304760f1c470538d84b631d29c5cbff04b62e629c4c0e300560a529bac03d26e94e1e01e91c8a70b00bc8205383805e051a9c0c4390bb94df62f6937ca6ff048c0a3537da61248ba9bdc1510b054de625889dca6ef189414b432da39a0cb29bac2af00ed4dce1e6849b083542a61cd90a8a6e3177c33f536f8aaa06ea9b6c12b02ed48de2539236a6d70d041ca5369842207529b3c21502e9370e0c782191496370a9b2c36907854d8e24c84a31d59436e18190db203d4d8672c8e5304be395a9afc1f3243e057286ec09105fa0b9486e4f2986a63ca29aeca93151e164454f5239a472007482c535b84960c6414a5303824e4c0a9abc4af07b6108a93ac4f108364946007801522b548fe7458fa30c1548b61ea8ce6a453129424c85c6a3b31294359519b8dc23b14967519188c2160a8aac5a50afd449e190829aa233084c0ba50ed8b46466c2be50ab8b12172281ac05d247e09ba804c49309913ffe02e826e9feb13b429c90ed0a153fae3458fe78e323ebc37d86f923110f8e387857f0b060f8c6734fe18962119a1c2c353140e49d41c24f959c720d4c5bb4f5f851a0dc235cd1910d7219e27aec6b90cf53cde1148ecb875a0f0a5bbcf5122aa3c6a526c69b0e9a1c5c461871f0d3617943a68717054e185c45888a2948344643344a3180ba3a8a50ed0ab0add286638c8fe0942b1a345bb4a09840a025c0859126939f03e491449c580c64762178c35705e1268e250834e933f))) (q (ReplayFast.packedGroup 6 0x6c441381bb02f2043473180e5288e109472f913b10861e648ed938723920a7c1558e53006e3954a24c6092479511e0868e630212394407280cf0196397477e91c50f1e1e64417885d1d8a131c2b385bd0b8616cc733524f83ea0c04449447d86d2396c190836706de209c0b4816b00da0d3404d84b301c603949278e65034e3944a22847d1cad51160fa8091060e1eac414912d2887075472754418cea0b7a975c091060e451a927c0e50966026c039832102f214d40dd81091cb20c0415991d50f2e202c19886db0c4a3ce43698f911fab19849b0482782d601b40bc834d092239bc6f588272882493c72f849b09463f547308e691caa026c19080e2a49f493c4e5c42d1cc5209e7378deb0176030c0bc834d104e398c24a84930932397c7308e69084a4d5c72e860d0c6e471472a878f0556443414148279cde37ac248816b00da10ac72f92eb0942126c2518e671cc239a42e78827013616e42d98e550e7615d41b383210e2a038c4e586710c5e137c9cb4e6f835239ba8a7c42d1cbd209e03980c10186124425d816b02f20d349758e5b288639440dd85cf0b721d5c1d3882722c6459c8a7544380da3b547ea521785fe0c1472c92171cad50e625687690b9e16e2975c16b00da124424d84a1094639847338e6901361da471885b90b9e5102737c1a525d6398c7378e5b085e397c2518b45064639a2975c06d092a124c24c8e5f1cc239a404d83db26ae50e439e863701024baaa20d441010a06eaa20ced5249f125424984991cbe3984734862326ad39be7378107037539be73781ba9fab02ec06184910936128c7308e690136038c18e83171cae396411f82a91faa09f2737c16902d601b41a68491085e397c24d84a1094639847338e690136038c190831d062e395472b8e59054e493c7378e4ea873026c24b84991cce39a40428e30a3bb069c8d64eab87ae3aaa8eac06f26ea01dc7298037048600fc01a83d71cb92d960bc91ac90b703dc1e680690926024c035885b1cb250448ea884910b2451c0fa81f703e607c472d8e671c9a393c0938b651e2e3a9e73281a923592d9604b84930db61b7c7348e311d4e198422b856703b9216e07b83cd092601ac08284411dfa4774733943910b607d40f981f11cb6393472781a9012e39947188b651cd221648a0841b0c223a6ca1fc3691ca9216ea1c817908823bf4a1b80f7092617145b2885b0fbe0892a1cd1dd1cce110477e8e5d020a0b1c07b84930892442c732801d16ca21648a0899f235a39328eec4411dfa03dc24985c3098e21648a09439130d4756a08916723ba07d40f981f11cb639347278e9b069a0da472a8f23054e09f4729823900a247528eed41100d2024c24980f71126215422480f7092639948ee8b64a8230bec17e82ff0606395c72a8e6904960afc9bb51dd88823bf286dc0691cb203e4157803d00f61e3c88690db1caa0bfc11d937904fa39a41a684b90966399c7308f6f040207f47268e9b1c9d436e72c80f9055e00f403d879910ba1e5c405878f107212448ee860d287a39a425c84b31cce398404989870a56147c7268e65034e436c98183691c9e396c0fd9410a87b396415780f90606508436f8fa9065e47ee1728e56a3bb124407c913b1cc212cc73486df0083010426542c1807a0b02845c1771c992d1625091fb1ccd282e4be8e55089211047328e5d05fe062c1538357088e398c4cf883f108241ec8728161002209f24bec4711cd20c8431282bf1f520a5c7c884491cae007c7298e6520b20b9472682ad0a462d12238c697287e50f47268a0b1cb247740bc897d1caa0afca1f8697287a39345058e5923ba05e44be8e550946040c2208e5d069e20fc8a0907b10b211c41a6835526b6396c72b90d51ca60ab41728b4488e301ac0b081631d5e07bc0ff8201012e396c733831f132a038c73184b108e2273a4bec303094650b4308835705061fb43f8907b108625f40b04a0ba87e128c2208e5d069e20fc83d8a0b02f2422c1aa941ea117058c0ff941e9417110472e84a3287e1124732834f107e41ec8458e532882282c1a683bf1cb6062c0ff8162a883103c72a82a3271d477608184411cba0f1ca2084472216477473154418206110472e943f094601ac01080511ca6510472a84491cca111c1a78e631076450436f80f9229a216426484cb08de3c2c2df8e67041612c4673898d0cc23a8472b54418542506c308884121ca27e2a1ed43d1cd150fea1f8e4d287b50f422083c71cb950f60818207034a05c400e84472216398c8ee82c71cb150eea1d943f1c9a081ca1e543f8a4650daa1ec103034a05c4981817512ea0074727834d062e0c8c18e8321088e442c72c8e5b1cae3954731829f01f208fc03f543b8972399ca1cc51f286f1124732543581e601eaa0fc3bf1cb54776a0f91dd1bd511f633a8ec08083128c469913b083a11f473085930082399aa19c4b1278950c60b58374a85f060c888457b869a0eb41df8e510af607cc0c18eaf02b910a61e683c91cbe10a472e4a3b812228eaa16c2a91bd650ae80f9429888e398a80fc2a72846201c80f54238c22128c8a09167083600544f9537981f20c341548fdca46f120491b51fb893612547308e630136265205ac001001a02d2807d00f1c9947ae8ed8dea925f393477891fa91670ef472d81fb03fe393c4978e4c8083) (q (ReplayFast.packedGroup 6 0x37ac12194991ca600f407780770f2e202c86fcf3b21bd526672982af21bf437c72c416382c6525e3e288432905525606e949502d6189414d549581960374885801f26ed524e10381991ca1268e28f89a30b3e5246441883ea91f39947788197040e3942a46c1951ca2081ca45c1871c9952267268207032a3942a43c4a3093210ac72f54838a561072a01c3a91cad0a263c787bb014d02a634b834d0196037414a935b0536090c72b8e5301220c24a018289015237aaa01c3551cb5017614f8deb00ba509a86fc0cb1fc53a5e0f7830f09463a5c2958e670422393c757808f22393a5e4b48e970122003c72b841f0c1a3ea202ecdeb01de037412189e71f22397c30686251cd2128c0d78e5d00ba182413645f5904a393a210c2191e820f0a144c209042e3944a018e6681530a2418f802b003e0b1488580a91cbe10cc21090de8153007c144910b0496395c734830901220a44121831f005e183425185f5083a02a4a3a8e4c815305e41628e5102a607cc4b480f70152398a2fac02f28ea3934a43852b042e399a0adc24b1cae02441218e531c9a520c18f852b1cce085c11c860d00e6521473484a3290e17d4730815b1cc63b540868e511cb20abc88b45f5819e0a44125824d063e085c2fa93c524160ee29e2c67b2789521e7298e4d0a4639942958e67047200ac01280e3095612c47318e6128aa056e1e68069007a44ec3c4883b02b61de2a42c6250496395c1218e53006600ac012947f1cbe14ac2918e671cca12e47188769042e47fc7c19439021d520e1258e570486394c019802b004a0c24734947b1c62399c2958e5f290318dca3fc4b7084551ee1848e6905fa396431291fea8eb084c0bb5445a852110472e836f06ce3a2c38a82c51ca20da472d9469069a03dca3a82c51ca203dc1b783671d161c5409583691cb60d3408282bb06263ea414b8e57003e10d4a30910b1cbe05ac0349444a8eb183431586251cbe39a40348495078e0c3c20d883f228220a48a383a7011e1d6472781151ccd50ee7d194278562394a9efc1090fb54e3e07993de86f30a7c19084bb057e0af415c86251bd639641bc8e53007a1df472f94350f1e1e548b587df271e037c86d84b91ca2399c9efc19527bd4e3e72c83210da61984a13477d807a189425d84270efa397433094350f1e45ac4178ea11cae3ce47308f0b09260f2422a4f17857a39623bec321096e1b4a1a7c2c51ca203dc20784490882399472e938f057e08f478b86db0dbe3a4c72c423d80960f1c07b849500d2216442e9141133e0d3c20d8e4d0a3e18347338fa9042a395c048823d06121df43d7811128d205da2bdce8b06d60d8c38a84411cba0f1c18f8b45058a394442d8e61083620fc83d857aa47318946a14f27879a106a791c85b1cc1282e15d83c292fb0d5472644718866397a162c103086a397c23892391cd2396c1628e59058e3f8a162d41112fa39541628a0b092a50a2505c4411cba25f472a84711cd25044a1d834f1416210472690e51e4d0b162388e69058a394c223844106a63c8c7318e5d0fe212541e388432876106291cd23928f6082416382c51caa394ca3a8e5905fe3c8c3f8884308e239a41918b4528760d3ca3ec4411cb948e62388e6906462d14a1d947b1caa110472e834f108243941df8e5905fe282c7268f27a47206941a68f271e46394aa3dc4351cbe25f41df8e58885710ac73154799046394aa3bc4331cc951d61a68e5506ae39340d28174a8e7038406e87570eb2399c2dc85bd0ba6173c7288e65030a0892356c3191cae02441898e59064239a403282fb01c2037407c84990dbe1ebc3d3882d22121ab435886650eae1d647308e670b76159c2bc8e4f1d5e51c61c781d0a8df07fc032835d1492451c8b0916700220a12524c00b001a2922a36c31f203e3952a35c2fb06260c5472a8e5b047e0d7408bc28521e6045aa34c1f303ea519e726946386d2396a976c12925d951760319117112639340f881f51c9e396c1b48e9a84ff08f418282a504fd47fe0868e6328c203940828deb02123944a2e8e550122033c06691ff1cbe518c14b829d053e445c1838e5b28cb0d8c1b5928aa3ff042472881051bd606040f9809100c6043473180e5019e032c0d5852b270e399c3c7879922c6224c42e92eb0612396c7348e370ed21b6c8ff85b8a8c700cc0678422a8c3124c24a945f9cc24d5c72f545d83e60c14500545b82f20604a2cc16f1c99515e295908a828308040fe81f71c9a393c728814121b637aaa2ac4491bd5514e41c87bb28a60d341b48e4d030e058aa29c7f50f92397c306841ca34f125c8d3544f94023952a26c66105bd50be04d8e61088e398c21a885b1cbd493e30686eb0dad485e035810501c5475e1a68369285e393221bce67086e147c73281a71ca207dc8868827069a05e403180e523ae396c1b48e550556476c3ca87df242e224c006827ca42f07dc07280cf0196032490b944f1cc5475e0fb882702d205e403180e50196514492788931cb20c2c187810d1caa39a4731847d0b86398411294470fba51348eb5451811e510a21bce67104e20e41178e5100e606ec0bc80e50832001c1e391c91cba1e543ef9451086e398aa28c1f702f2513e2e18224a89b0a7c1588e5300ba5122751c0e50192476c9c391c90556394c01b8e5504863a8aa25c0730212) (ReplayFast.packedGroup 6 0x81c72880f7092a0834727808f03de084c72d830b228e458c8a0948d0c224724003841a900f0aac4fe459f80ba39540d98e4d0426396c18581ef041a393c04780fb1cc6081c72880f7042a399c03391a70db612543d58883228e45042e180df01ba201c2cf4e0181f6398c24a81b31c9a0834727808f03de017472a8067040e394407b82131cb60c2c3d58883228e450410a8e6701be03748d386db0892399428f8f59100f10747be87570c1a1b5c73441b381f6398c24a805d1caa07bc0d98e65100e394407b8e010a56399c10b82111cb6393c757830b06ba023c88e818128a9380607d8e63100e394424a80f7035637ac0d99436900f03ec731849500ba39541628205041608246f58e4f1cce396c079852b11dd06ce07d8e63092a017472a8523036639441628205041237ac7278e5b01e623ba0d9c0fb1cc607bc07b85c5030a487c0c2805d1caa503c700880681f703ec2238dea81f703ec72d82171cce3a5c1098e4d041e3abc1048e5101de10e42168e5d1cbe00fc7a78e1681f7017472a81ef061603ec726820d042a081c7278e671ca2023c07781b31e761f647974f3b80ba395403381ef112612848a74f2f844a170448ec4431cc906cea4480fba91a017472a835d061607bc07d81b31ca203bc50040fb80ba39543e190e50556017472a835d03de037448e80fb01e2394c0768e589d2f08241098e51030239324cfd48f00ba395403381ef222a023c727820d041e24bc72d480786ba396a054d4411cc1017602e80a91ca20b14103948b1bd502a602e80a90432201c6f582bb0306393410983c2900f065402ec0a91e2e017407ac0f501e217d672882c51bd50176054805d100e458c2fa80d7857e37aa02ec0d7015201744cf8e5f0572394c31587c91cae0bf48f0499f933e3a5c3dd80a91c02396c15c8deb02c6394a700c1ef0426083c10b8e4d1d5e38047334e978f1e17d46f5899f857e02a22fac0a9057a0ae472c8e5301e24dd206bc0a9057202a472980d71e2d06ce10382051c9a444472740d781ae37ac01e834d00ba03c403b878f0f7606240b18e5a83130824109820f1ca217d4726416381e20c0419682e52849035e05482c505763b2a054c05d019602a41098215040e396c7338e5101ae37ac4cf816b2216007ca4d9377126639a43ac8a7081af02a41038e51032a035c05482071ca203bc03182151cce084c72d805d03de032c06e80770f2a1e5c8b187df1026202c0b1829526b6090c72b8e531e764bac72c84a5092e0cfc73486ed1cc5058e05482071ca20854733805d03de0d340b58a67071208942c8893322a1035e05480dd01ae034401e803f1ca639741218297052a1cf41b3816d1d5502a602e8e4d036639a40b180a90311058e72682c51ca252644cf834d02c639325b6c62b052d0626726805d03de37aca468f2f01de3a5c7328b6d0312470683d879523b506ce0d99376a1bf061c6f54629830639420d9ce4d0196007c0d98629133d06ce7268deb21be37ac726821903023a5c73281b32579437e0c38f2e9f4b125c4e24f2f9ca2082472d820b1cce081472780dd1e5e0a549bb834d1cd244443e1882b23813cbe72882091cb60814727805d0496395c1c7822914c53a5e6f5805d01de060474b8e6926ee090c1258e531cae00f403b878f0f2e1eec4058f2f21be396a797c1ef041e5214757815e9d2f37ac0c080ef00ba07bca4380a91d2e0004001803d223a394c18183091cb23cbc72b4e978302017405480ef03de3a5c03b800b1f493a5ea46806300ba07bc07780a9227e4454727830f041e396a5b6cdeb00ba0374732948f0a42148c7338e5f0422082c9a48e4f1ca239a407789e7015244fc01e8e52933f017406580dd052a4d6c00f84352216397c4cf82c51f4d267e72b8213041a08540d48e5b1c9e399c732838f0a3e2db202ec1ef0196037414f899f1c9a084c10a82071cb6399c7288e9700ba527414d8295003e442c0d48e65292a170473484a50eb211043158e5d1346397aa4ec29f1d2e01744cf8e4d019605ac88580511ca60ab4a228e589d2f267c72682071ca23a5c6f5949b833250da74bd489133f0a7c74b899f1bd6061c02e4e97853e032c06e8295003e3a5c0bc910b291a37aa74bc29f00ba10d414f80dd0536189472f829f00ba4d6c72b809103de39a42518309058a394422484471cca398c29180f72801267e4cf860d058a394414f86250c5639a472f8e9729330614a1b4e97888239741a682c51ca250a425183c701ee3a5c20d8e5b107e083c10b907b1d5e2484733499f853e032c06e82970536007c314c34d221605e40b1c2c51ca211242208435088e399472e8e5f1cc6503c83e899e80bb03746f5805d1f22509a02ecdeb00c607bc06580dd0c1a189431586291cd2397c251805d1c9a084c1068215040e396c7278e671ca20c3c3ac808f01de06bc3d391851cba453444286b10db6058c14a935b0472395c1698329067e39620b1c0d701a20a44158836702da3aac729405d8c4a39a43158e5f094652640b18e6704160172a4ccdeb01ba0a54121942680bb017472841639cbe14ac30681ef069a058a9bbc0dd26ed4af66f581ef0486394c01e9499257a396c1048213041e085c7288e4d1d5e399c077852100ee43bc0af52bd9bd6090ca4c824b1cae526c7288205257a393aa4dc24b1cae)))) (q (q (ReplayFast.packedGroup 6 0x16fc079820103fa07dc1018e4d1c9e394472d8097024e066c8e2879910ba131c1ed84af1e9a396402e842302e2188c0bc90071cd1166e03180710b7e14d424b80f300ba451c449916310aa471489c84c702f23bc4237809b07b612bc83085670846166c0ba861d003a1404978459b80c616fc079805d228e166c8b18521238a3934757c17902e127b624c84bb1cc23c2c26386650792502242bc03308464d5ca3f8491096a39847348e6710ae39541258e570cca10c421a84271cca37ac72e8efd0b7e0f24a04913890af12d47338491086210d42138e651bd6397477e85bf079200fc89c89ed10ae0a944238e5308aa09143328e56822f0c342958611022d3aa60328067287e393274bc4990946127c7318e5f1cc2026c4714e179ca2039472c818103e60d3402e82b316ca37de8e0815c96cb04440ea8eae847b0c1c72b401383fe458c03280f325d6395c3c788390016004c449830b0602395472c8b651bd608f4306863711a6397a5b2c2bb0c4a3ea2506c1ff00ca03cc0c0896913461e3c8b188390f7605740058013110e39a49a48e5f092a234c975860d1f52395a4d1c0f3239125a60ff806501e600040038003007a057472987c522463e8c421860d11a6397c31b8e69110f1264187914680ff019c11f809101e60aac1a9807f2236393c8b38f6925d6399c0ff8e4d024e2d948ed48759cae396c3c7910d05561faa076c31101d90d6e154835a8c3718343088e55047b0af47d441ef8b8607dc72f849503de18343088e55058e11247d18e651ca6268c11e869d1ff107be2e181f70432161c72f83c7092a12ec20d914110b23fe42248e650bb6147c4d186a5141a07ba2cfce5d1cbe0f1c24a8069013603cc02e84b10b3e39a430d8e5110ea01ac0829217240e484c18a8e551cae396c30881f527e24baa43ac09b0962167c734861b1ca2397c72e805d1bd621d430686111caa3e8c18992071d160af4729805f1f523ddc14b8e57005e47fc9e286d11c9921d624a80f3032a06ba30dce5f092a03cc02e82c5021237ac9038e550c220c34403459f8962397c72e805d062e485c6f586eb0b3e394408493df240e03ec72688051ca9167e375805d09620c5c90b8deb092a03cc2cf860d035e05e40c08e4d00da46b49b3801d006204ac30d92f08b3f00fc1e3849500d203cc79c8e371cae396c04881f5060e27148a387a722c647140bc81811c9a50ec8d68e55022237da263c0f3097639847858493098d153e18b91748a974bac72b419781de065c8e44277894601a4184809104ee080c238c1b31cb509de07984a300d20c2404888930f1e09dc23886111caa3e8c729803d287601ea238c0910612128c13b806901e6461487287af1086224c3c7805d0efe234ca4180071c9a4724a1d81791caa501c0ba427780d203cc3d7884311261e3c02e860d0efe234ca41829f000e39348e4817902e205d4017801d069204ac1588ea904d6394a0f7c0f300d20b142208e511cba07dc8a241b381e60efc72881f721f64e3a07dc0fb1caa062618982bd067d03ee07d8deb0c1a1254079806900ba184473484b9062e1b4c71b86611cb6062490980e31cae025c11f819f1c9d0626185806d1c9a07fc50040fb80ba0b14728942f10b639842589207242e395418b86111cd102f64b48418813f43944e8405d81f6398c07981b31cbe017472a809f092e399c10a82170422082c7268e5b1c9e39441ae80bd1bd60604412907b0f2a09ea0afd1c51cb902f60d98e5f28ee017472a80fb1cc6027c24b8e67042e396c10a8e4d06ba082c72882111d5e03cc2e2818526bd027e07d8e6301e6017472a81ef1b5a062413b8e51013e37ac05e859f1cb6084c10782171c9a3abc73385c3030611c47328521107a057c18687c510ba21d44438ff9098e153c2a58f590d1a4e4438f92c088e3027c6f581b308e1167e07d8e6301e6062404f8deb017a09dc72881b31cbe017472a806703de0c2c3d587df0b3e393410a8e670b86089421994931cc9167e02e8e5500ce03ec73180f3017a07bc185914722ce06cc72f835d050a0044219911d041b061473240bd81f6398c07981b31cbe017472a808f017a393c106820f0422393472d8e6728de1484a3b409f84ee394407d8e6301e6017472a859f011e00040058e4f041a083c7268e5b03023d3c04f499fa3b61e3c3dd926e8b3f09dc72880fb1cc603cc0d98e5f00ba39542cf8e690c46109c72e899f06160c1417f8e5b1cae396410b8e972752399c8e28f0b0b863ad24cfc0fb1cc603cc0c4805d1caa07bc908459f81f6398c07981b31cbe017472a806703de5234186914722c609ee8e28e0084ef03ec73180f300ba39540f782c5040e08246f58e4d2206396a079c0f301ee17d20c4c1b31cbe062421a8dea8313167c02e8e55061609ec13b8e5b1d2e47040c4459f8366397c2cf899f1c03109c72e499fa91e017472a806703de00fc8e2899f0f1e09e43dd8893011e002c727815d041a39322cfc1b30862397a0d9c0fb1cc6017472a806703de037c06e849503663934109820d042a081c72d8e4f1cce3944185808f0b8603dc8a387ab1126450441488551c0237ac8d384c70db6167c28f8e651c2e39a4797860d0dae1d5c21e8e5d007e3c2c4e28f3904f2500a797c41b078e10f472e4e1781f6398c7008deb00ba395403381b31c9a) (q (ReplayFast.packedGroup 6 0x21342b489d7079a0e3c2ce8456833f073409581290c4200a4011805d01c61fb488981cd0d52049c72781fb01ae39540958129022200c401784e713be067c730888505be41c472b856728e1067e01881cd13be51fc72f86a9024e393c04780b903f6035c72a8067025204ac014802300ba038c27387af109a46148d787ed1052444c088802f1b560f3442582df0db2395c3ab8763047e0e3c1d482d30e2a067c0e8835f06b2177c344923a9097019c02e866108ae159c66b87150ce6212a66bc7630b75277e0e686a9024e393c04780b903f6035c72a8067006204a409580290046017407184e70f5e21343f69113022200bc73389df1cc215a44eb838f1cae0b7c3308a2d88ae0f3440449df9c9e2214478c57f08d9221603386610cea212e96b8e5689cf139c73384a1101351fc72f44e780ba51fc72f84951cc6139c24d8e6089cf221426f84e719ce1adc2dc47ed839a1aa40938e4f03f6035c72a8067011e04ac09480b90f561fb424a84931cbe398425e93568fdb04a409581cd024e393c0fd808f0172035c72a80670d521eac014802300ba1244071884b1cce20243f6802f1cc648bc0838e591bd60aa419886db1396397c24d8e61110a183450888b5a882395a442c6d30dae19c43b187149097125c25087fb9396397a354c0230052017407280f301c612b473141cd824e393c0fd80d71caa02e40888023005200bc02e8e690d52039407980e31cc612a425584a71cbe399c73086110eb215a43fd851f1cca073445a884b23b223d42cec66105be395a0e6c0f31cc612ac73384a71cc215a405d9113110607342ce85bd043e3f7c72847fb9efe524447846a99cd21fec0938e4f011e02e40fd80d71caa019c48e87af109a461444290e513be399c35486111cbe4d5c2168e61084e398c2b48ec51cb91aa63ac80d71caa02e401791d90cc20b7c72b89d1069a1aa24efc0d71caa019c0938e4f011e02e40fd891d228e45048c290e500621f3472f861106a60a1681c8284923b128c24f945e8ff739a406b8e5500ce049c011802900ba18343fd87390e7a05d4354891d0922129424c8e671cc6412c2dc491d8cc218347348e4f03f6023c05c91850f5622143ef86b30eb2399c9d9817903f6008c014805d01c616e42de8231044a3942354c1271c9e035c72a80b9005e0b7c72b83530d511fee3068e69024e393c0fd839b01ae3954033808f025604a405c81110062007401787150be617ac16f8e57047e0e3c3fd82d305b21994730891d0f5628ec889829f03a209ac2b38e5320e2096c73387730eb2335a48ec031004600a402e8491093211a48f98e628ff7023c05c81110ff6453488987a703a2128c24f85671cbe422473046a983f6019c047838f13a2323c3f691671052451c35483a885834614415912c81af0b0472f80d706d2396c1b781271c9e04ac011802900ba277c07280f301c6398c25384ad095639842c28e691cce1dcc2b487591a8a147c48e49df8582397c03481271c9e035c1b48e5b03f604a4095836f0e2a0d3404780b913be39a45168e63092a4614415802f225a395c3399394945b049c72780d7069a0da472d82c11cbe277c73480230052017499d84ad01c604349b249df80d207ec04780b9005e128c8c2882b225a1b1616e8e568c730afc6f58631857a5082160c1271c9e035c1b48e5b03f604a4095836f0e2a0d3404780b9006218c4a3f9357084639a47308491095212d47318e670b0a1dcc07985690eb228b48df40d7825604a4017829d01ae397c128c6310c721c5206bc12b025200bc14e862f1cd20a540938e4f0172103c06b82bf1bd61b1412881fd1cce12c42558e611cc60b04a1046c581e23c5a19dd44d08ad094631782bf1bd639a4251829f0c1a023c3bf40d7805e0a5406b80290046017407180e5025604a4017829d0c5e39a42518295053e18340938e4f011e02e43bf80290046017407181fd03e2399c7288ed51e86508211ec05d124205740b28e670a4616e473285d10c5102e617d833b1cd200bc79d80b90c4a0a7205cc33b1cd2094472f823d1e76030c088805d069a0d2405c860d0d861b14317812b0a0239342dd8e67292e248205cc34d1e7602fc05c82fb022200bc14b829f057a39641808e5b06d2393406b81871bed0cee11e8f3b05f600bc34b83031cb20cec0e3857b857a0a5a160ce5f053a0a547a0860d053e0b1c72982c11bd50cee1818e591e760bec017833b057a0a5219dc23d0612395c33b83031cb20c3c72d82511cbe3cec06180bf01720bec088802f069a0d241b4836b0e2a39340978e4f067618344ef8deb088e15ec73149df830e06bc0ae8e5d20f63c543ca93871ca50cee14b8fa3053e0aec7298deb007a061c89f42519e7600bc1288e5b060e39a418490411cad0c1e018948084a33cec018830f290239a211ecf3b047a39a41848ec11cad08f679d82fb022200bc19d84b7097212cc72f8e671cc20c1c14e834d047a3934295892120fa261a11ec02f1e760bec183829d02560dbc1b48e5b04a208f2183c33b0d9618342598e610972399c25b8e5f1e760bec088802f00ba0b7c72b83071cb60ee44ef834d03ae393219dcf3b05f6008c014802f00ba038c16f8e5705fa396431286d306760a5a317c62f262d3cee72a830b1cb60c149c28e569e5f1d9433987149d6b3ce472b44c780e2) (ReplayFast.packedGroup 6 0x393c72c82c5025a04bc6f582231caa0aa44e580d71cb202e4018805d0846183425e82831cd21fc436f885d105a132c35885bd0d5d053600a8e4d022205740a690de841b10c4778414d858a10cc1068e5081af00547268065017200c40a68313062a0c4472a8e5b1cae07fc04880d706da451a128d0f313a1053600a8e4d01720444011802900ba038c90b80e5021237ac728818103e6057488e907b00020532111c0151c9a00c410081f303f2399c7288e4f044604b41284307860e39a2078c01512f9035e8b38dc513a1019e3e8882b082d005601880f11cd20d7c404801501e239a418b8e590642395415383231cb60c7472b87eb002a03c473483211caa019c0938e4f0646396c18e8e57071e08fc18b8e5901ea035c070808f0172044401887e922ce4534884914705b2074424d866106b10d7e0788e69025604a431040f1802a03c472c831506220c4c72d8e571caa0d7c3f483910c1a0d4c4e8439186be1fa400a80f11cb20c4c72a83151cb60c4472b83911cbe0d4c4764391802a03c472c83131caa019c06b81271c9e023c05c835f123a1e9c1b6c0f313950d7e0938e4f002a03c472c83151cb60c4472b838f0626395411f80d701c202e40888031229a442416c81d10cc219941acc56708da3982078c01501c204ac094803101e239541ac8e5f04a3094421143598222049c727801501e2395418f8e5b0632395c1c780d701ea023c05c83591bd6018c25187ab222607442b3882905660c941d2866d0eae1d6473183c320c6399a1acc01501e2395418f82c5249103c607882a9285a37ac0cfc4351cbd03c6078849909461fea078c06701ea035c00a81271c9e023c0958129017200c48c2880b21ca03c472d819f1bd60b147288ff10dbe50a20cfc0d7024e393c04780b9002a0384018819f1cbe184475d419f8846183490740f181c20c6c72b823f13e6067a06bc01501c203340938e4f025604a405c8031004600a405b81fd03e207ec7338e511cb638c41628f4d063e39a46f58e591caa0aa40788fdd1cbd005609581290062005406b819f9cbe03c6313842281af067c73480f10052008c02e801501c6039406b8e55024e393c05c861109460d6472881f124e90d6607281b3858a3f746f5419f81e200a4011805d002a038c072819f1cb6035c72a8067024e393c047812b025202e4018835f072219841d18e6106da06cc27387150ce60ee472b834d047e446c3f49167229a211c8a382d903920d620d9c05d033e06cc72d436d80ba04a4095819f1cb60e441d18e610c1a12f41b68e5e874719c40d9871487230d7c07880290046017400a80e301ca067c72d80d71caa04ac0948127017200c497986d50c1a12f436d8e5f06da3984478846908de137c9a58e63069a1254264912f05050db607880290046017400a80e301ca035c72a81271c9e02e424d927503e2394416289fd1bd50d7e07880290046017400a80e301ca067c72d80d71caa019c0938e4f011e04ac09480b9006200bc3b287690e2a399c0fe835f1cc212747b785690f5e200c426835905be395c51d860d0da61b6c85283311cb10d6633085f3145903c606b8e5501e2397c21a82d281e300a402e801501ae39540788e69285a396490b82d281e3035c72a8015033e396c09581290c4203c472b83590dae1b6437586e90cea39647318e61055237ac162885b1ca10d66094812b005e3cbc16f40f18062049c094812b002a00a4011805d01c6035c72a862109ce03940cf8e5b00ce393c04780b9022206cc38a83590ed2399c0fe87ab0f5e444c441884d01e239841afc67111e10d6636b86eb054e39620d9c76506da0ee2078c1fd1b5636b41e6856913ae115c1c886610cce198c97987572446168200ac0d71caa019c0938e4f011e02e40888dab1b5a124407880151cae06cc2148e5f074639a425c84b31cce39840fe8569079a1eac8a387af2226450442689d706b2261c22b83910c1e184c1af43a39cae0e8c16944298366035c72a80f1002a395c2488067024e393c04780b9096a12bc25b8e671cc239a40fe85690f5e21347f7842905a70aac6f541b381ae395407880151cae124403381271c9e023c05c81b31cbe12d425784b71cce398473481fd0ad219943d7884d05a506ce06b8e5501e2005472b823f0922019c0938e4f011e02e40888dab1b5a06cc73484b90966399c73081fd0ad20f343d591470f5e456c8899141109a183c30989d7130e115c1c8835f8a4a198c82e41b3847e12440938e4f017227cc30887f11476210c0fe83591cce0f342588e6081e3067c72d81b31bd603c40778e5906770efc72841b381e650a200ac49101ae39540938e4f017200540fe81f11cce394425c84b5058a39a472f8deb0c22201a00ac491033e396c06b8e5500ce049c727808f017246148a387af21ca450442681cd1cd20cec25784b1094e397c7338e630c220d6400a83c713e63974a168e59088206cc6f543598922106a19dc1271c9e023c05c849101ae395403387af109a073401782df1cc239a4248808f0172019c3d7884d228e450433082d30ad2399c25a8e5f0c223c9a169c49108ae0f341e48e011cbd0736248802f096e12e42598e5f1cce39842b483cd0675067e06b8e5500ce049c727808f0172044401781fb039a1aa43f69113033e124425b84b909661ebc72f8e671cc2))) (q (ReplayFast.packedGroup 6 0x1e42918e650b9e16cc2b385791cc2024c1e687a70f52211c01f803d08a63974729846f011101e606b8e5f017201e2098c0230052017407280f301c612ac73140f1805e04c472a80f1063e057c1a68295039a03d478b41cd80ce393c2c380f102be0d3401781311caa0c7c14e812f025a18bc0e68e57012239a43068295002a393410080d71cbe14ac03280b90222008c41e87af0c72210c73188eb1cc2060c5048e50839b259c2bb415f82623954078831f002a393410080d71cbe14ac0338e4f025e04b405c8111005e24843e2884302be45840488093001e395c730841f0c1a3b0414e867706d61c520afc02f01ea057c1288e5881e304c472a802f1cb603c40e680f51cb20c4c0af82518c1a15ea0e6ce5b01ae397c08880151c9a03c449087c51086448c0988e55040214ac0338e4f025a019405c802f22c24bac0078e57083e0c6430680a9053a39a41ba873b0eb2287a098c35b0262396406b8e5f039a39a43088251002a3934100852b017204440af8a4922c1094606b8e5f002a39340888311062a395c72d835d04a224820e6c1311cb20054726820101ae397c29580b902220c5c35480a922c207341ae81d1a83e3942054c02f0122024c0548e56839b04c472c83170d520054726820101ae397c29580b90222075a098c0151c9a080406b8e5f0a5602e408880f5026237ac1628e51039a39a40e881d7830620f20e8c02f0122024c72b8e610cea4e520e6c0f5002a393410080d71cbe14ac05c8611285a045a098c0f5002a393405c82011401045e2789251083d019e03381171cd204c472a80151c9a07e405c802900ba0c5c35481cd242e28046f541cd822e39a400a8e4d03f2023c06b8e5f00ca02e424884b309721ebc7308e6710860f34295841880cf005472681311caa0d5c72c80670262395406b8e5f002a3934011802900ba073472d81d1092212545a280e31daa37ac46d8e5083a339640e68e5b01ea045c73480151c9a07e404780d71cbe02e40888023005201748b0852b0a46399c73284b91c621da4a1c8f830892043a0e6c06701ea045c73481311caa005472681f9011e035c72f80650172008c014802f00ba07443d3918511de0b04423882b0a56395c73381cd05be038c33086751cc20f3422b8567258a1d5c1d341d181ae397c00a8e4d004600a402e8491092a038c73181071daa37ac5238e5080cf03d408b8e690262395400a8e4d03f2035c72f8111006201740708323063a396c72b835d071e019c16081d10942126c2b38e671cc211b436485ba822f04c472a80151c9a07e406b8e5f01721844251836d022e396407a942b03ae37ac1ae83071cb5045e1b680e101ae397c0988e550c22005472681f90222017418883151cae396c11f946b071e0d7408b852311da075c7338e650fd203cc8848e631cf607421b6c0d71cbe04c472a8611002a39341b6835702bd0db600a8e4d026239541ab81d781ae397c25180151c9a07e405c808f00ca1ebc421918521ca04c472a86110509057e06b8e5f002a393408880230052017407280f301c6398c25584a71cce075c7304131805e057c09880f51cb20c4c2bd413182be0db400a8e4d02620c6418f8e571cb60d541604131872239a404780151c9a07e405c8065037a057c1b687ab20f6035c72f8111005e017414e8297069a0d2431c9161124204c473185231cce140473284ab0b9e16ca1c8c08f002a39340fc80b900ca06f40af836d0f5641ec38680d71cbe04440178321053a0d341a489211cce12e411e876906e90db606b8e5f002a39340118029005e017424884a3094212547348e671cc60c8499d922f053a038c0838e171bd5057e0de80d71cbe00540118029005e01740af831f06da0e4472c83a3052a0d341a481310a020e9424884a30942038c7348e670ed24b121d2c0151c9a07e404780b90222447489981830be90e8e1c88e5902be0c7c1b680151c9a07e404780d71cbe019405c86251cd20afc25182b91bd6224c729878f030e4dd21c8c02f07220af484e4391811e005472681f90172057c18f836d00ca035c72f83911cc612543d5907b23ae0cea1c8c15f063e0db404780d71cbe005472680b9004600a402e810d1d3e038c733849111fe111c1df8a4a86db183406b8e5f002a39340888023005200bc02e80e501e603d40718e631cb212ac25382bd213a399c730834d03ad057e00a81bd0e1a00bc0af80f51cb20af484e834906e9057e00a8e4d0c1a396c3128e6901e2019406b8e5f094607e405c808f230a20ac44987d902be00bc36282c1802a393404781f901720194160415f83f20c643568e571cc651cc1d440d782be035c3158e5486bf12a4731435b802a0d5c7264307862a0c6c72c8e5701ea0aa451d40d7802a39341ab80d684f70aac72a420d802a3934011802900ba3a7c0868e5b240e0d7472a415f8062108c06b834d002a393401780e1053a0d5c72a40d7802a393405c811101ae124425a84af0952399c7308e630402024c07991610a4205362188e6481af00540a6907b0f2a10d46f5815f1caa035c72c820d01ea09ea06bc05d01ae0c4c74b830682bf10d46f5814d20f61e543e190e501720d640af8e590176035a0afc0150862109c778815e8447088c03d435985520d6c111c00504f9053600a8e4d029a02dc060820103e607e406b8e671ca2) (q (ReplayFast.packedGroup 6 0x395403a8e171bd6060405d80c30842394c312832d0f9247ea03ace511bd6005403a805d09221da42dc407580ba412a033c0bb0182030c500401586420c8c72a8a471cb5001e01880d71cbe019c727812d025e001c24884a30942126c24a8e691cce3984731857908da119c33887150ec61354759400780ce393c00a8e4d01720444011802900ba03c4733807500f2022473480a90972038c0038e631daa490c0838e511cb237ac0c08e6c800f01e40788e67011239a4054813100ea005472680b90222001c72881f303ad001e04f8079011239a405480f11cce04c403a80071caa035c72f80151c9a019405c802300520b149998deb1cb2495c05b8841108643943cc835902aa476a05bc0d71cbe022473480f11cce027c1628deb002a393405c806500ea01e409880a924ae261c4598e60813f022473480071caa03c473380230052027c72882c5266637ac1548e58813f01e40448e69015203c4733813100ea035c72f80151c9a02e408881f3035620f4a4c8dea811303c47338079026201d40338e4f01ae397c00a8e4d0172044400e8023005201740448e592486398c04f829f016e39440f981ab1bd6485c08284b1221639840bc8093107902de03c80f11cce022472c8075002a39340038e55026202e406b8e5f0c2251bca0f409f80f203c473380d71cbe001c72a8611026201d400a8e4d0172045c0f981b31ca1022606b8e5f000e395430880f11cce01e40988075002a393405c8023005250b408b81f31ca20b141108deb26f2398a03cc075000e395406b8e5f002a393405c8079013e0224734861128de396c18a831b1cb2395ca16946d1422398c3f888431efe506c73085b51cb9027e0708075000e39540788e6701ae397c00a8e4d022202dc07980f51cc639641068317062205947348e570f86184404f408980ea001c72a80151c9a02e40888323063a396c72b81ff06ba489203cc075000e39540788e6700ce393c00a8e4d017204442bc8e61012601e40448e690646396c0ff91f6811301e40338e4f01e2399c2bc8e610ace01d40038e5501ae397c00a8e4d01721844a378f8d1cb6199418d8e5680f3038403a80f11cce00547268111016e03cc07a8e631cb2083418b831102ca39a472b87bd108e022203ac0071caa03c473380d71cbe0054726805d0a46399403a80f301ea04c47318e5901c2173c1068317062216cc7348e570c2227444ae808880eb035c72f80151c9a148c73280071caa03c473380b900ea07cc0ff8e511cb60b140e68deb1cd20aac7ee4075802a39340038e5506ae01d472d80d71cbe005472685231cca03c473380b9022201e40ab8e6901520734314911c80eb035c72f80151c9a148c73280071caa019405c811106ba01e40ab8e690152451c3d3911d22c6459c0b0841500ea0946111945480eb001c72a80151c9a019408882750ef201d4a2a4161802a393405c8065228e459c8a080071caa035c1428e5e82af01e40038e5501ae397c00a8e4d00ca02e43088157228e45048b3828482af035c72f80071caa184434b80f11cce019c7278031004600a402e8091012626bc72b8e61096215e423680e3258a19dc8924079800e39540788e6700ce393c06b8e5f0062017407080790122024c72b8e61063a15e42368e690b7619dc3089125135d01e603c8e59019a001c72a80151c9a019405c8111003a451c88e916702f2055c734831d1cae446c14f82a9221637aa0abc0d71cbe02e4308942d050501e60038e5501ae397c00a8e4d00ca02e418b83111cd2395c308809121c22742003c0f11cce001c18c8e57064239a404880b90626396407a80151c9a019418f8e5b03fe1ebc426808911261f648c2882b01c2044402e80791ca2075c0ff85b30b7616f43ab822502b20e9a044c0671c9e035c72f85670af223d47304079800e0c6472b809101720c4c72c80f5002a3934032831f1cb607fc3d7884d064239a407080f11cce019c72780d71cbe01e42918e650ba2057c8368e610ace23d203cc2c51bd6001c1898e5901ea0054726831f1cb607fc18c8e57012203340788e670172044441e817924b63bc2003c0f11cce019c727812f025a005472680b90222008c014802f00ba04c400380791cd218bc05484b9053a038c1a6916103e607fc7288e5b0ed208d42dc4079800e01e40788e670262035c72f80151c9a044401780891bd6055c306841d107e210c83d879904a20a541a6818702c1094600a8e4d053e08f60c391da82af02246f580d71cbe00bc3188296800f01e40788e6700ce393c06b8e5f002a393405c802f0a4639940038157047a39a40448deb030239442e8815f1cc21e2431c860d052d08f600a8e4d000e055c0ac80f11cce04c40338e4f025e04b406b8e5f00ca02e4088802f0c5e02a425c829d0f5641ec11e87690e760dd2003c0071bd602260338e4f025e00c400e8023005200bc15f8295052e187c978400781ae397c00a8e4d00f203c47338131017204440178089000e07cc0ff901a839b12e43b48f8282bf12c49ea408981e2399c0338e4f0062017404980011cc24724258857908ce1e642d9846f10ba480a003c065223a1ebc3d4834d1086001c14e860d11a501e60788e670262019c727812f01ae397c00a8e4d00ca02e40888031004600a4017805d1cc608842558e5101c607cc0838deb0302) (ReplayFast.packedGroup 6 0x399c730809303dd08360cf8e551fc60cfc73483150622184472f81d79cae396c0078deb085a398c24c81d683df109c72e84311cca003c6f584c70b35075e43a807e835301d47348611229d067e15e8313033e46ec731419f8c1a0af47d48e5700ba06a4734831312e6067c72f800f1bd63a2c13b8e67096219fc7308665001e37ac7d18e53057a0ac45ae41a9857a3f8a0cfc313020a0d7a062c281007a03120c2d0c1052d014601a83d307b6014472e40bd85ca0cba028d0091cc1003e0cf81a91cb250440288e4d088e398c1628e5101e650dc24a81f3030a148c05e800f280102f60c280bc83530b14728942f0352075c73441a9888e398c1628e5100ba10d40d48f231cbd075e2208e5d088e398c1628e51086a397c0f7885b1cce167c73041a989660c5c90b4051858a3944003805d02ee05c473781a91cca10d42238e5f1cc6075c42d8e61041a014472c82c70882511472e8e55078e088473385db0a3e2e1c20c82a310724d8c7294221888e398c16284351cbe394442d8e61041a014472c84410b3d083672881f703e25072028c051033d075e1628e51000e170c2e28ea71ccd0146a3e8449058a394442d8e61092a01a4a0880f31cca17140cc8051044a39543ee87e10fb20a9ca11880b112649d41988e690122183436d8eb480a350441628e511cca0afc42d8e61078e125403480f3033202f472680511ca60ab41a78e690c4a449c7d4946921ba395a05ec1f30a4602f2028c00700d6026c0288243006a0f8402e86d102ed04be72f8e5505fe01a40798491000e017480f8e69096612e47308e6701260f3409791851126451c872878f22821064a2b851f069a0944732412f800e01740fb82011ca2393416280b71bd6261c420884321ca1e648ed822302f204ba0a0c3251cd212cc73084b91cce0f34049823900d203cc248800700ba36ac6d682730486092c7298e5705fa0b940a09185228e39ac8d791411d42106420d866728ae14a4292852b07ba39341c594628283038402e8141036708041019466820b0af442b8b6c8177017425a81050626055c05d4105896a396421180f300660f141e983db1cba39842498105053e3ea46a18e571cd21b7ca05410587a6397401f83db1cc212d4079807b13d61b7c7348321020906361588e530c4a3e8a0b2ce5905660654a34834d01ea001c02e80992152396c1b4836b06c639348ea878f0f762d940ae41619f22394a0abc1091ca206540ab82bd1eed055e7d18e53007a0424728810d1cc6018c0729469056201dc15e91631f52518472b92eb23fe519a09fc00700ba148c726836902ed04c615482ff01ea001c02e916322ce476c1ac81791de204be1a6816e816b0aa417f80f500c6183405a88930932188c734412d9c9a07fc49741058f3221743c7882f0926109c72e8efd007e27ac1e489cf08aa1b6c4398e6881e317b430540d7807a0c0c07a8fdd00f639543c7806f22d601741818ea11fba395c4c68e5481730c84312897280eb01d472c80f50dd212b402e8447085a110c21c8deb1cbe399472e82b30336476c078878f22d620e488680b90216041472a812d1cae02649cf87db01ae3934060899a825b001c02e911b022f0bc41a6908a820b01740378625131a3e443698e571ca6198475040b9888e37ac03a86e9095a045c72a81050171045e22184470376394403a8e591bd60acc07a8e650336476c3c7910d01e2001c02e81171c9a05bc1a6911b1cae0bfc0ca80f5069a072ca3c411786ae236a082ce59056639440ca80cd01ea18947c886d31ca619849b087c91c2e058ca3340f181ea0c8c18e83211cb6395c72a8353054e446c886878f088e37ac0cd91da81af01ac036900f1bd502e672c80f500ba01bc190862512e6263415c86d3053e3f5203ac0b90c46397c3128e55088e37ac30684430872399472e803f078e01740cd82ab100a01f4726878f00da20e40338075083502e622180b881770af44b940b9895a1ba483280b900d601b40378deb1c9a06dc778890d1ca902e625686e920ca41a40c68661021a01740339213012e4fa472b8e4f0cbe111c15e8deb1caa04fc72d87691266002205bc00700ba147c0b881a71cc9027e189829506d239340c3809f1cbe0a5c306805d0c4a39a474b81af01de0cea04fc31316d902268b5805d063e027c72b86650112397c31589e71ca63a8472c82bd052e00ac42b88e31cc5027e24f80b71cb20af404f8fa8816f024c00380f5013e1f241b48ea91c9a224c0fc80a98f42393a04fc8390c1a18ac7938e5e81130c7c1cd83cd00d22114417883922d6127c04988f50cca022407a8ea11126394c7c882b921aa18341b486b3083e39340fc92a08113127c41783cd11ea159c41c8e590112183420d4089857a1eec003805d1eee43241df8e4f23ae394203cc3cd093e20e420d86111caa1834034882f22d6024c003805d00f2395c47a86650ace022472c8313057a0a5c11c82d9071e4324727408981ea224c0ff81fb1c9a07747274079879a127c41c841b0c223954306806901260c6430d8fa91f223964a10829f1ca603d4731889328ba394425d8ed5105e01bc02e82031cce12ac4c68e571e1223d2033c10d0a9d00566f580bb0182030c033807500ba005418b922e80eb026c730849b229d019e037944e802b39446f58e59002a124402e80e300ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10472a82ff001e37ac15480f500ba4de409784951cd227f430680511cae026418e80e300da393403c807b01262404730865b1e7101ee0318893228e271492b878f22ce00148ed815904f901e60ff807b1cb501460208e55001e37ac03f82a905fe125407a89fd0c1a4de4734840f025e001c11f80511cb60c8c03c807b1c9a0f4404b809b1c9e39840fe81f1079a399c728876923ba4bcc09886610ff2212416c81c908ad01ee191805d03f2393c04b8dcd01c501e60208e55047e024424a800f1bd601fc17f82a901ea018c003805d1126451c92b878f22ce476c13e817902b201e2028c0411caa08fc0488495001e37ac03f82ff055203d4031800700ba014444991470f1e459c8ed827d02f20d7403cc1711c9901460078deb00fe010472a82ff055203d4003805d03fe3934028827d221a1e3c75791da80a301041a98e54808301041908e6900fe01e473186df09320c6472b8091063e396c17d80d300de03d40078deb000e01740448e53048601ec05b8e5f00a2399c05d860d052605dc72681ff0d5901460078deb00c6001c1018fa5112600dc42a8050816f0c940078deb284202dc8e69434816f090c037800f1bd6001c01b803f006a39741fb923c80f7003c6f582b300fd01e6020807f001e37ac15983191cae024418f8e5b064239a417d80f5001e37ac21684391cbe3974251803f00f627143c7820303f607d403c8e671c9e394473085d302bd022601e82af05ca0b5a020c06f00fe003c6f5805d0082398c8948e61016e397c1598088816f01044e540898082398c037807f001e37ac02e80891cce12ac4c680e31cae01d4734866501ae394c15c8f9113d2258a044c49b01260104731807f01ea003c6f580751cd20c0c044877f138a183401e81608113003c6f5800700ba06cc10182011cb63934044816f0f1e45da020c07f064a003c6f580b71cbe02e430686251cd2508402082b3001e37aca1a8037007e00f406d8e5c80831b7c24a800f1bd603d43c787991072217402040b9816e397c03f8325001e37ac02e8f911ca600f415794350f2e202ca1e80b9052e05044b940b9816e397c03f83251f22394c0078deb055e00f4a1a8797101650f473480f506f21b6c05e8e5701721f2205ec2fd017902e6037807f064a003c6f5805d131a059486d8e50816f01fc07a800f1bd618ac4f380bb1ca6399c01e82af092e02dc73486df027a053205bc07f001e37ac4f38e53055e18ac02e84b70efa196c4b9407f9cb202dc05c8e6300fe3954189862b020901fe0078deb055602e47318e59016e01c407d800f1bd601740768e53022e395c508910d0f1e06240798e610136038c18b83151cd2396c24c807e81e703b472981171cae396407d8a11221a1e3c0c480f30172398c05b8071001e37ac02e844d092601fc72d831501c6257c30e86230d0239a4332896283130c1404880b91cc6396405b800f1bd6018c24884b500fe11c4733411781e602e47318e59016e01c40078deb00ba484c0c48f15095e1b6c72e8e61007e27aa076c0b91cc6396405b807101f6003c6f5805d01d903ce05c8e631cb202dc03880fb001e37ac02e829f05860af47298e5501db03b43c7910d04fe27e472b8e69096e484a076c00f1bd600f4a1a40b99cb210b405bce5f017201d473480b71caa10e472e83c701d902de05c80751cd202dc007805d00de0af418989732712481c90989e9012e026c72b8e4f1cc219944f2838f1cb60da41df81b11496246a076c0c5094623847a2823f1ca603b472b40b9816e397c07d805d1cc6045c73080b91cae026490992071caa01b4726800f1bd644ec421879901e607443c4830b1cb60efc4ad81ce83a307cc0ff81d08173397c07d800f1bd6398c08b8e612276210487280b903ae395205cc2cb1cbe03ec0078deb1cc6045c730913b1076211c05b805d057a3a2c05c92070d0239a404b83090cca23d47278789039227920ebc2ab1421045e73180b700ba026c9038e551cbe03ec08b8e69062e038c01288b5092a003c6f580f3060a201a0cfd2eb22ce27420c4c311067d045e0078deb061a0aac0078deb01e63f72062c00f05a502de07d8e5f016e03840078deb018a0cfc15882ab1ca63954134863d1f45031607d8e5f016e3f8c2488e5f001e37ac07d80c51cc603cc3c282411cd227cc72a81171cc212c473382772849045e2488e5f01f6003c6f580c51cc603cc12087851cd227cc72a80b722764504421818910b21e6436d9435099200dc01e8efd01b7512472940c581f602dc07091ba816f038406d80d5001e37ac02e829f05860af47298e55007a031473489f90fe24434421878f1d723944a1a8e63245e129c7338e6111d63dfc05b8e4c818b003c6f5803d000e017403a84b91cc6399c079822728ae0d3406240fb822e03ec72f41179396067c72a8117096e39a418681ee835312ec78589eb079250d434c878f105e115208bc071001e37ac0eb82c31ca600f40cf8e5504760a7c003805d2426395c18294350f1e443408b827c81f7067c72a81d70352398c19c800f1bd60b0c729803d053e03eca1a8e670f1e1e5488687df140e4e3c0e8420da8b6394209ec5bf027a50d20ebc19f1caa017410686eb0dde0cd47348e63061a184472f80710862109c7328e5d03de484c0718e5703ae026c4f683bf0b8a39420f7c4b5095e) (ReplayFast.packedGroup 6 0x393400280e5001e37ac00080c10016005476a400b8002003c02e8005021e002c8a7405d800203040068e4d000a03940078deb021a398c00ad44f0016397c0078deb092e12647338e690c6e02ea005c00d1c9a00140078495094612847318ed51cd200547334003800a0334121829f052e1cf406480c7001e37ac00383631d560acc72e809f1cb1000600280c9018e003c6f580070002002c72a8003053e01041b1836b05660ac472c8e530486014603c809f1cb9010614f800d1c9a001407280cd001e37ac14a829b21aa394c1578e59021a04243158e631ca2397c0ad81aa80070034726800f1bd6061c001800d1c9a07e47278001000e1e82001c00100163954020800d1c9a0014072800f1bd6018c88a8003007a4474729834d00e10106003808f0151002e0078deb001a39340c38001001601043c7400b818a002a020c7bb001a3934003926f0151002e00280e5001e47aa000c00d1c9a0014072800f1bd6018c72d81ff000239640848e510302002c72a835d03960144729400b801a39340078deb000a000472c81091ca206040208e5b01ca3d04729803d00ba445c03b800b051101760078deb1e82394c01e8005001a39340848e510302043473181ff01ca018c14f935b1cae4bac8b189a2800301040078deb00020abc154807f1ca6090c72a4001800a03940078deb00c600347268e5b03fe00048a3916711261e3c02e8e5506ba0d6202ec041001e37ac02e803d1ca601c61218005019a0ae414a405d801a393472d81ff001e37ac031800501ca44dc000c0411cb6003472680050192003c6f580070122024c000800b1cae39840388e53048a28c472e807f00ba1e3c3dd8187014d01fe00280cd001e37ac14f82a9052a395202ec00501ca003c6f5800700ba02e403b8ed5041901c672d800f1bd600347268187001e37ac005800d1c9a07fc00280e506aa01fa020ce5b008201c472a407f82ba43bc9ba407180e2023c727800700ba0752038c34d001a39340ff800501ca003c6f58063228e448c038800d1c9a00140078deb000e017476a8e51104a510a038c00d1c9a07fc0078deb069a01c48998e5880f3090c7554071800a003c6f5800d1c9a0d3408481571ca20a34506405180a2224c88e878f00064722028c005001a3934072800f1bd602440058e5702ba3c5483d8e5d0f2a4712020c00d04e60dc2006c00501ca033406480c7001e37ac003805d02ee05c40bc88270082397c0288e59001a39541b4836f06ce396c0388e5304863aac72e81af0c1a3e42038c179001e058c6f5400d80a239640208e5f000e01740bb8171104e05e41a6800501ca033c0078deb00c60aa417f80710c2201e4734810f046201ec8ed81310f1e443421b827d0b7200343b491471cb607eca21407180a2396417f800f1bd60aa40208e5f000e01740bb8171104e001407289fc80a3010472f800700ba05dc0b8882702f20d3400280e5001e37ac0288e5b06d2395415591db0f1e443421b8f2d000a033c06686111cd21da49274051800a042472880411cbe001c02e817702e2209c0bc834d01ca033c066800f1bd6018c0fa80511caa0c2c0e58e5300e218343088e690dd6493c161807f1cba511c8e28e6122c63ce42a5407f8c12197c21e906880e30014072800f1bd60c2c0e58e53021239440fa8063035e397478a819f1cad014600281091ca207d40208e5f001e37ac0868e63000e01740bb8171104e05e4072806302ae18340d7944b1cba3984751847d22c639a4a288886808310c4003805d02e2001400780411daa06ea020c00700ba05c4002800f00a2010472c4051801e12ec003805d02e20014192822f021d010608481ba800b003c6f5800700ba01fc0288e5f016e398c05e8005096a12dc7338e6903ee08047288e4d008201ec73285bf200d010605e80511cbe001425a8e6704023934003805d1d5d001605e80b71cc6014472f80710082395403f800f1bd601740028e4d03fe07e41008e5b1c9e399c75880971c62395c73486df016a022480540b580a2397c0078deb0082395405e80051c9a07fc72d805d00e23ac472b80d70f1e44341784005816e398c05a80511cbe01c403f80411caa0bfc0078deb0552001c02e817702e20d340bc80d70f1e443488d827d0506395c002860d01324d5c17480e31cc2397418e81a91cd1035e0078deb00fe010472a82a901ea476a05ec0b71cc602d40288e5f00e201fc0208e5505fe003c6f582a901ea017405e8e5701ae397401f80b9138a1e3c049800d221a398413e84af1d620d4c72d40d780a2109c72f40bd816a01fc0208e5505fe003c6f580f500c602448a3800f1bd601fc0208e55055202dc7319163017239740288e5f084a04c205cc03f286902de028914e816b014472f89cb0172399c03f80411caa0bfc07a800f1bd60aa405b80b5025a396c0288e5f00e212642498e691cc2026c71840b980fe010472a82ff01ea003c6f582a9016e02d40968e5b00a2397c038805d092e129424e8e631cd239841919128816b014472f84251cba10ac0078deb007e03040288e5f00fe010472a82a9092650d4730878f016a4d5a05bc00700ba05c4003805d104e05da044c34d000e01740bc815528b101ee0d3817080f3184403a405180a2398c03f80411caa0bfc0078deb055203d47ee807580ea39a2028c40f00fe)) (q (ReplayFast.packedGroup 6 0xdc41468c7885f30fd4289427d800a155417c81b9042a0b642ee84ab04fa16ea17cc555088e1772178d2ab0e890ba6145828d0da50b6600285a518b6313427992630e2e161c14e8b23058330640bac1c524f9001613d8c8124ba05d40028c850a6a0b046418da511b21c5c81d883085af154461e42c18aba05d2076c71b01d905d61748c8321762c8c16b8a990bae08b41608c3d029604dc6018a99189a05d40ac853b1d910b0614e85d5000a32141748c832176300c39582c104f6320416c8c5b189a165c882909485d3001416082d7153209ec6408c8505d20a7463c828117a10ba616b8a99000a0b04642903b05d20a0413d871f20521aaa174c27b19022eac34787171b7e0ca43208b5c85bf40ec14e939085b337b491b87ac85af08cc74742c1858208cc16082d389760292160c2c10f0230f2160c4bb05821752162c5e125210b0654c8c4d0a6a1c6c13d8c81000a40ec2768b23026e142c4318bab05731a3c41842a589761762002c005054a157464142a5854a24cc60142a5800a0dfc2af8a98800b26cc4da93930bae175411989331532300c15c800523720a9215cd085054b0dfc641429d84f60a5692e8c80800b12b400242859fae1802141c3c10bb109ee32b8c8304f6157c54c865b21f109ee270827b0ba90a062a08c4c84fb37b46d384f9246e4dea13dc4e104f614d42ee8283189909ee32b8c8304f6235c43c8587050a0a042d3827c850b195c641827b11ae21e42c385a304fb313462d84f304fa2c8a140c2810de226cc4da90a48503195c64185870d2e0a1429a82811da23212140c2850a6a195c64185870b4a316c6268281187a09ec46b886110f2252c90d83e5089a4e8c6158041051319446384285989a26d44d985dd04161a5c32b8c830b0e0a1461e85391da21e7464242858d2e195c641858705063b441408c848507195c641854104662a62140c9b3136a16ac360855104ff08d42ee427d8ade071460c427b9f76313213bc68f24e109d6389834703aa4c6a128cd73038a2cf2125c24b1b361a9c6cf424b8d361a746cc40e79b3a368c34c8da08073023403180e70071090e0fb81f511e5010e0218580848316b4166423f8146414417c423d8d86071a11dc6951161089e68a854715b1089633f8679063a1b5a03bc69d00ed088e048916e84430f7c748420d8aa637b2101c4ed0e0e38fa100d1ad210907f61ba8377063e06120fdc451130619a20f9c7510682232a0f8c5bf221d07be2ef86fb204e19ea00ac0150e1e464201ec5370079075e8688760835712540d541d181b617ec85181cf803e051a0e6c4f908c24ef428c40138bda0054078892d048a015400941cb8c4a449a0e4c7390b521b2c3b541bf91ee206443c92b1072906ce5908c3b026e2a5a0d7c0fd016106a63a888b0833f1adc7cd4191834a0dc20c6c7390edd062683081890895062e73c8f7305d63db20c4c4a708cd061ea1a849512b10606049895080bb0b4402e416f90621bfc300416594160dc20b1c66b1fe60e4a0b0c7bf03cd057e0908205219102be02980ae82bb28dc6c4415b80660b74171831d1d49055e230841282ab150c355414d829a055470982a51f3d055615782a11c2105367cc8e0f05523e5a0a0d2970c0504fe26186e0827b1a1450c413198ae2d545d18f7918b104be35b876c825b1aec0df411787da3a0a082c40b0a3103ee37e86f90fc903d6247848b07aa11b2079c231014903b609b87e481b700c4010814681af04dc58e40c5987e04dc59240bd9d0a02f42a385491a11030e04d806f064233e2060c09b09623cca05ece85017a353205fc4d5091d02f674285451a2502ee05d8ec70322381205dc17f030e37ea05bc5891abd02d669f85911ac502a66b28d411ae5029e04f8ae5158e14dc56b409f813e4a8c55e409f8a862ae2044d07f0b7101fe385871306e901e611b83c280ef1a2c2f086e10912180203ac695233901c634a80a3233d0176341926480a30b449d540418a7200f627683ed0a1100de10b85b8802b118433f4013815a0334080909705bd003e3a7871b25a9003651b875a80171c443848372800f37f40c5819b1be100161918f4680071b3c36b84b30cfd0006001834d002a39540068e4d000200140038f411ca651ec72b833726b5001e007800b0002001c0024003801e002c00080050006001e72c810f060601d2001c0151caa00040068e4d000a0324063800f1bd6001c0ab80131cb6000c72b947b0612394c7348f4104860adc31a836300a1000e0098e5b002a3954001800d1c9a003c6f5800b1ca2060400280e5000e092c3d08e4f227e00dc01e8e53056e099a009c005021a398c00a8e5500060034726800f1bd6002c72881810002030c05f80e5061e25a473480770f1e004c48c40158002001c1858e5b0152003472680050006003c6f5800b1ca20604072899e8007003c6f5827b0002003c6f580031cb60c041878e59031a39a2001c0010186003c6f580410006509a005c001018600140078deb0212396417f83011caa396c0058041055e000c729400b800200140848e590602396c17e8e57060639a417f8e55018602fc0068e4d001e37ac0058e5f002a1e3ca29813f0a5639940e68e66802b00140078deb001a3934072823c801700041808e5b05fa395c1818e6905fe395400280cf0c6e51943fa4001801a) (q (ReplayFast.packedGroup 6 0x4fa280c4610f82160428081d48c2316942eb43f1909a115a184c74f20bd05261fc8512805b04349034023a5da05c2003c02d000e184c85d865d145500660a48f291e55001e00c8023005a051c003802d1211001e00383c112b503662d2876a80df0f1c1f8406d8df21c043c6406b89da0b02012d0570c09001e4de8025128a01bc036806b00460064164865b0caa193412b89b7134e26b478d8721113623743a28535005a24240a38006805b18a401640c986123f32013c2b105563f12012c02d0192184400c80270046051c012829f04ce01bc036806b0ca2036431789771d7a37d44828eea8c5f0f049fd40d9853e25aa064c29f01b2032419f86118c220a7c00c802504cd184630882ab144d18ae2ae90ba8c53157c036806b046606e2013c23327f6009a313c699000918763a78830804f48cc013461b90ca1a2c30d40278abe138401342958d220a52013c651004d186e2f08f648c27158c2ae89108c2301ac51382a30c1f0a9c70d45f58be61b0c89245e7922a1c3c3e043238bce0c8a157c2af1c5517a627c8afc8bb71c6488f45cf9eea0d5c78c45c586822ff22e1c1230a220cc22e0d2ad17ae14e45e645bf927a16d66e392ce83c73a1c0f181e503be39da28fd2550a3e3152179c80105e5168605180008b3f3ab48198475205d167604791348aeb15d425892fa8b371ef441a83f28af71c6438d8d288af3411428c40bd878e128a053c0bd014d128e03484a3228515de38a84ff8a0213fc01a45698eda16ea2a9c5390a862e1a2a7c1a1023e44ac0b8454b8bba082c2ea45298f9a112a118c231021d14963a5875119bd148629c8d068a3f31b42cb8c4689e317dc2fc83a489cf425c41987c082930d5c0a444df96c6096c5d844cb80023bfc1738f028993314c29c8c42818b031454d424b8eda4ccc3b740e78496039a08bc3ed2326045a08ac1151e02145202bc48b00ae121a263c4c719fa1a545f344c78d261a445e444bd97da2f9c3448d9283f713cc0e281fa896f11840e344af89fa051a252d3b50e1e1fda250c3fd0399126e2ac8e02892f1a5c48a44958ab237e2249c68b12f112463a787511821122638c868b035111f610881d888e313bc0e28751001e1f942e0816088bb05d437e86aa88ab130c37344538a86404221bcc550a8630d2219c3ff01e110b6259846688571a0c00244299dc6310a212c0310042053a210c1c509de107e50e936a883b2a7459381371881106e3bb90a703a910663458c2c882f151c67144139b0a151469d43e1888a123a1eecd7d1b0247946c443db8c1603c41f143d387fe004a1e8c4270c150f161078776825304a4a3a43b9873a22ea1d4d2c70e6232d21d3ca371ae90e960a1814500690e8e0b48ed2872b1a448f143918e52473a1c7c45d27d90bce34482f287171a2c9d2437984664dba1adc0dd06b50dde24d890e81e7138c079407b840e01ea04ac09524110dbe3ab92d0869f1d041a7436d8e422b2a1b5c34925dd0da63a6918a86cf1a1480a43638e964a921afc74d25750d6e1d8928486b31a146e7434f8e3e2aea19dc34724290cc602c90b880b7051c0a5805b1bd90cbe11483c283ff01940ff9184865b1c2c7a542fb8aa6175216fc4d524ed0a6e18f829a850b178429c8284852b0fb42a18af88447088c1cc42898f1604fa13dc5e1007a3f5c08b4005800a319c626827b0a7a0b7c641427b8512320414a8c8505be320c0028c67189a1644768869d18f21ca43a288d7207609ea16fcc4d052a3214394800518ce164414482fb19010a56824829518560b7c2c3833085bf0cb4641873305be1e0c54c42df800a319c1448c8109860b7c2e3888f0f162234437888b0d1a313409f86971f36300c8508c190dee06a216fc32d27ce320a14acc4d000a319c1978a990a7e0cc42c38295111642fc5914295852a0cb464182df11621c6c90c8c3c86630cbc54c832d190624cc601837b0cba2d72197c32d2526320a16fcb23183200146338c4d18b616242798295065a320c0ba871905bd0cb6626800518ce14f439190490d560a561448294864717842f487748633412435543118d3a3fea185c39d22410c262c3876b0d2e04fa16cc717219d0a26144830905b23132184c65719060c248248bab23e2235c4a08c790d7a3e6c7828c028613195c641903b190a1c7c3a288d723e22eaa183c591073a4562182c7210d261aaa022c5ad00890a16142894a86071aac3a286ff12e10c0627590eb00fd09ee31f827a85fb1a3448142d9800a319c29e82d88113082c04442fb8c9219743298c7916ba0b5c63842d98cae320a09fc68d027d09f61929252800b09f46418005131509ee6389029149d001613d8c81000a161c13e8c830e66321439a8c790e3a0b645ae82d705bf194c63842d984fa197464142d78d3a34d488742c18e361f9214ec5df0c010a069b690170a2909f613e8a99053a0a0416f429d84fa001416b829d05b240ec38b858702a6085417d82c1189a05c417e811f1b4e30f2160cb230582316a17dc005042a09f416b8c4d02e213b4279811f187a369c62d42d7989a14d416f815305fa0b5a16fc27d15320e045ae837f18060b6464280050b0e09ec17d8c8084fb313413e8c3d05b2321429c8da505be235a17ec53909da0b64642871f000a161c29782df10d909f6119827c85f723cc768839b0d3a) (ReplayFast.packedGroup 6 0x100c305870f0a2d27a62f286a72521279e2af863f07fe0b7c26a80bf26ae45cc225495992b230cc29e8c36881f103c22549e5a6ae112a4dbc74d136d277e27c91ed1e25276616593aa93af10246f641c183820e624e7c70b0edd272e3448154937b13543fe848728661dea4dbc68911610a562a1829487531c8c1d442d78e4e0b5a4dac53d212506ae07781aa93671a0c52647f59ffa1fd22bdc68b129d0d9638b857a82530d9409447938d16466a0e0c08f038105d63a881748de71d343c9416f8e3205ba0b0c75102c109d61a48274830301a40c041418d26050207dc6f301f526b63418a40827b1d3409e49a79e3e50624d1c2bd27c9267e42b939a861b0c347ee438585460e1223dc69508f51b7e9f486de8c3f187c164487590ea150c29e8b2c9337266c29c8547154d266e5528541197520fe41f846901be054441e498d8d7617624c3c37d18091b5641586d493071a6c1c8497d955a150467049778aa237b46fc84f921da4efc1fa846892eb13cc2cb817484273cfc10981b892e71c945b44971845e06c24b5c587014925a62af8afe92c708cc91945218a4234442a38ad49173157c45c495f97fa150c5fb495d8ea21d34647495b8abe021c46649598a86254629c8c46928b1a0c50a493d8e461c9464d492f8376047c0dc46d5895a1b52490c3fd091d101620280590a3515e633a82f9028e00d41fa857885f3156428a855905f20e9248ec7250e42329a442c8850a86353a48dcecf273a3a247b1491986823fda47fc7510e9a2dca416cd471059163639088fe816b02d42c68d4892231d3496685431b05243e69985431afd24368e38c3a916708b4459490992122ee43428bba92131a243498ca8920b0fb449149038ab237b2480c23327f51ec61a087b091ff1c8c3928c9c84a3094466e48f5a55e3012479cb4b06fe2982478c14b000123be380850889ff13fc0e9858291db2e945d18b9b037e2c22475c7230e42312a471c3b72861238648f82610d8e119a0fec71103f905960b281b091b713f413282630069234e33a88b4919b08cc0dd48c783420cb245dc0dd01960cfa45bc72117d120ae06680e109d1154e2a9882a916b0e9499b48b38b4e1762449c5430a7233aa447cfa91a8619ea414c3ad1051221e65d853d19792216691853d1a29220e5ee8543177d21d659a8b3090e749ac2dc485d8e760edc2d5876e90b733142a08aaa8ff31fe45738d0a90b3295c55880a314f5215e42b8d0d0a822b0242bc5470a722b4242ac53509d64ad23fac5591b4e1fd46f6454d89da16448c18e151c4e04cc0a9854c909720ec02b484784664b2a3f0c7510fc1211638b89a4830b01fc0c2483d907a3c4a0e8c1d126fd094e129867c9087155457f48418ab206d241fc4f9277920f625884f91e02160a41dc0cb250d20e639e837306ea0a4c0b6897489cb2a541c08b5889a7134c27280e290674d4447b482da56e3472415cb7d0a7a2e02414c16b06e1209e41385150a260fe41d2482789f619d41d2840b0a3520968e58004902b4eb428a47eb8fd62a342a08c328fd714e42a38a8e844f089c29c8541159109fe27c87ea83b716ac33b827f01c5048609081da901724cc25c8f9a90131a4c5d648078ea247c211fc695047d201627680ec90070cdc1e147fb8bba175c2d386768ff3150429c8abe8feb0fd41d240f3a58a03ca3f8c34926391fb61e684a28d9b1b3436580e28fd748048bd47e98d1a39f23f2c74b1fb51f863a68cd082d305a401a47df875a038a3eec28b0fce000e001867a837f0e74994858d038a06fa2ffc4ef0bfd1f6e26d85dc8fb314d498a47d1873a411c40b88bb0b0e4dac0de8f128f93077c46647c3838a1f0a3e2c2cb03dd1f0e467881711991efe09783b107661adc3de83bb0eb11ef619e90ae8f630b4487a40458e7624cc02285af0d021bba3d5c5ab23a100961f280248f5308744a947a7866e0ccc07147a3875e3e6c03383c28f434e5c3b6479d912a22a494c404f89f2369c8aa85a5009d1e6e6d385a50f334e9c02d479780460dc23c4c10500691e1608286b284970efc1254781875e002436c477f8b561b4c3b8477d8ede49143b6477588c208f23adc33d0eb51d8637687708eb71a0436092be8b8703fc0584007800e170a2bcc0070af115de003857689ff001c27f44f1800e13c2198c0070661092e003824a874b001c1d243a3800e0e8a13ac00704e9030600380c0825b001c0964067800e019a3acc007282d1c3600392f08def001c3d846ef800e2762370c00726891b7e003937c8db3001c99846d1800e4ce2362c0070f451b0600386c08d77001c95c46b3800e4b8a358c00723e51abe0038fec8d5b001c40a46a9800e484a208c00708211a0600390a481c7001c0714677800e412a01ac007006919d600390448b0316943e0431b8b4a4554569858082af1adc2308157122a094c384831b025d19c6003873903924d1214ac3ed052a1bec37e8fab1d050e561ca90248cdb17cc9924669859619ea179c2f312c9180e44c87030c0517fe0f985ff1cfd0bce179889e8ccf0d0439288b68b7f11442df4665805e46a2166c70b25f615d41664663843242ca31ec0b3097e0154078463988c21e6c2c046378ea61bfc4b8894087c73ff41f1858f800e163a31ac6c312cd18c63b68709122918be92486e28c533be409f4613918e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c99e85ab0ec130f662281c5163530d62eb83c3042e16ea295c22d0a5530ae37885dd0a9604b611a812c9833111c53d4bef9bda16ea5f6c40325f21ff206dc0db107d2f7e0028c3f18d230143a68a408f5708cc2af80870f552a9653d85d694ff161c25d85d48f571eac79f4a7d8a6a184411987ea94db1a343478b9c845308a45364a6f8f020f0a536c22f17bd29ae116823517bd298e0dd81b7040e05da52fc461122a089455284ad895a015a477c8ef116111e623c813f0f97113434b87ca936729f44d98a7e816b29b452f8a6b14de017453140a9816a1a740544beb855a0bd2502c53f17d50bc639182f08dcb12ec37249f5946a281416086ab0e4627d25f4c6b1091d15ce39d93c08ad30b442b943e1887e0f82171c56905c50ede39d80dd076e1e825f2c6c3123d2f7e9f486c687c3427c1f04bdd89ae112a5bdc0cb24812c1e0d78f3d0bb9259625684ab0ee11e765838b7b01462d22294c79d12c9029629480a48d8f1b2436380e28deb0d049e743cf879e128a335c8ab11621c6c37a8d37142a19aa064c88b117e03225e8c5e517a12f5e1be8bb297ab1be43a24573838a15ca30cc72f04f218647bc4bd387624d024bdc34112f52f4634c8451098626b2599c3990c5a2cbe165844d04c12cb65998b2d09e62cba5e4c8df112217324b9c72312e5230e38b88c29723096c5624b89972227f45c44b798cee1772599c4ef09da2cca5b8c3ed26b12dae2798492968f33c46bb836d1af124964928c9f0e5a32b2492c72f0e62355a18dc92506352d0e3a88b708e032d0c5a3869516f114263a286ab11ae1d4438088610a122daa2e1c5c31e7a1bc25c9c29926b6093c01d4b838aa62e4c5c5853717051ec634487b08eff037406f83b30efd2dce5b98bc90d1a2fba309c6130b992d0e347868d16852f361ad8822978f34841f68cf495531d3c3a88aa89437415434290bc91c71cec47141d38b5e074c6874a059436281451a806a87af0f5c3054bc3a53e20c2115c55f0ce608aa5e0d3bd08d2339c06f81510afd28b65168ac081c32ac407089dc95032a046814ae795ce364a5dfc67f0cf21b244114bbd8e760dd48d6876e977714fc85f493b8e1624ea5dcc7510e9a33625d5d05b04e21db2104c2090edd2e06493843d1b4d1dce5c085d88ad30b7482080dd01c21b242b487729703110c2eb4b7da6ce1dba107c1d9041e08443b74b738d2a1a3c68143d787ae39225b6c7631fc219e25b4c85d0d81056e096867a806b163c0ad80348457038c11587fa876b1cec1da91809127224c67249ff93fe14e45094b658e461c846a84b5d8bbe29da5a2c5e10c2d2cf625c8224966b45e424349e593ca121a598ca4911612b863498bbc948f1a2c57086930a862f4a443c8870a72150c66149cf8e9e1d445548541198118e63a783048b0316942c08639139d28de5238a3696470d0439587190eaa45644bc88210b0e13ac8d9936a960b1a443498bc095fb1d2c3a78d7495f3135c4904af180a602fa577c0a31f792bae5798af50d362bda1d3c3a717de1a2c5f34ae18d261a2c5ef46738abe2b822fcc5f90ce529ee9728f3e948f291c3458a7a95cf33541688be690974c3c42546738b1e19cc04c82ae87b30f6483c928a86af3c941ab8fa095b34a746c34a159a6e285465f4ad395a634bc6964ad586a638e2568cad114f2365222fc5f702b7056c22f4aa5819a033c36b46738d9e163c33980d315492b4e69e90f71a712a163a5924680db01b43554a798d161a446814a778cfe0c7433c406d8e963ebc0364a75950a29d453c8e1514ed01b60368d2a95a31a343458cfc959701b407d4ac98bc22b12563cd9d1afa16446ab4ac58e324622560d2e70cf11196018846527d52ad68f782c0850b2ad456a8aef158a0a1457544238846112a55ec74f0ea2332255dcd810b22356a488c74b12212ae61c78f61006900361b7800c946b27ec5028a350a6e286a558c2dd00052ab69639158954f151c4be4aa58bee0abc83c86d688bf117c33f4a99a4d215fa2a2caf11a6215146be441388262bd2540c3ed1a75293621f848e94932924347868d0d162f0a524ca4917ca1a5467d4a498d221a4c5e34a37948e2a020f3c7d703cd0e9e34786931b29057651b815d074e16246b04a478d1e1a4c5754a418e4a0552155ca4105620aac7e04a419c3e0a8c7144a3b81c2033c19f49dd93ba0892518c25b047d0fc61f887ae945b3d7423341cba6b6072c48f4a2b943a0f0a50bc2a31c5904260849322863b0c7416e42af8cf619f404d858e85530abc50b8e2105523f3a157cfe5055e3f0a295c2350d8106ae29581aa944f289c15382ab1c65289e71582b31fc9287e2c686aa943b033406e82368b6b0acc15882ab1f7111c638d8470816f16d44b240a9816e02a250ccad71a9a087459b4a1585a22f52508d327097216e2054cd4b1b0e165c05440b79a8202dc0544a0da5061b9a505c10b09d1282618b86d28c071d44160446d8d161c6c12d82b90c0603b208bc1370bc2045a18dcb05081240148b28055015a033c080846d2135036642e873b0b4a036402184b308d20c6c01881d4937b0ff44de4a0789f2277c1ea858294030e3c359490f8e421c7c48740fb81f61aaa4fec7230a7a1aaa4fcc5390d5527ce1ce8f5082df235c46c889702dd17fe43085fe93db161c8f349eb8ab2) (q (ReplayFast.packedGroup 6 0x96c5a78b5316aa07ec5a640b78a5202dc1688c0b08a230422e0cb9d16122e845d181fb1735013e29a804f14f915de194823e8ad32e9c6138b1f000a30542b48c568ae30ca4461450d8d864a02235cc3708d62a4a25fcc69052a30fa235c5470729103625f8f3d035e4eec05889270aed0f6e1e08c2a87b30ca422a42d38b0e0b4a11dcba70476309a1ebcb29014630c2118cf7917ad0216271808504610a869f789d484bf1a5c79a42518e461c8450941cb9fb227ba0d0c7170342235c3a286f90f9d068643088ee81b338dc2ba8678816b2e7c4a58ba0815315445bc40758c7e01d412f840303960a8406c8509075e02d4328839b0151036612f81cb016a0682054c34f20761c5c5e280d911ae1d1446780a910ee22a412883d71ab214f46bf43d7800a2ec402e8c1e84a3094456c41a18ab21954328840313d6182c0a281430e221c242f885ef03fa1bdc83c83d90342031c740425f8caa097a0fec70f03f9097e0e582a1075e02d412f865100ea0f5a12fc1cb05420ebc12f42a187b6100c15085350819036681d871701b1103697c851287b718fc05a8075039610341ed846a89a31e845048a2a881b195432880b500ea0a841ebc911110a347c2a9888307ae1702150c63f054202d403a81cb081a11ae7cd880b0ca2282451586d2881b1954150807510e90a8603a81cb054218fc1edcf9b0e7619449cb80d30642002c1b987f10c160d1c35642a18c7e097a138c14f0375097e3288075054103665e288b0816b01d40e580b507560ebc1d680d908064c2c32a89770ffa18fc385870f0e2613ec27e846b080e051c00f8297278503ce9fa833f0ff603ca06cc1cb00ea097c29a80b507560ebc1d680d90ca20e6c32a8bc520761c5c3a1932b22a222c42a388f71536382c00240d984662bfc2eb8b7909a2025c2dd8c8307b502d65f6863f00ea072c32880b5111e072c03a825f0ca214d405a8271064a195481d8bc5265645442a38a9b116e001205ac25f00ea072c3a093fd016a3e6c49980d90d2e161c561840d133e14344cd85e5204215c40e28b2c816b195412f93fd00ea19445e2871720764cac8a888cf0a8e22a454d80b513660f5e0028329116d097e5f6825f00ea072c32883d71f36202c18b863f0da50f5e03a863f05432f141a7889284e308cc31f8aff109e10ec63c88cc84bf09c40e5825f075e24cc2e883c284bf194403a82710abe195412f427180ea072c13886510c7e0ebc9fe814b01b23e6c39d8757069a1e845d5820f019a0c840588e9d28263bfc7818ef51e0e3b5c77d82a1227909c603a883f207609c43288bc50c7e2c1c74e83d6907f19449fe865500ea097e5e2825e85770aec0dc43d5a77e369c6f683d5107d22de34d88c2855313e41544893a0761aaa447c73b1f360c5c3d048759f7e097a42bc5b908d21eb2427c60b247e002a380c20706e115de96285d88a13036c4934479868e0a5a203c555265e210c9df91fc8323064416443f7a5be46b41b843d785b222dc35543b58e121c441d783b50f4101d6078840300e902a61a787171fb602a4474419183220f0a154c9a71531089e10a8f1280eb195403a41099b4a250463f40758396089c084865101e218fc1f285ed0e2e21d42a988871a3e170419487510d1e230c34b86791f36113444280750d3a224a084c0f1080e072c1fb84410c7e10f4328822707ca17b41549309021228ec19f8c810196052c1eb89dd16f624ca1ebc63d27d21acc2f683d7005e07540b88edb1496296452d8a5308f229521ebc84f0aed0aa6078840727d2072c1fb86b30c7e19442f68857077a0aa4284802f0e021cec1eb4701839603c42f686510c7e101c9f483f70d66215c1de82a90a12110421e897c8a13223c89880e08553215c1de80f1080e4fa40e583f70d66110431f843d0ca20aa4017897d1f3608a45de42a981e2101c9f481cb07ee1acc220863f087a19441f285ed111e15dc154871d0e0214224bec0f107ca17b40e5834f055614240018a2690af03c432881cb19020f0c1d7915105560b62427c73b1561000e3f3828f0005097e16c915081f303e412f422781e2100c113450d92fa2a9c29c8aae844f072c286865101e218fc21c884f135a25a42c3822714d63e6a113c7170a42089c42b8bcb069e1a743478a848a1b03c4201865501e2072c2868f9b14d626b2286c65101e20f9438b843d08722bfc99591510e96369446b8861116229b4062850c935b10f49c0447988f225024a2c74f0ea23232170c35b05c1213e21c914a88f323743c588d7109e11e2155ca6d175a1a5461641cb935a25145fb86510396251432a81e5055614e45fc42ab855641244c3d2610d550bde5f582f6928b26b432a837d16a219440e581e5128a41241be87250d5614e45a942ab8d061a3464941cb8caa072c0f2c98716bd072e32a89ad01e207940e58b4b17ea0e045438c8317fa130c21c8441055507961f2872506fa2d444798afb169e1a346418c670a86130c3a288d711be213c430889108fe14340f285cc990708cc640c441087a06ec63cc92f280931c60d48c0c97a329f424849ad8caa2fb4201865101e218fc63389ad16962f441c08903150d26b61be8b4f16be00145ad88f309861a642f28903135a11445aa4bd197fa30145fa8c01000a2f445fd4c67a1fe2d5a62dc37d173131361be8bf48ec3) (ReplayFast.packedGroup 6 0x5bc29e807514921c5c3a588b1117e193403a8a49189e130c91a8c4a82df02dc38b807514921d2c47287d5119e228438f8c25163a2e9463480a302de2a4c0c9832511861a74177c64d18c9064e043864d059208ec632416f8332064c0f64109821202dc1778c6d18622ca4348837919120f5c10e8a9f07c61d3c37c8c610e8a05bc20bc3e512050f8e34889fd18a50f5e38b87e90b9a1be48474379a5fe1aac390864718fd0bbe35682d8821301d41778109016e20b2177c1090cb601d4524814f85b231da08bc3ed0341042632d80b70212045c0a7874b097e01d438b8b31114622fc12a832527c209f634e82758c9a243212ac0870e3e1934164890d047709cc2f0869d0c2d053e03a8a4905b1045e6368c43052a30c2084c0b700ea042408b8c63105a31dc6398a95184e2c7c10e8bc91b49045e03a88f3021302dc03a87170c8e045c4168c7702121d2c11d88d6822f191c05b86ad022a0424487809f082e152423541158e2e235c2e08c70816f045c05b8115029e09541d78f9b27fa0c5c339833e84ab053c08a80b70466045c13e8843265e15542558255186a22ec2dd42558aaa13e47fe864b1bda0f542d38465116a205413a84f116f20a3c16d825484fb053c08a80b7022e01d413e8c77189231cc6138c390e961c7c34689f884fb07ec1778743132e132413e823307360eac1d688e90cee25aa13ec23303f60bbc264874b0a6a4ff451d88bb1d1e16ec57f827d09762c946168c3f0f7e2eb20a7c847016d045605b811700ea196c5248115075e24cc42e85a51f36202c9fe87970d2e0c9419980e313c2230c4dc4115816e045c08a80a58466021c2af81b9125e06ec0b59405084a053c00d83d7075619dc32680a4822b08cc421932f0aaa0454255808703720de4497816b028a101c2dd809b0aea0f8c3f183d685df1c5c87882d905de32221ebc55f0466021c0dc816b27fa0ccc5bc40b7822e01d447783d70ad20ebc49985a51f361a5c52484e5016e12442868977153629cc2b88a6092ef0e0445b8b5f169e0db45ad4569a2a21d2c27287170ad22a6c5398a6115162944441c329146115a638b8381116e2d7c5a090f111b20ae21ebc8ef022e01d41eb83af126621742d28f9b0b0e1e5c4418568920b0ed407145698d2e15a44d586c691070ebc3cb89330b4a217439d83af126620e47cd8491076a1e84363890b133a26c44b6854106091e5e11a8802881b25d456e43d791de2414206807514921e5c54f8bb118a60f5c39185410d5615446d8479780ea23bc5248797120a1c5c3a58977153629cc8f882d911ee14d4326874b11062a5c6f683e51fd125de03a88ef14921d2c38b88e505b21f542a081990326308c58d91d3174124164778075120924463fc82d8920b29243f590f10f2e0b640b78c4307da30c2479ca4911e6310c54f8c3107da151c0d048f38e2e1d2c16c88e50faa23cc5458a8d16e2193454b48f38a8e06640c98b9f1842474c58c48ef822e01d447789330b4a3e6c0cf86970cb602dc27248ef80ea196c27286ad22a219143a582d9116e29cc5308a9704b62b2245bc3810a822d4a3cbca95189231dc2a082d8876b0ebc39d893310723e6c364828b076a1e5a41cc28d1ebe4b7c8d64117907208cc08b8555072b210c60c932e822f045c03a91df27ae223c93083950a72224e5a9837d17f1223e6268b4e9073045c3cf473f8e2e1c7c3a591591b7e18e61cd832527f9045e3268117107201d43a0865e887715546f6843b14f518763a592fe84fb14d4119871714fa2bfc2eb84bb0b0e13243a5915904fa36fa177c8d70d1605bc63883ed0831045e41c8075022e0bbc29a86390b3b14d452491e90e7e1e6c43a8717152e2a3c5488a870bc21874279859d151121d61bf854117f11cfe8f4853514921d048b6874b10ea2a6c39f874b0e2e22c441888f711320a74441cadb221e2a5a14ecda71bda016c1f2829d024521d638b837f0332064c5898b9923422fd2177c117107201d42a882ef0c7308cc2e8d32f08ef021c53d42ef949247a416c916d0f3616341778aa90d550bbe1bf8b99180218e45fd4117822e22143f5428586fe151c5fb4117907201d444285d123d2045c5248883050a0bbc0d7858d0e8a1aac0b78de31b6211dc54542efa65a223a142c14b149212ec79e858d050a1d147f586ab11ba36d46d8878b28260bbc37345d1910a20e403a91e9022e2924441844308921634355874f1126174443a8a9091274cb4554411786fe2c4c5fa8c01022e2fda447caa9143d221611980870abe2a92441c2d922d921d611a822d2026010c42786c70966030c50482c8909f0ef43b84337866e0ccc00480e28d5f00cc01880210d5d1afe11986be907f0ce4004852b0d7f1afc1e148398cb6211c3cfc8f3070242da2e9c7710786174c37846bf8d7e1da400487810da21e7a30cc5e10c31119627c846489ff007427f459d8e2e16720a4c4fb02911536394854c900b0d2441c47f18ea21f0a3e7c71921d10c1e39483068f7f1c6c48247998a76201227fc0d109fd199e7b387be8b3b1d4433341f983f2167237bc7991b4d1ab63488693173908161028f128be308bc1e1428991ae237414484188bdf35dc6c6813f19ed170638b88d708320a5461283ed02dd12fe25f8c2c883306a460541fb8d22106205bcbe3000a178c2e080b71d32))) (q (ReplayFast.packedGroup 6 0x4cf42d487bd066a038a235c719092222c2232c4db116640743de86f100ae116434044538d2e071a12fc91704be241a20cc46109f20ff43d69191042221ca1f4cb0b176e2ecc5da854308a633cc0ef8dbc81fb136c230848b212e015c07e89ac87c71a5c33440418bfa0102096c22d0259064e5e988232791045e421932f0976161c37386392161010602081170326223c6148c25016e095c1f18e41113623744a0853d18450f8e32d81fa822f045c02081938c9a223a08bc6ad00822fd405b82571852390444a9047022e30b41be8b4f06fe103c54587ab1861045e32d888e80830fa402083e30d2202dc12b811718ce05bc7f3411787c6106434880b704ae196c7f3924d0c9a1a440c9811688331a4405b825718da3f9c20bc53d18a50f8e05b82690d22196c20b83e3016e095c7f3864d0f5616721f1c0b70832095c3488fe717a241d41f683e288331a4405b82570bc23f9c5e88ac4882f196c34880b704ae32248b68fe7046614d48db8bb10146174412b8c43206a0fb46d79076881f2b547a843e987d21d2c34880b704ae2b142f080b704d219343a58c6513fa312a1f4c74b0d2202dc12b8fe720ea2b1429a83e507da17841f1851b0a2609a402c84fd110a051a1f1cc3b0c9a4f5a020cb1306fe2944020837d15f602dc1ec8b1d0d22095c7f3853d16350f66119932f0aaa11da020c691016e095c58c83ed0c0a227458d886700810f5e9448004872f24bc748430592a230da145c03f00f90a2627c833b0fe905062f9870c818314f45fc40b7816e01d40608c27174e1a546318c150ea204fe4fe8c4881932d0c5c440c1816e032414586ad072e030461289fd1845030606080b705161ab409f828901920e5c03a8717060a05021cbc74b0ea21d3400293b7183d0de63a88a88860b1c5c45889fd117e2e841ec8c4e82832c7463493d3174a0ca405181410dfe08fa09fc0c1169e02dc06080c905161ab41448b570e2e0c145b18f9b0d2e1b0c47f88b1117e04fc5af43058e9627f45a9428b818202dc03a828905150a562c3866285170794447869118ce0a2c1be938b18b63eb445f83d885170a2c3a88b4c8517319c34889fd11250a2632280c883e323dc45f81f1246904c62f08899114a452472040c9818202dc03a828b02623e6c34b87410e2e1ab406482890a7a197c7cd86b720920c12144c6ad1f361a5c14a819f05120cae47586aa852b0014824813d0d561c849d840c98d5a4f4c0648b5718ca2e946128b1d112a1c842f080a31142432c0a04131816e030463386ad0f3e01d42c6888f052a4f5c0b786ab06061d143a783e511ae15646f6889702610bbe16c84df1fcd0a2e06080b700ea1ab4177861d051614f43568717060b20c444c8b5317423de462542ef98da4f4c632874b15910a2e3568115822a0b64936427396b60df4600416f8a7a224a08ac2d925fe1aaa064d3d31c823192060c64d016e01d40648109022a05bc177865b18c614f406087511989030603a8a491f361a5c4058933075e1c5c41888b1114a22fc2f7872101820c943718d5281831a5c0c883c304e60a2c3f382e9045e185c060937085df3e6c34b82ef14920c1419587510df2334c65b86290e890cae38b86ab11621c8445f85ee860b2d1c3a88ccc85df24cc2c383af0672067c37783c317c61f845198219108905be03a80c9016e05bc0e0cc630a7a31220b7c0750192247432d8a490d561d4460a4115816e01d4064816f021204547cd86971266161c05b8075019207045248c63184e0a2420c41c1821224cc2c383af016e01d40648339033e0f0c5f187e1043221146314115819201d48f440c98c9a01d408480c9022a14f432d8a4903823e6c34b8c230e2e0bbc4588751181d0bbe45f813f189d070605b80750212032408a853d0cb6292461181938a7a2e8429e8c0f18961c5c3a888311132233c40b8807117e14f42a185351fd239041f282ef032637b4627813f08aa1a5c172876d073630f41cb41938e2e1d4441888991c8209647f483e90096233c40b8807117e150c25f819312be264c09f845506821a7c35082e506560702177c70b0a2630ca08ac11500ea196c0648109016e045e52485350e2e31a45d28c65184a2c7439085e10146045c7cd869718261d442448fe91ff6228c04383e50976103c30a41178e422c7429a871718261d442e28b7111ca3fa44bc8c370faa0f9427589030a2e315409981c503d5045605b924d0193193408b8379021202dc03a865b14921c5c08a86f90e3a1c844588c29019231ea08aca490e8a1aac18183e5149204544818490822f02dc5828379184a0bbc5d28117060a30dc3a78637082e31521bcc109016e196c32686ad0e2e0de41eb89331f36161c34b83e30512269420c821d15150a2638b87510df2306c144874488331c5c35582fd0e4231ea1f1c717164a2c84144894087af1c5c2c687450d56235c46f87511122106458a8a89043a173460d4379984a31a4632836d04771d44609419396320a5458b416f952a15246314109821205bc03a8c7682df01d40848c270c9a196c3a580b700ea042438b8a49116222fc6318c7318de130c91a41098212064c29e816f18a5064e0b780b718d905be32d810900ea292438f874b0e2e233c450816f0a92064c6168a8b04760c94461869d0c9a30a211dc0870c9a0b2411d8c288327) (q (ReplayFast.packedGroup 6 0x203c0af88770faa00e458e8c47182625d462a4039861e14f46228c0f13322c6c0e287b90742383424f8485007203bc0f441dd8eae14d415441b9892a02da0d6c5fd035a11ca0afc1dd0372057c0db41ad8a6a06b4154c7f5050e20a4154446585b21194239c47306b731b4629835b18c111ce7cd83af101624cc83685b3078620a40b588e306720a1c15b82e902ca0d2405b8145006911962fe81ad18da314c4fe8fe72076095c23241ad8e760ebc405893304fe16bc05b87a7071e06b40c88287104d119628680b6873f369446f889111aa411c38f875f0b220e441cf915f0b8e48a44ed445398da314c60f84238ea227f220bc4d5090e02fc226809d061227b40f6440f8d5641d429a92a8844b118484b84cd044a1c3c8c887c104224c3a1d2c0cf09b2108a1adc74f13f90cee8808004866b10a40628b7703650c665ad8381152d05a639e86b306e60dd41488168835b0f0c0d681a700fe1e141ba43058a26231c28d430395360e045af426d8056006c136417d851a1cf41e18f5f25be05f213ec00b0c7509d627c838f06760e943c442558756038a11ec02f068e0a1c124416fa18612bc7014117967a19e207ec5ad2669030645d83c2813f16b43658966809f027c2a38549186d01061d983b10db21d6438486b8807700ec29a80c101fa010411e8149022e0024027825502de493424a83fd010e09d4225864d28fe1f343b5427589b2133437085b3041629ea0b7c16f18cd09ce32d879e809f0104027827312c61e7c326849106fe1c9447a8a9115122a3c54b834116d5045e08b841718d908f601d804108ca256208bc27522d900ee06087250082045c01d84df0e8a235c44b846b09920c6201dc0c10e4a17f401d904904632094355403b808208c4139800901820df433381570d6e1c2424887bd0cf200ec22d835b0db2038c8cb820b078608f419c8693168108c6060872501fa4bfc11886aa822f030408b80050d0a412439286aa84e709cc13e879e822f03043928305022e1d1446f889111ae010438c84df08d60c0c0d4846107ca304c84b848b1259045e06081170e4a01040ab84910d561c9438c86930e8a2e7c5cd8ba30bfe235a182c041022e3c4419a80c10b0212443928520822f030407e8c1f0ea2310c392811718da0554118c6931761045e02080fd12c645b2060c117018208c2142c461277d095629a92d2846309541188284847b199c38e86aa84630104182840f0462118411e8a1f086f1d445f9440f8bfa2424345804102ae3012182c0fd181108c64ae8986822f0104118811712c626f43f541178462300c3428117050b25144c3427d8466136c80e9081267a16a434086bf0d8909ce26d883f237908c602089630462045c4a2804112c6010478880fd22da0cd447a868b130d045e020847301fa045c601868512ba0104139827592c60102139d16d0b4a404c4e68671143d045e020858125b622148b640c181822ff207ec27501fa045c13987570e32147c3a58741155a0e7460989fd181d09d6139811701fa1a4c4764273822e09543a58bfd13fa2fe212ac6931731045e12a8041137a045c29a804101fa1c6400484bf04e60dfc2ce42738082045c4b1823190ea2a1a08bc255008226f4118837f06fa369446a904711ba1e2c46b804104aa03f43a58009050a1c7c38c812d09be13f408b85748463095402089bd008209cc02080090e3e1d2c09682310d55095613a8255060a09f21f4c69317210c169eb854318cd09f607e827504aa369446b874b04fa0df4142d1f1168109f646f889111ae21e4430874b23e20fa213ac30504ab15a414282750cb6257c04f82551a3d09d62b48285086e010432d800508a60d8c4b18a7284ab1d2c38c868b116223dc451827d064a095412b840f04e909f63a5827d118510de2b8865b0ad203f438c8a4712be11dc44387f1086d15a632d85688ae3002407e80410e3204b42b482850ae2167626f89630aeb2a2452887f1152115c62b482850082258c54345698e3e1d2c290c4df0d5504b619c84db0de230ac34b812d0a6a494c46244f1854e38e2229c96311e910ee119932f0876210a182c04104e7258c3cf40fd81fa010413984f109be0c14229857105b1114e00284df0e322f7c34d8363279a2e6a182c0fd09be010423085210082118407e84df0e3e1d2c38c82d91162347c182815503e230344868453279913c602084f10ad215c629a8df88ad303f411882d889e303f4118895f05b109ce07e804109be09cc4de846505b109ce07e84df04e511ce29a8df908c909ce139804088cb258c3f5427388c20b6429a93bf09e21fac1198aff0bae12ec2c3873e84631a2c57040fd8082196c3cf80fd0e3208c4139837d21fa2d04239800484e717f4484874b18ce1c7c0aa80410d5614d46fc8bf68463136c232823315fe1a5c2ec853527b903f6020874b08c24e8432d80fd06fa43f41398b41073a1a4c59140fd8082196c23093a101fa319c38f874b0e322e64349815520e601042648c9704622d9a290d3bf099214d48cc450d9bf2154420c44fd9f663172278c9630a41137e3458808899313e423081cd27d60f940178b5d0c01076e31a8bd30392076a25fc4db07b61f6a245c4e722f21c3c00f8a7688ef2c2458a8b1316322c74349875114810cd626d83351f6208b41df875a866b420426d86b71f62) (ReplayFast.packedGroup 6 0x2ce0a1814503ce03d413a852508be07740ae88cf0d660504226904710ee45fc275856d073635d45178d6680530aa40a18145005215e41a3807d850e15ca014c2a9028a02cc0f380250bfa0e9c0bc829f069a0e2440987950e3219342ac808702ca2bf40ae85b1119e21dc0d0802903ce0ada014c29f09f614440c481910052012c03e8def08ea390a15bcafd0ab217f41d3826b0a250aa632d849b03ce00942ac8da7157a193453c851b04d70f9401441e78ab642ea07ac14507f2144435983a301e9077659a848c834333b467a8cb91656375467741918e32232444d8e4118f905fe27c8a98822f292432c84c6809f2aec6d040398f82118408b40298e323fa463e4025804a00a42fe801b005609bc78880b68053009401c896d0d2600a4027817e8053009401c896d0d2617f400d802b04de035406880291ffa051c05b819105b24ffc4e441918a6a380a01cc025003600ac2fe803904d606440ee802512da1a4c0d041dd807200947fe802512da1a4c06a80d10b6626744998719025a0bba01cc0390bfa009400d802b04de064201cc02500721a2c349865b130100e60128039034327ec012817f812e034404d8029003600ac4ce85fd04de02dc391874511ae2354435846b0b06010c55c8587075e0c0201cc02501aa034438c8ffd0b6600e4499899d025b278429e89e3144624e44ba8a3880733ff44f080d501a216cc49982d9147227f45104025807205fc349829102fe1a4c01280390bfa035c5d884df0d5a04b4412417f834205fc01c87ea8343009401c817f0a6a06840ee88b70a6a17f413480b705221d0c38c92952512001425f8303139e41dc562840f11ca0f9438181330faa294420b8a9083bb00942fe8269016e00e44c884f921da37b46d393bf050a45441f2848100b6113400285dd06b208d41de88050631068601c802502fe17f429a81a102df0ff40b78af11c05068629a80b7080a09bc017823d028e24ea0c1c4f91b4e20540ee417f804a00e40d08381056e2bec16c9151126626445a9858705522d3439181c509e648742b7817f0306079c44042b7804a00e406b82d918a605ac60f41a183420bbc01c8291252a00947cd83af101621747f583030d0214ac1e141a18342369446b874b149d068601c802501ae2a7a07dc7191c5d035e7cd83af101621743cb8b691209009601c80250d260684148402580720094027802500720adc1ad8381057630dc60980d70ea203ea15dc9330b0e1cec40583af0e320aec2d78383169a2bec1cbc75124410e0e2c388390f4e23ac030c06107850d6e549837913fa2a3a15bc0250072013c012803905b210a45658c42804b00e492682b71266161c012871909220aec58e8c5508ba304a15dc4911266161c38c87a513fa3f9c3558831119e12ec12b86fb0dfa226443b80b70c020f94243844d0ada311215bc039249a0adc16c8c6c856f0b6401c8025056e1c645948c61043a1d3c28f89a4856f0b6454f42a996aa0e045484025807217f427c80250e763e6c1d789330b5e09fc05b85e9232a4ef41ba8371140202ac061429194e60e045a0402589f2009429a88151b4e00e42fe81dd80b600bc1378df9016d03d614691c2804b0b640128bb121e2235c38c89b70a1a0012012c0390bfa02dc12b827f24021c74137802f028e009449340398bfa00e407a82690323258c05b40f5807217f407a8963108e292207ac03903ba064429a82910466175c57f84ab01e9064601c819105230ebc405885d0f4e4ff20eec039016a08cc0ee85350bae2bfc2d185a70f4e4ff41d586bb132a08ae05b83971199077601c899103230b640c841b988c2425c4968a77003e45e20c8c039016a0a7c0bc834d032105ae39193b8816b08cc421932f0aaa12ac05a80f510ba1e8a07ac233186a16ec414816b057502d699788430956169c3d393fd075608aa01cc03901ea06e434984df008a2ec44ac8da511ae21e4430871f09be1a4c2fe8269016e20945cf8ba116122e9405a84d71fea16448af83e5212e2e8c0ef908c808b011406041b981ea25640dc40c1875e202c499906d0b66077406041b9837200e42fe8fe727a60a3e5cd875113fa2e820dcc0390bfa3f9c9e9825b02bf2d4c2118b4c81eb03d4349815f174214f45d2415f807203d426f869302f206e40ee8bb11b4a057c46b887917462e845d28dd5173507767cd89330dde2dec7f140f58bfa00e413480b701ea14d44138347037207742298535104e0d1c0ee851f0936430c1fe88e9073601fc94d816b0a9e0a4414786b113c90776405893311c616ca07ac0390372077401c81b90bfa09a405b82ef1f36202c49986ef033e41b42d986ed01ea05ac1f3884083bb0bbc1d7880b126641b406085b2837317f401c8269037106b66348c1b0846313a01cc0390343196c26f41658ab20aa20afcb11161a24ac5878929073d00e601c895905b200e40af835b1f360ebc40589330d2e41b42c385b3078620a40b588e3064a0ce414682b702ca0d2405b940d280a123c25d846b111622fc46b85c727c225046bd41919fce310c4e389c317620e0c5948c1f0342097412c88110ea20fac3bc813501f5057e22980451f360ebc40589330b5e1e9c1e1822f0d8e0ba40c882571fcd00e623281ad0eae07742d8874b0e8614d414f81790e320d3428f8383010e233c47288e9150a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc4321847881cf195c07c83c3075e0e6c01a800d0bfa09a485d81050296045c0a686490892039a0a6c14b0bfa4f4c74c809504b60ab410e94131dbd045e0a583c3075e0e6c76590bb0e6e00342fe86490892014c525809514ca29a45338a71066a3852082c557217503e650e90bb001a192403dc3bd00f5039e19a8eed056637d201ac657006903860138e2280f71cdc03d82970e020a3203dc02f068e01ea067c0cf0b6a183c70c40cf855a0a8c1588e24812b4a5453940358c92003401a8f9b075e017c6a192e104020dc202fc02f068e2ef201ad0bb0bfa00342ab814b087a11241348035003e007402f80cf147622ec8329307012a05c49aa867a819f1cdc07082490e22000a01ac00d006a031651d88bb20ca0eec4d1828c806b0034062858f00071cdc01a83470006092201ac0e11562037401a40c58692003439b802f01c24f0c9aa813b25c20eb41cd81a32176155c38c8a991996137c06780c50366455c21440cfa5c20ef41a4873727864d5409d802f208242ec2ab814b0892110c330800d0bfa09a406780e71bea065476c40e784d24f4c74c821d029a3b9476f80f91db9038614b92f51455033e2fe826925c2068c1cd83ad153229d42d88acd252a3bda006c025001a19744e0400d8cb60032053c1c518bd016e62085fd074e00a654e8b270f323142006c64d0052003432e80d7004a17f41d387190a4a20c44588899114a23dc63e8c871916390434e8f5106de0e145a2403587560a32006c65b006a0034326802902da00a4012865d083a17f450d814b0e321b3c8d580e700b620c44588899114a23dc0538f0f0826151478d8f510bc21c9c1c28616814f00a432e85648113033c22d84ad04a500d632d8029001a19740128565083a052c05380351dce28646da865d014e17f41d3806b188100d632d802920fe287410c800d0cba029c2b2814b004a10746da80e1006a1cec4998117049608f42c3841105ba321c265895317c100d6014907f143a0864006865d014e15940a58025083a03840448f0d020a193453c8db50e3200d436b8ac715022f1c78787e90d3a3412082c5e707820ef40be86d681c3003401480250cba159405385fd029610746da80e10b62067c1d38ab518810386499815d1e19014e01190a302e1003632e800c809f06540c78dfe801b196c0298029004a03843268029004a003439d83af044d00362fe8a1b17721c6407388e51162224447b800d09f217a49de844d130a36045798d5b009e2eec59c40e19772041432680e102db1cec091cf9b075e202c26840e18bfa286c38c88b111ee0382082c5fd09f21424503813b0516041439d8117083504162848a0702760a2c06d83d50bfa286c5dc871901ce22c41fa843f11ee048c42b907f1496016c572839115ad0036073800d19150386073815d07ba003457b8da31ac2341429f82fc80b72fc46d08da306be3672029c029004a016c32d80e1075a128455e85fd02da1cec499845f074e161c10a807f06ea1acc2058105102a014c29a848f09761c643d28c6a82db19341d683fd02da1f7498c8207057a4d920b6c0dd00164a6c1b88ab10a3205b40e740e18cb6128455e80e107360ebc326871902fe23dc47e88b111221a2c6c28af51b4635745028b3a82ff05741358d89167e2bdc6d18d610a7e1ea2070c4a1040a038425083fd0bfa0e9c55e81a081c31cf42f980231ebd016e014805b01c20eb40bf83391d96081c03f837126320a1c3f38ac10d5e28b20bfc64d05523e6c49985b7041605fa154c0df01ba1b5c1298467006617dc55840e1804a00a402d8abd0c9a08140ae80e10736196c38c8a79116223dc1358d89167e2bdc6b0853f244109ae1b790b081c3081432d80e0840b202c9ff40e18c9a03820d0c1a10fba4a6c1b891950a31038653c8abd03421f7494d837102e2465401780e10a3106863879319232a09ac28c405b8052016c091c117075a06841b8812302ff0af476541238112081208bc5af1265016e02d83af02fe05445c0405b8052009432d85fd022e1934154873b1f3624cc34b86c70b0e200c10c8b81232a4c64091805b0a6a0aec3a882b68577333c66d861319710ade38c89a518d50aa60d0837126321f72146d2e124cd0a2e14691c3078a3d7a12ad3031531089e3d083b70769015e067845b099e015a0b7c55102dd01ee03d837483471cdc387871327850686981822702fd064634d8a84814b1c6434580f4805319740148025138100a601480a5004a05e414f834d0712203c3dd80290cba19340c889330b0e068419c86ee83430094620834d18fa31ac2fe83a7190e02cc6288c1d09da1cb42448751058221b44a988e70a5d064632d864d0cba009463585fd074e1c646438c5118fa03d464541898e964c4a0b2c8330721050e3a5831081eb1cb434e80f4828301548bc40f58b222a12059cc6b207a310203ec4c3185d00d638c88c91136321c2bd8c7c805302d432d82a9028a00940bc829f069a0e244098795006a00a4059873b1f360ebc405893300fa0ba41b983b7140216ca059c1e702f20a7c32686cf01ce021c24a83fd02ba16c4818828b1c9501f61468f5f2536068c07a8512806b0aa40a18145004a00a4059845f006a1acc03e40b383ce17f41d38143028a1c640598559010e430c1fe857913ca1c2c3898287099a13641b9882904a9) (q (ReplayFast.packedGroup 6 0x6bc0be41498ab2100c252849b0c7e05241ef8405234607740d18305230e27920b6c00b18e9000e0b680030016194463a416d8332048c00181a1018206940b68c6a834b0e9c5b983d319fd05b60d08199024603041d78f9b012a000c005816d276e1b34144822f21ae0f0c192863f17722e5c5f3938d15ce414a0b6c1a11f36066409180c1075e000c0058c75269a435c0d581a504520f0c192816d190d069639d880b12660ebc7cd87a114120c8441583c325be4a6c1b881a527d6069c9ab922d089506ae9a689330b0e3e6c34b873b10160ebc1ff801317721e84504866b06420f0c4458371043206940d385cb097627920d0c00318d6000c0cd81a08347156424d8513104e0514182929b065a091415783a50f6a27920d0c0030246002c0d0863f0016000c09181990342068c64590d7190e314407a8c7c8347322c2018903190e314463e8c5f164e307434e8dc283432e5c8a98be7271a365c6ca8d5506521d2c394859101ea414c5428d8f05961a5c34d93cb1b2506660058003024631d4635819f033606620cfc73b1f360ebc499805f07ee18fc6a1419b990e1a3c5d74199801631d431f8c8b16c2321c5d7832918a231f434e90d124f5048e32a81230016318a091c65b0caa048c00581990c9a2d920ccc123001631cc5d38c49182a1a3c29e93b8832b00145d689cb187d063e38b82d9116207c20c2c4c3028505fe3268c6e82bb0c8c4a541238006002c07cc65518e9039e16c845281c3463c1e140c58bca1bca03dc4f92402489a029c149094a236c9da404f8d1e3ed493f40358e961d3c6b740038c92000a015c26f1ffe47d2013c1e30546246a011c32924f1000e32b8002803703840138a168007000c32e90bb0ac60ebc7cd873702461b240738201005e0a5c96f4003a176158c32e80030ca640ec85d85350e6e002c8148557089225fc0a5802b0036008c1d6805314962afc012c06b159d008e0158737078622ec029815c8007197432990bb0e6e002c2ab8449029600ac06283c31d960eac00d802303fa03e4001402380461c3c12a401b92fe16c428f8025003500ae85d8a1d00f500960278ee880372afc5718a57155628dc2388adc8017006c01289c1005600d4006800a82fb4eec0dd400d90ba08cc3d189688017006c0128b27005600d42af82332456006c01280350056258c6178691046630742af8c8b0e9600345b087190bfa321c0988c7d0e7a31444ba8c5f0ff625a406683ab05264ff47f1800b210d025645d8f36806b00d4015801b001a00945b08045175e322c12d874b175e1a4c6358719164e4a244728ac5000a21fc2ef87030bc231f49d08fc90d6a1134165890700e202520b8d17313c900d600d8025190e17f41d3801b004a2ebc0068b61065200d2081c8c90f161ffc13b832905964bdc3714035805605e438c834d02da0e1c645880f10261d2c098910d0f2a2ebc12d83290e3222c483a8dbf20a61fcc9e889d1056900ae015803500360094620800d175e2a74593864516c231f47bc889d10ce15ac6284035803600945938103175e1a4c0068b61005600d400292e90bc64f1c44a889f1152200433782f7089a02740519019185d00d601a81038056009400d800d16c22ebc12d83d70036009460e8751164e2ebc6358a9d033e322c8f8888b140a314201ac02b09c215441ed93fa8057006c012802b153a00d40a5841d004a006c0068b61190e17f41348baf04b60ca477a8eed0cbe066c0cc873d1bea3b640818e93086a0efc7f1827c806b00d400d8025005600345b08c870bfa2ebc12d832902e2322c60e82f3000a076c32f4171804a006c643800d16c22ebc194825b164e1c643a58131047e31f4617873d0eae1d2c194868b0e320ae41b18dbf1132001425d829d00ae175492c85dc806b009400d8c87001a2d84635868b153a1c645d7832902da322c01a874b188240b40be416d9f361a5c0b88c1c80b71d447da4035804a006c643800d19161d2c5b08baf0652096c2fe826918d61a2c38c8363000a00d46df402b82fe00ac006801b02da00942fe8269175e096c02d873b1322317c0a58c1d164e107410781c51d99016e00d802519161d2c02d817f8aa205b600d816d0ac905f62368b2682db006c012802b190e009400d8c6b0d1614d4006871902da24cc2c38a9d183a0e5c593417183523dea0b6c5fd04d21a2c635853519162ebc62885910e52096c1948367000a00d45064095985e245462f403598a2322c2c88a9d0976130c61783fd0832123c2d8909f1fa20f0404a402b801a006c0128b6080374d3c01a801b02da17f4006826d018e442c069802b0cae192414b93f5019d05b601a800d129100d639b898b006904c634587270d3a04c446086e3055a13c20a6c8890a5d045e71f90b5140900d685d8563006903e639b802f052e0daa01ac6570069039e39b818506e102567ce81951c4500d600680e701f242ec2248035261a17f41348737069a28ec45d8117020a052c04a8649088610c409180530b72292c0a6815d07360cd475e8ed91dee37d477981ab1ddd057639b807f08362a620a6c14b03b22b347ce8f711f963bdc19a81df22d102560a585fd27a63a6404a825b05620874a098df2822f003407388bb01f242ec22480350bfa1cdc082814b0c92014c5258a6081f31cdc50e907f241a0efc9ef88bb06ea) (ReplayFast.packedGroup 6 0x321c19c8fb10d6e042c02085d30ee2082c11b41a1983a1d4410c8001180e1cbc32a8c750d26454c0d08c6b009647c41cd835311462d1434b877118a2161c29f8952834319540008c0702f230741a087510e5e31d462880290aa21e6c5b58c5e805330743a881790051058e60e82d106821cbc2f2869900ba22b40b1411ba2322df205ac39b00970d043a8868b0e5e0dfc4df89bb030608740d48493022a3fa43aa80b5117e205c1e587d7009609641c9936b05d60b9408d81ed08aa04dc84c4089983a1d44345800107860c94199833706be36fc00284c3011230ba0cfc001007647a20ccc71b17ed062631f8c7c81ef1ca42c884ed0a6e1d2c38d918d00d606244728a8522b207d407b887109320c3c089852e832f1074478419580021e7c70380010f3e2d820c1c18306fe2c9a0c1c001162505f609b8bf682f700043cf8a9c82db21ec40d8b3282871b0c5e98739028505ae219807482bf057c32a8165800207920afc0c918e5030639189b5018212ec226909a82a32a6c0a4c657000209cc54e41438bd62f94336882307a104fe4b1882c80671a3c3458ba6804300cc010826e825b042406b412580c643640cb40ef80c603bc86c803f032d02ce4ac80b28247052c0a381250a25045638c868b119d0426000803b23bd03ce3a5871911050146395805081db0df4628401f803e4e0a073c3a71509035e5b0938d175d03564b285a90505034e34e872b208e22847a8835316890346347927e80a301441ce90668193000401d40c18a7a40fa05ac68b1785026e27680fa812b1a3c02783e320a5012627687270b2214dc1c88165259223dc47c88fd10c221bc4488e3f0a5a172402488e7082a166a03fc5370b2213b41c892c911ee23f4430889102f64032036c665048d016e14d91272159015e39d83af07ee24ca01ad3530a29002e017801d04dd0006005863f0002194400540018002015c00593e901aa034c068809b0da63e6c02d93470466101c4e090d7133a09444e48ee1022a27fc29c80351405016e000800b27d2034c06a86d31f36016c03f93e9146a02549fb806c812b283c4e082510d5501fe9f48a0f27f23ff403689c10e2e2674128812d0d55015e000805700b625244e08381121501b67ec81cb0d0e290a02dc6530015015e32a800b801626ac00040358d3a050c1698a84804b4bd46a190ac80473e9c0d8400d8e9627f4918853d0dba4242001c55511a619d41fd85128003009400080230006258c05b884704d20034060822101e625a2012c0030002008c05a823312c6157c043822a8003000c00080d71f360ebc03f89328003002c011800109ca1944000802305220c0c34791510016139400181a50e961c7c35585350e2e22c447b814314fe443a000c65b0006008c01280350caa04248db8257001631dc524871f00b630e40a5897f000201b42a38858806b008c0128655001631dc01a8a4900ae0b62042c8590001015e38b800b1892216c2a0840d14ad009632a800b004631dc3a58c73174e1a3c6248057187225fc3fc84ed004a03b458f40578046015c001805b8aa2060a02bc6550046000c0058c7300162e9c3478c77122213542a8877b137a152c02b85ba8047000c011805b1f360ebc499800d00ff1cec02f923907ed016e03f863f00b501fe03f8003108e000c03f823300b6008c04a80c10192157c0be808501ce28ec832833f240e1aa41d5929b123e25a474785bb01e610945e040f38abe111c46640e78abe08cc9fe83ab16f102162af80cd01e60212064c00300b6279c03f40c1812a210c99784ab269a16ea03fc05b018201fc328819b19161d2c014c029188101fe001807f27f601fc001802301920eac1d680a881930f0c45d8a3b135a1dcc2a88bee80ff000c11a822d00b6008c03f83ab01c6100c98585510cee46940a8883d0ef6431c225407f845a100c98587fd232a01fa060c62b0005016e001800b0c5631d2011c655004501160d08a82804719740b640038046002c001865118c5000e0918003033e008c02d8959008a05e4005834d0ca243c446f889111aa21ac8238c77187226a4624871f246216447fa84ed0ebe48a4848915f1e920bc418780f70486447202dc5590ca209a405b84d707fa126c57c917307ce2f744f286230de1008e00180c118d2008c4ac8ba5188e304c347816a8047000c09180c118d2016c0cf80950e2e4d340a4863f040a0aac6328ccb116222fc0648ba5004631b2064cccb170e2dbc5c68b0312ea2e52060c05b033e000c09180c901ce030409f82ab07fe06640a7c42b208504fe7cd869712b206b40af828f24fe0ca446088c311b22f52073c0030192256402d80e70ea60aac31f83ff069e1d1446b88d510f2411c09f868f189e30fc644819509da17b4112825f18b904fe5d08bb1175a49ec5d440e7800603244ac80e68193000c02d819f0246025438b934d029218fc1028ccb055622c44fe88bf11ee2e840d684530346312a02dc19f024602540058c730016048c0018ba70d1e067c38b813f12b2053c7cd8697019249fc02d8c14829f002c5d3868f029d04fe0058c6304d202dc24a8205199604fa0cfc0030246002c272819f034e194418141a7a49a454438f874b24e60a420d2c63f0631068e347927b0d3a49fc5a941a1956e052c20e80b10b4229720ccc5ed01e211845df417da2e6))) (q (ReplayFast.packedGroup 6 0x2b4c50280f681eb01240068c7d014a03442c880f5111623dc50283b9130605440f38d8a814b012406881890b22029410581ab01ea222c47b8a05077205440f38ae9269e329a0d5c6db0eae16f4230822514be100438781ab0f820794425420b8c9202920f3c9af0e321a2c0d780f71a3105460a887190d1606bc56f81e71941054665381e715d103d602480d10e9621e41028dd51ad102960c48049001a31f406886db0b221ca405280e711ee0ee407a87190d1606bc0a840f5800232aa073c00d0e9621e41028dd51ad902963ab84b70a1a1a5c1b280e6809303440c4800d0db6183434e927b014a23dc47e881910c221e44488dd5140a012407a820b1a5235b40a482848417082c68b8add127e1c2c167420b8eae143452f8abf0e121e0a07ad27b11ee218440c80a50d3a23f4448804910f2375445580d10c1a062400686db0b221d5c2de86cf04161a0c02e90e301ea37a42d8838f0f9a377420a8377109220dc1f78dd707fa2f3a105cd271ad648646c940d18ca6034207cc6830d3603e2068c1890c7e0ffc2fe800d0db61d5c2de8c7d0d3a49ec47b88fb11fa206443088790f1622446ea804904161b3c1128655171e03445ed420b8c7e003463e927b11fa224450288f710f2375440c869d0b221ca42de800104160e749d582cb123e089c1078a14844f1d5c2d88d711bd21a0c8ac420f8292275a105cca315464d3464c4189841e06242c8874b0416089c11483b8844f16443a5822b0a7e08744a9822684571924648934f156508a647b8205044f192467b420f8ca60626006820f04160622107c00d13e21d2c36d8cfd15a21c640528205060e06bc63e888b192a33bc5028ab701ee0a24674400d8b220032105c69d24f6029447b88f911fa2064430887911b222446ea820b140a01241078cef156e33f49a68ce8841f029493d88fb0f161a74329865d16ea08360688ba68093164429b84ed0092142c3e485c884171ca481b420780022fe2102c71923f1048e02c8122840313e486183d48247048c28d41fd894a01d20facb51026e2bea0f8c00125b5056e9f9815a81ab1c8406a4053a7f2014a0f6c58d1249079601784fe83c7057c64341db842a4db20e7c74d0f61036638780d883974c845f441b38e122db20d7c74f12e906b63468454835717cc2fc41a78bc20fb43e741a38ac24d1c2ee8c190bad06861198394821b130c6df40b181620434635865d16ad02c605881a118d2068c632810d18d60dec54985630ca641a4631813118d906961bd8056834704343248c6a8343043432b8c6a832b3de471a89e883071d3c15c410d8192318c000865518cd030e0008c66816300045fe40ad8d1e2392042c41d007625fa022d0130b4a060c0228233045a1b4411a804301c642143b7877101861b2418b870b22aa011c017801d006202b423480850baa02c41ff848e816309bc52682c9008102160c185a5008a08b402190130da21dc411a80e30d921dbc3859155008e00c426a8468808b060c2d2932d008a1dc42718780808b4cb42718045030629ba022d32d0c22060c2d2893320261bb418b810d067e019c33887810dc21dfc842870b0b0245540588e8f1d364d0c22286550296292c022803b12fe02120c1c5a501be060c99684a70085060e06f85a5008612cc427417b8c4e321a0a8c001194505262ac805680ef0004550405783562a5403b819500ae2a7203bc17b008205ec530814915362a7c3298a9500ee4d740d2407782922a6c0bd8a610ca62a5403b84bb153e054417d8587034901de0d7817b14c205440a48a9b153e192454b82d700ee2b6c9ae83e5041905ee32e8a9d032a195454a415182f62a540ca8a9d0cba05ec54a8195153a2a340c18a8b07da052454d868d153e29840a88649152e1a740d081a282a305ec54a8195153a2a340c18a8b07da052454d8a9f1526130c03b815082f7194c0bd418383062a7c0d38a9f151e1ca432490e7152e161c0d681af8ca62a520d6c14915362a7c887869d1a6a19745304183953a06540c18a94834f05240d38a950357194c0c18a9c834f2a6c3ab935d032a2a7432e8a61034b192416b8a9682a3192454b405782a21a5c32e8a610c922a5c2f0871906f241a45448557151e2a3439684ed12f62a1c1d7805700be350a0a8c649152e05447cd8a870e5e2a243a8834120d2155c5478a8d09da124a0d1c62b150d06861628e35129d06562fe819e83071d040bdc6550081058e0008008821715542eb40f98e362a1206ac7270e5a3582020c04102f502d60008c06805305e40148194808305e40ca402981f2010464381830c8e31f40008c070052322c60e839d175e1a4c38c874b0f862c8c62f40418db630740008baf0052322c6038c8700820e74349869d1f2a3d4406988f7117a206437182e52755012e383856a80531954014804a811308d41168bd30392038a025c00518ea00045d78693180e193432d8c7d02c6321a014c0290083193463e40298caa31d45d7869313820104025808907860ecc1d880a9005102260008773077603542d583368097010460e8001175e19548a98c75180e31ac02586970d6e321c04480b50785022660e8693064a1b8c40388be8097010432d8c8718d630740008baf0caa454c63a8c0703060874025839b06aa0d4c1e180890ee20af410a8f20808305e45d789c10342) (q (ReplayFast.packedGroup 6 0x7ea037c0770bc21d24627806f0e3a41a485d80a5014202c2052c719014a32cc66e8d3d0ea20d0410140a5980a306c8418c3e812b0ef410940818e96034c08a407fa176068203bc64900ee194c63740778c9201dc614906918fe2c8432e865716b631ec0798ba880ef192403b8c3b25a61d2203bc649189601bc32490692176300463f8077016238541ce8c1680ef42ec32487490e1601bc8348c7f01422c84600850500ae052c0ac90010a763b242c385971d3615fc62c406f8e9201bc324865318de19745ad8077187641a463f865718f601fc002833b06d22ea203fcc7b18fe1c6c3a587091752096c194809480df1974037807716a241a403780771886195c61f81310ca630e2037c07f20d22ca4329807f20d204cc0528505085201bc32e8b6304f2314c05885370c9242ec63b827b186202bc2208081088e02b40da925f091d02be531802f1ed60a647e182b11c5502b685d8e9b20d645cc71e40a580fe41a428280a1085101fe037807f0cba029405081a4814b2bec09b8057014308cc0d1407f8cae01fc32e8b53189e194c049c131189101fe03f84ed00de02c429b85910126015c850886f111a4a9a049c5910a6e13b4037874902661c7438486492176024c34b86a7000a02849d7852f07360e74437888d0b9208640da81bb07863a6c1638f7718362d3458a864f22e609a401340a182a606d40db82191c4e0d7472282bf1f5219ea049c59101260e4203fc4ed02661a74058853700fe164493d805701274b2447e8153112239c40da40778e921c2c95a406f8e9204cc385851521761924600806f0cae301434e874b033219745a5804f173101be83490bb181101a603b806f00d24cbc11985350142024c10a9022812701dc0378069265e210c25582330a6a024c05283c30f020ebc0838a7a814b01a4037807701424cbc42184ab00020cda050c07700de01a429a80a5015a028479b40ad908608cc0498f9b075e1e8c9fe86ed27e90296034807700de4cbc42182330a6a3062050c0cb01ba240419f4093a65e210c8fe8407230e0f5203bc07700de01a40008885112501de03780690a7200044428b5100020df45fb406f80de14f4058406f800201bc32a889280df000401d8c4880d31fac29a819f03fa1824091851a80cb19140b8406393420102026c5ab04124cf2024c6c101c61db418a86f0807f1d4405640119116172445f84c5061a130426180b9007e0f1c3c78791030e20bc41a90ab0b2601bc1f9900d0d16219437188af05fe1e4c4e2894d12aa425c4b0400d8b221ca43ab874b0b7a1b6c006804908de1a342618077014a1a7435186a500c60bf40d791590352233c4728307216614dc29f83a110da205c3ea8853043e18cc0328011037a0e340f081f9015e1edc27584f5089a115c2c2884d0f5e27dc514810513a500462c880490d1a130c2de872908de01dc05286a30d4a1d2c03182fd22b20c1c859853f0742233c40b88e510a6087c31987570db61a743ea8065009a06a443685370a6a06bc00887b708fe07ac22683e501de02f41e48133022614cc068845709d604ec42685170b0a27dc3d740118b22012434684c30b7a1ca42378077014a1a8c352874b00c60bf48ac8307216614fc1d088cf102e2394429821f0c661d5c36d869d0faa019402681a910da20c405080a301d204940088069012602bc28e80d1027638342178f8881a33d542178e08815f14cc1e7878681271d2c2c886a50d3a1ca438283430a6602f40c0859880d313dc1a2811c809b013405181e11f2604ec7ad801183fe44748d7801102320b541cc404d88de11fc75b80ef009a391a032c46f1f1e20ec03285b9096212d403481e108fe0f9407780bd0b3e013471d406980d2024c09d8f8b0fda3e1a049cf570fda3d4a034c523223a3e1c08881d480cb11bc108821500d23c740328113223a07ac00881190146088a034c1df03c207e476380af1ce5018e024846f0d1a130c05286a50d4616f4394859100ee1b6c3ab80630b623e3c2b380d1043a087c10d8069006e16e46e98211042a0e746e081f91b6d01a625884b51bbe37640498069079a0fc2068c7570b7a018c2d88567009211bc36d8f8f0d1a130c05286a30d3a1ca42c880771b924b7425884b51bbe03446ec4063809211bc34684c3014a1a94351869d0b7a1ca42c880770db637940318dcb0b96282c44584a9094e21e46ed8de11baa03461e68f8526e5018e2de821d043e086c03184a9094e376c6f083cd0126128a031c4e91f02041c0808dd11b5236cc031859522c603aa052c5910e52425203bc6db0eae198434d8a8500ee3e3c5088de680ef37a436a8de4809303e402480a501a2003436d8a1b01ce23dc4c18d931ae21c640d74049809202940c4800d0db6164439487570e9616f41c78f6101ea1c64345820522b22a14183888b07361a6c50280f702a21cd4167807682a32bac6578275003a05a207bc74b01ea08144458a050e321644394868b150a1a6c18380a5001a03e452280f71a6d03e6324804881eb012405280d1001a164439480f50c921b6c6c98a1b06ca064207ac0a501a2062400680f51b26260c47e8891140a125457640f5a4320622024c0f90092003463e8189243203d207cc049135e029406885910e52054469280f91b15054636d85910e521d5c3a587190d16081454283071116) (ReplayFast.packedGroup 6 0x2c9c14f80130736019c60e409380260e6c60e80a726d5023610b806080e71cc40588c8b1c3a171c1aa814c80cf029c20f406380c60dec02b806306fa016c62f406380022fea02fc9630cb6018a020c03b18ad0096630802518be01040648c568083195462f8b5500024f8a012c65d0072158c0128bfb0ac6015c1bd8b54804b0ebc32487330ede017c01283f6805b16b49ed8770803316b42d786808027006400980730116317c0168c6b0b12039a00cc0730032022c0f18001005a31ac009804100123074046818d0ee2449c5b08093117628ec504831700ce1b1c90b80ff003609a486688230c12123c4704093865e0f0c0ec821901250236039808b183a004c00c81e3005a31ac23e808d04320f045b0809398be2af45d78b27014e066c194800f1b7631040ba816110aa2692046c013003200b41e188bb147616ca016c0730032022c0208013000208cc1e180e7001222ec51d808d18be13cc2c381d9183a01040008c07175e2c9c05387310682070c20f888106a60d54410921d0dea0e6429a800505962bfc01686df00ce19f42418269031502363b880670bb1022e00c80730082004c000871702ca022c11980e7011a0df44a28bfb16262e645f984f30d1e013c5128174811b1c8c38b8b5515f62d045a6849109e61a3c35587d902e9022e00c81650e2e01cc00980010186022c07389730a7a1d1446c8b5503062d02045c0c300020df45cc801300020df45fd874f00e600640b2868f13fa039a00cc0bb002601cc020800100120064075808d065e1b0481589650de1006649a80011eee01cc5b0807300262af40498041000200240758c6b126a31f40f680e718be13cc2c486510002039c06b82690116301c000827900323f1410a82808117000460380b30115024e0008073008200240758c6b126a31f40f680e70026024c3288c5f01ae026a075c2330ec20f0a04dc4f30e9e14d40008589180e022e5d78c750d263de407d889506a2022a049c0730ca204245b0408d867a17c2024c76f0eda12e437486eb065e0f0c117804880e7195c048928f210a004c99f85b300c322ec19740138022004c04690688027004c05d8013126a00040048041008a018432880d704d201cc35b812f232e2e4c04985c30e161c242d685af02b61a040718fb105b6110c22382f9019e2e0c3ce8e9480e7039c000804518d603ac0028013001224d40308c2f01ae09a459392fd01361dc42d685af0d021bc42e1844300e63a5204dcc7d0d2e449c82d85291f6e32ac13c8b9680c331f460e800103da039c020849502ae194425e80d70ea2301c6208c750682026a009c0410046039c022801318d6078c60e875100c230bc24a80f1000a03ac34188b11192228c45f88af01de197c0c687390b0e1db44d28697043218ba077c0050d063074000863f03da31f42f2869900ba185c07782a7169103c63ba83d30cbd018634684c31ff6043434b83250ee20a541e14023a1ae4d348a9401381ce011400080c302ca14f4391874511ba237c3c588910026223c2e6924b0359004e022804102124d340738723018614f400080130eda1dc438485870b5e434c8af83df044208640bb8022802704241ff8013008a18fc0738723018614f4030870b0e121d8c07e90d30afe28241ef904c80c31dbc3d08587062e0182077cbb90cd63dea075c5350a6e080462040e980de1d144a18afb16b62d445a688d709da1e343a8886106da07cc09a813902b9039e10380ed16a503765e9809f01c5034e395906e81a3190463e403f807e214c3db40cd89861a3407883e50b321f2c7fd40c78292380a051cc2f164e01ce0518bae80df01bc0398001007619544d4406f80e601bc1be8946817b196c05dc651021102b638c90c48123004402b407380e602bc4df408f807202362b1805680e702c44df80390ac624c4047808d0122015c10e81e90fa6205c4c78399068201be000898880b7158c01c402987561f7a008c0ad06fe00a432e80ad06fe00a401c8535017a01bc000817915f60874324855716b62d440a581f516a61cbc0ac856b200213b442f886910c2164443587c716c614c40ce873300b6195c08d8073087a110c5af8ebf1d86004405d40bd815a0dfc01480af016102e62ab8038815f157401c40ad80de00045a5865d00de00045a58179005219540cf406f853e0dec0008179008200e429a85570cae194c5fb806f17f230145ff84ed0d16180c5f940a7814e3072052c67b085a19fa050c42b03c5024e06580cd018e0cf42698fb080ff4b1c1d48d6080ef13e48fe406f950e05f458940398cae42ec03780390ca62ffa01cd0bb00de00e432e8b4a807300e4037906921763024098807680df01dc834865d0ca601bc5b18c770bc2307c5d8875107d101be329865d00de015c01c80770e921c7403f8093221e23ec3c5869d014a0b5c0508b4c814b08345ac40938b0e16448da80b080ff024c5a9406f807201bc345871900fd02863a585e10e320d044f988f7112e232c2bd84f309da0f945aa8ded16a101fe03b90690cba0dec5b1869d279a2d32037c65d0ca60dec5ac4039807242ec602805706f619745af4039807201dc83490bb180a3224002865318e619745af8195175900e601c865318e500e63a48c4f0e121c2c324906921761c64037807f180a32245928c1b016206fc1838c5d0072)))) (q (q (ReplayFast.packedGroup 6 0x76c0bb8129005e002c38a861f0bf5010e00387e111ae1c5c81488b0805b24cc003802d00861dbc12083b30a0202dc134800b04fe1e0474881d5033e020c117857f26da06c2021c02d0086001c38587c1016e15fc0058269008e0b0c1e14043805a1c2c3e080b7000e0ecc0498f30805b24cc004803b000e1f84022802d17c602dc010800b00fe010c04685848087001c499803b0fc211a404f804280ff075406580df0dc211a438593ea805b00b44b789330076001c41280690fc2287a016c9330076001c3f0902900fe00b45e9804280ff24cc01d80070fc2259c021c069143d00b60228007126600ec3f09029011a00b41d9804308b201fc369409380160752046c4f9105a24f4355407f876615fc3bb862080fb001c0cf402d831a1dbc369870b005901ce00680050d122d02037c6ab001a25ca003c045000e256432a863f0ca21d0438b8001001a039c0b2858d01d22d2a00fc7410141001e003806703f9001e900934d1ffa13e402280671b4e37b49da83fb0c0e001c00f93bd028e036c37b826703a6118c3b187670f4e247c1e18a1d1045019e008814880c71d5c012874f0d550186006865516b5013e0528bc4806f137c5d3868f02bd00c686683df0a05009e5d080c100f62e8a011c08312e100760379106802f01bc00b401b89721da401b4013a79631f2006c0b506fa004c0478c8b0176078c00d80b1164e307400680ec8037007405a837b00ae155401c801d016a0dec02b801b01760df414f89c10466210c9978031011a19da00ec0b506fa0dec02b805b0176078c011829f0002006c02780270be64d6c97b801c809f1a2c31f8c74803b02d41be801306f6015c02d801d191500c618f83130785009e05d80b506f6015c02d81e306fa004c64580050d36028400ed0d70039008e05a837d00260dec02b805b191602ec86b81e3053e000400d935b224e0a6463e824f0d3a19ec050801da79a3072009c29f0002006c9ad801305364f24002839b016a0dec02b837d003a19240118030803b0a7c009801b00020a6c312801b053e00040099399049a0a6c90589670b0e13ac05a837b00ae016c033401b817602d41bd829f00ae009c027801b0ab24d344818201003a109c2fa401b816a0dec02b802701360df400d804f07620ecc4e0855900c608cc054404f804e02d41bd805701760a7c02780610466210c9a1808d23f9018605a837b00ae009c027855900c5013e05d80b506f6015c013809b06fa066c05a837b00ae009c04d837d183a322c3e8874b0046233a013c0b506f6015c0138233003600042af8213088e25a2013c0b506f6015c05d837d053e02c4013804f00c2016c86b8baf033630741948751021a233c617881701e2024c5934061816a0dec02b80bb00b6078a027c005003602d41bd805707360df402d90d700632ebca0a8c1c804f02c405a837b00ae02ec0138005029e016c00d839b017602d41be829f01ce078c6458baf0b221a6c19481d6804f009c02780b506f6015c02d8073006212ec2209096809f02d41bd805700b602c405d80b506fa078c03e8072804f02d41bd805700b6009c018c0b1016a0dec02b801b07360df414f80e7191602cc2a68c40804f02d41bd80570892018a00ec05b0cbd006e000808f053e004c05a837d00fe039c00e8027011e02d41be829f0026322c3a580bb06f6015c00d800104662c9c1e18325175e066c0308c1d03aa0d041ce83570b9e029c0f0843b1882435c27693910fde3ef482e88f70f8a001200ec08f016a0df414f801319161d2c4e080bb03c6039c000807f06f6015c017801d0062030c11988d30786310486b8baf03364c1c60e84ed009e22c41a0839d20ba1a6c47b81ef0009030e0478027816a0df414f8013191602ec0f180e701d602c200dc0b506f6015c00d829f01760004030817680370074093811f018602d41bd8057004e059c095829f003641641e080ce803702d41bd8057053e004c05d83c31476035c54c85b90a3e018c224801a81af0f0c05a837b00ae0a7c009837d2586322c60e8b27073a48147464027816a0dec02b829f00260df406b80ef016208cc59383c3240a009a077c0b501760df414f80d701ce078c64580eb983a003459340d78e8e00e2061c29f07bd01ce14f80e7016a0df464580b10b22310405984ed00e502ee32b829f0ca202d41be80d7175e191432880b506fa31d4349829f0176004c60e83410ea20e6c63e82790e5e3de430c80fb112a20341b0852701d902ee32280b506fa195c63e865118ea2ebc7bc889b0d26322c8a98fc6816b00040088057016a016c60340b580022c4c14f87170e82042405a81e3017601d44478257173210dc2bb40bb853e0424000801100ae258c05d8bf70292083c03140bb8002004402b829f12c602c4084863f0b1a1d0405a81e30a861d1446b80bb0d1e2e6205dc0010e2e06a45f940b5853e02ea047c011011d026e2ad803880c7016c04d829f016a018c0738c6b0b1213cc5938067191606fc60e409b81360a7c02d80e700c600040849261018603ac32881e281d7162429e829f02120df400089b50e8a457c26188d70432223c43081b5018204cc8088bf68137018c14f805b01ce13cc0a9809b018614f42c482f08137018c14f805b01ce31ac2c484f3016a019c02d80b500c631ac6458c1d037e2c9a033c06306fa) (q (ReplayFast.packedGroup 6 0xe431f806080731d0405e81e3006e0aac003802d0caa07c201bc0390caa0084008805712c602c40118007017a1c94064803718ee30e43a5815480730084008805712c6008c0038741017a078c006810903e2154c31f8b5b06162d32010c001004203245ff40218caa00340008b4a800708cc2af8003004100d60648b1f001a195457d40338afa0062018cf13003100b63a5818e805734045dc8005175e307497e8b27185e078c4648aef115e0ca402e80d116c1009e5938c1d175e4ba4824800500320b8405386f5114e208422880ad0eaa30bc63a90d71b72048418d4025808a0062011c0b9012200b424d802b0162009438b83fd028a077422685590a261c3c38584eb0032001c28f8309004e135c011402783c600dc3478053004e1fda016c49b07fa1564289870b09d604cc0158025003200040588b27183a301c6288baf014e06fc6ea83410b12322c43e8881083e1e2c3eb8821073607ac1cc876d013a0bb4173869715f2248437281e28057258c0b7402580ce37e2011c3fd0ab2019457c401fa65e08542aa895680371a6c00240138d2e1a7400940198002006462f8041001a19545aa40198072155c2ae805b004a003432e8b0100ae2e145c68b7f026e045a007c0070046007c00780450e761ce4399871d18fa346c00c8c2f18ea1a440228c5f0e9e301c01581a680331ccc00780230032028c31e81970e661cec442801a8047006400f800f008a1ccc86b80071a361ccc39c8c7d004631d42f08c510e76301c38e84d5008a317c3a78969164e307402b83410095008e022873318be314439d8c07164e3074053834102da218c2b5896300ad0066399873b000e1ce463e80230032003c0228d1b21ae1c746038c5f000a00c40f1805f185e11440168bae80631ccc0038005004631d439c8c7d001e011462f86990062258c0484031a7b216fc617402f889a0b7a011c733175e003c399873918fa194439d8c0702f6008c002402d839e3072011c5e5008a2c9c05389191839007e39980071881003e003800e803317842f28d92801f1ccc39c8c7d0032435c38480b118a2310401181e3003e31d4345827b185e00b41f28baf06be0014593800f0372317a007c74f0b12003c03581df134900b630d894a803f195400f402b86823072011c65b003f1ccc00dc00d16c1006639980b280132c9c60e8c6b1baa3142003c0190caa0004003800900d2498c039806e8013000400c85ed003e434c00d8007001201b400c801b048a247c3648143003e098c00482470812008c287802b03960ecc045402b828205c2011c51b0936031c221817307c2292c8ae848e8037007c00c93e90046006c204867500b2015428d84432621006e0038019001217b432a801a804700642f680090e2a0d2c32a83de803f002400c800700ea000400f85ed177e0b34150824705c6238200fc019000219440038bc524c2007a010c92f04e1006e1ef806d00624b62004c019001201d400d86552199006e00c80090ca21c74384800700362384027801f80d2498c355401b8032002403a800710464c04122831d0762006a004c019003e1c2400483ff0c16457405f40098e76007c00c80090e120084011860b01c202fa011c3ff003100861d883b30ece263200fc01f0caa006200fc019003e001c0b58bcd123e1d94045401f803e194400c401f8e761ce4003926300d2007c50f401b83661dc200cc0010036001c01d8021003202dc1348193123a196c52481c100c5006608480070042067c32d80870032156486180950e161df453d876e8033067c01d813f003200cc6394021833e258c05b87ab04d1006e00d865b0211006e034902900020066003803b127a018a00ac1c917a61ce426e86bb0b561b82003c007005a16bc00a801b1ffa006435b87630d7a1b0413f80b709f200d4055849503a1006600a802d00363ff400c80210a6a01a46f684391f6100860038f9b00760114631802d000e3e6c01d893d0e8a237c448801500363ff400c85870b8e12ec378401b8036005400380210d6e1af48248be300d20caa010c007002a011401685af0b5a161c7cd803b127a00244168c630e8a237c44885c709761b1200dc015000e055c034904900363e6c01d893d0461006e00a802d126e01143b1801b0092024200ac0070212058c00a8133005a001c3a080210002008c1c7802b0bd20212015c0010b5a16bc3d38083045e011c1e1802f0361008e00380b700160054099802d0b5e05dc011807c804300b42d685af0f4e011436c8079005a16bc06e85ad0db21e9c00383c3043200840238069000200ec0214021802a04cc0168587000e01145248a3f000200ec49e8096802b00b42d785ad0b0e001c0228015016e01fc3d3807d236e0084005808d1492064c04986d901c61b1c1e18f9b0eda086401d893d0e161c2433d82db0056025e4168a1f22be08ea049c083045e043c1e187a30ece51d406c8331036102360168007002a02dc2d6807f00fa002c9b48021236e16bc3d380691b22277c7489049011a020c117810f078606c43d19474811b00b42d780dd065501fe00a80b7000e4a3200ac007008a1d0403f809701323ff498f8015209213ac51e89f480ff0324016807d008e01a40038001008724f40218744808f16b42d787a708c2011c11786d90d8e18c2023c3c307621da4129402f8ece) (ReplayFast.packedGroup 5 0x45c40038032805301bc31f808a804f001410c80750042006c03289cd2102176425d84cf1192233c3c59047003a014c014924903c6006c373401d8076006c395875d004e1fc402a4005812224cc029809303c6009410c8075005a008400d806500c64cbc03d804f001e0ec41d984ef0ed601540e2834108424dac0fb881d103e1ffc3ea887f0c5a12744c68059010e413c227808303d60014165831d027204d436382f504720394193801c810718b422684ef0036413c002863504c201e4045872f034d01ee3b7810b001d01d63a5874f004a00ea013c03b03c61a5c005869d00f2009c0e340738ace076200cc5830031009e2308018803701cc01686930ca2022a00bc07b004e01cc0f180550ea202c400d88e5002e219c448801900ea016c059804f12960f9484b84e709761c3c24b8ffa8037008c86b401780f2009c03981e300aa1d4400b808b0bda434c32a82570206006a00bc023009e015403987511062226401381e301623c6c4a7825d04b20fac00b850708e2008200bc023009e13bc02a875111ca219c46788770ace19842378063202200840418175026a18b42c592b3002d01ee013807303c601543a885f30c7e19348a9801b025a040a03ac775039a01e41f284090bb6022a013c07303c601543a8800500ea1a5c34c800b00f21ce47cd876d00a60e6c1a09305102e233c39c807303c6454c86b85eb0c8201ec013407580ea0014039813d0116008c86b80c50c7e01e2028c00500aa00ec028809680f701ec3fb40978002014a04ac6550115024e32b808d8cb600ae006801a8007000c01540278006009a045c00318e9002600180088027000c00940878006028a042c003198d020e00180a680ff000c0cb407d800631aa03cc00318f901d600192fc80e7000c0cd406f80064f62036c00316e501ae0018ad080d3000c20e4067800646c2032c0031381018e00189ba80c3000c689405f8006357202ec0031a99016e0018c5080b3000c6174057800633b202ac0031839014e0018c06809f000c620404b80063612024c0031949011e0018d60808b000c6c44043800632e2020c00319b500ee0018c8a8073000c658403780062f6201ac003171500b60018bae8043000c593401b80062d82008c003166d002e0018c8b0036078a003c4f90031000e01b80b7000e1d0405e81e30022015c00080c90556000c0848c7700160084058802d02fd008611983d91d2222e2001c021017a00dc1558035016e095c00880570002003438b8039016208cc2af80030e9622144478b41047e22c419288f707860e6c80185d6800700dc05b801100ae001c0f889c9010e098c13280028073))) (q (ReplayFast.packedGroup 4 0x3f4c00b802d010e1f540f5803f037a113400c401fa2a6100c8be4009804200742de8055012200542c484f3001207140ba85591102454c3eb802111a204cc04381ea803b01f40158001004d005e099814900650056049806c801f0054011800e802b1d4400d8719116223dc01d80210002014c1ce801c801f013c2fe802d00ca005c0078025003e011400a8bd3011201342ee898d00b614d42c3901110be21dc0e181c5004100160168017005e161c01190d7001e1dbc1cd8004805f00b400b8023004a014486b802f004a006c184406391920334428825708f62cbc038405189de013a022c1e3000201e40458053008a020401d40458056009e3d58090803f009c00f8133015e256c0344027815e00aa00fc027026601140488843266e007c03b40458b5604cc00080910aaa0a044ab4033800e1452014c067008a1624023400580a2135402880050042021c79e8029004a0244119807b076601540398e748053014479e808700b2001427081e3097601d4010801b00761d5446789130fae411c0f48f51037a01e4014807f006600c2014d32f005101462ec82330121002e0058050806745c402d4027a65e0242002c2190bb21384013808700b2001401d821900ea00b4010801b03c623244678851208e3d4403c82a512461ecc226802900b6) (q (ReplayFast.packedGroup 3 0x1a74002802b0caa008c8a9806b001a000c2c380290b2200c40de80d30021002600480850715003e0028023000600ea006c00300f2015c02e805f030a011a005c0050046000a002c00d0db6002c0018055000a003c045400b80aa00b400686db001600ec3a590d700360004029872b073a233c3f2881713b2004a008c0010091002660984c30085001e0008038800701543a8801d000e005400690d71062218c004809300b2013c010803d005a022c0318002801b024c0f1400980aa001c00e809300c2015c02f80370986003401a80110ea21efc04a400780b601540488179003a1d4404981e300b200840048007003e) (ReplayFast.packedGroup 2 0x11e002c0028003000200ac1ec80908007000c31f808d000a008c036800122a6016c01d80b100aa0c1c029400380561954001865b0089000e0468005004600ac32a915300d600340078003009601041838006800700140118003001e00ac32a806b00f2022c06a91530d3a00245428079001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40121 : (runProg 6 (evenMask 217) (s40121,get4 s40121 0) p40121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s40121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,Z7631,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4576,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),(R (R Z5322 u26 26) u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2581 u52 52),Z6749,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u100 Z182 100),Z3741,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z941,(R Z4781 u86 86),Z941,Z941⟩,⟨Z1951,(R (R Z5412 u26 26) u90 90),Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6927,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3903,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R Z4913 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2943 57),Z7122,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z551,(R Z4244 u86 86),Z551,Z551⟩,⟨(R u28 Z1414 28),Z5150,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5848,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,Z7722,(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R Z4620 u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1797 100),(R (R Z5363 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2644 116),Z6802,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z265,Z3784,Z265,Z265⟩,⟨Z971,Z4809,Z971,Z971⟩,⟨(R u7 Z1995 7),Z5483,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z6987,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),Z4046,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z4947 u26 26) u78 78) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z7189,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,(R (R Z4284 u26 26) u90 90),Z574,Z574⟩,⟨Z1569,(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),Z1569,Z1569⟩,⟨Z2427,Z5871,Z2427,Z2427⟩,⟨Z3376,Z7414,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5380 u26 26) u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2696 116),Z6870,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3828,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1008,Z4863,Z1008,Z1008⟩,⟨Z2038,(R (R Z5551 u93 93) u107 107),Z2038,Z2038⟩,⟨Z2860,Z7041,Z2860,Z2860⟩⟩,⟨⟨(R Z465 u26 26),(R Z4120 u78 78),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u57 Z1248 57),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5793 u107 107),Z2252,Z2252⟩,⟨Z3071,Z7234,Z3071,Z3071⟩⟩,⟨⟨Z602,(R (R Z4308 u26 26) u90 90),Z602,Z602⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5261 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2461,Z6273,Z2461,Z2461⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R Z888 u26 26),(R (R Z4752 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1905,(R (R Z5396 u26 26) u90 90),Z1905,Z1905⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4882,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z2073 100),(R Z5708 u107 107),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7073,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z517,Z4175,Z517,Z517⟩,⟨Z1367,(R (R Z5086 u26 26) u90 90),Z1367,Z1367⟩,⟨Z2287,(R Z5816 u107 107),Z2287,Z2287⟩,⟨(R Z3235 u64 64),Z7293,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,(R Z4392 u93 93),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5296 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6661,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3473,Z7572,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3548,Z7661,(R u1 Z10 1)⟩,⟨(R u71 Z739 71),(R Z4590 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,(R (R Z5326 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u116 Z2602 116),Z6761,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z188,Z3758,Z188,Z188⟩,⟨Z947,(R (R (R Z4785 u26 26) u90 90) u93 93),Z947,Z947⟩,⟨(R Z1972 u110 110),(R (R Z5416 u26 26) u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z2781 62),Z6933,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3986 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),(R Z5754 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,(R (R Z4255 u26 26) u90 90),Z555,Z555⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5159 u107 107),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2402,Z5852,Z2402,Z2402⟩,⟨Z3328,Z7380,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,Z7783,(R u65 Z28 65)⟩,⟨(R u96 Z790 96),Z4641,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1848 100),(R (R Z5368 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2648 116),Z6813,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z270,Z3801,Z270,Z270⟩,⟨Z976,(R Z4818 u93 93),Z976,Z976⟩,⟨(R u71 Z2010 71),Z5495,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2839,Z7010,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4053 u78 78) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R (R Z4951 u26 26) u78 78) u90 90),Z1195,Z1195⟩,⟨Z2206,Z5777,Z2206,Z2206⟩,⟨(R u57 Z3030 57),Z7202,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z581,(R (R Z4291 u26 26) u90 90),Z581,Z581⟩,⟨Z1579,(R (R (R Z5203 u26 26) u86 86) u90 90),Z1579,Z1579⟩,⟨Z2435,Z6017,Z2435,Z2435⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4720,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6878,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1017 u92 92),Z4867,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2053 u36 36),(R Z5564 u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2866,Z7049,Z2866,Z2866⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4128 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5071 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5797 u107 107),Z2261,Z2261⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7262,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4312 u26 26) u90 90),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5266 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6329,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u86 86) u90 90),Z4761,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1920,(R (R Z5400 u26 26) u90 90),Z1920,Z1920⟩,⟨Z2740,Z6900,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),Z3875,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1080,Z4889,Z1080,Z1080⟩,⟨Z2080,Z5715,Z2080,Z2080⟩,⟨(R u116 Z2910 116),Z7079,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z522,Z4186,Z522,Z522⟩,⟨Z1384,(R Z5093 u107 107),Z1384,Z1384⟩,⟨Z2310,Z5823,Z2310,Z2310⟩,⟨Z3257,Z7301,Z3257,Z3257⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4524,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1718,(R Z5306 u86 86),Z1718,Z1718⟩,⟨(R u57 Z2522 57),Z6705,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3500,Z7599,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,Z7675,(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4602 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1776,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1776,Z1776⟩,⟨Z2632,Z6780,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R Z4791 u26 26) u90 90),Z958,Z958⟩,⟨Z1977,Z5459,Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z6942,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,(R Z4014 u107 107),Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z4930 u78 78) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R Z5758 u107 107),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7173,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1464,Z5172,Z1464,Z1464⟩,⟨Z2407,Z5857,Z2407,Z2407⟩,⟨Z3352,Z7387,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,Z7816,(R u65 Z32 65)⟩,⟨Z802,Z4648,Z802,Z802⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5372 u26 26) u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2655,Z6833,Z2655,Z2655⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3818,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u28 Z984 28),Z4853,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2018 71),Z5506,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,Z7023,Z2850,Z2850⟩⟩,⟨⟨Z436,(R (R (R Z4059 u26 26) u78 78) u90 90),Z436,Z436⟩,⟨(R Z1207 u32 32),(R Z5014 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2213,Z5781,Z2213,Z2213⟩,⟨(R u57 Z3034 57),Z7220,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4296 u26 26) u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1588 96),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2448 u107 107),Z6087,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3405,Z7475,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1879,Z1879⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6886,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,(R Z4871 u107 107),Z1032,Z1032⟩,⟨(R u100 Z2061 100),(R Z5573 u93 93),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2873,Z7056,Z2873,Z2873⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4152,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 Z1344 28),(R (R Z5078 u26 26) u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2279 100),(R Z5802 u107 107),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7272,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,(R Z4336 u107 107),Z625,Z625⟩,⟨Z1680,(R Z5273 u86 86),Z1680,Z1680⟩,⟨Z2487,Z6521,Z2487,Z2487⟩,⟨Z3447,Z7519,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z916 u86 86) u90 90),Z4767,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1925,(R (R Z5404 u26 26) u90 90),Z1925,Z1925⟩,⟨Z2757,Z6911,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1092,Z4896,Z1092,Z1092⟩,⟨(R u57 Z2091 57),Z5732,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7089,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4212 u86 86),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1388 u92 92),(R Z5109 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2319 u46 46),Z5833,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7317,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4547,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),(R Z5312 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2542 121),Z6731,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7712,(R u65 Z19 65)⟩,⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨(R Z1787 u36 36),(R (R (R Z5336 u26 26) u90 90) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2637 u52 52),Z6793,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z967,(R (R Z4795 u26 26) u90 90),Z967,Z967⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6973,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z401 1),Z4030,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5763,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7179,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4277 u26 26) u90 90) u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1472 u30 30),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,Z5864,Z2415,Z2415⟩,⟨Z3359,Z7400,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7834,(R u1 Z36 1)⟩,⟨Z811,Z4672,Z811,Z811⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5376 u26 26) u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),Z3824,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 Z1000 116),(R Z4859 u107 107),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2023 71),(R Z5540 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,Z7037,Z2854,Z2854⟩⟩,⟨⟨Z458,(R Z4096 u78 78),Z458,Z458⟩,⟨(R u96 Z1226 96),(R Z5052 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,Z5785,Z2245,Z2245⟩,⟨(R u121 Z3055 121),Z7226,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4304 u26 26) u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1605 u93 93),(R Z5216 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2452 u107 107),Z6245,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,(R Z4746 u78 78),Z871,Z871⟩,⟨Z1899,(R (R Z5392 u26 26) u90 90),Z1899,Z1899⟩,⟨(R u116 Z2710 116),Z6890,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1049,(R Z4875 u107 107),Z1049,Z1049⟩,⟨(R u100 Z2069 100),(R Z5582 u93 93),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2877,Z7068,Z2877,Z2877⟩⟩,⟨⟨Z503,Z4162,Z503,Z503⟩,⟨Z1352,(R (R Z5082 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u100 Z2283 100),(R Z5810 u107 107),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3231,Z7280,Z3231,Z3231⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4348,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5283 u86 86) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6633,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3469,Z7553,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3735,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z926,(R Z4777 u86 86),Z926,Z926⟩,⟨(R Z1945 u46 46),(R (R Z5408 u26 26) u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6919,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1102 u30 30),(R (R Z4904 u78 78) u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2115 121),Z5739,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2938 57),Z7101,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z546,(R Z4228 u86 86),Z546,Z546⟩,⟨(R Z1392 u92 92),Z5145,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z5840,Z2336,Z2336⟩,⟨Z3319,Z7329,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,Z7619,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7637,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4580,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R (R Z5323 u26 26) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2582 u52 52),Z6758,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z184,Z3754,Z184,Z184⟩,⟨Z942,(R Z4782 u86 86),Z942,Z942⟩,⟨Z1954,(R (R Z5413 u26 26) u90 90),Z1954,Z1954⟩,⟨(R u62 Z2774 62),Z6928,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R Z4914 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),Z5750,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2945 57),Z7124,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4248 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z5155,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5849,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3325,Z7371,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,Z7770,(R u65 Z25 65)⟩,⟨Z780,Z4624,Z780,Z780⟩,⟨(R Z1817 u107 107),(R (R (R Z5364 u26 26) u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2645 116),Z6803,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z267,Z3786,Z267,Z267⟩,⟨(R u28 Z972 28),Z4811,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),Z5486,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z6988,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z421 65),Z4048,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z5773,Z2198,Z2198⟩,⟨(R u57 Z3021 57),Z7190,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z576,(R (R Z4286 u26 26) u90 90),Z576,Z576⟩,⟨(R Z1574 u32 32),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2429,Z5872,Z2429,Z2429⟩,⟨Z3378,Z7417,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4712,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5381 u26 26) u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2697 116),Z6871,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 Z1009 116),Z4864,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2044,(R (R Z5552 u93 93) u107 107),Z2044,Z2044⟩,⟨Z2862,Z7045,Z2862,Z2862⟩⟩,⟨⟨Z470,(R (R Z4125 u26 26) u90 90),Z470,Z470⟩,⟨(R u57 Z1253 57),(R Z5062 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,(R Z5794 u107 107),Z2254,Z2254⟩,⟨(R u28 Z3081 28),Z7242,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z605,(R (R Z4309 u26 26) u90 90),Z605,Z605⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5262 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2463,Z6281,Z2463,Z2463⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,(R Z4754 u93 93),Z894,Z894⟩,⟨Z1911,(R (R Z5397 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2729,Z6896,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4883,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2074 100),Z5710,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7076,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z518,Z4176,Z518,Z518⟩,⟨Z1378,(R (R Z5087 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u100 Z2288 100),Z5818,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3254,Z7294,Z3254,Z3254⟩⟩,⟨⟨Z657,(R Z4396 u93 93),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5299 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6675,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7667,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4592 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1756,Z1756⟩,⟨(R (R Z2611 u118 118) u122 122),Z6773,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z948,(R (R Z4788 u26 26) u90 90),Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5417 u26 26) u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),Z6934,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3988 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R Z4922 u78 78) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),(R Z5755 u107 107),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2956 121),Z7158,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4256 u26 26) u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1458,(R Z5163 u107 107),Z1458,Z1458⟩,⟨Z2403,Z5853,Z2403,Z2403⟩,⟨Z3335,Z7383,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,Z7784,(R u65 Z29 65)⟩,⟨Z791,Z4644,Z791,Z791⟩,⟨(R u100 Z1849 100),(R (R Z5369 u26 26) u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2649 116),Z6814,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z286,Z3803,Z286,Z286⟩,⟨(R u28 Z978 28),(R Z4820 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2012 71),Z5497,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2842,Z7016,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4055 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5010 u78 78),Z1198,Z1198⟩,⟨Z2207,Z5778,Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z7206,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z583,(R (R Z4292 u26 26) u90 90),Z583,Z583⟩,⟨(R u96 Z1584 96),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2437,Z6029,Z2437,Z2437⟩,⟨Z3386,Z7462,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1866 100),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2701 116),Z6882,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z4868 u107 107),Z1023,Z1023⟩,⟨(R Z2055 u36 36),(R Z5565 u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2868,Z7050,Z2868,Z2868⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4146,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5073 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u36 36),(R Z5799 u107 107),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7264,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z620,Z4328,Z620,Z620⟩,⟨(R u1 Z1668 1),(R (R Z5268 u86 86) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6337,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,Z7509,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u86 86),Z4763,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1922,(R (R Z5401 u26 26) u90 90),Z1922,Z1922⟩,⟨Z2741,Z6901,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨Z2083,(R Z5718 u107 107),Z2083,Z2083⟩,⟨(R u116 Z2911 116),Z7082,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z525,(R (R (R Z4190 u26 26) u86 86) u90 90),Z525,Z525⟩,⟨Z1385,(R Z5105 u93 93),Z1385,Z1385⟩,⟨Z2313,Z5824,Z2313,Z2313⟩,⟨(R (R Z3258 u125 125) u128 128),Z7303,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4532,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,(R Z5307 u86 86),Z1720,Z1720⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,Z7677,(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4604 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1777,Z1777⟩,⟨Z2633,Z6782,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R (R Z4792 u26 26) u90 90),Z961,Z961⟩,⟨(R u7 Z1981 7),Z5460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z6953,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4020,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5759 u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z7174,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4273 u26 26) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1469 u30 30),Z5176,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2408,Z5858,Z2408,Z2408⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7818,(R u65 Z33 65)⟩,⟨(R u96 Z803 96),Z4652,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1853 100),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2656,Z6835,Z2656,Z2656⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3821,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z987 28),Z4854,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2019 71),Z5507,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2851,Z7024,Z2851,Z2851⟩⟩,⟨⟨Z440,(R (R (R Z4060 u26 26) u78 78) u90 90),Z440,Z440⟩,⟨(R u96 Z1213 96),(R (R Z5021 u78 78) u107 107),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2215,Z5782,Z2215,Z2215⟩,⟨(R u121 Z3045 121),Z7221,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z594,(R (R Z4298 u26 26) u90 90),Z594,Z594⟩,⟨(R u96 Z1589 96),(R Z5212 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2449 u107 107),Z6089,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3412,Z7476,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4740 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1893,Z1893⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6887,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1044,(R Z4872 u107 107),Z1044,Z1044⟩,⟨(R u100 Z2062 100),(R Z5574 u93 93),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2874,Z7059,Z2874,Z2874⟩⟩,⟨⟨Z493,(R Z4154 u107 107),Z493,Z493⟩,⟨(R u28 Z1346 28),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,(R Z5804 u107 107),Z2280,Z2280⟩,⟨(R u62 Z3181 62),Z7273,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z638,Z4337,Z638,Z638⟩,⟨(R u65 Z1689 65),(R Z5274 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6581,Z2489,Z2489⟩,⟨Z3451,Z7533,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z917,(R (R (R Z4768 u26 26) u86 86) u90 90),Z917,Z917⟩,⟨Z1928,(R (R Z5405 u26 26) u90 90),Z1928,Z1928⟩,⟨Z2758,Z6912,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z3880,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1098 u30 30),Z4899,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),Z5734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2933 57),Z7090,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4216 u86 86),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1389 u92 92),(R Z5111 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2320 u46 46),Z5836,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3263 u125 125),Z7320,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u36 36),(R (R (R Z5313 u26 26) u90 90) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2544 121),Z6733,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3509,Z7612,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7718,(R u65 Z20 65)⟩,⟨Z762,(R Z4616 u107 107),Z762,Z762⟩,⟨(R Z1788 u36 36),(R (R (R Z5337 u26 26) u90 90) u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2640 116),Z6795,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z968,(R (R Z4796 u26 26) u90 90),Z968,Z968⟩,⟨(R u7 Z1990 7),(R Z5475 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z6976,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z405 1),Z4036,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5766,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7182,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1553,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z1553,Z1553⟩,⟨Z2423,Z5866,Z2423,Z2423⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7836,(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),(R (R Z5377 u26 26) u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,Z6864,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3825,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,Z4860,Z1002,Z1002⟩,⟨Z2030,(R (R Z5542 u93 93) u107 107),Z2030,Z2030⟩,⟨Z2855,Z7038,Z2855,Z2855⟩⟩,⟨⟨(R Z461 u26 26),(R Z4105 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1227,(R Z5054 u78 78),Z1227,Z1227⟩,⟨Z2246,Z5786,Z2246,Z2246⟩,⟨(R u121 Z3057 121),Z7229,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4305 u26 26) u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5218 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2453 u107 107),Z6249,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z877,(R Z4748 u78 78),Z877,Z877⟩,⟨Z1900,(R (R Z5393 u26 26) u90 90),Z1900,Z1900⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6892,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z4876,Z1062,Z1062⟩,⟨Z2070,(R Z5584 u93 93),Z2070,Z2070⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨Z1355,(R (R Z5083 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2284,(R Z5812 u107 107),Z2284,Z2284⟩,⟨(R Z3232 u64 64),Z7284,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4356,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5290 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z6641,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3470,Z7554,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3737,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z935,(R Z4778 u86 86),Z935,Z935⟩,⟨(R Z1948 u46 46),(R (R Z5409 u26 26) u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6920,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3884,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R (R Z4905 u26 26) u78 78) u90 90),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z7103,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,(R Z4232 u86 86),Z547,Z547⟩,⟨(R u28 Z1402 28),Z5146,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2339,Z5844,Z2339,Z2339⟩,⟨Z3320,Z7334,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),Z4564,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R Z5319 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2556,Z6743,Z2556,Z2556⟩,⟨Z3522,Z7620,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7639,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),(R (R Z5324 u26 26) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2586 u52 52),Z6759,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u100 Z185 100),Z3756,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z943,(R Z4783 u86 86),Z943,Z943⟩,⟨Z1963,(R (R Z5414 u26 26) u90 90),Z1963,Z1963⟩,⟨(R u62 Z2777 62),Z6929,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z4917 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z553,(R Z4252 u86 86),Z553,Z553⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R Z5157 u107 107),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨(R Z2347 u125 125),Z5850,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,Z7776,(R u65 Z26 65)⟩,⟨(R Z783 u32 32),Z4628,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1846 100),(R (R Z5366 u26 26) u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2646 116),Z6807,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,Z3787,Z268,Z268⟩,⟨Z973,(R Z4816 u93 93),Z973,Z973⟩,⟨(R u7 Z1997 7),Z5492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2834,Z7001,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),(R Z4049 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R (R (R Z4949 u26 26) u78 78) u90 90),Z1182,Z1182⟩,⟨Z2200,Z5774,Z2200,Z2200⟩,⟨(R u57 Z3022 57),Z7193,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z577,(R (R Z4288 u26 26) u90 90),Z577,Z577⟩,⟨(R Z1577 u32 32),(R (R (R Z5201 u26 26) u86 86) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2430,Z6005,Z2430,Z2430⟩,⟨Z3382,Z7428,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6873,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3830,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 Z1012 116),Z4865,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2050,(R (R Z5553 u93 93) u107 107),Z2050,Z2050⟩,⟨Z2863,Z7047,Z2863,Z2863⟩⟩,⟨⟨Z481,(R (R Z4126 u26 26) u90 90),Z481,Z481⟩,⟨(R u57 Z1254 57),(R (R Z5064 u86 86) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2255,(R Z5795 u107 107),Z2255,Z2255⟩,⟨(R (R Z3092 u52 52) u64 64),Z7258,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4310 u26 26) u90 90),Z609,Z609⟩,⟨Z1659,(R Z5264 u86 86),Z1659,Z1659⟩,⟨Z2472,Z6325,Z2472,Z2472⟩,⟨Z3430,Z7498,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z906,Z4758,Z906,Z906⟩,⟨Z1914,(R (R Z5398 u26 26) u90 90),Z1914,Z1914⟩,⟨Z2735,Z6897,Z2735,Z2735⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R u100 Z2075 100),Z5712,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2902 u64 64),Z7077,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z519,Z4178,Z519,Z519⟩,⟨Z1379,(R Z5088 u93 93),Z1379,Z1379⟩,⟨(R Z2291 u107 107),Z5820,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3255,Z7295,Z3255,Z3255⟩⟩,⟨⟨Z663,(R Z4408 u93 93),Z663,Z663⟩,⟨Z1712,(R Z5300 u86 86),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6677,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,Z7673,(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4595 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1763,Z1763⟩,⟨Z2613,Z6776,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z952,(R (R Z4789 u26 26) u90 90),Z952,Z952⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5423 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z6937,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z370 71),Z3990,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),(R Z5756 u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z7167,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R (R (R Z4258 u26 26) u90 90) u93 93),Z557,Z557⟩,⟨Z1459,Z5165,Z1459,Z1459⟩,⟨Z2404,Z5854,Z2404,Z2404⟩,⟨Z3337,Z7384,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7786,(R u65 Z30 65)⟩,⟨(R u96 Z794 96),Z4645,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5370 u26 26) u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2651,Z6815,Z2651,Z2651⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3805,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 Z981 28),Z4849,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2013 71),Z5501,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,Z7017,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4056 u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R (R Z5012 u78 78) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,Z5779,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z7207,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z585,(R (R Z4294 u26 26) u90 90),Z585,Z585⟩,⟨(R u96 Z1585 96),(R (R (R Z5205 u26 26) u86 86) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2441,Z6031,Z2441,Z2441⟩,⟨Z3388,Z7468,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2702 100) 116),Z6884,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,(R Z4869 u107 107),Z1025,Z1025⟩,⟨(R u100 Z2057 100),(R Z5566 u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2869,Z7054,Z2869,Z2869⟩⟩,⟨⟨(R Z490 u90 90),Z4147,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1341,(R (R (R Z5074 u26 26) u90 90) u93 93),Z1341,Z1341⟩,⟨(R Z2266 u36 36),(R Z5800 u107 107),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7266,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z621,Z4332,Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5270 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6469,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,Z7516,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z914 u90 90),Z4764,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1923,(R (R Z5402 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2743,Z6905,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1086,Z4892,Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z5723 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z7084,Z2914,Z2914⟩⟩,⟨⟨Z531,(R (R (R Z4192 u26 26) u86 86) u90 90),Z531,Z531⟩,⟨Z1386,(R (R Z5106 u93 93) u107 107),Z1386,Z1386⟩,⟨(R Z2316 u46 46),Z5826,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7307,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4540,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R Z5308 u86 86),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7602,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,Z7699,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4608 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1779,Z1779⟩,⟨(R Z2634 u52 52),Z6787,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z964,(R (R Z4793 u26 26) u90 90),Z964,Z964⟩,⟨(R u7 Z1984 7),Z5462,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z6955,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5760 u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7175,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4274 u26 26) u90 90),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1470 u30 30),Z5177,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2412,Z5860,Z2412,Z2412⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7827,(R u65 Z34 65)⟩,⟨(R u96 Z804 96),Z4668,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5374 u26 26) u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2657,Z6850,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z3822,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z993 u52 52),Z4856,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u71 Z2021 71),Z5508,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,Z7026,Z2852,Z2852⟩⟩,⟨⟨Z447,(R Z4064 u78 78),Z447,Z447⟩,⟨(R u96 Z1217 96),(R (R Z5022 u78 78) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z5783,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4300 u26 26) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1597,(R Z5214 u86 86),Z1597,Z1597⟩,⟨(R Z2450 u107 107),Z6155,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3413,Z7478,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z4744 u78 78),Z859,Z859⟩,⟨Z1894,(R (R Z5390 u26 26) u90 90),Z1894,Z1894⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6888,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1046,(R Z4873 u107 107),Z1046,Z1046⟩,⟨(R u100 Z2067 100),(R Z5575 u93 93),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2875,Z7062,Z2875,Z2875⟩⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,⟨(R u28 Z1347 28),(R (R Z5080 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,(R Z5805 u107 107),Z2281,Z2281⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7275,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4340,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5275 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6599,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3456,Z7540,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z155,Z3732,Z155,Z155⟩,⟨Z921,(R Z4774 u86 86),Z921,Z921⟩,⟨Z1931,(R (R Z5406 u26 26) u90 90),Z1931,Z1931⟩,⟨Z2761,Z6917,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1100 u30 30),Z4901,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2097 57),Z5736,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2935 57),Z7091,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4220 u86 86) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1390 u92 92),Z5142,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2332,Z5837,Z2332,Z2332⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4556 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),(R (R Z5316 u26 26) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z6734,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,Z7615,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7719,(R u65 Z21 65)⟩,⟨Z771,(R Z4618 u107 107),Z771,Z771⟩,⟨(R Z1790 u36 36),(R (R (R Z5338 u26 26) u90 90) u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2642 116),Z6800,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨Z969,(R (R Z4797 u26 26) u90 90),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5476 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6978,Z2830,Z2830⟩⟩,⟨⟨Z410,Z4038,Z410,Z410⟩,⟨(R u71 Z1171 71),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2191,Z5768,Z2191,Z2191⟩,⟨Z3018,Z7183,Z3018,Z3018⟩⟩,⟨⟨Z568,(R (R (R Z4280 u26 26) u90 90) u107 107),Z568,Z568⟩,⟨Z1566,(R (R (R Z5197 u26 26) u86 86) u90 90),Z1566,Z1566⟩,⟨Z2425,Z5868,Z2425,Z2425⟩,⟨Z3373,Z7408,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7847,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4684,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5378 u26 26) u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2693 116),Z6866,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3826,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1003 116),Z4861,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2032,(R Z5544 u93 93),Z2032,Z2032⟩,⟨Z2856,Z7039,Z2856,Z2856⟩⟩,⟨⟨Z462,(R Z4108 u78 78),Z462,Z462⟩,⟨(R u96 Z1228 96),(R Z5055 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z5787,Z2248,Z2248⟩,⟨(R u121 Z3059 121),Z7232,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,(R (R Z4306 u26 26) u90 90),Z599,Z599⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5219 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2454,Z6269,Z2454,Z2454⟩,⟨Z3424,Z7493,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R Z4749 u78 78),Z883,Z883⟩,⟨Z1902,(R (R Z5394 u26 26) u90 90),Z1902,Z1902⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6893,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4877,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2071,(R Z5585 u93 93),Z2071,Z2071⟩,⟨Z2881,Z7070,Z2881,Z2881⟩⟩,⟨⟨Z514,Z4170,Z514,Z514⟩,⟨Z1358,(R (R Z5084 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u100 Z2285 100),(R Z5814 u107 107),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3233 u64 64),Z7287,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4364,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5294 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6649,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3471,Z7556,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3738,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z938,(R Z4779 u86 86),Z938,Z938⟩,⟨(R Z1949 u46 46),(R (R Z5410 u26 26) u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6923,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z4906 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z7112,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R Z4236 u86 86),Z548,Z548⟩,⟨(R u28 Z1403 28),(R Z5148 u107 107),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5845,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4568,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R (R Z5320 u26 26) u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6744,Z2560,Z2560⟩,⟨Z3524,Z7622,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z7654,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z4588,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),(R (R Z5325 u26 26) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,Z6760,Z2596,Z2596⟩⟩,⟨⟨(R u100 Z187 100),Z3757,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z945,(R (R Z4784 u26 26) u90 90),Z945,Z945⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5415 u26 26) u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),Z6932,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3984 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z4919 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z5753 u107 107),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z7141,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4254 u26 26) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R Z5158 u107 107),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨Z3327,Z7378,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,Z7782,(R u65 Z27 65)⟩,⟨(R Z784 u32 32),Z4636,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5367 u26 26) u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2647 116),Z6812,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z269,Z3789,Z269,Z269⟩,⟨(R u28 Z975 28),(R (R Z4817 u93 93) u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),Z5494,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z7003,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R Z4052 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1186,(R (R (R Z4950 u26 26) u78 78) u90 90),Z1186,Z1186⟩,⟨Z2204,Z5775,Z2204,Z2204⟩,⟨(R u57 Z3029 57),Z7196,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z579,(R (R Z4290 u26 26) u90 90),Z579,Z579⟩,⟨(R Z1578 u32 32),(R (R (R Z5202 u26 26) u86 86) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2431,Z6007,Z2431,Z2431⟩,⟨Z3384,Z7438,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2699 116),Z6875,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3831,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 Z1015 116),Z4866,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2052 u36 36),(R (R Z5557 u93 93) u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2865,Z7048,Z2865,Z2865⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4127 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 Z1276 121),(R Z5070 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z5796 u107 107),Z2258,Z2258⟩,⟨(R u116 Z3105 116),Z7259,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z611,(R (R Z4311 u26 26) u90 90),Z611,Z611⟩,⟨(R u1 Z1663 1),(R Z5265 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6327,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3439,Z7506,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4759 u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1919,(R (R Z5399 u26 26) u90 90),Z1919,Z1919⟩,⟨Z2738,Z6898,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),Z3874,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z4888,Z1079,Z1079⟩,⟨Z2076,Z5713,Z2076,Z2076⟩,⟨(R (R Z2904 u52 52) u64 64),Z7078,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z520,Z4184,Z520,Z520⟩,⟨Z1381,Z5092,Z1381,Z1381⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3256,Z7298,Z3256,Z3256⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4516,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1717,(R Z5301 u86 86),Z1717,Z1717⟩,⟨(R u57 Z2521 57),Z6685,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,Z7598,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,Z7674,(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4596 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),Z1765,Z1765⟩,⟨Z2629,Z6779,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3761,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R (R (R Z4790 u26 26) u90 90) u107 107),Z954,Z954⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5427 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2787 62),Z6940,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,⟨(R u7 Z1149 7),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R Z5757 u107 107),Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z7169,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1461,Z5170,Z1461,Z1461⟩,⟨Z2406,Z5855,Z2406,Z2406⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7798,(R u65 Z31 65)⟩,⟨(R u96 Z801 96),Z4646,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1851 100),(R (R Z5371 u26 26) u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z6823,Z2652,Z2652⟩⟩,⟨⟨(R Z295 u78 78),Z3806,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z982,(R Z4850 u107 107),Z982,Z982⟩,⟨(R u71 Z2016 71),Z5504,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2849,Z7022,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,(R Z5013 u78 78),Z1205,Z1205⟩,⟨Z2212,Z5780,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z7209,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z587,(R (R Z4295 u26 26) u90 90),Z587,Z587⟩,⟨(R u96 Z1586 96),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2443,Z6071,Z2443,Z2443⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4732,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1876,Z1876⟩,⟨(R u116 Z2703 116),Z6885,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3839,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1028,(R Z4870 u107 107),Z1028,Z1028⟩,⟨Z2058,(R Z5570 u93 93),Z2058,Z2058⟩,⟨Z2872,Z7055,Z2872,Z2872⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4150,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1343 28),(R (R Z5077 u26 26) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2267 u36 36),(R Z5801 u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7267,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z623,(R Z4334 u107 107),Z623,Z623⟩,⟨(R u1 Z1675 1),(R Z5271 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2485,Z6471,Z2485,Z2485⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z915 u86 86) u90 90),Z4765,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,(R (R Z5403 u26 26) u90 90),Z1924,Z1924⟩,⟨Z2744,Z6909,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z4895,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2923 116),Z7088,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z540,(R Z4196 u86 86),Z540,Z540⟩,⟨Z1387,(R Z5108 u93 93),Z1387,Z1387⟩,⟨(R Z2318 u46 46),Z5827,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7314,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4544,Z705,Z705⟩,⟨(R Z1733 u36 36),(R Z5310 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2541 121),Z6728,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7604,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7706,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4610 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1782,Z1782⟩,⟨(R Z2635 u52 52),Z6790,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z966,(R (R Z4794 u26 26) u90 90),Z966,Z966⟩,⟨(R u7 Z1986 7),Z5468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4026,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z4941 u26 26) u78 78) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u122 122),Z5762,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7177,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z564,(R (R Z4276 u26 26) u90 90),Z564,Z564⟩,⟨(R Z1471 u30 30),Z5181,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,Z5862,Z2413,Z2413⟩,⟨Z3357,Z7398,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7833,Z35⟩,⟨(R Z806 u78 78),Z4670,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1855 100),(R (R Z5375 u26 26) u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2658,Z6857,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z3823,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z997,Z4857,Z997,Z997⟩,⟨(R u71 Z2022 71),(R Z5536 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2853,Z7028,Z2853,Z2853⟩⟩,⟨⟨Z453,(R (R Z4088 u78 78) u107 107),Z453,Z453⟩,⟨(R u96 Z1225 96),(R (R Z5027 u78 78) u107 107),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2243,Z5784,Z2243,Z2243⟩,⟨(R u121 Z3048 121),Z7224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4302 u26 26) u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1598,(R Z5215 u86 86),Z1598,Z1598⟩,⟨Z2451,Z6213,Z2451,Z2451⟩,⟨Z3415,Z7489,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4745 u78 78),Z864,Z864⟩,⟨Z1897,(R (R Z5391 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6889,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1047,(R Z4874 u107 107),Z1047,Z1047⟩,⟨(R u100 Z2068 100),(R Z5576 u93 93),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2876,Z7064,Z2876,Z2876⟩⟩,⟨⟨Z500,Z4160,Z500,Z500⟩,⟨(R u28 Z1349 28),(R (R Z5081 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2282 100),(R Z5809 u107 107),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨(R Z647 u78 78),Z4344,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5278 u86 86) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6625,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3458,Z7552,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3733,Z162,Z162⟩,⟨Z924,(R (R Z4775 u86 86) u107 107),Z924,Z924⟩,⟨Z1937,(R (R Z5407 u26 26) u90 90),Z1937,Z1937⟩,⟨Z2764,Z6918,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1101 u30 30),Z4903,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2099 57),Z5738,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2936 57),Z7092,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4224 u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1391 u92 92),Z5144,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z4557,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R (R Z5317 u26 26) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2550 121),Z6735,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,Z7618,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7720,(R u65 Z22 65)⟩,⟨Z773,(R Z4619 u107 107),Z773,Z773⟩,⟨Z1791,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1791,Z1791⟩,⟨(R u116 Z2643 116),Z6801,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z264,Z3783,Z264,Z264⟩,⟨Z970,(R (R Z4798 u26 26) u90 90),Z970,Z970⟩,⟨(R u7 Z1993 7),(R Z5479 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,Z6986,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z415 65),Z4042,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z5771,Z2194,Z2194⟩,⟨(R u57 Z3019 57),Z7185,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z573,(R (R Z4282 u26 26) u90 90),Z573,Z573⟩,⟨Z1568,(R (R (R Z5198 u26 26) u86 86) u90 90),Z1568,Z1568⟩,⟨Z2426,Z5869,Z2426,Z2426⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),(R (R Z5379 u26 26) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6869,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 Z1006 116),Z4862,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2033,(R Z5549 u93 93),Z2033,Z2033⟩,⟨Z2859,Z7040,Z2859,Z2859⟩⟩,⟨⟨(R Z464 u26 26),(R Z4116 u78 78),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1231 u86 86),(R Z5056 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2249,(R Z5791 u107 107),Z2249,Z2249⟩,⟨(R Z3069 u107 107),Z7233,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z600,(R (R Z4307 u26 26) u90 90),Z600,Z600⟩,⟨(R u96 Z1640 96),(R Z5258 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2459,Z6271,Z2459,Z2459⟩,⟨Z3425,Z7495,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨(R Z885 u26 26),(R Z4751 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1903,(R (R Z5395 u26 26) u90 90),Z1903,Z1903⟩,⟨(R u116 Z2714 116),Z6894,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u86 86),Z4878,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2072,(R Z5586 u93 93),Z2072,Z2072⟩,⟨Z2888,Z7071,Z2888,Z2888⟩⟩,⟨⟨Z515,Z4172,Z515,Z515⟩,⟨Z1359,(R (R Z5085 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u100 Z2286 100),(R Z5815 u107 107),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3234 u64 64),Z7291,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,Z4368,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5295 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6653,Z2507,Z2507⟩,⟨Z3472,Z7569,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3739,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z940,(R Z4780 u86 86),Z940,Z940⟩,⟨(R Z1950 u46 46),(R (R Z5411 u26 26) u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6926,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3895,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z4907 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5747,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2942 57),Z7114,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4240 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1404 28),Z5149,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5846,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3322,Z7347,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4572,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),(R (R Z5321 u26 26) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2566,Z6745,Z2566,Z2566⟩,⟨Z3531,Z7627,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40121 ok40121)
