import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s37941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7674737324360576057356) (lf 90117)) (node (lf 3422871587) (lf 83568655663128) (lf 8560289160376162697290) (lf 3422871587)) (node (lf 7449731147) (lf 954863182198341686) (lf 7449731147) (lf 7449731147)) (node (lf 132506789224625) (lf 9372026969911710318676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1138699) (lf 1106006) (lf 855785094202769428) (lf 1138699)) (node (lf 3154468903) (lf 589882) (lf 3154468903) (lf 3154468903)) (node (lf 15034122392) (lf 5771952186) (lf 15034122392) (lf 15034122392)) (node (lf 2089087) (lf 936830094205911060) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 131950724382778) (lf 6125039693076896153626) (lf 1204243)) (node (lf 9076653869361651925158) (lf 131956025983066) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206689) (lf 1117004865827602496) (lf 15101206689) (lf 15101206689)) (node (lf 3309861) (lf 6051252706886319079432) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 1053965467167572064) (lf 8560145024297365651492) (lf 1269787)) (node (lf 125358554235012) (lf 126450682888236) (lf 125358554235012) (lf 125358554235012)) (node (lf 136904835916005) (lf 1035951066443415624) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 8191020978444014092300) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204359) (lf 3441023) (lf 8191029990041315360788) (lf 1204359)) (node (lf 1315106069256880132) (lf 981868287690981400) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843385361) (lf 1053942375476953142) (lf 62127843385361) (lf 62127843385361)) (node (lf 679987) (lf 8412724223781565628506) (lf 679987) (lf 679987))) (node (node (lf 112159649513604) (lf 16107044875) (lf 909808495971876884) (lf 112159649513604)) (node (lf 11216124826914795126800) (lf 14630469696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489244874) (lf 981901273039798330) (lf 122060489244874) (lf 122060489244874)) (node (lf 3252619) (lf 101166881873968) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 112159514787912) (lf 936849887898239002) (lf 1220629)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1117012562409111616) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 8560027915313891016712) (lf 3178801) (lf 3178801))) (node (node (lf 1279072873855795212) (lf 1144042957541720170) (lf 8560289140584953397286) (lf 1279072873855795212)) (node (lf 126457193447558) (lf 1026937269984591916) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076604459) (lf 1117024657037197384) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 6051225687487578062860) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483200005) (lf 819738704393715736) (lf 828750302298767380) (lf 2483200005)) (node (lf 127005875364007) (lf 9150638986443679940632) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1026920777310191670) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 9150621011627589025888) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 125351036813323) (lf 720658411133599766) (lf 1302667)) (node (lf 1515699) (lf 16107044936) (lf 1515699) (lf 1515699)) (node (lf 53332690034775) (lf 1053965465221333050) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 7305541231908302716936) (lf 3195149) (lf 3195149))) (node (node (lf 84023517438318590189256710) (lf 981896878281670732) (lf 7674611234566125731872) (lf 84023517438318590189256710)) (node (lf 139650796011678) (lf 1035927976698888236) (lf 139650796011678) (lf 139650796011678)) (node (lf 61029808136231) (lf 954875276826345544) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 855785093397463048) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 131951596797976) (lf 855780693606121520) (lf 14966595743)) (node (lf 113813212455107) (lf 1080983764853276716) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194661) (lf 8855419052257054507084) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 8191075021639542636556) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 12214919222) (lf 828753600833699860) (lf 1237127)) (node (lf 26941055131685) (lf 16643981356) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287651155091476) (lf 9371972910223507357750) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1693419988264583272) (lf 9372063014101892137072) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 891813891356016662) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 128657088397396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621479630) (lf 112155286896704) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424537) (lf 7674512142180183867400) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 8191246169420499304480) (lf 18143619751945)) (node (lf 1859779) (lf 112155286831148) (lf 1859779) (lf 1859779)) (node (lf 1108013067185733798) (lf 1144030862041055304) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408201) (lf 8191291192222633558024) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293657) (lf 9371765728147973521432) (lf 1044946176573243466) (lf 53330676293657)) (node (lf 44535388921869) (lf 1144042956669141036) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1117009263874195540) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 7305676342096147333132) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 936825695689637900) (lf 155659)) (node (lf 12013838499) (lf 1035911484024619032) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 1026920777310011446) (lf 14027448523) (lf 14027448523)) (node (lf 16174940336) (lf 1117012562409111638) (lf 16174940336) (lf 16174940336))) (node (node (lf 614411) (lf 15033491552) (lf 1044936278552674324) (lf 614411)) (node (lf 7449468967) (lf 14630469690) (lf 7449468967) (lf 7449468967)) (node (lf 136354475966616) (lf 126450682888250) (lf 136354475966616) (lf 136354475966616)) (node (lf 14093884496544902398014) (lf 792721503602212896) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422740499) (lf 112159514787904) (lf 7305631313796454940698) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1008922871206674496) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7010483398720960593928) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 1035953267681312868) (lf 828759099599880230) (lf 86871821664394)) (node (lf 47833655337027) (lf 954875276826345516) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117024664621465828) (lf 1035953265466703944) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473749) (lf 5903633720499123699724) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 83571943604235) (lf 6051225691885624573972) (lf 1335435)) (node (lf 125355399856260) (lf 1116976278525362200) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298454544) (lf 7822338321638029361206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 8855464095949909688410) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 16644137080) (lf 8560289130689348747284) (lf 647185)) (node (lf 16107577518) (lf 15704342592) (lf 16107577518) (lf 16107577518)) (node (lf 999919527894007962) (lf 1144030862041055290) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 122058139672670) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 123154362794056) (lf 8191246166121964421146) (lf 14295408787)) (node (lf 35738356211759) (lf 139653681234026) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604255219359170596) (lf 1144037459110920256) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326257) (lf 7010510420318724866056) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 100065759117336) (lf 8560081977201117233194) (lf 2214846487)) (node (lf 44535120453641) (lf 1117009263874179116) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 8265096220299510841420) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 7010456379322219577356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122437) (lf 918817896196046872) (lf 7674566191972782178324) (lf 1122437)) (node (lf 1035927981531652230) (lf 475180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151171) (lf 8265123229802647207990) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 9150621013826612281444) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 128652189450284) (lf 8191093041535610290198) (lf 1433735)) (node (lf 1515685) (lf 13690912844) (lf 1515685) (lf 1515685)) (node (lf 69825498701855) (lf 1053967664244621370) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 8559919828922833928200) (lf 3244303) (lf 3244303))) (node (node (lf 100615582834835) (lf 1035940073541779532) (lf 7674638256163890004000) (lf 100615582834835)) (node (lf 35738356162593) (lf 4295442476) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 1035940071326974024) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408193) (lf 999900281473581064) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 83567715909656) (lf 1044931877956026416) (lf 12819095703)) (node (lf 129206375243971) (lf 1053965465221333036) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693613) (lf 9150593979034708475980) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 7010501415318493364236) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852209157) (lf 475147) (lf 8560036929110215540756) (lf 40133852209157)) (node (lf 59926403964965) (lf 12214403126) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745045) (lf 9150666024534118629430) (lf 1745045) (lf 1745045)) (node (lf 16712130745) (lf 720650715424620552) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 1116992772475125814) (lf 1044936278686892054) (lf 5436219409)) (node (lf 105015777091751) (lf 14630469718) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621381278) (lf 123151745351744) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 5903633718300100444168) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349911) (lf 139647037456470) (lf 8560289137286418513952) (lf 101715631349911)) (node (lf 14161633475) (lf 125351036977196) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 126450683002952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 5534689831825006821388) (lf 3195211) (lf 3195211))) (node (node (lf 88521290481808) (lf 1026904284635545624) (lf 122058139615326) (lf 88521290481808)) (node (lf 12249124504285802504204) (lf 100059853570102) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 110621361574202983892762670) (lf 8634085149367948017748) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3482023) (lf 7010555458514021908492) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 6051207677487115059220) (lf 548883)) (node (lf 15235080355) (lf 918817892639277080) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 1144014369366474806) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 1117018059967332438) (lf 1007735) (lf 1007735))) (node (node (lf 1663115) (lf 15301640203) (lf 7453376399873705295892) (lf 1663115)) (node (lf 12819243183) (lf 15704342586) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 139646433034298) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114775742) (lf 891800695404544032) (lf 17114775742) (lf 17114775742))) (node (node (lf 12013707411) (lf 125353654517824) (lf 6494019610548032061466) (lf 12013707411)) (node (lf 16711622809) (lf 139653010145376) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 1144030862041055296) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 8191075019440519381000) (lf 3195179) (lf 3195179))) (node (node (lf 2214813717) (lf 1117018060974129252) (lf 936849888703545382) (lf 2214813717)) (node (lf 56630687899719) (lf 1026932871938015276) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880548) (lf 1144039658134208584) (lf 136355549880548) (lf 136355549880548)) (node (lf 3408215) (lf 6493929530858903093260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 7010456383720266088468) (lf 1597603)) (node (lf 56628540203047) (lf 9150566928849641881624) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353741) (lf 8486421108292781178934) (lf 132506252353741) (lf 132506252353741)) (node (lf 135255098540210) (lf 9150639022727563657306) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385055) (lf 3892674571) (lf 6051252714582900473878) (lf 385055)) (node (lf 16107577488) (lf 13690830920) (lf 16107577488) (lf 16107577488)) (node (lf 761947) (lf 1008926169741606970) (lf 761947) (lf 761947)) (node (lf 3383707) (lf 5534653800828964536328) (lf 3383707) (lf 3383707))) (node (node (lf 954846693886673028) (lf 131950724382792) (lf 7010501426313609642016) (lf 954846693886673028)) (node (lf 69823216705591) (lf 100059450884140) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789605) (lf 1144039658134208576) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 6494019600652427411464) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 112160387203096) (lf 7453340383171314171946) (lf 4228112411)) (node (lf 1477237857751474184) (lf 125351037157420) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 15772434602) (lf 8855392030659290234956) (lf 15772434602) (lf 15772434602)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 1008889888475185176) (lf 6272631656766815633428) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 14227767340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 9371927874227233570870) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 9150666049822886068324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 139647305891884) (lf 6494019608349008805910) (lf 1695919)) (node (lf 101167016476820) (lf 128656551526476) (lf 101167016476820) (lf 101167016476820)) (node (lf 105785658228184424664121374) (lf 1080990361923141690) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178773) (lf 5903624711100845686792) (lf 3178773) (lf 3178773))) (node (node (lf 711652314142883974) (lf 1144026464867303500) (lf 936849888300892192) (lf 711652314142883974)) (node (lf 175926222913568) (lf 119852807700524) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288167) (lf 116554004594760) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 7674701293364533772296) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 1053925882802307096) (lf 1044939579503476798) (lf 1318945)) (node (lf 129207314800843) (lf 1080989262411497516) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 9150611993433217990732) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457387) (lf 7453232280287582666764) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 1138752) (lf 7674611227969055965204) (lf 9740205138888510980100)) (node (lf 11068532859376786292748) (lf 123157516910646) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248672326) (lf 5771886650) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007723) (lf 720652914447876108) (lf 1007723) (lf 1007723))) (node (node (lf 14026940557) (lf 123154362794042) (lf 8191210135125922136086) (lf 14026940557)) (node (lf 135802102669463) (lf 15704342614) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555735073) (lf 131948912115776) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 828744803935240200) (lf 3490077) (lf 3490077))) (node (node (lf 10805780629) (lf 1026940571136852058) (lf 8560054952304818077732) (lf 10805780629)) (node (lf 15369674947) (lf 136347495432236) (lf 15369674947) (lf 15369674947)) (node (lf 66527500755017) (lf 1008926169741606984) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342667) (lf 6124985642184786214924) (lf 3342667) (lf 3342667))) (node (node (lf 1008894837821472912) (lf 83567716073496) (lf 8560181067388035842110) (lf 1008894837821472912)) (node (lf 114362968260748) (lf 981884780365168694) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913457) (lf 8634112170965712289876) (lf 62129856913457) (lf 62129856913457)) (node (lf 3424627) (lf 855785093665898508) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 828744804740546580) (lf 1138821)) (node (lf 1351717) (lf 8633995044390051610648) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 981884780365283382) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007715) (lf 1117021358502264918) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 15436177510) (lf 891794097462362132) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 589888) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 1026932871938015290) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 792723702222815268) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 131948912050187) (lf 828759098794573850) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 136354743648356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 139646433148992) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 6272631650169745866760) (lf 3375405) (lf 3375405))) (node (node (lf 2214764557) (lf 1144040758250029158) (lf 7305766428382346068006) (lf 2214764557)) (node (lf 98531217821735768159698950) (lf 1117004865827602476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084331) (lf 1144040757645852744) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 8191029985643268849676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 10200743947) (lf 6051252713483388846100) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9150593950447406153752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1008921229322190992) (lf 8486457137089800208438) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 9372063002007264231514) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 5771722763) (lf 7305631311597431685142) (lf 1187975)) (node (lf 1466531) (lf 15033172040) (lf 1466531) (lf 1466531)) (node (lf 6241820749) (lf 1080983764853276730) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 6124949611188743929864) (lf 3260681) (lf 3260681))) (node (node (lf 47830836387863) (lf 139647037456456) (lf 7305658338692754096160) (lf 47830836387863)) (node (lf 140200551833775) (lf 954863182198259756) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029942616135) (lf 1117021358502264896) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473723) (lf 828759097586614280) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 123155503644696) (lf 891813893100847152) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 139646433148972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 1035940071327055948) (lf 7584194667) (lf 7584194667)) (node (lf 3424613) (lf 7010483400919983849484) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1053925885017407512) (lf 7674584206371291693076) (lf 188423)) (node (lf 1053937981793255562) (lf 15301640236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 8486529194683838267446) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 9150666050922397696102) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 954863185621057590) (lf 828759098526138390) (lf 2214731789)) (node (lf 65424633159703) (lf 14227783764) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862863) (lf 1144042956669141050) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 828743704423596040) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 1035944471588290644) (lf 7674701306558673305632) (lf 1253401)) (node (lf 6644359235) (lf 131948912001068) (lf 6644359235) (lf 6644359235)) (node (lf 1108013067185963206) (lf 1035944469373550664) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3227975) (lf 8191246156226359771144) (lf 3227975) (lf 3227975))) (node (node (lf 6509830169) (lf 819738699360550936) (lf 999907981276201030) (lf 6509830169)) (node (lf 8634058124478226456714) (lf 1080990361923141676) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856897071) (lf 9150639015030982262860) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244399) (lf 747674511339733004) (lf 3244399) (lf 3244399)))) (node (node (node (lf 684626317392527492) (lf 13691347020) (lf 7453277320681902964756) (lf 684626317392527492)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (node (lf 15101239449) (lf 126450682822714) (lf 15101239449) (lf 15101239449)) (node (lf 1007709) (lf 792710508485935116) (lf 1007709) (lf 1007709))) (node (node (lf 11879587985) (lf 126453166161978) (lf 8560199059796312801302) (lf 11879587985)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323032608) (lf 981896874993221696) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277089) (lf 8191029983444245594120) (lf 3277089) (lf 3277089))) (node (node (lf 10805780617) (lf 1026943869403299936) (lf 891813892295540772) (lf 10805780617)) (node (lf 15369674885) (lf 5771952172) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642313) (lf 1080983764853276744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178833) (lf 7010429357724455305228) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 1116976278525181976) (lf 1044939574537420862) (lf 2885984291)) (node (lf 6376005711) (lf 1080963973643714614) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 8855491114249139077204) (lf 62129454063665) (lf 62129454063665)) (node (lf 3252619) (lf 1044936278015803404) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 8191246158425383026700) (lf 155653)) (node (lf 6644097059) (lf 981868287690866712) (lf 8560289163674697580624) (lf 6644097059)) (node (lf 6375989319) (lf 100061330014262) (lf 6375989319) (lf 6375989319)) (node (lf 16175136976) (lf 1026940568519524438) (lf 16175136976) (lf 16175136976))) (node (node (lf 106507) (lf 1138774) (lf 891813891221798932) (lf 106507)) (node (lf 4228243499) (lf 13690830906) (lf 4228243499) (lf 4228243499)) (node (lf 136354475966616) (lf 119852807815226) (lf 136354475966616) (lf 136354475966616)) (node (lf 69826438225983) (lf 936830094608564244) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 136348770959418) (lf 6272613645666841002010) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 136354072559706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709957996704) (lf 1144026463994478656) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162407) (lf 6125039683181291503624) (lf 3162407) (lf 3162407))) (node (node (lf 6107389979) (lf 1053965467436007520) (lf 855774096536354852) (lf 6107389979)) (node (lf 1026937276964814980) (lf 128649974579244) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 136905372803303) (lf 1080987063388209224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 8559955859918876213260) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 3473791) (lf 8559964871516177481748) (lf 1335431)) (node (lf 1315106069726666756) (lf 1008889885857857560) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 101553310987325458780586000) (lf 1080963973643829302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 8486511200076538052698) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 139275) (lf 16107266160) (lf 8191291198819703324692) (lf 139275)) (node (lf 91882494649641645491191824) (lf 15033172032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060489244826) (lf 1008922871206674490) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 855780694075883568) (lf 3260675) (lf 3260675))) (node (node (lf 5704458261) (lf 116557561364552) (lf 999900282681540634) (lf 5704458261)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930430972003) (lf 1144034160575987776) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211569) (lf 6272640657369000624136) (lf 3211569) (lf 3211569))) (node (node (lf 1279072873855746060) (lf 1144046255204073483) (lf 828759099868315690) (lf 1279072873855746060)) (node (lf 126457663250566) (lf 1035944469373550636) (lf 126457663250566) (lf 126457663250566)) (node (lf 109412288176133265261609034) (lf 1144046255204073544) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 6125012663782550487052) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 83572212318232) (lf 7010483405318030360596) (lf 9463472261)) (node (lf 819750800901554310) (lf 9371999915328597213208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 1035927976699150390) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 9371981940512506298464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 125353654517804) (lf 6272631657866327261206) (lf 1433739)) (node (lf 12416606373) (lf 16643981384) (lf 12416606373) (lf 12416606373)) (node (lf 69825498701915) (lf 1117015860944044090) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7453115184498247565320) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546404981246148614) (lf 1008918475777507404) (lf 8560054950105794822176) (lf 84023517546404981246148614)) (node (lf 139650795946142) (lf 1080963973643681836) (lf 139650795946142) (lf 139650795946142)) (node (lf 65427854647335) (lf 981896874993221704) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309887) (lf 891813890416492552) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 136349643374616) (lf 8560181059691454447664) (lf 10671579287)) (node (lf 120410416455883) (lf 1117012562409111596) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 9150566957436944203852) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 8560009903114404757516) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 12214255627) (lf 7305658332095684329492) (lf 1368199)) (node (lf 26941055131661) (lf 17046683692) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 8855473083357955145782) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 666607519493423112) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957257) (lf 1035927978913873974) (lf 909828289865531414) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 131955623329876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008928926708908190) (lf 116553870278720) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490073) (lf 8191020976244990836744) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685128) (lf 126452897726550) (lf 8560181050895361425440) (lf 1261025489527685128)) (node (lf 13624729795) (lf 116553870213164) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 119852807929928) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457353) (lf 8560226073697495678984) (lf 3457353) (lf 3457353))) (node (node (lf 87046201075363972919787536) (lf 83567179153432) (lf 999913478834339920) (lf 87046201075363972919787536)) (node (lf 12249124504285802504266) (lf 1117024657037197356) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110620845065368920025317422) (lf 8265123246295321624660) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375473) (lf 7453250294686092181516) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 8560289126291302236172) (lf 286731)) (node (lf 15235063971) (lf 1053925882802536472) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 1035927976698970166) (lf 14027448519) (lf 14027448519)) (node (lf 132506722107568) (lf 1026943867054456918) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1155211) (lf 15033171979) (lf 101165002768404) (lf 1155211)) (node (lf 7449600047) (lf 15033172026) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 128649974579258) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 101165808132128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570224147) (lf 116557561364544) (lf 7453205266386399789082) (lf 5570224147)) (node (lf 12416639129) (lf 128657893703776) (lf 12416639129) (lf 12416639129)) (node (lf 7181492323) (lf 1026937269984591936) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7305631303900850290696) (lf 3309863) (lf 3309863))) (node (node (lf 119857371897994) (lf 1035953267949748324) (lf 855785095410728998) (lf 119857371897994)) (node (lf 56629748359235) (lf 112155958018092) (lf 56629748359235) (lf 56629748359235)) (node (lf 131957033582820) (lf 1053967664244621384) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490133) (lf 6051207673089068548108) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 1105931) (lf 6125012668180596998164) (lf 1597579)) (node (lf 30239724199971) (lf 1143997876692238360) (lf 30239724199971) (lf 30239724199971)) (node (lf 123709085573325) (lf 8043699250522946633782) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 9150612001129799385178) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 17046683659) (lf 1044916484793237524) (lf 253963)) (node (lf 131953275027600) (lf 16107044928) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321755) (lf 131948912230458) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 127555697860712) (lf 3482023) (lf 3482023))) (node (node (lf 10268876933) (lf 123154631229512) (lf 6125057710773940551712) (lf 10268876933)) (node (lf 35738356211743) (lf 136355548954736) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134604257418583777316) (lf 1053967664244621376) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3359031) (lf 7453232278088559411208) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 10201022488) (lf 891813892698193962) (lf 4228128799)) (node (lf 57729259986953) (lf 1144030862041055276) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176132714901618730) (lf 8412670172889455689804) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 7305604284502109274124) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 83571944112152) (lf 8191075026037589147668) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 524332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 8412697182392592056374) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 8855491123045232099428) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 131950724382764) (lf 828753600967917590) (lf 1695879)) (node (lf 1515669) (lf 123158993305676) (lf 1515669) (lf 1515669)) (node (lf 69825364451415) (lf 1080989262411497530) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 630578722004631560) (lf 3260687) (lf 3260687))) (node (node (lf 100615985504407) (lf 1053954472319729740) (lf 8560081971703559094304) (lf 100615985504407)) (node (lf 175926223028272) (lf 4832313388) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 1053954470104891464) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 1044936277747367944) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 918817891967926296) (lf 891817192172601406) (lf 14966579351)) (node (lf 129207314784459) (lf 1080987063388209196) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315497005) (lf 9371954907919625748556) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 8560027917512914272268) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40133852274697) (lf 1138746) (lf 747678909386244116) (lf 40133852274697)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 9372062982216054931510) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016057) (lf 666609718516678668) (lf 16712016057) (lf 16712016057))) (node (node (lf 9731940489) (lf 9328656442) (lf 101165136986134) (lf 9731940489)) (node (lf 105015777091735) (lf 15033172054) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144036915530023070) (lf 125351037042752) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375389) (lf 6051207670890045292552) (lf 3375389) (lf 3375389))) (node (node (lf 10805780631) (lf 139646433148939) (lf 828753601907441700) (lf 10805780631)) (node (lf 15235375299) (lf 126450682822700) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 131948912230472) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 5682263784414951669772) (lf 3244363) (lf 3244363))) (node (node (lf 1008894837821472912) (lf 1053925882802421784) (lf 127555697754216) (lf 1008894837821472912)) (node (lf 14027432139) (lf 100060390441014) (lf 14027432139) (lf 14027432139)) (node (lf 1974385) (lf 9150593983432754987092) (lf 1974385) (lf 1974385)) (node (lf 3539313) (lf 7674638245168773726220) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 6124994653782087483412) (lf 548899)) (node (lf 12013887651) (lf 8265060162915189489688) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 918834384642572342) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1144039658134208598) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 15301959780) (lf 7674737328758622568468) (lf 1155085)) (node (lf 11745452199) (lf 16107044922) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 954875276826345530) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204243140798) (lf 936836691275677728) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161191059) (lf 126452897726528) (lf 7010528444612839030810) (lf 14161191059)) (node (lf 136351858475160) (lf 126459138850916) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789603) (lf 119852807929920) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 8560009900915381501960) (lf 3244331) (lf 3244331))) (node (node (lf 2214813709) (lf 1144039658134208523) (lf 999900283486847014) (lf 2214813709)) (node (lf 98530627489893313900199942) (lf 1035940071326973996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 1053968763756265544) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 828744804203675660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7305604288900155785236) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 9371927857734559154200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085556881) (lf 9150503894947532996662) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 9371999951612480929882) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 9328607276) (lf 6125039690877872898070) (lf 647199)) (node (lf 1466419) (lf 14227767368) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1026940568519524410) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 5682227753418909384712) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 136347495497735) (lf 7674584212968361459744) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 100059853537324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638241445) (lf 1053968763756265536) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 828755799051681800) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 116558433779736) (lf 855777395071238186) (lf 6375596059)) (node (lf 1663051) (lf 128649974693932) (lf 1663051) (lf 1663051)) (node (lf 15772237994) (lf 9150539935839179931724) (lf 15772237994) (lf 15772237994)) (node (lf 3539297) (lf 6272613637970259607564) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1351813) (lf 1026904286984699928) (lf 6493992585651732906004) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 704556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 8486511180285328752694) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 8855491124144743727206) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 100064618348598) (lf 828755799991205910) (lf 7600842271574581133446)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 1117019159478976570) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 6051198663690790535176) (lf 3195157) (lf 3195157))) (node (node (lf 819738705199775878) (lf 116557292945492) (lf 999900283084193824) (lf 819738705199775878)) (node (lf 1597507) (lf 123151745237036) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 981901273039798344) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 4362346527) (lf 1080947480969183256) (lf 104465953570878) (lf 4362346527)) (node (lf 129207314768067) (lf 1117018059967332396) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 9371972922318135263308) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506539) (lf 7674593209172499939340) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205143286557491204) (lf 1105992) (lf 8560054943508725055508) (lf 9740205143286557491204)) (node (lf 11068532857727317475340) (lf 125356540198966) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104422856248672278) (lf 119852807749690) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007707) (lf 747674511809495052) (lf 1007707) (lf 1007707))) (node (node (lf 10805715081) (lf 123154631229498) (lf 8191246163922941165590) (lf 10805715081)) (node (lf 105015642841255) (lf 16107044950) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457348688) (lf 136347495497792) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 7305586267904576503816) (lf 3522845) (lf 3522845))) (node (node (lf 10268876937) (lf 1053962168901124186) (lf 7010555471708161441828) (lf 10268876937)) (node (lf 15369674957) (lf 139646432968748) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642341) (lf 1026940568519524424) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391821) (lf 6272559594774731063308) (lf 3391821) (lf 3391821))) (node (node (lf 123156108083344) (lf 981868287690801176) (lf 891817187206545470) (lf 123156108083344)) (node (lf 1695823) (lf 1008906378532044854) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 8855473099850629562452) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473779) (lf 891813890684928012) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 7305586274501646270484) (lf 1204357)) (node (lf 1315075282931302404) (lf 8855355973274968883224) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62128917192781) (lf 1008906378532159542) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 1144042956669141078) (lf 1007699) (lf 1007699))) (node (node (lf 79174300680324) (lf 15704612970) (lf 7674755343157132083220) (lf 79174300680324)) (node (lf 62126769446957) (lf 13690830912) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 1053954470104891450) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 101166210785318) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 131950724382784) (lf 8560081968405024210970) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 139653278580836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772442819) (lf 1008926169741606976) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 6493992579054663139336) (lf 3391789) (lf 3391789))) (node (node (lf 6241394709) (lf 1080992562758418538) (lf 8560145025396877279270) (lf 6241394709)) (node (lf 127007486173379) (lf 1144026463994478636) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930565173291) (lf 1080992560946430024) (lf 59930565173291) (lf 59930565173291)) (node (lf 3473755) (lf 8559964867118130970636) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 10201686040) (lf 6125039689778361270292) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9371954879332323426328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080978823360118928) (lf 9150539923744552026166) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523817079) (lf 8855464099248444571744) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 119856096297004) (lf 7674566193072293806102) (lf 1302673)) (node (lf 1466515) (lf 15301640264) (lf 1466515) (lf 1466515)) (node (lf 761941) (lf 1117012562409111610) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 6272523563778688778248) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 139647305891912) (lf 7674593220167616217120) (lf 47832447000599)) (node (lf 140200551833759) (lf 981884780365135916) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029942616103) (lf 1144042956669141056) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506491) (lf 7674638242969750470664) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 125354526933016) (lf 936849889374634032) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 1008926169741606956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1117004865827684428) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 7305631306099873546252) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 8191093040436098662420) (lf 319495)) (node (lf 128654538793098) (lf 15435874348) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531287651155091538) (lf 8634103147273783115830) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1144050661371723958) (lf 9372063008604333998182) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3288473613) (lf 100064618528822) (lf 7674638250666331865110) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862815) (lf 1117024657037197370) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 7010429355525432049672) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 1035944471856726100) (lf 8191210140623480274976) (lf 18143619768341)) (node (lf 1630403) (lf 136347495383084) (lf 1630403) (lf 1630403)) (node (lf 1108013067185963174) (lf 1053958868151468104) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260743) (lf 8560181037701221892104) (lf 3260743) (lf 3260743))) (node (node (lf 4362346513) (lf 819738699897421848) (lf 1044943977549987910) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 1117019159478976556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574767) (lf 9371999943915899535436) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260783) (lf 6494019602851450667020) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79174032212100) (lf 14228185172) (lf 7674638249566820237332) (lf 79174032212100)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (node (lf 16711852185) (lf 136347495432250) (lf 16711852185) (lf 16711852185)) (node (lf 958573) (lf 101164465954828) (lf 958573) (lf 958573))) (node (node (lf 14027071633) (lf 128649974464523) (lf 8560226081394077073430) (lf 14027071633)) (node (lf 135802505322663) (lf 125358956118106) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321425) (lf 1008918473160097856) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 8559964864919107715080) (lf 3178789) (lf 3178789))) (node (node (lf 12416458905) (lf 1026943869671735392) (lf 936849888569327652) (lf 12416458905)) (node (lf 125358554316994) (lf 119852807815212) (lf 125358554316994) (lf 125358554316994)) (node (lf 13282160193960349040712) (lf 1117012562409111624) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211601) (lf 7305577262904345001996) (lf 3211601) (lf 3211601))) (node (node (lf 3422855203) (lf 1143997876692058136) (lf 8191291226307494019142) (lf 3422855203)) (node (lf 7449747535) (lf 1116992771199549494) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992464) (lf 9150639019429028773972) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 7674701295563557027852) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 891789699415851020) (lf 286725)) (node (lf 11208532131) (lf 1008889885857742872) (lf 1044949470142070864) (lf 11208532131)) (node (lf 7449731143) (lf 981884780365217846) (lf 7449731143) (lf 7449731143)) (node (lf 16175136944) (lf 1035947767908483158) (lf 16175136944) (lf 16175136944))) (node (node (lf 221195) (lf 14630838362) (lf 909828289731313684) (lf 221195)) (node (lf 7449468971) (lf 14227767354) (lf 7449468971) (lf 7449468971)) (node (lf 16644735128) (lf 123151745351738) (lf 16644735128) (lf 16644735128)) (node (lf 14093884496544902529118) (lf 101165137043478) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570207763) (lf 139647305891898) (lf 828750302701420570) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 139652607492186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 116554004594752) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 6493974564656153624584) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 1080987064931844192) (lf 1044925280886259748) (lf 85232590957989897410068490)) (node (lf 125358554316932) (lf 131948912115756) (lf 125358554316932) (lf 125358554316932)) (node (lf 136905372803301) (lf 1117015860944044104) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 666609718046916620) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 3506559) (lf 675621315348185108) (lf 1597575)) (node (lf 15369281699) (lf 1035911484024733720) (lf 15369281699) (lf 15369281699)) (node (lf 101553901283135817486237712) (lf 1116992771199664182) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 9150593986731289870426) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 16644104312) (lf 8560226080294565445652) (lf 253969)) (node (lf 11216124835161333678096) (lf 15301640256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060489179290) (lf 1080980466318344250) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 1044931878828441648) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 9060401224) (lf 1044936278955327514) (lf 10182981044251920580612)) (node (lf 35738356244511) (lf 131957099724906) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134604257418583777378) (lf 1026943867054456896) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3244337) (lf 6494001586253917896712) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 1144050654123114616) (lf 7010555475006696325162) (lf 1302559)) (node (lf 1035941177349128326) (lf 1053958868151468076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609002) (lf 1144050653250650184) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 83571943997464) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 1035923583015338118) (lf 9150666008041444212760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1116992771199778870) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 9150639026026098540640) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 126453166161964) (lf 6493992586751244533782) (lf 1695883)) (node (lf 1466533) (lf 17046683720) (lf 1466533) (lf 1466533)) (node (lf 69825498701911) (lf 1144037459110920250) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 7674476113383164837896) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181766) (lf 1008918476045942860) (lf 828759099197227040) (lf 84023517546408279848181766)) (node (lf 1144019320927797406) (lf 1116992771199516716) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108203214782563847118798918) (lf 1008918473160097864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 909828288926007304) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 139648178307096) (lf 8191291214212866113584) (lf 12819095707)) (node (lf 129206509478091) (lf 1144034160575987756) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194605) (lf 8412724216084984234060) (lf 7584194605) (lf 7584194605)) (node (lf 3457383) (lf 6125057699778824273932) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 12214951990) (lf 7453232284685629177876) (lf 1630343)) (node (lf 59926672416811) (lf 12214288438) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916693) (lf 9150620988537844842550) (lf 14295916693) (lf 14295916693)) (node (lf 206716307144808) (lf 666607519896076296) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3288604689) (lf 1080963973643681803) (lf 936849887629803542) (lf 3288604689)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144037465621479582) (lf 5771952192) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522841) (lf 8559955857719852957704) (lf 3522841) (lf 3522841))) (node (node (lf 1261025489527668744) (lf 131950455947350) (lf 8560199065293870940192) (lf 1261025489527668744)) (node (lf 14161600707) (lf 5771886636) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 123151745466440) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 8560289124092278980616) (lf 3490121) (lf 3490121))) (node (node (lf 123705863954585) (lf 83567716024344) (lf 1044949475108126800) (lf 123705863954585)) (node (lf 100344827939109294114947084) (lf 1144046255204073516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110621361578709332567638062) (lf 8855419056655101018196) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408241) (lf 8560054939110678544396) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 5682272796012252938260) (lf 548875)) (node (lf 11476983971) (lf 1080947480969412632) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 1080963973643763766) (lf 14966989007) (lf 14966989007)) (node (lf 974965) (lf 1035951066443415638) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 15033524320) (lf 8191210134026410508308) (lf 1269899)) (node (lf 11879702699) (lf 15301640250) (lf 11879702699) (lf 11879702699)) (node (lf 51133398212635) (lf 131948912115770) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310257855) (lf 101165808181280) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10134659219) (lf 119856096297024) (lf 7674566195271317061658) (lf 10134659219)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1053958868151468096) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 7453205256490795139080) (lf 3326247) (lf 3326247))) (node (node (lf 119857170497674) (lf 1053967666459263076) (lf 891813892429758502) (lf 119857170497674)) (node (lf 47834058006599) (lf 981896874993221676) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093924) (lf 1080989262411497544) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539285) (lf 6124994649384040972300) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 6272586620770541846548) (lf 1335443)) (node (lf 56628003266595) (lf 8265123213309972791320) (lf 56628003266595) (lf 56628003266595)) (node (lf 132505178595533) (lf 8265060179407863906358) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 9150621008329054142554) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 17046790270) (lf 5903651740395191353366) (lf 385035)) (node (lf 131953275027600) (lf 16643981376) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869909) (lf 136347495612474) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1044949471014486096) (lf 3514795) (lf 3514795))) (node (node (lf 14295441557) (lf 126453166161992) (lf 6493992592248802672672) (lf 14295441557)) (node (lf 69823350956087) (lf 139654083887216) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241507) (lf 1080989262411497536) (lf 15638241507) (lf 15638241507)) (node (lf 3408183) (lf 7674593206973476683784) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 10201071640) (lf 936849888971980842) (lf 6375612447)) (node (lf 57729796874249) (lf 119852807929900) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 8486457149184428113996) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440993) (lf 7674539165976971395084) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 83568655269899) (lf 8560009907512451268628) (lf 11074117765)) (node (lf 1400875) (lf 589868) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 8855419040162426601526) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 9150639028225121796196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 136348770959404) (lf 7674593214670058078230) (lf 1433759)) (node (lf 12416491669) (lf 125358016593996) (lf 12416491669) (lf 12416491669)) (node (lf 69825364418639) (lf 1117018059967332410) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 5534689829625983565832) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 1080976070084001868) (lf 855785095008075808) (lf 100615985488019)) (node (lf 175926223028256) (lf 112155286781996) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 1080976068271767624) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473729) (lf 101164197462024) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 1008889885857513496) (lf 936853188446388286) (lf 14966841503)) (node (lf 120410416439491) (lf 1117015860944044076) (lf 120410416439491) (lf 120410416439491)) (node (lf 110016382146554406048989228) (lf 8634103159368411021388) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391851) (lf 6494001588452941152268) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9739988966106397196292) (lf 1105984) (lf 6494019607249497178132) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 116560447045686) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232641372183) (lf 4832362554) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708339384) (lf 666609718919331852) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10805715085) (lf 112159514787898) (lf 7305766419586253045782) (lf 10805715085)) (node (lf 101717107859607) (lf 15301640278) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 126450682888256) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 6124994647185017716744) (lf 3391773) (lf 3391773))) (node (node (lf 10268893321) (lf 1008926172627337306) (lf 828755800930730020) (lf 10268893321)) (node (lf 14295867587) (lf 128649974513708) (lf 14295867587) (lf 14295867587)) (node (lf 66528037642343) (lf 136347495612488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260747) (lf 5903624713299868942348) (lf 3260747) (lf 3260747))) (node (node (lf 123156108132504) (lf 1116976278525132824) (lf 7674737351848366751806) (lf 123156108132504)) (node (lf 13758980237) (lf 954863182198292534) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946225) (lf 8634103163766457532500) (lf 62129856946225) (lf 62129856946225)) (node (lf 3359091) (lf 8191147079233580695564) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 6272568606372032331796) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8412634115505134338072) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 954863182198407222) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1053968763756265558) (lf 974931) (lf 974931))) (node (node (lf 42334217707533) (lf 15436144742) (lf 8191246162823429537812) (lf 42334217707533)) (node (lf 12819226795) (lf 16643981370) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 981896874993221690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114579134) (lf 1044923082332766240) (lf 17114579134) (lf 17114579134))) (node (node (lf 10403111059) (lf 126453166161984) (lf 7453250302382673575962) (lf 10403111059)) (node (lf 34638576050203) (lf 128658162139236) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 123151745466432) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 720650714552205320) (lf 3309867) (lf 3309867))) (node (node (lf 6241394715) (lf 1080990363735162982) (lf 1044936279760633894) (lf 6241394715)) (node (lf 98531217785703672605851654) (lf 1053954470104891436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084387) (lf 1080990361923141704) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359067) (lf 7453160222693544607756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 10200743943) (lf 7674539170375017906196) (lf 1089541)) (node (lf 10847144907794593103878) (lf 8412724187497681911832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353681) (lf 8043735279319965663286) (lf 132506252353681) (lf 132506252353681)) (node (lf 958565) (lf 9150666044325327929434) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 9328656428) (lf 6493974572352735019030) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 704584) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 1035947767908483130) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 5903588682303826657288) (lf 3211529) (lf 3211529))) (node (node (lf 30238247673875) (lf 136347495497739) (lf 6494001599448057430048) (lf 30238247673875)) (node (lf 96114251527134608588390430) (lf 100060390408236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 127558718603428) (lf 1117019159478976576) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391803) (lf 7305676339897124077576) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 10201251864) (lf 8560199070791429079082) (lf 4228112407)) (node (lf 58829174317131) (lf 131948912230444) (lf 58829174317131) (lf 58829174317131)) (node (lf 129207784521898) (lf 9371900864724097204300) (lf 129207784521898) (lf 129207784521898)) (node (lf 3375461) (lf 6493974566855176880140) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 1026904287253135384) (lf 828752501322055700) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 14630469676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 9150593966940080570422) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 9150639029324633423974) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 100064618414134) (lf 7674611229068567592982) (lf 1187857)) (node (lf 30239992635415) (lf 136353133035596) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 1144040757645852730) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 6124985639985762959368) (lf 3162391) (lf 3162391))) (node (node (lf 819742003801809030) (lf 1008922874092453972) (lf 1044936279357980704) (lf 819742003801809030)) (node (lf 5033746499) (lf 125351036928044) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1008922871206674504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 8560145008904202862600) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293663) (lf 1116976278525018136) (lf 909835988728627270) (lf 53330676293663)) (node (lf 8043708269824413548682) (lf 1144039658134208556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 9371981929517390020684) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244397) (lf 8191102043237306908684) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205143287027277830) (lf 1138760) (lf 828759098391920660) (lf 9740205143287027277830)) (node (lf 11068532859376786243596) (lf 126456051843126) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104419007622332438) (lf 123151745286202) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007675) (lf 747674512212148236) (lf 1007675) (lf 1007675))) (node (node (lf 11879456905) (lf 125351036928011) (lf 8560181045397803286550) (lf 11879456905)) (node (lf 105015642841239) (lf 16643981398) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457348640) (lf 139646433034304) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178785) (lf 7453160220494521352200) (lf 3178785) (lf 3178785))) (node (node (lf 12416393365) (lf 1117012563415990362) (lf 8560081973902582349860) (lf 12416393365)) (node (lf 14295867525) (lf 112155286896684) (lf 14295867525) (lf 14295867525)) (node (lf 62129454227529) (lf 1035947767908483144) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457357) (lf 6493920523659648335884) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 1026904284635594776) (lf 8191291221909447508030) (lf 1335331)) (node (lf 5436465227) (lf 1026920777309962294) (lf 5436465227) (lf 5436465227)) (node (lf 62129722695729) (lf 9150621005030519259220) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506547) (lf 936849886958714892) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7453160227091591118868) (lf 1335429)) (node (lf 1315106069726666786) (lf 9150503878454858579992) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 62128917192777) (lf 1026920777310076982) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 1117024657037197398) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 16107044871) (lf 8191264177221939052564) (lf 918813498284261508)) (node (lf 62125695672337) (lf 14227767360) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245001371) (lf 1117004865827602490) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 101166210834470) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 136348770959424) (lf 891813891624452122) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 128658296356966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772442787) (lf 1026940568519524416) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 828752500516749320) (lf 3457325) (lf 3457325))) (node (node (lf 6241394701) (lf 1117021359777448042) (lf 909818391576526886) (lf 6241394701)) (node (lf 113263053914246) (lf 981901273039798316) (lf 113263053914246) (lf 113263053914246)) (node (lf 59930564976683) (lf 1117021358502264904) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490139) (lf 675616917301673996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 83565836697611) (lf 6272613642368306118676) (lf 1409392645)) (node (lf 127005338427555) (lf 8855464059666025971736) (lf 127005338427555) (lf 127005338427555)) (node (lf 1080987069898670224) (lf 9371900852629469298742) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 9150612004428334268512) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 123151745122315) (lf 8191075027137100775446) (lf 1433745)) (node (lf 12282388643) (lf 15435874376) (lf 12282388643) (lf 12282388643)) (node (lf 761933) (lf 1144034160575987770) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 6493884492663606050824) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 954875280517398604) (lf 8560036935707285307424) (lf 47832447049751)) (node (lf 105015575691422) (lf 1008906378532012076) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273252903) (lf 1117024657037197376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 8560081958509419560968) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 126454038577176) (lf 1044936280431722544) (lf 10805829783)) (node (lf 99740291233317385855918090) (lf 1026940568519524396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 1144026463994560588) (lf 7315742797) (lf 7315742797)) (node (lf 3506533) (lf 7453205258689818394636) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 6272640663966070390804) (lf 581639)) (node (lf 128654337392778) (lf 15704342572) (lf 128654337392778) (lf 128654337392778)) (node (lf 12544308438262509879316) (lf 8855464076158700388406) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 9150666053121420951658) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 981884783653765174) (lf 8560081966206000955414) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 123159530176596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612367) (lf 1144046255204073530) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 7305577260705321746440) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 1080980468130512980) (lf 8560145022098342395936) (lf 13745439023113)) (node (lf 1663171) (lf 139646432919596) (lf 1663171) (lf 1663171)) (node (lf 1044962122311188646) (lf 1080980466318344264) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293511) (lf 7674755336560062316552) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 8412535036313332006936) (lf 108864000081990) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1080992560946429996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 9150666036628746534988) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572078723204) (lf 14227767307) (lf 8560081965106489327636) (lf 83572078723204)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (node (lf 16711950489) (lf 112155286896698) (lf 16711950489) (lf 16711950489)) (node (lf 893021) (lf 855760903269236748) (lf 893021) (lf 893021))) (node (node (lf 14027202705) (lf 128652189450298) (lf 8560289131788860375062) (lf 14027202705)) (node (lf 135801968320663) (lf 126458467762266) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321377) (lf 1053954470104891456) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 5903651732698609958920) (lf 3195173) (lf 3195173))) (node (node (lf 12416393353) (lf 1035951068658057312) (lf 1044936279626416164) (lf 12416393353)) (node (lf 116561924341892) (lf 123151745351724) (lf 116561924341892) (lf 116561924341892)) (node (lf 13282196226605860044872) (lf 1144034160575987784) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244369) (lf 7453151215494289850380) (lf 3244369) (lf 3244369))) (node (node (lf 6644080675) (lf 918817891968155672) (lf 8560289158177139441734) (lf 6644080675)) (node (lf 5302214727) (lf 1144014369366425654) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 9371999948313946046548) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408249) (lf 8191210129628363997196) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 8560226075896518934540) (lf 548869)) (node (lf 11476967587) (lf 1026904284635660312) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 1008906378532094006) (lf 7449862223) (lf 7449862223)) (node (lf 132506722107568) (lf 1080983764853276758) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 352267) (lf 14630871130) (lf 936849887495585812) (lf 352267)) (node (lf 4228243495) (lf 704570) (lf 4228243495) (lf 4228243495)) (node (lf 16644833432) (lf 125351037042746) (lf 16644833432) (lf 16644833432)) (node (lf 14093884496544902529086) (lf 891797396467007514) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 9060286528) (lf 7010483408616565243930) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 981901273039798336) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 828750301493461000) (lf 3227943) (lf 3227943))) (node (node (lf 120407194820755) (lf 1117015861950873696) (lf 828755801064947750) (lf 120407194820755)) (node (lf 1630279) (lf 136347495497772) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 1144037459110920264) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424597) (lf 5682272791614206427148) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 3539327) (lf 5903651739295679725588) (lf 1204363)) (node (lf 15369281669) (lf 1053925882802651160) (lf 15369281669) (lf 15369281669)) (node (lf 101553901350691461298487312) (lf 1144014369366540342) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 9371954915616207143002) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 16643981323) (lf 936830093736149012) (lf 385041)) (node (lf 11879694480) (lf 15435874368) (lf 11879694480) (lf 11879694480)) (node (lf 120410617757850) (lf 1117009263874179130) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 104465953628222) (lf 3350935) (lf 3350935))) (node (node (lf 10268876947) (lf 119856096297032) (lf 8191210137324945391642) (lf 10268876947)) (node (lf 69823350956091) (lf 136355146301546) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280612) (lf 1117015860944044096) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 828753600028393480) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 10200907800) (lf 7453277332776530870314) (lf 2214846491)) (node (lf 57729796874311) (lf 1080980466318344236) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 8043735291414593568844) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342687) (lf 828747003226963980) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 918817895927611416) (lf 7453205263087864905748) (lf 11074084997)) (node (lf 1035927981061849222) (lf 12214255660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1144014369366655030) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 9372063005305799114848) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 128651921014828) (lf 7674584207470803320854) (lf 1302663)) (node (lf 1466517) (lf 116561923440716) (lf 1466517) (lf 1466517)) (node (lf 53332690001951) (lf 1035953265466703930) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 8190984947447971807240) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 1026932874555457612) (lf 7010555469509138186272) (lf 84023517546408279781031942)) (node (lf 1144019320927797406) (lf 1144014369366392876) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108203214782563847118798886) (lf 1026932871938015304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375425) (lf 936849886690279432) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 83567179038744) (lf 8560289146082511536176) (lf 14966579355)) (node (lf 120410282221763) (lf 1026943867054456876) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 8634085144969901506636) (lf 7315693645) (lf 7315693645)) (node (lf 3228009) (lf 6493992581253686394892) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 1105978) (lf 7674593213570546450452) (lf 1122313)) (node (lf 24741897609229) (lf 12214337590) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 9371981917422762115126) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 720650715021967368) (lf 16712130793) (lf 16712130793))) (node (node (lf 5436088337) (lf 1080963975456096310) (lf 999900282413105174) (lf 5436088337)) (node (lf 101717107957911) (lf 139652204838996) (lf 101717107957911) (lf 101717107957911)) (node (lf 9371954918371161129118) (lf 119852807815232) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 666607519023661064) (lf 3195163) (lf 3195163))) (node (node (lf 10268893333) (lf 136348502523990) (lf 8560226086891635212320) (lf 10268893333)) (node (lf 15235342531) (lf 123151745286188) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 125351037157448) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162443) (lf 1044909887723470856) (lf 3162443) (lf 3162443))) (node (node (lf 123705863905425) (lf 981868287690752024) (lf 114361558220880) (lf 123705863905425)) (node (lf 12249124504285601153036) (lf 1144050653250650156) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110621361578709332299202606) (lf 9150566961834990714964) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3457393) (lf 828759097855049740) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 5903633724897170210836) (lf 286739)) (node (lf 12013854883) (lf 1116976278525247512) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 1116992771199598646) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 1117015860944044118) (lf 958563) (lf 958563))) (node (node (lf 1400971) (lf 15301927012) (lf 8560145015501272629268) (lf 1400971)) (node (lf 11879702695) (lf 15435874362) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 136347495497786) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114775774) (lf 891800695001890848) (lf 17114775774) (lf 17114775774))) (node (node (lf 10403094675) (lf 123154631229504) (lf 828753601236353050) (lf 10403094675)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772459235) (lf 1117009263874179136) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 7674566185375712411656) (lf 3162411) (lf 3162411))) (node (node (lf 981871590588432522) (lf 1080989264223535204) (lf 909828290939273254) (lf 981871590588432522)) (node (lf 56630151028807) (lf 1008918473160097836) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549880550) (lf 1117018059967332424) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359063) (lf 6272568601973985820684) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 112159246352395) (lf 828747003763834900) (lf 1597587)) (node (lf 56628540137507) (lf 8486484142194890063896) (lf 56628540137507) (lf 56628540137507)) (node (lf 132506252353743) (lf 8412634131997808754742) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 9371981937213971415130) (lf 1728691) (lf 1728691))) (node (node (lf 647179) (lf 3892674567) (lf 828747003898052630) (lf 647179)) (node (lf 131953275027600) (lf 17046683712) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869901) (lf 139646433148986) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 5460866824533992112136) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 128652189450312) (lf 828752502127362080) (lf 14295408773)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474425509) (lf 1117018059967332416) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 747672312316477448) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 10201137176) (lf 1044936280029069354) (lf 2080595991)) (node (lf 1477237857751474246) (lf 123151745466412) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15772434634) (lf 8634031101774372962380) (lf 15772434634) (lf 15772434634)) (node (lf 3490145) (lf 6051252709085342334988) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 981868290979348504) (lf 720657311621971988) (lf 1155205)) (node (lf 58827831877675) (lf 13690830892) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 9150566945342316298294) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 9371999957110039068772) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 139646432804875) (lf 8191102048734865047574) (lf 1695903)) (node (lf 1351829) (lf 126457528238156) (lf 1351829) (lf 1351829)) (node (lf 105784551419033653416149022) (lf 1144039658134208570) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 5682263782215928414216) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 1117004867103031372) (lf 891813892027105312) (lf 6715326495144419672198)) (node (lf 1441187619047604256) (lf 116553870164012) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 1117004865827602504) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506497) (lf 7305766411889671651336) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 1026904284635430936) (lf 999903583229689918) (lf 8191210140627843104918)) (node (lf 129206509461699) (lf 1053967664244621356) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 8855464088253328293964) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441003) (lf 828753600296828940) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 524299) (lf 828755799856988180) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 119858981978166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 116553870213178) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 720652914045222924) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 119856096297018) (lf 7674701301061115166742) (lf 11879456909)) (node (lf 135802102669479) (lf 15435874390) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332689952801) (lf 128649974579264) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 6493929528659879837704) (lf 3440925) (lf 3440925))) (node (node (lf 12416393367) (lf 1026940570868416602) (lf 7010528450110397169700) (lf 12416393367)) (node (lf 15369609411) (lf 131948912050220) (lf 15369609411) (lf 15369609411)) (node (lf 62129454243913) (lf 139646433149000) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293515) (lf 6051198665889813790732) (lf 3293515) (lf 3293515))) (node (node (lf 123156108132496) (lf 1143997876692008984) (lf 8191246185913173721150) (lf 123156108132496)) (node (lf 14027432077) (lf 100061329965110) (lf 14027432077) (lf 14027432077)) (node (lf 62129856913489) (lf 9150611997831264501844) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391859) (lf 8560081960708442816524) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 6493929535256949604372) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8486421091800106762264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750395977) (lf 100061330079798) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 1144040757645852758) (lf 974899) (lf 974899))) (node (node (lf 5167751181) (lf 15435874315) (lf 8560181044298291658772) (lf 5167751181)) (node (lf 12819226791) (lf 17046683706) (lf 12819226791) (lf 12819226791)) (node (lf 104576584816600607743361050) (lf 1008918473160097850) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243140798) (lf 1044923082735419424) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 128652189450304) (lf 8560054946807259938842) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 131956697071716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 136347495612480) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 6125057697579801018376) (lf 3326251) (lf 3326251))) (node (node (lf 1812111373) (lf 1117019160485757030) (lf 101166210727974) (lf 1812111373)) (node (lf 98531217821735768226848774) (lf 1080976068271767596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084363) (lf 1117019159478976584) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 7674521151578461880332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 10201653272) (lf 8191048004439824875540) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8855446045267516456984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1080987069898670284) (lf 8265096208204882935862) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958549) (lf 9372026973210245202010) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 116553870049291) (lf 828750302432985110) (lf 1187979)) (node (lf 1499315) (lf 14630469704) (lf 1499315) (lf 1499315)) (node (lf 794717) (lf 1053962166686400570) (lf 794717) (lf 794717)) (node (lf 3227913) (lf 6051162634893771505672) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 136348770959432) (lf 828753601639006240) (lf 30238650343447)) (node (lf 96114251522628260181950494) (lf 918834384642424876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 1144040757645852736) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 8560054936911655288840) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 119856968712216) (lf 855785096081817648) (lf 6375596055)) (node (lf 58829979623499) (lf 136347495612460) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207784521898) (lf 1026932871938097228) (lf 129207784521898) (lf 129207784521898)) (node (lf 3391845) (lf 828750301761896460) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1035911486239457304) (lf 7305649324896429572116) (lf 73735)) (node (lf 95668988559498) (lf 15033172012) (lf 95668988559498) (lf 95668988559498)) (node (lf 981901281160872082) (lf 9371954895824997842998) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783927) (lf 9371999958209550696550) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 8560054944608236683286) (lf 1140957193)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 1117021358502264890) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 6493920521460625080328) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 1026937272601968724) (lf 101165808074784) (lf 819742003734659206)) (node (lf 5570617411) (lf 128649974464556) (lf 5570617411) (lf 5570617411)) (node (lf 135805189808295) (lf 1026937269984591944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 855758703373565960) (lf 3211591) (lf 3211591))) (node (node (lf 4362346521) (lf 819738698957897752) (lf 936857586492899398) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 1053968763756265516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 8855491109851092566092) (lf 69826572574823) (lf 69826572574823)) (node (lf 3162479) (lf 8560036924712169029644) (lf 3162479) (lf 3162479)))) (node (node (node (lf 684626317392527492) (lf 13691314252) (lf 7305703368091958116372) (lf 684626317392527492)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 16711950549) (lf 125351036977210) (lf 16711950549) (lf 16711950549)) (node (lf 1007725) (lf 792710508083281932) (lf 1007725) (lf 1007725))) (node (node (lf 14026940553) (lf 125353654517818) (lf 7674755344256643710998) (lf 14026940553)) (node (lf 100617327796375) (lf 17046683734) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457250336) (lf 954875276826345536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244321) (lf 7674521149379438624776) (lf 3244321) (lf 3244321))) (node (node (lf 101715631349897) (lf 1117012563684425818) (lf 855785095276511268) (lf 101715631349897)) (node (lf 15369609349) (lf 116553870278700) (lf 15369609349) (lf 15369609349)) (node (lf 66527500738633) (lf 1053962166686400584) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490125) (lf 828743704692031500) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 1053925882802470936) (lf 8560226103384309628990) (lf 2617548835)) (node (lf 5436465223) (lf 1035927976698921014) (lf 5436465223) (lf 5436465223)) (node (lf 62129722499121) (lf 9371981933915436531796) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539315) (lf 999900281742016524) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 7674521155976508391444) (lf 1597573)) (node (lf 10773348923200854310916) (lf 9150539907251877609496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750363153) (lf 1035927976699035702) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 1144050653250650198) (lf 811059) (lf 811059))) (node (node (lf 112159850864778) (lf 16107233392) (lf 8560199058696801173524) (lf 112159850864778)) (node (lf 11215908654132681342992) (lf 704576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410684874907) (lf 1144026463994478650) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 792727000757698602) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 139647305891904) (lf 909828290133966874) (lf 7748434236364146507923)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1080983764853276736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 7305649318299359805448) (lf 3522861) (lf 3522861))) (node (node (lf 1279072873855795220) (lf 1144042956669141003) (lf 8560226090190170095654) (lf 1279072873855795220)) (node (lf 1035941177349128326) (lf 1008922871206674476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 1144042956669141064) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162463) (lf 5903651734897633214476) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 83572212203544) (lf 6493974571253223391252) (lf 2483134469)) (node (lf 127005875298467) (lf 8634112137980363456536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898653840) (lf 1008906378532274230) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 9371972933313251541088) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 123154631229484) (lf 8560009908611962896406) (lf 1695889)) (node (lf 12282388627) (lf 15704342600) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1026943867054456890) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 828739306377019400) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 112159246434380) (lf 7010528447911373914144) (lf 84022336846697872777953286)) (node (lf 139650796011694) (lf 1026920777309929516) (lf 139650796011694) (lf 139650796011694)) (node (lf 56631493189671) (lf 1144050653250650176) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244351) (lf 792708308590264328) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 128653061865496) (lf 8560145030894435418160) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 1053962166686400556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 8412697194487219961932) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 7674566187574735667212) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 1138732) (lf 6494001592850987663380) (lf 1122439)) (node (lf 1053937981793255562) (lf 16107044908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1531287650685304852) (lf 9150611981338590085174) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693419988264583272) (lf 9372063010803357253738) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731785) (lf 1008906381149601846) (lf 855785094336987158) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612319) (lf 1144050653250650170) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 7453151213295266594824) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 119855827861590) (lf 7674737335355692335136) (lf 18143619768329)) (node (lf 1728707) (lf 4832362540) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 1117009263874179144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 8560199052099731406856) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 9150404799263056248856) (lf 936859785516154954) (lf 6510092321)) (node (lf 1679437) (lf 1117021358502264876) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 9372062994310682837068) (lf 61030076833839) (lf 61030076833839)) (node (lf 3309935) (lf 7010528436916257636364) (lf 3309935) (lf 3309935)))) (node (node (node (lf 83572548509830) (lf 14228217940) (lf 792714905660030996) (lf 83572548509830)) (node (lf 7449485359) (lf 524346) (lf 7449485359) (lf 7449485359)) (node (lf 16644833492) (lf 116553870278714) (lf 16644833492) (lf 16644833492)) (node (lf 1711434936395595868) (lf 891789699885613068) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7674638256168252833928) (lf 131948912001035) (lf 6051252716781923729434) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 128657491050586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 1080976068271767616) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 828747002958528520) (lf 3227941) (lf 3227941))) (node (node (lf 6789122479188201341064) (lf 1035951068926492768) (lf 7674701308757696561188) (lf 6789122479188201341064)) (node (lf 125358017364100) (lf 125351037042732) (lf 125358017364100) (lf 125358017364100)) (node (lf 132506789404901) (lf 1026943867054456904) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293521) (lf 7674512144379207122956) (lf 3293521) (lf 3293521))) (node (node (lf 2886000675) (lf 954846689523990552) (lf 1044943972583931974) (lf 2886000675)) (node (lf 6375989323) (lf 100060390490166) (lf 6375989323) (lf 6375989323)) (node (lf 13577312604388730732592) (lf 9150666041026793046100) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3424633) (lf 8560145011103226118156) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p37941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d436288090d6601c4002933ca5a302d49688140868f0be41a343dd81220f729b1cb1f164a1774596536180c60a3c069535b836202149ad535f881a13aa9aec2d70e154d6e08382d725f54d6605f82aea6af00dc04c535387ea015c1aa9352a6ab015c9a9c3a907294d3e9a780b4a6a31de4212534f8d921adc03846cf8d9e02d29a6c683066d4d2e234816709114d2602b815f02814d1e2d083bea68b0b4c12153438d6e1df29a0c3ab0d43015c350533f8d8a02d299ed2b504691fbe40887ef0c4529961938a64a677015c01d806ca6731adc392533782be037c13d870aa66b0c2c181533386920a92998c4ef08514cbe05d80cd0d06179c95ec5eb055d1c2e02b92df0f4a1c2c119800f000a4af296fc0570d761b7496f52cba59608e2996c32717e11d063ee87408557180415552c1802a02d4960869c8e2b1e9438a425f811e097a995c061039605423afc7450ebd1afe35f80b48d8f1b1c05a5329a6320d42993c6b70d854c96083813e84a30c5412853238956111c2608494a553018c9545321810e0942989c63326254c7e193834aa63b207c39ac8110e694c6e07782a6a5d7022c07792eaa6331ffc3a546a58d4a1e0298bc28f0485198633093158cfe1ff4408880e8d5b1ab43c552a9851e4aa221fc43f09e94c4e31d8660a623207c3cbc8110f2d4a9696987128e671ccc40e92a48fff20043ff46cd8d9a02d292fc7930f6220923c2c8110f091c3e387925f053d4c3e1a586b18d621cca986c4310c111a2632284c50d114c2e2b49224a6130ad41988318a60f03b4955481b903a206c94f53059786132c5db404381d6010a981c0f303d11c4612980b525821c42980c8090e1d4bfe023807ca5fb07fc2a0823a8e0f1fe438346b78ff21ada979c05b25e54bee02c80b525a2051a97cc81d0e654bde07d850103e14bd60678346a5b31c4496c82a0a5e700e403646c190161b02957d2af054148a6311867f24521fb2978d2ed0d114bbe319929f25db19fc914881aa5d7013404d52e5810e016c0ff92e504a61c14967c80b0e214b2e96787068e07016c97246bf8d8a202435f40438116010c04d46a78ebe1a9605a86a70d9d1a6e381870b0d361a94359875d25951d6636480b48d4302d436286c90d361a84359875925974b2c03852e98ff21d62973c70b0f4a1d72972c1ff04694b8e1aa846d07314b8608392cca5bf01b4001813ea5bb011c91f52db8d824b664058722a5af024420480d2a5ab4b4405a52cda59a02d2969c7f90db14b4636c92cf8ff21b22966c6cb0a9e04fa393c6a50e4d4b2e0038394a557022c95546d590121b52964c0590076037c0af92c780da4ab605a92ad0d651ba63ee86e8a5734ae438152c5835e04fa961c8090e0501de02f80768dcf202c373425f840e097a3aac8090ea94b0640586c6831702340c552bf81760a9a36dc6db0fba1c2295ec13f00da4aee36a92b990121aca369c80b0da54ace04792b2a4a7024492952b78d4a1c2a3e6c8110f994ad638580b50d4a1b32959c29504b54ac60ff8232a55f02d439092ad90121b12955c04b01354aa61028242a54f0c3433647e780c60a5c10282448d571aac3f352358c761a1c90d865e8683012491a418f811a063a19fc341019a0cfa937c0cf06851cc620e857924dd1abe3578730841f083c10886308d5b1ab440252a58e8e0d32951c63d0ae2197a950c183033d4a7e31d928ea5074a0c39946a98ffe1aa43a5834aa53b03ec0f7529b8c920e442385299839a0d0c94bc0d109d11ac63588746a52b191c34452938e8e1cae40e872aa52313cc3c288110f554a3e33786888cc718cc331528d82760b7a3f8c7f10c451bbe377878790021e1a3cac795103a1baa945c64f0d211b8e35686e2a5131e743d8873aa50f1e0c942c81d0f294a0e40e87faa50303e4153527f8d521cbc16f527d88e249ee3c1878f903a1e3a93cc63124ef00b4017851ea4eb0a5412b527385260962938c66f0d0a17ec40d881d0fc549be32f926d89e610fe3ff88010f5910de21b80bf087d49ae31b844308b549a600d802f06f9499e1038256a4cb017c07a807680fb017c03e523986c648e2931c091081e0d8c1ee52618e06497e4048720a4bb02fc06781ea873b01941ce525b8eb6153e3ee86da873f0e7c2a5c54b0a9e18c292cc0c5019600ca92bc6350a56082e33f87b91002204a104c209041618c292ac065081e0e72929c41107b9494632784e0a49f19ac0bd8488a49b044c22b524b881a49260e084e280f303cc02f817900f11e7e404879e83e702e406381ee83db07cc05d81eca48f13fc922c40d0879490e1579241819a07ba03dc05f01ea01ea91fc05f00f548f607c82aea477193c32a8586a473024420783d4a46702441ae9232a46f102c272c06506b60e7a270c4e5019e138291ac05f01ee01ea919c3eb08120f52918c40b073948be33f834b101e20443a4522d844e0894019522b892619fc3ca9229903a2032913c20d04ad489631986610a4e488e3fe87b790221eda910c67f0e3a1fa440a521f8ce612bc1db8496a43b12ac24a521b8ff6486640e881aa42f18cc31f8662a42b18ac3138558a42718cc3208662889f113c2288032a423297c2df8b24a41f171414d85fea41b19d415a8321062d482e25586730982111c249520985361714137465f8c66197a903c391075d) (ReplayFast.packedGroup 6 0x502e32b868ea81303e40f480cd054d0d9e1b383650c614ae695c8234a4970b5c92586db0465501e16b810325621b6c09f540582f607c2a01d33f06f9500620583a4a57f033495f53ff83ee4cec9fed2b904650aae07e82aaa7f7104c1d253f987f21ec29fbc35b24614fd607792aaa7e700dc03653c5837a4f129f8c5eb0bc54fbe00b809aa7db006c03b53eb808a48fa9bdc06126f54fa61489280a7cf034421c53e5839a0cf29a2c291039a4d129f1c5150b694f8614882a6a7bf1d1438653dd80a60df29edc02f07394f6699f8380a7af09ec29d85f10bc54f5620984e4a7a7143c2da53d1821a05429e7c41307394f362978630a797011403e40158282153c00a53c982f607a29e3c40b08714f160b481e8a7874be43fb53c186b60e729dfc35b06f94ef6018837ea76f1ec436786b30ebe4eda9ddc20904514ee63358484a76f01c49dac00707254ece2368146a6a31ec49a853b18e7a188a9d7c1cd09c54eb63d285e4a75712f49a4535ba5864d6c11953a985d64e9e0e48154a74b14dc1d253a3808e01da9d0c4ff03dd4e7e086814ea73b1d4433f539b82f207a296cc27925b2094a9bfc77908454dce2998380a6e31e4c3f6535b85a60cf29abc0f107de02729aac35b07011c3e043826103f21c3a9a4c67f268f1d441a6533f86c20d7c318533d83661ec299bc06d25764b12999c1bf03d14cc607d8438a65f095438993098e0e08ca183c15f25890bfe17f8629060d4bf607681e88d93018c36440b581d202d2978c407265d1c3e13c870e8d7f020c35f52ef80b64cf2965c05b25954b9633792f0873f01941cf52e381d24dc2353c3fd0d4d1a6e02e869aa59306a49644251810e094294ac3f92661490e13e9332a46b02249a3521d850e4d6a40ec05d25f920661ff92e2902f19bc977481581f2490a409c1a926fd20460329372901b06a49a4480b83524cda404c3f726a9200604193568ff30a0497247f18cea4c223f4c66f24691f86337929480e3015c038406d80ae01b2039c05700e501be02b806e80eb015c03a45ab8ce216aa2d3c6710b4d16a633885a88b4b19c42d245a38ce2168a249c673092514a631a85288467016c119409981060262129c08704a506160428184872b01741ca43bb81120eea1c9c05d07250e6602e8398872f01741cb423780b608da11dc05b047508d602d82348473016c11c414780b2051a0a0c0590281050e02c8142828b01640a2413f80b204fa1dcc08907710ef604483bc88bf18dc22f44618c6e118222ec63708b909560438254877f02241df46858cde1a1218bc675062d125e3398496892b19cc24a47df8ce6487218ec67506390c6e33a831a863319d418c46658c66199222dc63708b51a1e33786868d1719bc345452b8c6a14aa292c6350a49149e31a85268fbb20043f847c390021f0a397c8010e5d1b8640086e08f7320043dc47d7902220323b9c8110ee51c6e408871a8ddb2044376469f8ff21a7a3e3c7f90f8d1bfe3fc86fe8f63202499f469990121a623b3c8090fad1d4e40487668ea31d4c3a8473d8ea61cf238fc7530e3d1bce3a986f28dcb1d4c37247af8f621eba3cec7b10f391e4e3d887928f171ec43c547778f621dda3b2c7b10ec91bc63d886f08fa31fa43e847c58fd21f123bac7e90ee91d8e3f487628f771fa43dd46a3903a1a8a3e5c81d0f951d163a287e08f4f1d143d347818e8a1e023d2c7a50fbd1f263d287c88e031e9438047a38fba1e8a37cc7dd0df11a76405869c8dfb202c37e467f903219fa407c8170cfd2036407867e8fef203433f47f5902a19fa3f9c8130cfd188e3fb86228fdb1fd431147d58fe6188a351c7ed0c4517363ea85cc802b1a8c00a469f8d3e005234ec69d00291a6634c8014a563016c95852c5820e0164962539988160e8a98bc063262d4c8e33993228d1319bc3445273811e49ca93ac08f24e9499e0479266a4630194918524781f6491a1eac09107a9028604580a08487018c12143d781220f5a1edc09107b5092e031824a848f018c123424580c60912124c0630491095e047825684b3023c12c425b811e096a913c08f244d0976047825c829f01840a7415780c2055a03fc05f00fd0276045809c813f022c04f415180c205420c4c08d03110636046818c874301941d0525586c6495203dc04700f501e602480788e1f1c3c1295397837a05560308154a72b19ac18953938a3600ca9c8c10d02a701840a9471d8fd21c72979c0e125e54e3e0de81e88137022c04d532584fa03941a4829ea49706c402d82d726491b1627f924a816b02d41fc84ef0d8a202437a877903c60a6c213538d809a4e2e04580ed01354e26280843c83d7070427e81eaa70f14040f643a580ca0e929c2c1f704d6086a9c1c4fd03d94e0696f87438f4a1d0a3b8c7450ee149960239264a56b4ad411d537f8206056c09f537d811a071c9a2537b837a034a9bcc20504514dde130936c816b03a41fc80b4a6eb15bc93846cb8d9602d29b9c0fd0816034a9a2c0fd0db3103406946bf8d7e0262364c057016a015c36487f90db24d1409f537187524dbe2f98424a6db292c524832714c54dae3aa86b28d4f015c04486a726a51fae3f587530ea20d421d1c0630aa60e8a9a3c355268d4b2e96580b4a5630a0495853698eae1da64058768a6cf023c14680d287b302441ec536580ae)) (q (ReplayFast.packedGroup 6 0x1e742588494ab3f18e4348479b8fa21e6aacec1810631566e03182450052034aaccc7fd0f6e14923cac4950f2a0682acbc6550d1d565631e865eab23171cac855938a121492ac8c5770a49563e0df94daab1b1ddc3de54a78a6a014ca53558b8b96025cac4c7f50eea0fa2ac3c5cf0a16168aac2c32d0699560e02780a0ab03024404793e2aaff461c8c785a1232d55f62b68898a44b141491252b9a57201c2abdd0d923120b5c8db55798ce254dc47e55778c6612dca365575a35e3fe413191bcaae7024404785dd0b6623f2ab8c4bb024652d2ab7c31f2adb1954348556b863e1a42ab4c26b1fb955062de9540aacf141c31a9228aacb19443365563a9be13d2ab0c62b0a69557e90c86868fdb1fb4aaec78b08b5556e25c946caa73172ca9c5559897e205a817d041205e064c7bb55578122023c2e385bd11864f4c4645555897a12c44a04f87a05a410c18a8f86aaa71004aa8c5e72a9f1e94366554da072064c7b74f87811602347c39042a2e7099c1308fe89f933f241319172aa970244045843107e15526048808d09aa1292816c08f205a55240c9819720795526816808b011e3dcc0c88fb2aa8f159429a55398122023c2df85c92a7155161db8492aa87111422e500d81220234806528d8c9a4a3293dc4bb0c9a04ec091847324f61172aa0c509049e0edc2d4500d889a129a7c3d54105ae403485681991f0d5506045808d220240ac0cc8fa2aa7f1fd42fdc6ab0bf51ce63e88738aa7b1fd43dd8524a05b022c047808d1f4a440c0cc902c91af0c8446b544387fa510aa9dd2ed0d0d54e64a593d3128d54de048808f0b6554a6a94899b0b8a2322a94c5b90b7e232aa8dc6752a35263e4c785c10b76266a4c7c98d0b72263a821c08b011a1abe82186aea4ff1904a9b5043aa52410c0cb8fb8a20f1cd43964fa9a4fe2082357cfa9220d0b7e35782deaa6f0b7c33186af8d5e201a9e1c18327860c62a9ac43d07e154ce356845c9f5b06640c88facaa631f74410547da8fa1fcaa97d49f08b554b6319865f0ffa54ae3db87d70c32149a818c16f029d3ea681881991f5154a60c881931ef1549e01380c102ad5496149820d0489548e95d813eaa430a3ca8b551f8c261874238551d8cde16fc2ee87d7103e540aa8dc5bf049e1fdc97c83168427084c10a8630aa33021c13c86ccaa2f0814122536987fa0d541cc9369077d545627e84e8aa27016c0fb8698aa2310041aa85410731543e08392d0aa1b02241ff87b0aa170a1c0dc8758aa13036c0728eb4aa0f07dc10d55058b260962a81c6430d0d540607c81bf01a553fe30082a8a9fb03e40e080d2a9f70a3493354f9a29e46e48e594f7837e5352a7ac02f299a113c09854f381e64e8aa78c5c1296d53be2b685710ad2363240dc81b0ff553b62b9852b2447488c32f54eb80a64f6298ac633262a484aa74c29b245d539e2fe86ab100553963c387cea87750ec1c95311a6221252171c0fb01da3dfa16dc2db0c2e0b8aa71c27b04fe41aa9a1d3430849538614b833ca9bf1ebc40754dd8b421792a6dc08f052a034aa6cc5b124c5535e08181071ed55356148833ca9a71a7435a54d1817a0cf2968c05925a1533e0298032a99b145ca65c6590c61532613c81f904c2094aa63c4050a720e5296dd2db0541531600e923ea98717cc15254c1838604540ab4385881e0e1296ac1a925aa0512a5fc1c5052a0cf2a5ec4b309e61eac158c78508c10aa615880bd055152ee198921324364a3aa5cc43b0a0552de2838526a96b110c22e54b389ea52c63d78824a95f194c2c2866ca95b1744343438586c60e921bdc37b003e0e12a55c0f1013952a602783ed294f0d741be54a58c4a14d2a51c58528c952861648534a93f1e2c407549d898612ac27a54618b765182a4dc7850f6e149430e845a8b4f16e42d35499864e0c6aa4bc50f292b0f2c2d754938ee61eaaa48c78708b5523e315853500a60d7c1be548d856e0b42a45c10f0311169e2e885a6a9131e1c39b54878a1e16baa42c3cb0941520e378880ea9031e1426287ab09e551fe28980328f331e64a3ec78708b951ee31d8662a8f30a541a154778a261444019545d896e5172a3ac44d094151ce31384a0a8e307140c45451895a5142a37d319069909c614d8270a8db4c54331546b894a189c3499469838a508aa33d2f90dd551962878534a8c71dd43cd54618112021ca29545f8ffe1f3aa2ec0850106516e0ef81a0a8b34c8c3cc94578ffe198aa2ac40d086a034aa29c5090b5151462228496a89f016c3ae92e9256e51363ac800b0469512e04484010f61512604580ed01a51f562a387c50fa9511e18a8336a88b0d741ee53a181f64e82a21c355075651061ca936b00e11b660e080fb0db1496e02c846d1032496c0a3433384fa0d24199543f8a2a16baa1ec27d06921b343a18332a8774dac0375439a8723c3406b8fbca873037c06c8ec2a86f0a4415554358042063aa19c1c3022a0622a18c5ef0a72178aa17c11b031150b607a942b809248faa14c1b505ae04faa13c53306fd50960dd8188a84706240c5811d09414b6613081f925b150862348484a83f03e49e2532f850207fc18a82d7265d50760e48150a83703f415753938a3a4e4aa0cc48b09c5505e20684e8a82b1a0427554138a6e1392a08c159281f03e40f4540d819a07a2995c10d2655) (q (ReplayFast.packedGroup 6 0x14ccafad1792b6f00ecafa51aba0060194494805f1e860eb48ec806121c2018c8c68417083e057408195f90d661ad436a86c12852472c8d591091fe546ae02f80651e86031c01188010332453c93a95b72356098c8dc55f980be01947a1806121c205748ed933b22f244a629995caa00724a416595c902f60194801912920894fbe2998228a2c31b0c35b806ca253031c032802122123dec0c981892065442605c93eea0071a6c49495c908fe05ec06380b900ca008400b910922c2118c0cc90030322027489483ed0942063a884c9292b9205ec20a80cb018e138c88480c7017201940108017013a57de0c48faaa21302e400b809b00ca0fc424e8fab9f5644240cb8fba9f5706640c88faaabeb07dc99d95f38d6a1bf411055f190561ec2af0c63b0d09577e24e8eb2ab931a6c243550f83ee5702a20c175286b11a424448db8caa236a960c327253d43061aa83b892531a6c494847e9de706bca874eb3818e50d24a4c0c9018e0d12494c3a9125124e649f8391129124a606380b903de11a406380b900be008400b809b0312249644f8ed11d5e064c767489f913e3ad40cb8efc913f06640c88eb2905f017c0418089105e3afc1f68f4490db017c0308ef1035207cc783485185123d3234dc0c701721ecc34d866b10e62224436847b03e2227c23491e910a2160cae8489f88f619acae9883690db009400b889f0701215e032805f1e860e9c7a5484580ca017c77283a71db91a6e422886d0d36215c09d92c091a712cc27a485790da249234dc85710da031c05c884502b207c43d9892901c601940318061217e42e485983f70a7a1a6c47188d30469238e00980052881234e14490c090af21b406380b9108a05640f8806100be215c4948ee890af21b442288570276249242bc0c7017221140ac81f100be234c788885700be3c4c0328f0b00c63c0c29e85612b92238a469c8452b92234a436c8450f66019403195eb10ae158443648d580ca018402f8efb074e3bca436c0c7017205640f8806511022254436839111aa241e032805f1e260e9c7854845906e0c4442248d5875a458a422d5e10196032406388452bde577c1a2893911aa241c19684e9239d57be327866c908b0c4442252c1ab9223528f4c06100be47a209ac137026a4b02af6c5c12ac557ae032805f2bd247f41d68f58abc31ecc02f866d10ae5784af4c3a9074e3d9242dc86d106d2146428841d10b5227e2c28873083a227aaf3d33b0d6608c43d855c98ca60c34ae45339a6720a82af2c0cb0172579242bc0cb018e215aaf2c5850879215e32784e88f67032c06387b309d2215a8f4d16923d23b64030805f2bc7056c77851e980c245a402f8f06a343008400b8130a2d345a40af8161203145a6820815d216d43ce11d86db028d266677b815b1dc1215e42b91690cd6056446c8999059625a24ccd0f300ca26628b4c85702b2018446c916921ce057c8a9516980be3d224ccc15f22d226648b04ef982ba057c825496980c2017c77c89691e2143ce032806121fa43cc4ccc3ab10e525a60ad8ee290db22240f0886c91b3031c05c81f090af236433587b30196031c03184e9232623643d98857018e032c274866b00ca47642a091e890af236433587b30196031c05c896910ae160c21e84e923c525a646c866b0f66032c063847b09d2032c05c8025002e478c21e85850701236641b831108f61eccaef956512d2236447149698f665594aef80c7019613a423d80c92bc20d148e789992342192c1c88968a34324e419689069333244c196899892d3031c06584e900c625a44b0896312a612cc27987a924321a142a085392341578603291d8abbf0324063806300c20d0c17f55dd865a1f84aedc34b11bf1d4441348d391be078446955d980ca018c030815f02c2404c80d853d204524a6494884503c2241aae7c15f02c2407a46dc06500c615823d9d5cf11b61eca433c31f25151ece41b888910da078427b87b30ea2219aaebcf0f22be0eac8b34867911221b441b81e1061a21841a6832110cd4a46948845aab9f236c327866d2b9e160c41b80c7017207c443988812ba657561c88894aba70194030805f21c23d0c0af914eaba3215c42283911095573e06580b9087a031c05c81f12b8e20daae4c06300c20adc18255c780c2017c8728f4702be454246dc47b0622571a46cc8d511be236cae488d8ab9b0194031850d0abd571e065864f0172019401280170cda573421e91d70702571c440839110e55736327866d0b0a009400b8380ab97005c0118228a6e319249b8929aab9312cc221929b09e61e3c3d455c78b022252ae2c01d0485570e35c875b07520e4c003806e866706ac19955c184f64bbaadfc69b046956f6949834caae707dc9f1c289046944ee024807c91f3024404785a12ae623f49f188f8a27344e41d4913a868f0a5c1a355bb87da56e61ae83d4ab6f03e4adac4fd03dd56ce32b8690ab6309fc06d8758ab5f083c12155ad8776178c3d2876eab5712440c2534d83720a2c9a655a9835e041c0a355a780b206dc36655a586d618c2ad1c281047556860da8146853b02242d081ff25de08d43fc870d053a1d142f1554faa9e178aacfd46f0cc9381e3c3874a9bcb12c425d8de48e7718fc31c873b1c0e32ae26a868e8e7718fc30b86390c2a567c655868f063e12fc0c183190e76) (ReplayFast.packedGroup 6 0x3c740fb80e700c23bc40d483f725a20e44977453f81b214a402f853e8ac3017c1d388451e8d1126294805f00ca11247a1452984020364032806300c20154294856109f613f44a480df130205d423c91ab1322475c872912123220eac042810723ca4dcc8bd803b03ee4cec35986d50d320e244064991804a005c1c0852101be019403183a9075a476c8c693732be9260642e80d8929301944228853a2a20ea48a745618ac2214c42ec4692341214e0ba817122a52116234885c8ac301940108017108a15848ec484587522114234885290bb05d48d04853804a005c1be83ef234205d48d5912303263fda422c021002e478c2b0c46902ea04c2294c021002e056427bc4690261112616580d886b3159403280630ac1036627b888901b2019402f8edd108a424c1d6909701c64254030901b00c6418c012801709fa41140af888f089211e49b9838106b2415a224c05f00ca3b74030901b212a13f4822815f212e420c335806320c621742248484889712b4158c2b10ff91126414805506e6212c429863f0cbe1ff43fd87b70f1e547c23885290892112c01d81f729a64cea447c025002e0df423c8836908b019406c909509f608023dac0650f5b40cc82281931ef5080627b888881b313dc03180d907520eac10090a520d242a427d903d12fa1504855420189ee08044444203a7de4162100c0d907560ea40318061004a005c10184fb210e419c33584fd2092037cae7820108f24dcc1c0905906b31484adb42019d023a0c0319067210e018480f8055109620a442e839108d611bc1c6865f0ff608041ac8289214d080e03090a3204214048258ef901be0d5c1ef83eb0406427481b83fd06aa3acc24584a10772118c3b593730d6e4cec82d4357819602e4012801708760df41bf857f08f25742101c3ef03263e0206cc05f1dc60364ae4805f00c63b540308ecd1db2032c02a84fd1da206a427d8ee1108a0fdc1d380e70cd60d5c1c8846b08de080c3518359010602240428eaf1dbe3b3c24e95ba8d47017c0318ed505123b9a1acc1a90d9a4adc1ac420380be3b643358e6500c63b5473181f70406080476987b50ff614cc294865f13210d6611d82d30625080610182010d450d5e02f8e6500c63b540308ecd1cc60154418896705b2017c77342d98a820a243ac92e9073200441ac835725f60b6416a845f8cbe1a8c3fd40d980be3b6406c817b1da1036602f80631daa3b8c0308ecd00ca015401280170352036427d847d08f23b8442283f7074e039c1c093730a5a3b4c0fb8ee70a820a2422f85630caa19644a48edb05ae20b495a445f932e25644b1846b08de117c356865e81b3018402f8ecd00c63b8c27b80cb018e019434d883312c213a44c3839108de25f432a80d91dc221141d3865f0ac31ff43db85630a0a14b428a8979130216ec29240d98d02018402f8ecd0352018c76a80cb0172015421e84390bd60fac1f78ee71dbe3abc14480d92aa513de06580c701720194031806100be015427690030ac21a6c27b8ee11dba3b647668ee3087a10e41ef848702f63b440d4847f09c6122c1f583ef06e63b7c757808907fa0d543d683b901b218043b88ed729c61b3a42dc75b25d2153c3ac800902811eb602f80631daa019476e8ee5207a1b8629e8989132d13de276856100ca017c27b82cb1e8513de165856109ee017c1678f1c8a8714242dd852689ef1584801854300be13dc3d686e102ca20dc0ba81711e0d150e2b0869b00be150c4478f4b02ea216a447c21920ca417c4528577111e41ae2868534a0cb018c02f94411e4d417e29e8894931315c42bb898890db032405c82a68a87032c05c85610a8610f4300806300be0b2c79388511e9a3ce443681f7080a1504072882b25dd150e02f90030a7f0b2c7a3413584f6015436386cd2b821a7495b85430a7e042408582330d4604d43fd865f10b9417624e818ea09f1da438248778a0e14922cfc28726b9158683782cb20061a6c06580b900c621dc2b083ab214a41a4854843d08720fac2f583df213e0ff41aa903d21560a242a095ad132e165c2cf94bd0cca25643fe83730f6e14944c4504780aa57640d492c6a07b032c06390248ac321dc34d80cb018e019484a90970ac22254812c8db09d115862b888a48abb1584312855c90ef400c34d88770aca229480ac66510061d8c1d74877a0de400c46395f910ee4054ae59058a02b018c8338061203e159434d882b114a199440290a70f5e101414492c909ed21de2b2869b06e6229443b8665096a49b2463c0cb017210e421e83df0c0217ac1f583ef118e405480ec17b11b1231e031905f1ee2018c83590650192008c12b85b320ba098c2d088c6a02b018402a9015204a41fc82790a11f0a038413d815f035202241fe8037258d4056030805f00aa101480a9439208e407483c8f7d02be06a40418037210940562a08289080a03240308055004602241aa95ad0b26168412c90151ee641b481e803701ae057c0d4908580da1adcad8506fa006032c06480b900ca018c01195fb210e420c830843d087217ac1ef83eb210a422c1fe835505121504ad685930b42096483755fda7424762afdc69b08d211fa9b9c025002e4dcaafcd4bd10f546ae063948aa0071a6c032806300be009400b841f1252400c7a1918d075a476c8d5908308d212241c081590a42)))) (q (q (ReplayFast.packedGroup 6 0x4d41be846906fe036405a8403019602e4031806100aa05941d482310876407c8338e831d0206dc236893f1062259c42589650cca01ac2e1880305b217ea118c57f2baa22020b2c2b10cd6121c00b8025026a159402f837d08d202d406c84bf00c23b3423682311cca05942814231927e032c05c805f0876259420c8ee0826b0ac442281348407018c02f8f2d01ce3c0a09ac0d9016a08c409a8edb00be0f7c06480611d9a407c1d583ef0a02408c7b4900f035a080c15590168407018402f8ecd01ae00dc1d5902300c6404c02a8017004605d49f79010826b08c402f80b505620364030813508da3b3480f83ab118e408a09ac23101b202d420182b100c6018421083ab0d4619ac463901f20ce3a0c74081b704063dfc1f6909b06aa21b483d808904f603841d580551df21d640ac806925d204d41cc800f045e4bea101c8c707be080c436907a8407035c01b806320ce015400b802302ea080a351c42107be100c0318061214a41a481183eb07de06dc84f8f8306aa1a8ca8890aa8d47035c044806320d2032402a80230eae4ba43b4875907760a042c9825920e5108602f83df0806018c03080551dc23b3476a86e507d60fbc0db8edf1d5e0d542108ee50a7a20643ab87690772122c2488eb31d9d108606580b9087a017c0318ed500aa18047738ed72a224ba4ad8423181b202d420182b100c2017c1d483a71d9a3b94236823106e6108427684ef249e3b42210c05f0dca14cc76986a300c23b340db83df019202e402a842109a603a41538ed689a71a9421344218842134a372c08301123abc1f68ede89a7017c0318ed503ee1a8c0308ecd036e015436787a709a64bbc02f85d71dcd08c605a83a905620e9c02f8ee50cd603640308ecd08da0f7c201823112a6017c77286a30cd6018476681b7019601540b28ed101ce109c3bc879f2a1a1ec42678edf0106122cadd8eae82cb07440bd884b12ce059437288070cc908c615880b500be0ea406c80c7017213b427794051da102d615880d9018e02e4032823110c2424c05a84ed09de501482240b580ca017c76e83ad212e22143358061203606dc1fc80e300c6418c02a8025002e02d443d87590d9e1bfc3c0888f06fe0f7c21389538bd61642447c5210a66415c01d81f7044102d6032805f1dba0eb484b888507f2018480d8025002e2224822815f016a0dfc447853310664b2482b40b580ca018480d805f1dba057c44281b701c612fc02a83df016a3dec1f690910942543422686b326e64cec82b40b580ca018480d805f1dba057c44281b707f2038c02a8083006e1b3c35f8781016a109c83b85eb0891222606380b927912216031806520c60a2484c487b8196019404180891ef656ec8484861908a0ac242ec24f24191ed62eb85448897175c196950284630ac406c8231108a019428080c70042005c822844b295606243da444b80ca12fc06383eb07de3dec0c99423206508c606c84bf0562019406580b9087221141f5909107fe08c423184a107de112c1b9841510ba25bc4ba85772029217603284911d6640ca225c47b1d6623643da423180be019406580b90872211476e83ef1ef6035c01b8083004a005c1c0847f0cd619a4ae6848100be019476e806320c619ac030901b02f60c3c822889510c208c482342b181b20194012801710ba26041be83eb0562420c8d5806523aa12fc43d911c85632174012801713020df41f5805f01b212fc03082b11db23bc47a2846d23563bfc252849112bd0ac606c840310ba009400b898106fa0fbc03083ab13220ac48748ff9036e11b406b8063232a01848748025002e0df41f591e100aa47ac8d082892a22056442d42b193220eac42e8025002e26041be83eb0702036425f80610562112c23691ab21c642bc43dc4a509222212158d5e510f62294444866509660ac2225c025002e0df41f591a1235611f4252895312ce257c225866493230eac42e8025002e26041be83ef07be017c06c80cb0172018c0308055203241847bb9089036e11b401b80d726e641540ba90750c0210f4280817f23d2212a4c0c85d00be036406580b900ca018c03084691db2420c80c9061075611b484489812082140421e88d90c02056479c90749303018480c805f1db207440af817f10952176032805f10ba11a476c90830752421a42ec05f01b2018c03080551322100c4c090871e8e43948c883ab036e11b48f2937310ba45ecae391510076037c03686b30eaa1b540a2880d00120044af38398930303644c8805f097e0ea476c885d1e0e13bc281805f00c226047784ff78dbe1e9c269499180ca420c8eb899110bb05c442e499180be01947a195d31322453a79cc40300aa06dc23688311df3038413d87b125a21acc001806c9db711b44404e6580be018c76a80651dba009400b843106fe3b9c2bf854112c5398e277898188da25824a4c5412ae51c0e0ff92ee8d330a0438145618192031c19e453f84d64584400452990364c4a100c6fd0e4505d613d81f704d61afc04c838f0d861c1c11a40d98402036402f852902ea13ec1658f4882eb14a406c805f02ea21147a44449819202e4157417581b2080429484490ac2032405c806300c2017c27e853f10ba05640ba84791e4e3bc478391ab1dfe041c34c827b054e3ce234cc05f004a005c1be83df105e018c7938f4b26e6) (q (ReplayFast.packedGroup 6 0x442402a884b01be0eac01c810310261b5c2a786d30d72066499d886d1fde21847e34813819602e421e805510960eac081881328520b4c0cc88510ac23fa2428c6010ac23ffa247c1590206009400b84fb08f244241be84310332123c416942920163ff4a1b8fec891f037c06480b90a9e1ae499d82af1fde4dcc7e341fb901604d41d580b500720564428847908fa442427d80b5020604d40318055004a005c1be83df07d621ec42b9373033239d47398fd11faa3f141fe835508da20b44b386d70dbe19943b4869d0ebe1ff41dc81fd03f62064247863d0fdd2146031910910a2215e0cc8fd690a3032c05c843907d610f40d480630c02221442881991f992146031887b10ae2142442c40507fa467243dc08301123f4242bc06304fe06647ec485181be00e402a92c6901704d405a880b0249212e0d480df02064bcc13d86b30d6e1b54961880d07220e34a26445988b211fa418c08303ee20c499d838929a520c60fb808301ae4cec35986d52586544c0a0838b016208d2414c78508b5202e1d4817b101621b405c80172292066404d8fea901703841d583a9007205ec0ac810300c601b435986d51052467c8b39429101647dc1698560905303840ac803900da1ad4369817b0206218408180e1007201b435986d525860ea40328063105244e40cc91091fa520a607083a904f650a4414856105a6202c9ff913290530ea48ac917f101a07dc1c882348f67115c31846a582ba20da16cc05f113d08ae1a884f903e71ebc3a74125824a02d409091e902b21082092c0b500be005c011812504563d1c42b81f300824fbc78e41f383e620a402f8125016a0184778810304563d1c09a83f70d4a06dc23687b30dae0b6442b80631e4e015441893731e3a07dc34e83551e8a0fb475f80dd10a24b42418c0c7017207bc23c884a83e70b6406380b9004a005c1be81f3105f11e40f44829824a017c041882f1d7e0f7c43d46a585b2049402f813504561a947a347b385b2049402f813504563d1c05a80611de2040c41686a59e9213f449442d980be02d4030812102fe20da115c0b500be01840928ef1020604d44228ebf007a1a941ef83eb1e8a0ff41aa87b30dae08ac0d782d91dfd1ece031805f1e4e032402a80230ed217ec1dd95051e6508ae092805f016a018477888451d7e1a9409a83eb03323c1c1158415020605042368f490f661b1423f844d05b2129a352c0cb017210e4115c50100be01840928ef1026a02d4090817f109611b427d8f48824b04d406580b907520eac09280d701be08ac8f28ff922aa0fbc117c501087108ae09280e101ae04d41d4822b237621147f3422b824a037c06b80cb017208ac300843b087a0fbc2808fb68457049406b8135075202e400b809b1fe9049605a803900da04d41d583a9016a00e406580c90172018c030805500461acc35a8753024a465487491e504561404081843907be0fac8f083fd06aa0eec2fd859304b246ba092c6b30daa04d41d480b500c208ac09290e5020607cc27e882d23c5049611586b30ece04d406580c90172018c0308023024a432c2808439087a0fac2f5860121d6438c86c84050a8209fc2f185a10b26096486941258d6a1b4c35986d5016a00e409a80cb0172040c280843907d604940a08143015602cc0d7822f05b2447a117c3df0d661d4c3aa86b500c601541aa83b907321a74245822f1d66443a092c0b5020604d41d4803908da1ecc092847e84571a9402f80b5024201840bf88290d661b5435a8135075200e4031805522a243948c888130352040c0a08389071a08ac34e46a580be02d4090806102fe04d41d480cb017220c421c83ef110a1a9425f87b3090d221685b81991f2520c605a806109f61a9485b819922123e4a352c05f016a0484030817f10521acc36a813502061a948a9882d836e1b4623681408d4b02d408186b30daa1ad401c813500c60154406881303520e24236838d0d3a464c115c22b0f6104d609a806510621a9436891db075a475c28081f28da302d4030806510624384081813502ba1a9401c888523ae038c41686b30da24cec4309178905b20c409a80b500c20194870815d020600e4352888523ae038c44784fd23b206dc1fc882d063e074436a813f05a653e40328063231a015413d95f0911f07cc352482d80c201948708063231a015417f91cb050e0b5c41692cc910b018403290e10196031c05c80550a02211421c843d1fe60fac30091dd0106035c8ea806d237209fc20086b30f6206dcafe487b8172005c04e4861a6e6049622c8124908b005c9ab483191121a923d3c29b06a11e7e280901c8ec706d42cf46a389da1a8a3abd2f304f64ab2372c19901691a9605a80c700ca008488495f68d4713bc80145fb810e07fc34e42d9818e00840c4413585b204d4210c0c7017207a216cc05f00ca3d0c0bd8135816a017c0328f0b00ca017c0cc813485631d8c4018665114908c6300844882cb020c13d80db0d9d04d68848ec081b309ac04c40b581b2032c05c8061004a005c05a813506fa11a40b2823107520eac81190a508da10e423c85011096057c826423180be009400b837d08d2018476d8ecc82cb009400b813506fa11a405a82b101b2032c05c806100be059423c817b087208c47668ed11cc63b82118c06107523b6c80f4165856219ac2b28025002e) (ReplayFast.packedGroup 6 0x9400b816506fe1434a5041658a6e057421383b90242018c02f8055090e10847818f0f108a0fac27d84311d6a3c344b4844907fa20640db8f050ebe0592213c025002e0e0421395cd0cd21212213c06300be0e2c213853d1e5a1e7c7814427824625621dcc4771db61a6a1c5c05f1ec61e7c7894359816a056c0ba4203895a1114414417583f604d403280630aba574204ec0b5013a056c0fd8836813b04d41d481fb024a027480e89070cd6121a04ec175026a07ec09280b5013a2224092409d875202e402f80171d6a02741d4805f120e080c02091291e01080e02f83a91d6a0fb4786835507be241c33583f70206080c16cc3730909080e044805f10da3c1407484ed0b2217ac213877b2b96204a0bac135075210540fd80b500be024c01e80dd040610844838f0d07c20fc402f80631e060154012801706fe211c49c85330afe3c040ba84491e09080e05a8135024a07ec10180dd007a0ea4031805f05b20d641ef837311b23c0c483866b10da572c7828f0104f60e2c13580d90bd64b6a1c5c3a90b22241a1acc2d9004a02d409a81fb007a040c00b837f0a42020c1d4806300be236478189070a6621b47808f0503ee09ec135821f0df64b0ca89838b04690b660fd8421016a04d41d48093082a140caef82d882eb07dc13d80d902ea1b0c09b930884074ee41d480c7017207a448341fb826a02d409281fb0d7e0ee41fb841502f6018c02f835904063c0c79586a30112123c4368f24891f017c031817b1e060564247827f1e5d123e0d4810300c6017c02a853f259a078c16983490ac23ca21acc025002e0d6423c837d016a04d409281fb0d7e0ee420a910907e1107e354866486b304d405a812503f61afc1dc83f702f60564081805f091e3c3404483592006107c0db846d25a209ec4368f0486b304940bd81fb016a04d435f83b9120e19ac02f83a70196031c4b08987072211b4237865f12fa3c44274865506b1123e05a8135024a07ec35f83b90196031c01280170d4625841c8846d08de25f434d847f091e0f7c20c837f130a15fc81295ea891f04d405a812503f61afc1dc83a70d461a6c4c3865f100e1d443fe87351066039c0d483f702b2040c02a894306e625e42cb86c109a6123c2fb950f29d91b0602f827b05123cfa2cbc0b5026a04940fd86bf07721a8c41981590206015414c848f05020a1c0c8831b11e1123e07381a907ee14fc96681e305ae0d2a1dcc17b02b2032402f8025002e165c1c0837f08f211ec1ef86c10da61b847ae8f0f1d8a0ee4072848e8773040c064805f0772123e98d8f3a877306a41aa83fd0112032c063805f00aa09ec405848f08da1da41dc8f608dc305640bd8597004a005c1c0847908f61b04369837f07be040c06580c700be01544228ec31d6a02241fe8355109606a475e80e504f6202c247846d0ed23b1c1dcd41907711b4e031805f1e5a211475c46c180c6017c442809300be06647878f0d07fa1b043698f052a12215a369c06500c6017c1188f130aba1b82360c2891e29165e0bd805f10621b4c418817b02b20194031805f0d820f7c1b98861046211242f584310aba223c0cc8e691cce3c347898f1507fa0d5429e828912b225f4ad684b30b2e231ea6f84f8911f018c02f888490c3018c02f8861110b066478148618126017c0cc8f051e1a542413d83fd10af215c0d781b51dfa3c24010947090af01540cc80930106040c02f8021259a0b5c7849471113d20c60bd81590206032c063806300be015441888450d823b0c75a8eb907be02241fe83550352212c75e80e504f6202c247846d0ed23b1c1dc885189f65062425c6c100be018c4228eb902f63ad4032823108923b24218853d0aba25f40ef8912906305ec02f8f0f106221b479d48318352017c7ae83fd0112018c796815902060154072827b259a0b4c16b85611ea11afe0fd812502f602d405c805f004a005c41886bf06fa0dfc23c884b0da60274762484b826a212c4a1893f08da400a425c06500c6105c20c8961130a0e444be857f0ab91b4e0cc8f0e8d7f21b441583ed07be20c40fd812502f6056409a80b500be212c7878f051d6a0fdc48380e90d7e06dc0d78f112bbe3bf235fc03d00be018c781827b0206015424786bf0da609ac4308f0090970fb441881fb024a05ec0ac80b5020604d4063806300be00843728ec51d723af41fb827b101611b4763905d113d20c61f586c09027018c02f80550ed21a741dd8593102620c40ff81f91e2d20c6031805f1e4607dc78c48138192008c12c480b83520394968448f8dae123c36346f785a652fa29fc6f70dea4b4c3d8848f871a05020fdd10903f6202c09a83ab016a00e4092817b02b2018c247913d1f6244a436080d722560f7c118853f2269123e43681fb101604940bd8135016a123c06b80e11f69123e36083eb07be05ec0ac8103019602e441892f30d661b54416848f10263f042f584fb08791b0606580b9004a005c21c847906f9123e97986b50d8200e4247809890630eac01c810300aa3ed48a58831225244b2409c3ab0072040c979827b0d661ad435d86d30e4e0a842478fc31f7a218404483552a263eba247c10325e61acc36a94290d6a1b4c1d5803900aa0084011883104c6065c247886122ba49d48a1448fa26251c487f41fb901604d41d580b502b201540fd884b091e))) (q (ReplayFast.packedGroup 6 0x402e3fa87d11ffd400e2c286029fab16ec7ea4fd381a202fc7e94fff8a1617742d14fed812e0f9a7f5c6030c0a0a3c7f3c0fd054d3f6604b82729faf10543054dcd9b9a17242e38b949b9b2f3c2e58dcc9fab16fc2de8b909fa70a9c7cd4fd1a44209ca7e6c0971f93203c3bbc77707cd36a625d84b7097a36a27e3c4bd1b6533de25e8cf69f8b077c9a443e5882a0f927e1c32d26913f062b495949f6b0dac28f4f9d8a1a15fc29a4f9b88121822764c5831d913e66a4f84609f2b1314ab14f9386c6103c1eb4f8da68e209a7b1c6710a1216ec7aec20b0a4d3d2632885629e8b15c45894a3583be075c51a4f3f8c8a132c9724f3ba96213ca79cc13b24fd3cce0ec88c69c0713147014f2f83ae3c5a796c5730aea3672794c63b28ad3c960ef8f23864239ca78ec1df1e2f0cb47394f15a5120c72788c63f28d93c360e2834283e707cc1a84edd8b823b72784d3290cc53c0e2dd94529e03191c196868688bf19c4285863d08bd3bf632a850d0ac53bde22e8ef18f161ef2776c6550ac53bae2b695949dd3175c2b687e89dcf03ec21e4edd8ae63b6e3eb87fd0cc93b4e2c0850d1d913b46a4181a29d9f141c2b385c12a7937e632185d70d0937c66f88df89d9319442ac4df18bae37c26cac5d10bba36526f9c5d10bba37ca763c44528a24a1c22d4e0d89963832762c4cb239d3b0e07493509d834a143d44eb9a73a0d3a0f8c0cd03e137de2e78df68bef1ebc3a884f90bee0d4240dc81b0cc516ae28585dd0b55234e34494b111a53ace1ce85629d631e2c402931289a7134c6cd4e8387224262740c5d10fd139d60ef8e73a8de484a734c5d72a05399e0dd80d29ccb016496a4e6383be231a6ccc66f0fae1ff49894cc78ffa197a4fac1d913e9169ea2f85a6833f077c0cf49978c9e1a4a4c8c1bb03dd262622194910f9d261e98e86868f2b12c43ca4985880256b24c0c4bd2b1525f632394ba92f3014ca1349758396055a02ac56900a91ed632187b492df038cae14969a2e63f224b3c0e92985259602d950a92c706dc92d49618506511a4afc405286125660da940692a70a1c925494987f64b8a353c0e30d4d11d631f847481b300fc06c45fb80b617ea4a1c1b32b5524fe01d950692730a44a804929888649ea489c1c12a2909461418250920f039c94a48f181ca490a471c3fd24692076142881c9033017440c43c980a60f220fdc1c703f523660e3905c91ab03bc05a48a583920d1a447c5b92b0d22260709508910b159ca784881865a1f82436c4b3296921860e093a09003035c40041058a9a041242bc29524cd212e2e59556908f19d4abc48458526489a41bc35d07ad20ce0b5925c9063150435f46ad8d5a485a415c58110531564409c41327811e7e10282428eaf0a3c12446e5840a091a371c5c10a491b86a2f86628da7057c2cf46c181e2027a35fc8e32b7d1a960ff95a28d4715cc2b68cc68b2f2e942e28df888eb110c23a44218aea10822b0c659074114fe2698d990b9e367a269c5d70ba2364a247c6590a1a1562224cac30ada2af2213cabb084315e458c43c98a660ee6103822887631134251438b838e522a1c4c4b125410d6628c803286af083493942b180a608a2118c0f300fd087e1a1940b067907ee208849d09cd0596188866c82c7146c09ac3c90b5d049601c80e100d90416312862b041e032e1478244819307dc11982210dfa1c1205ac04f013502c603f807d017e007c1ce409d8b8e149202ac63d0a0e566432f40258a824f8a00bc125002e4074030805f013a04d405a80251dd2017c04e80610dca44247584025a03a01841d48025217601840cc91091f2d00961d5803900c2032c05c8063087a10e43cf85eb07be211401290b3217e3e24118912901ae42d4858826b04f64b6c06c402580c221141d5802503323e6a012c845225200940b080df0072018c030806d0d664b0c0cc8f8d12923e72012c06103323e2a00bc09d026a02d40128105075613ec28080c9018e018c03080170162029402a8161035606b487e90f1219e44a419e90c905a64ffa02ac061018e008485e81b3031242b200bc3ab007213ec280806100c6015400b90b3217e42f4422823108063e2485a808301ae09ec36386fd22524e148584017875613ec06f81610332005c030806300aa21141f58f9b1f1a3e647ca8231080602243ab8f90802f018400b94ab06ae3e6a082c06100be02748848eb100c2017c04e80250a021b947744025813a0094030805f1dee235408291291dd50416030809d00be009477b8125026a235433580b502ca21b477780e9074e0fdc0318eed00aa01040fb8837114a20ac440827b07220e2431f95c1046a197c38287fb100a1a743c786e3020a058c0d6847282cb018402f817b1dd2017c03080b9002e066404d8eb0804b04d404e8061024a02d409080c900c6009400b802300720ea41d590fb219a222485d95cf01be20dc23c838106fa4dcc29083df218e07dc99d86b30d6a1d4c37e8199043e3e5c43694a921b643dc13083fd06aa0eeca8290d4813b07ec05a86a5024a05943358565013a0ac41d84175895a111422d4165813a07ec0928135016a048406580b900c6017c1ac817502ba0e2c21383b902ca10847818f0f0a7a265c4c48373087213ec4b1846d12d11086031805f0f3e3cb429e901d09fa258c2368f6082cb) (q (ReplayFast.packedGroup 6 0x57d6a539486abe30a3412b55eb849e0c5a95ac0bb2569579e0e18150abcb15fc30255dfaab64f82aedc0bf054d5766103825cabab070c08a814eaba707140c755d186ba00caae6c4bf0a51572e0688256ab93040c0a055c786d20f52a0ec305283a0c02a1cc0bb2871570e14b8244a293452425355bf99be0c8463555bb8c663b6aadbc327069956c61278272ab5b0f4ca4355ab82a20bfa429c8531e0d5696a008606ab4748d4253558d8b962b5a16fc63b05be51eaac5cac3161e105c56a550b8cb254bc31854eda9da542aac3d5350c6155e61938beaaa3b18dca8e55738f961692a8aca7d152e0c845574a65aa2a2994533555f860a557608c8630aab702f405d8342aa3b0c9ca8e51fda3fa57a49015557874e0eb47a1553585720aec019546d8c6644d4a36552f857a54ba9abc04f26ad117e319845eaa5f0afc019551f881a10e27adcefb08da3d6aa8ac32d066229fa439c01710e54b8631d92e0853b0a2414e4ef980b63be2a89c4b52a11542e63d8331181d542620b84f8aa0f131470455058c5e0c024c3c327130e0c6a5f7c327065a2fbaa80d20d194d313e65d920d189d4d66193831693df0c844f74a339e8242040b0914c94474d6451684cb144528ae51984c1145553e626284c315d153c632d8630980331bc1988c00a9db0cb41938bfaa9cf31cc2658c70a9c704440898630a88f18eca2354df838213a2a69c1bf068511262248ac0a9970c9c73454c38b861982a5ec6332ab552ee22983d687830fc4a2283c124a552ce22284ad250d524e6728bff027627c2a48c35b074152062bb8573158151fe23c8312a8c712fc440545985220d12a2bc6590ab5514e196834a9a2711142218d12a89b18d476e4fd58a123f52943d2870fed511e32286471889510646f8686a87302fc2755437a86e12b42578db2a86f379c25c8dc2a43f221469a4433888a111c6f0442b886610ac069479b8f36487aa18c6331e210d6628b8358a84f4264019525f80a60dfc794c031045111ce92f8472903718ec40d48218d123ca44105419897e1a3aa05c13b216d501e02993ba8dc30ecc37053e3a8be3c0a9e4c15906253d8e2e485bb17bd1fae2b9829b0d511f96acb8605268a180a2fec5c90c6a1f5c3fb8f630fca1f2c2fe82610fd54e862b48b08a70b0ecc78143e3a8c60f8a3f1d55f0fc5411e19685d1208d133e36587a3099d4c46322844709964c449475373a9664a3a812c653061a40929aec41b118d429e85385b90b7e16ec5e853598986131451047eb8a121692105c6710416564a38fc2730e3e1efa2ffc7eb0bfd4d1e14d920f25b60d2a1e1c4dd07861292994c41109c54c76a28879b0b454c6e0188456a617524c1f14fd58c9a48a26e6cfd51b99381e7038460a61302fc27452e38ce216fc40752e18cc6486c34352db8d561d3296ac63f28b14ad606784389057143441552ad897e407a433c29b10ce48ba80dc7ab20354a8614d8aa0a52b17448635287a50a125293dd48124d5406e262901aa4e7106c20b8d5ca4e312fc936c31f132d496e14d85fca49f0a6c551524b8fae207c34252438cde19c472f523588220f5a913c6710fad47a610390e2a35712fc34951a1a4da198a8cfd19f0b9616f45d2519f9b5e16fc5c4519d888a1f7a8bfc01d00620df28bcc615206d45ce28694caa2c3350425a8d549c6719c4719514ba29616f42df8b8ea297371c2e58bc88b2f165c2dc85bf174d30e6320863d1871452620884e8a287022c04880b7018a54d289ec443206d3b1e2568ec6a2730e742ae51358c76190431e8c66a25b104480f512b8a16173c2d251298c6651b2891c0bf09c5447e2898216a213198c320863f180543f60689358a1f7289c1db8a10a1ef19cc3388e30a1c70a3412c50e181a2138a6edcddb0b7a16fc5cd4ddb97c2172c6ed4bdd97ba16f42df85b9172d434e02c92e09baf375c2df85b917c5433e86785bd0b7e2e62867cbdf0b963762866c63b0bae15b493850c9abb61a1a863d4e7262542f6780832d2bb542ce2e885a30c261a1a719c66f0ce638ca858c67320b542ae3eb874906a1375e72e85c517bd1ed61c887b497bb42ac6eb85cb17b942b61ae83daa157170c2e28b949c97392c2b985791b15392e72585771b35429e85385c50b822f3a853ce4b0b922f72851c63d0cc1067e25b819e9c07130c70150a1812e3eee0eb8fbaa13b075c8b1509b8b0615741478604a133196484ac5190c61424e26584c31c1d424625b84b11c49422e3ff8fc0a0f318ac3139078a10b0cb4972507f8aee2a6283cc23f0ac5198631986609c17132c70550598b7641626e5c4bd096e37226e2c4b71b8933ee25b84bd19f5371625e8dc48f8712dc25e8dca8a8f1f3c3e18546a0ef0cb49174de3896212dc6f146a98d52197a83ac2990c1141ce2dd92232b2541be2e487d6a0d355743de5067888a110c704501ba03613ca832c5c7206d0f6620483d8a0c7014c1c0505f8bba190c342505b888a40da1ecc43107b141662df8b68a0af131434250558a0e18f4985504b8a6a0ddca3f5047abb63c02822c659060940f6187848091a7131446950378c6e54ba370c6e11e0540ce2188502a04b160c33650218862180a80fc64f0d1d407632586350ad2198280dc4150c0540661f3958d2b253f4e7e983d6a02b10543045011809a0282807c3692b49) (ReplayFast.packedGroup 6 0x3eac3d64eb79d763c6c75b82611d793c6e13182671e35398e25b8e62adef022c0478968adeb02440468627094d4a9e32992a6ade711a41c052a78aca4a9ab78c89b10be093c4354f319196266c12789009e33030c060833c9d773aec78c826b1e615bbe32a85150ab15bb606180c106855bae44c88930ad621d2b74c38528020fc2b73c6710b7a12f43eb50958caa4252b22d645216d328e25b84bb19455b9601784532dc7129c80b84a09a1312dc68456e1896212ec65056df896212dc6584e27896e389ab6ec4b70962346ab6dc08f01224f4ab6cc6710b7244a2a20c327288256dab6bd525020a16c2b6ac4b70fad5b4e9938800ada312fca4256cf893a49220a1c103028508de0fb8236a6d74dacb2556cda6323f02b65c27b04695b26359806cad8f06d4ae456c58a0e54f2b61c2072cb528ee1938816841716ec1054a2b8c8251ba511ca23145628eab60c65906115afe323866f066254eab5dd6bb0c055af62c290032d774bb430256b98eae1812896d12d106d5ade18694aead6b465487482d723a15ace19d815086d30da424c83dcaabf0c0418281c92abe05421c5c4a707161282b58d49b198d5abe3188563041e5aba9dec01d27795abe14b82f30485012e02580a0ac53160cb1456ad855246f2415c82b203d58ae2bf962b0c0555f6208943eaa8b19542ad421b96e62dac7348b6e8403038413c81f90076098414f8201043554162269670a5db407c9a2928a88e71914239928ea4fb49ac221927ca22f0cc415a8316a167111caa24fa78a2a16c249dd0b312763e9a37ec7050dfa086a859c1991f4d3e8e0cc81911f4534de143823898f3189ca824c0b810e021488b48319a6e31e41988c0a8d0f1014418460f81ae01c2306c6710b7218343e885a32166183c976460d90461fd43068686a61f4834190930ea20b237cac250cd8c6e12ec3eb502b9ee240ac0c9903a9f4f3edc0c88fa69277065c8824937926e2c645958567164124de49b8b170ada2c4a49bc5690ae62c7a498d57d114524b6498892d126e433449d492f8b4224bab55c03b00dd5aa612482452d4f0bbc10756a580ba0e3c3d84141820e0502b51c21304ad4296208849d2b71425e85283a9212d5a8620895b8a15342a42369096ad3f0d841bf569d842649d2b4dc54d0c615a661aa83fd07295a5e01b806ead2b17142e08b7ead27190431f8c16ad2302ec067843aad1f04640ab568d881220dab45c3b309415a260c4968580365a12b43c2b50631405e0e381889ddf072c0aa4ed7a02e3bbc76b500187f61014800470f9eea3dbc3878f72ad0b00bc1bf532f9ef23da47b58f71265e3dca152c27905495a0e8c682d723955a0607b807eacff14342c08534acfb08341498242abcf0454af353ed82aa054c05d93ecacf7513c1ca9679801a004c97756778b8a16fc2f1567586ba48d2b39c4070bd10b8602c805b05c159c61e584a6acdf1354251566d897644a299cc0e1267201c2b35c4b72ac559a60918460accf0c34a96c6530cd93ac62218eb108b93d7631a952d0c2618447ae56658c7619bc89446858c7a177434256638c56128c253836b246954c6a98928eacc310441ea565f8a2a156a7cdcf9b0b5d597625887d69db718cc25e8edaacb7014cae85659a5121252936c7d72ac61d2425f926d06993cce33a8f32acaf58e4a3d5655957a2afc2e78ac0aca7150429d91daa6df03a49b7534f80ae4d3ab28c20f048d593e1b1926329b214541d2564d811e0a4c069564b87fa0d541c9421584b6095c10a85aea76706dc9d9501782c2057c80b56498a1e16c23b0c7850ec146ae18f91aaac8f038403856458cd642fa7d4c6451f521a22b21c8df2b6d4c8e8e9854123954a8e0c19322887f10fc9515641a31a11b48c9563f82ba056c789563d89761982a99d5330cbd58ee15a832105b958e63fe878524d5259e13f896692c306c44b0563782b658da6f1c4bb1bc5564e2dd959281b3036c06c55698cde55a266cc66f19b153d601894f4a5e30a2c97855ed8c6a57b2aa9c0892aa54b3602c92cca87b06aca1e485b80b2216a415c65110554b9e2a0951125ce08e2b1bc1a92b9150ee38486b900da001411a496f82be25bc1d4854f101a0044001943a9de70214779506f8c6a41bab1ac4f329624a3ab19c67509663e6631b8f98aa5718d4a95563180a249a4098562f8a2e0e72b16c1d72c3d58aeacb956d0afe4d1430256298fca55b2b13c4b924d55896028837cac470c440f4546fa8de197ab10c29b069d530e2b694c2ac3f12c4222812308ba1bbc1c4561d89aa140ab0dc1df096e13d2b0cc4c30fc1585e2d888450ac558560468091094d49ee259927aac27052418256118c4e18a408f560f8a6a14441be50b1895a42c2777c16102b63bba4ebc32713ad583628795f4ac17534c0bf5161a2c212cc25c8d448abf19642af5609896a50c20f8c0bd03e1541e84995071c4956feadf8d3eac0f0adca6655e385e218c28b4d5f70c1109be127826e9db345a478395e31db158161c88e1eac0709841a54cd98cea19c466c55698ce619d465e4c9b8b9616fc64d4cfd8b9616fc67e516f849a16c28b6d1a32ad245b24b4c969234a3f7c135916eaba30244ae84b31865a0c9c5985601864e0c62affc0b701860a9aafec6270ab557ee92a855cabf315c459155db81a2576aafbc28d0b61))))) (q (q (q (ReplayFast.packedGroup 6 0x53b4adf48d1980e0cc463a48cb9196099c1308f9091973e2c13190c4919319cc33a8cb6918f163430148c589b21a3a45fc4070f6122ee1449364916b101c9644393850a5372115c4b7045500460088392915b275c4ec4899915a22623ccc4450f32124a425c327065a2fca3e8c603109613ec33687d106221202456c1d903ae2a8a451c643288122664dc81df1359224e0ae895890e321c4562488d851e0a9a443c17d2d01212e30183e509f6212a438c32d2af121ae61e8ca906423442432ccaf188e0c8468c47d18c060f9420684770fa2138495a81c72a0911c62238470909f57dc302484b8c4e103492884e9256a071cb384849896e12f46a248478b8e2dd20f9c1e103e613d241dc32717ed20a60be807e8fa311dc274469b859251922cec47d09c112aea53837a891b3d841d591fa87cb54dcb5d901f0c0612fc27d869a84e712ec25e8dac812b21ac438885f0aca219413983e5012a148406180c10122023c0468983113216fc12783b5115a0d0c19391b122261234248881687cb21942b88874876b1434acb8655105109ce4388095114621944498577095615a41da86730c66023cb758fa70fee4be443596f104e6060c18d43b5811e16ec2e488c91f4e2312156c633245d025604a900d110d09ceb75831f064e55b44564095816e030c153888d10960254423886512420ab41da82730122023445d88b32a92234425283272ab10ed6486890b1212552448f863b297909ce04a82ad12422234425884710ca18cc06180c1012202342b287d70fea207c3ba953704e655241a184a5097e167404b83b5120a205caf0832711f20f9430343b58116023c7ef8fdb06920ed22cec8ed147625421dac08b011e3ecc430860a84e722344a0809704e50c8e185948c84e723bc04a88471242219431987f50e3a1fdc97c859d0116023c1da8973241a09cc46e82190fa10ab61568219012a2484446884b108e219431987f725f21674045808f10be0c8c487897b11e6093c90688e10fa30c2c8b64323911a0254490884b10ca159419181df10e10c8e42387d0855b223404a8921108e212c43286330fae1eac2b282ad116a22fc0ef8fd709f10ab644680951242211c42588650c661fd438e856506460ab43e8cfd70c66231a1dad6db109d0c8e4a2897b11e6025cad842ad83be24243e88fd8812b2234443859d02b2219431980c3018202dc41d96db055a23dc19e952711962124435887110be093c048808b0102023c046829b012a235c8d24095849e469c88890d11fb646941da81af020e025419183212599232e4ae894d12362404473899b119612e447ec2b50642546a47bc0b701860ab4b6d859d0116023c18588f7129a3cc446580971fb923de2ce830b011e21c4424885f053621ac12791a290935b6c44d483b9092251c82986751076263c25c8091011a129c2209036911b22344439143011a024425284bf011e129c31585b5011654a41f8841511ed2236446888691ef023404884a70c56189c432865d018a00ac2b29549073a156449685710af22652475c4b526b922360468091094a12fc2538441201a2194045802b0aca552c1f89231242a22342b88923207224aa446c95b207225fa43fc24f10f30a6c987459d8b3a228a424c86512ba15cc4ab483b926221922ced0ab0b3a410c4248879107621ac43290ab201a075c43f9043201a197406180c1011602340919027062a1abc1a19549090521e6855859d208640b242cd21325064832424d02d0fa323ac3e896db122e093c45a47d191d6023c42c885f1f4e093c48b459d927a1674424884f108e2194319884b0fea1f4442f8879111a25c447b885513192236443889b2a8221aa42ac24f10a9216643289110ad22452427c08f1f4e5baa424d6db0b3a42ac42790ab012202344248a4f119220fc45983b70306442c0eb88b4909342ac048808b1092223404b8859108623f41db8fbd03ae23aa42cd0ab011602340c1824f1f3e21640eb8916911b23b4127894a9093023c046885511da21240c1910303ae242242ac0910116023c04680971fc63e941db818311f9213e045808f109e250445d809712e63ecc0eb890c8b3b024404583f110ca19742ce89270aee25544b8459d90ea2194aa5888d082a42ac49e865d0c660244047808d0ae215dc4aa898b11ee21547d38f33030607644c6910b0b3a440a4aad54b06e6122249ec96d201a248625d84bd096e24f4aa58954895712bc25589212a9624aa4b6c4b709625554aa5896c9307226cb6d889292f7219404789832db63e9c4bd856912fd263eac0898e928f21944a68573128d212ea9c884b149d42ae06080b703d1414e43288f70ae62402451c865114615e443a5043a01a009c00c8130a07312cc048808b07e21054948502984ce098c82947198c5218b42ac426f84de093cab987189f631714a7443e9812e0fa27d7d2f924193eae8a6815f21bd3c6e0ae908090cb22a495388649d8b553481448839f5e43fc0cb903890cb21ac441886510e2030c0608321067a3b1478d82cd20853c6e06080b72c453b1606180c1067a21c44328321016e0a9cb7b885e9d7b0314060900d08ee138a441c5652bde19b4b7a80c1018a13ac061834510e22194456886b110e220c1908ec4934312dc33a81df21552416482824f134125ce477824f12e53aee0cb8fb08f5b) (q (ReplayFast.packedGroup 6 0x4b2466ad67d010e3dca1b4cf791f021a0c20380df034a4b7c3d292f10a6e1a54a9088ab25923dba1b1c0df06924e0419a41cf814e06947578085039e3dec29c84052681073e0e881330302073c04280a7019e3abc1b18031042208141068f6f074a155c964820f08020da47be4363814e3abc65b84011efa0d8c067839c996f041c04281a5019a1b22053c0cf017603340638eaf014e0a14145827f1ee63de47ba820d2b1e07240e28f6d1ed23dac0af94fb1ede00ec99b8bf385a6090a493c057051214ec97787b1000a5b22491c065012a034ca6d8277052e0a447b98f711eea021c0ff8bf3046a0384ae0870d12461d141d693d71efe16844938f7c8ebb0a241f984130816103c2f38f811efe3df41d680e30eba132421448b5837e07347b688b51f010da62d88368995f07240ab491199523de44eb89111ee532a61458f8498eb056409f81a902f63db2633c0f5111930f601a803b1ede08149f74c07848600b40a94bf582f201fa5f9c53b1f092e6e29b8a3b1efe0a4c7b9828f1eea3e1402c827701a202f4a8c87a512e6179c2f485eb0b423df4598c3eb087525ce06880cd0d021a0c4b98f8094770a4c7b98087051e3dd47c2805904ee034406680e907f617cc36786c70e8a1b9c2f185e70b421a043418f7d1f0213ac245849d1ed6535c18a8184801f06d402c82d713f61d6497d8707001e08ea4fdc009001643ca486c5f301d209dc14b82951ee23dcc4868f6f0d3249841c949ef84761b6cad449e18be63b0a14ec401053927667b482f91ef1275e1428f8493373df41c28f7a932b05640af898f829e3da24c6c46d12ad017e02f80f501a5262e1d484fb1efd260e0c48f6a8507021c141875892ff05a47bb497b87f63e124b9c4fb09d125b61b3923092bf4cfca67495d9eee0bb47b442a19eea03a413f85f32a4a0a841308f7283f707ec214495b81e60b8c757871700761c8a4abc1571ed11ca600e8031073a02fc91f41eb82f207aa391c0e300e105de079807f02ee3dda38bc3a9098f01e4757439384c20a82197c2ed1eed07ee1d4840510124d4c1cb87291efa131c0fd8f808547168413c80872992098438b92cf0e8a1c8c3638393065e0a8a4aad5c5247d22961d388a492a310441b4494d82960c0a488d67d0e070ba47bb449b810e1c0a17acf73297e3daa030c053034a06b40d581a9034e3e047bc8f691ed6103427d8061011a045427484e329821a3424d82f5041224424a5c23925964b0c00096c8921b2514757890d1eed004e0098024928f05f47bb494581d20a244a0c3a90d0d24f61f5968c927712749314923814a14ec34c870d0e8a24ec2c985a11efa248c931493ba7ae0d1e2028401068e3dea496c5f10a7609ec45d808700163dcc11a82950e1a096c3a285930bc522ee13d92ef2a1e07fc7b788571ee51f6629d87d91175248e0d280b31246105449382e31eda069c0d6892c924f103c03285f10a7609eca6d8f730d321c343a285e30b260fac7c9492381663dfc0038f7b124e24c44918f78926306e40d8892d9f0212747b5492786c6103c2f8923907ba0f7c2c9842527ae1e943bf49239efe001c7bd836300ca14ec05981a5012a09ec4918f6b034e06bc0d98f6d1ed23e0424c838502d605440aa801b05a6542c11c85150e1a598c3c083df26dd248e24e8f81036e3da4490c11528e1229692a8f7a8fb3000400592b88ebb02241fa9364868f49547be41fb87ee07ec3ec876725d21de41ca936f06a6004c1ef875c83f709fc2f980e907ee178c2f385930d020d1c1ca92e90efa10a427681fb1ed606c40d78f79114a3da21a3c1a506a6494c24e8f6b036206bc7bc83471ed11d7613f85f307ee5a8491a849d0b263dac0d881af1ef23da43ae8f710a82178c3e3d3df04691d7617c89151eed1ca60068353000e3e0c13f85f301d20fdc02e86cf0d9a4d443c087450e2a0f7c21487290bc614dc2a08f7112f23dbca6495251ee51ca625a83551cd639b42de8fc8800f1ca44b387290a720e9c13f85f301d20fdc02e8e6b1cda0a8400383950eba4ba43e487a50efa15ec2be895f0bce59dc9b78429096a41bc3fb881f0f9651843ac832f09924a7a003c5f304fe03a439482a10a720e9c1fb805d001a001c1cb875d25d21f243d2877d0eb215f42f3967726de10a419784c9096a205a003c00d0be609fc0748729054214e41d383f700ba39ac003877d0fb21d649b784290bce59dc25a84c70c8a0cbc97240078026001c00685f304fe03a439482a10a720e9c1fb805d1cd639b435b87070f8e01c411a857b1d5e3dc429085c900924de47b782611ee60d5c2c9895f0e8a1d9c367877926de10a425a81d5098e558a394c539074e09fc2f980e907ee1c94390872925d21d9c3c094c7072e257c2f3936f08520d4c1aa84c50b260f7c7be92351f01247e0e4891b82aa245e0b78f76922b069448a8f6d02d2055248ac1a71ed605bcaea4911a67e00ca487d41f1ed924360be92fe921712d42e595889213034c347840d0c11232633888c8920b273c480c5cb142923e62e485c7173523de2e389ca91e724ec81748ef95ce0c9c5424831906233541908c6691db31846988321199d239e4738c09066231da473c32d064e2fd241dc831065a20ea470c8e116662d241988b7291c32cc45a3832116b9237645689ef13f522b645689e091af) (ReplayFast.packedGroup 6 0x254e0168242924f258c7b4490f9ee20a1c7bc82811ee600b493a48bf8d1e229631285ae910f06e448a82eb1ef1216e91f8eae8ebb00c41d0423b8a760a2411a870d0f021d143ae4023805a01ac4ab83fb029a14dc018805910b6008c7b8820d0aa63dcc7c18087050a17bc36687b10f4a1de42f185930b423df420783d707be2294212402390b605340fa8029004601ac144823b010e02247b98f7d051a081c2078f6f00be034c75780f91eda08d40af92c30d664cea11dc28900b20fec0a681f500d61d64383823b05ae53547bc485b8052008c0db81a9036a3e047b68f79082624e2414c2bd20f242623ecc28908da15044f7413f87f610142008f7f1ef63df40488810801306d402c814d02be20a442d86b30d6e1b5409f80090fb1216e0a6933f00de0ea41d68f7b1f06154c1d04829836a01640a68001000604fc96987d99f0a1b4e1fd828b0eb11b467bc81b51ed206ac48746b9857e0464af144c782d64bda1b1d2b70d4901ae0358f7b019e4f020d2c7810845053607180e7098d029e06784e480d7029c7b8814d1ed207247bc828700d63dfc0de8f6d01ce069475783a907ee1afc0e1c5411f0906960a68f6902da1f620a6c06b1efe0fdc0538f71034a05347b680e7038611b47c081cd038e3de47b594d7050e0b5c04292cd02b2057c3ec8eae838701ac7bf814d1eda0fdc073896f1d5e02ec4148f76829b01ac7bf83f7014e3dc40bb81bb038206fc7578f6b1f023de4071846d243901ae0358eaf018f221c7bb406b80d64fdc7bd406b80d63de40e28f6b010a07347c081c91ed2249c0638f83014e3dc40d280cd080611b477c8e6480d7031c7c180cd1cca01ac0a68f69037a3db406f81c31ed602140e58f81034a033c05d834906c6078c276843d014e3dc4143805b034a17ac4788f85117e1c821b1c06b029a3da40de8f6d01be070c7b5808503963e040538f71050e016c0d286f50df21ec4a1d84030a6e216c7bd406b829a3da40de8f6d01be070c7b5808503963e040538f71050e031c7c1841500b606940678e6b1cda01ac9e08f7b08061ec439083631eea4c9447885c5032a54fa1b1c0cd055505364aa80a71ee2031c7c181a5019a167c0708e64818f029c7b8836301be3db40de81bb037e3da47b58f7905ae255406389530dba153c00292b70d72053429b8d3686c70d8c0538f71034a1b4c7bd853d075659ec1438f79124e1b4495d80748da71b4c4aac06b1f09249e0df81c91eda057c7b446d3a4aa3df404480a71ee20d8c0d289271f090d8e05486d306c63e02369c0a71ee206940e581cd03823da47bc86d31ed9216e1ff83851ef91ca607280e1098f131c7b646d1834a07240e281cd1ed2535c3688f808e4b038499d414d80da01cc07183ab1efe48dc7bd40c7837a06ec7b492c51ed5029e05380c71d5e0cbc4aa40c7814e03340638159180e3dda063c0c7014e06f47b680df00ae072c7c081c91ef2069403686b7029a59f47b9828306c7101c7c2414d865e029a063c0a7019a031c060803b1ede081412282430cb20bdc0a6895e814f029c05d87291ef61c941b1472992aa033439482450cb23ddc06782e50de70d9c1ce436392aa0b4c0bb8f6d1f0a3da46338f7501ca0d8c134c7031ef1068e2a98244814f3e147b48eaf00d6029c7b681bf1ef207047c081bb1ed603340d18245048614dc1698f85258a101c14586dd196e1e94070885a83473db40df8f7903763dac7358e6d040a08347b78f73062a26ac0f28a8b096e068c379867f04d22922053cf851d5e057c06f81a5068e029c7618001000600ec9668f6f04fe0a147ba94fb1ee53b0e0af80a701be0694761806d0012548a761c06b00ae069406f80a7266e4b1c7b5828b038a3de24aac0bb019a2552732c2ab1ee91f6605d807e8e4b056403f406b8e4a01ac7b6472582b203340af8f691eee1c946038f708e4b033c0ac83470fb23e0c0af8f691eee19ac06f81a500ae07247bc828b03863dac04286cb0f461b343d281cb1f021a0c39296730b263e047b581a5019e121c24284ed0762134424894451ef91c9629b854106d313947bd406b868e1f647c18057019a06f40dd81c1037e3da47b58f811ef201ac7b887251cca038407183691ee939961458683010a069406786cf243a1d1423685e71a8b504c7bd47d99eee0d1c0ac80cd0fb23dc40358f69180f0bb460347d98a760a240d28d451ed206f47b680df0fb20eac1d68f7b1b5b4fdc7bf4d45851206940af8f6d037607040df8f6b1f023de404282d704724b2c38680e10e8a216e9788f7480d7057c7b681bf1ef207047c0868300b2216c0358695158922d6236839690b706fc7bc828b03823e04341840703763dac04281a5019a1b2c36787410e8a1c942f385370492549416989611ee51c9606780bb019a17ac91e8f750be64e247bf40a785a602ec06682432cfa08147b98f6f010e0a1405388b5298a3aba053c2d32cfa3dcc1428087019a090c1028f6f003a092405d923f1d5e029c9648f83080a154c7bd436985563dfa1b1c1a5051610141b1846d1f02071c7b594d7010a4b321b1c85b1cca021c0e7c00d1ee60e6429b9524814f3e1475780df1ef2069406680a7039e3dac0e38f810d060da47ba85f106c623c416987250f3e1adc99d8f6e86d33abc06f81cf1ed6071c0538f81080e0da416992a91ede))) (q (ReplayFast.packedGroup 6 0xc54a1e93831ed90cde0d7829314763dcc7bf897312c10cce0128f7b1f0a10140098f69035e021402c890f020200bc016806b05a606c47ba8729048659f436386cd01a23dcc37387a5062a061424585b107ba3df42d089430bd250547c042378302009400985652c221c642ac862b023d079e08d811d0aad00960098f69005e00940db93cf1f0100960098f6903ce00947b882d71ef20a7411b853705a6243c03582a506790cbe035833c854b0a4414a8f751ee61ca424d4025853a08dc0f382d300263da402c802d0aa64c5cb3e82431f0a3e0c7ba8f73052e17c43948f79036a0094a8c83210e4e0a9214ec3471f0909660098f690042009c035934501fa3de49b082d71ee108de01783a083cf00bc1d093db08263e040098f6907e606dc2058f7f029a0404487840f1efa022497d92cd02b2016436787810d9a1e9495b8f85017e006c29b80771d5e079c7c185531ee21a9411b8f7307923dba0f3c3ad0bde10a426285e683674bdc7b641a787463e0a09fd647000a08ca054c6db0d49009604380131ed2243c080802700d606d40128f7501523dc414781a726c2017c07c8eaf1eda057c0d892cd027e3e120d8c28f005a2fca0d3c0251eea02a47b8828f00263da40da808700b2243c01683f30826103c36586cd1f023df47c287410f4a16849a6868305a617a429b824a8153004c7b481b5010e016448782d701520fcc20986cb1f023e143a0934c8153004c7b482d703fe06d40438059121e00bc05487130e7e1d6412a83370bc23e12012c0131ed206d40438059121e00bc0d38f7d004a3dc416b81b101521cfc3ac833307ea0ffc7b68f7f10c23e020d8c3f3082654647c081b31f0900960128f6b023a046c0098f69036a01640168557036203441f98413049654647c08f8505a606ce3a1934c836300947b5811b023a155c0d841a7804a3dac08e811b005e103c0d981a71ee106ce20780251ed6004c7b481b5010e01644878101005e07fc16b80a90e261cfc3ac8255066e164c49d92b11f021c24266854f2b4102a638393a50d4900960098f69036a0c7c1268101030200940c2848b036602a40f38f7d24c6164c99741e78202004c7b481b5004a061424581b301523dc401783a50a6e0a747c241b38826103c7c084911ef902a648780131ed206d402c824d015254643d28f85036214dc2aa855329b23e0c7be85f10b42178a063c2d3048d02a61f98f850802593c7be402580263da40da808700b2243c37486cb07e64f6a009cf850026031c7ba828d051e3dcc7b880a90e0a009429b8698804b02a43828013018e3dd41478f71051a3dcc0ff81b3004a3dea0d9c01301a206c601783a4815304547b58013018e3dd41488f79051a3dcc18a828f1ee207fc05480d1121e040401792cf0dce09540c285930b42122c1ee8f7c834f155c1d240c7818e3dc47bb81151ed6004c14b8f7905263dcc18a82ed13de05bc4d540c7805e254c39480a9022a3dac042890f00260344017806b073a3dec2a092cb05a6246a054c01301a202f408a8f6b0232045c0178021004e01ac05981a703623db47bc817712720a5c7c28eaf1eea3dc40548f7b128a131c7bf40a980d6248c1cf8f82802700bc00980a9073a3dea054cf85004e0084035801301a603540548f79065e3dc408a8f6b121e150420281b31eda069c06341b381aa05dc17187170d0e3aba063c08525960b4c48f4013865e3dc406380131ee604547b5811904b23dec209840f1f0212a47be8f85036612442d081e715fd096612c8f7f065e3dc406380131ee63e140ff83f3022a3dac487801b004a1504386849b0ebe06cc1ca8f8106aa10447be4259818e004c7b983f3065e3dc408a8f6b121e102c2068f7b1f0a3e042a081b30935031e035814d1efe031c75780df098e3db2063c14d018e3dfa009c0a91ef2004c7bb82eb1229004e1f9832f1ee2016c08a8f6b010a243c00d86cd0eb24adc9748f8504b2103c2048f7b1efe15040098394877b4af42f14395817e2024757816d00ed096608a8f6b065e3dc4016825903cf3df47c283f3010a243c02d86cf0ee21d6497486cd0f4a164ca4381e709223e04209840d1ef63dfc2a083550bc60e5420c83ba83cf0fcc017801b077a0f7c1bf41dd89460f72054c1151ed606c41978f71121e0084013802d00d63e140f380d5029a034c7bf840b081a10247bd8f811efa1504341849101521f6c3b6967311c6164c12c8f72815305347bf840d1f0210247be849101521e8c26884ed03ba20cc7b641e79f0a079c08a8f6b010a243c0d8832f1ee2016c37c86cd0f4a00bc4cd8f81180e15041d08f7a980f1a0c48796730b26301a4cdc6f9005e4fec7bd8f77133605bc777499b865e3dc42a081151ed6021448781b105a64b2a37cc4050802266a0f3cf85065e3dc402d8115005e01ac29b8cb70caa19640aa8c0712a6164c29b8f851ed606c4042890f0d9a1b2c3d286e90df217a43418f812afa05640d881010042009c03580d309d613a424584ed03ce06147b6832703c5301e08a8f6b03620cbc7b8890f005a301a65bc5371f0a04547b581b1065e3dc408c8117121e00b43188515180f09647b9849b005e254e1fd84051efe48c47bd432f865e254a2abc5550aae18c24f7c06b02b20552487c90f1f0925560168244921f243c13b802d04860a2c7bc8703121d) (q (ReplayFast.packedGroup 6 0x3dc40128f7b00263da448780cb028e3e142a0800f1ef20a4414a8f751ee6243434c8f7f0e1a1d7ca8892331ef9051e068813d01523dc40068f81004a3dec0098f69020202940a687291efe3dd412c828d028e3e147b986dd0a820d8a065cf850196031c7b5800d1f0212747be848b027a02a47b880251ef6004c7b4890f0a82003c9b48f790b420a547b940cb81a204f40068f8100263da408080a5029a1ca47bf8f7504b20a340a38f851ee61b5c3b480ca827b02a47b8800d1f0200947bd806b027a053439480a31efe3dd406884fb04b20a342718f851ee61504352904f019504f60128f7b00263da40548f71001a3e040638f6b0202008401381cf035204f47b6817709fa3abc0d88f851efa15041aa81e30db23dfc4a288091eea1d6ca7e854f24ba31d47bb41e389fa02f44c841cf81523dc40128f7b03c63de40e78291052a3dd47b98f85010e07fc2a095c0839f073c16981e3065e3de20f1c0131ed202a47b882d7039f3e140e780a91ee200947bd890f0a824b2c0128f7b01523dc42a0800d1f02031c7b5802f0042009c03580870112225c7b98f7d082212741ee80d3287216b477641cf81523dc40068f81018e3dac0128f7b005e01ac06881cf010e02247b98f7d093a0f747c284eb0b5a15047768896839f02a47b880131ed2016448787590e0e3e140128f7b121e150411c40a9801a3e040098f6900b2243c03580a901a20a4c14b828f1ee63de47ba8f85010e06d439486cf0ee2032c0e78f6d09fa138a0e7c0a9001a3e041498f731f0a021c487828f1eea1ca40098f6900b20a5c7bc81b50d9e1dc406587b10dea1b343a1875925a60344080801b00d60d240e792d1101a056403e8eae839f06d427184eb09da1a040f1813b0669032e0638f6b004a3dec245849d11c63df2054cf85019602a40128f7b00263da4080802d046e3abc1d489550a6e0e5c3ad854f04860b4cad08268819702a40068f81018e3dac0128f7b00263da4487802d019604e47c282371d5e057c7b684fd03623df40e786a6819702a40658eaf1f0a08de0638f6b023a00947bd802f00360084013802d04860914a85854d1f06319c0038f748197004c7b480a9001a3e04051890f020200b406586c9036a3de401682aa83631044b6740cb804a3dec1d4800d1f02031c7b5802f00d602240008f7d00de104424e83d50d7a138c1ef878109da108a054c00d1f02028c0638f6b00263da448781010042009c016806b1efe1b642068f6d01a606a407b8eaf02be13ec271849d1efa022436440a38042009c03580d5029a034c2068f7e801b00b40518f7101520a5c5f980a31ee202a414b80131ed206dc0128f7b08da031c7b5811d0236243c080802d27661b7c3af80cb25f6021c044800d1ee63df41cc853706ae092c2d682fb0c61032e01680ca8153028c7b8802d1ef202a40d887291eea0a3c065c0cb039f14dc12241b19ef206c40128f7b0202004c7b480a927661b7c3af92d301463dc40db846d018e3dac08d8059121e00b497d8283001a3dcc1cc82930a6e092c7c283030cae1a0c4b541b1804a3dec08080131ed202a49d986df0ebe4b4c0518f71036e11b402c890f03624bec14181ce8363031c7b5811d0e523dd414796a90a6e032a054c0a31ee206c47ba872905a6004c7b481b7005a091c5cd82428147004c7b480a905ae028c7bc40a9846e3dd40128f7b1f0a150405480131ed206dc236890f0202032c4fd92fa8147028c7b682371eea00947bd8f850a8202a425f80c71ed6004c7b4890f0202006c03582d31eee52fc1a28f73203e021c19b80d501be216a19bc1b708da4f2496840a3846e3dd40128f7b1f0a150405480131ed206dc236890f00d60cdc05189fb001e0b4c2ac4337846e3dd40128f7b1f0a150405480131ed201ac1ca8337019502a60128f7b00263da4080828d05223dcc7bc82d701524eca1cac0251ef608dc7ba80131ed206dc236890f020201aca0892d0866f0b4c2f042a58a82061211bc72900263da40db80251ef611b448781c3030b513cb3c8398818f3e140638f7100263da40d780251ef6243c2a08405046e06147ba8729066e0b5c1528f78830b08dc06880251ef6031c7b880131ed206bc080806b051a0a447b98f7903fe0c5416b87d9103a0cdc7c08705029a1b9c7bf8851030908de0128f7b018e3dc42a080131ed201ac11b83950196178616b8559867a3de21cac0131ed2031c7b8833705ae3de411b832e866f00947bd840500263da40d7890f010a031c7b88541259508de0128f7b080a031c7b8854100263da40d78085121e0b4c96580cb804a3dec0098f6902020084013806b01aa05340698f7f081a10247c089631ef9031e0168237018e1ca40658f74818f08dc19b802d0ab20a4c14b828f1ee63de47ba80c70729156611b8954898f10341e4c4fb09c50cde0128f7b066710147c24237805a08dc14b82ab8e06090a11bc2371f060ccc0a687291efe3dd414782aa866714dc7bc82371f06153419980251ef63e142028013030258447b481af010a243c080802f00360084013802d259a056419b8f75262e0afca858303089e4ee219bc0131ed214dc7bc82371f063e142a6833300b200947bd8405035e243c04286cd0e860cdc016839504ae3dca1cac0251ef6004c7b48085035e040448792fb08da3e04966815900b2) (ReplayFast.packedGroup 6 0x8e02b87b10eb24d3c9db86b30e0e001403a813b0465001e0018729039e3abc0068063004a030c13b8293052e3e147b98f79020a3dfc0a68f7b0752001c0118f831ede08140a7855100c9053e0018f85020a3dfc0a68f7b000e3e0c14c8f770cd618242c7414d804a03441d18f85000604147bf85f30532073c7578f830c0e0eb45604023810e015c01d826103f201c435986bb26021c9ca64932100460a7c19285d30f61041601282931ee63e140018729020a3e0c2f8814d1ede4b642c985a1127a3df20a6c1051f06018c00682052cb608140e78eaf004a0a4c7b98f850186018c0068f7d0b42014c019835b06c23dec2db83ab157d041608293991ef5041601282931ee6021c14b8f791f0a09dc0018729039e3abc02b8405020a3df449e835d07d648cc2c9964906fe24c402986cd1ede1c54a644105804a0a4c7b98f850b42041420282971ef2034406180030e520a640e78eaf00ae00340a68f6f0e1e0a8c1a485eb27123db20a6c063040a014c29986e5006616341b0835f0ca60adc3184105804a0a4c0618063000615442a6823d020a3df47d3893c820b3e147b983b30b4216dc0828f6f04c22972082c00d00cb3ddc161895e804b018c03580251efe4b5c7be810500ca3dea082c0251efe018c035840b01a600ac04a8f830aa65002032c0251efe018c03583b300ca3e04206964d01a63dcc7c285a10b66226a032c0251efe000c006806b1f0a01940d981ad036e3db47b4816b029d019613f835507fa022439481cf1d5e015c006806b0eb24ba4032881904b20e62032c27f0e52073c757805728961acc006806b0a6e545c7b7933b02b24bdc7b681851329009601281cf1d5e3e0c1d680030bf2105414c86071581009600180251ef6019429b8f85020a073c7578c3d014504162f983f7039e3abc1d487290d661af43aa878103f501960128f7b00060a640e78eaf2a2e3dbc01d80a30d761c9c1508f84804709e41c940039eea000c7c1810500463dc42a99490804708bc7bf897b1f0a3dd401182371ee60a041178f7f029a073c75780570476021c3ac87070d4a0b4c1468f77020a0194006806b04aa3df404880d305223de416b90311ed109567ba8023046e3dcc140822f1efe05340e78eaf00ae08ec04387590e0e1a9436687150d9e1d140ff82690b420a442f4825506623de211dcf7704763dd2146c2371ee60a040e78eaf1eee08bc7bf814d1eea0414011805701a20fcc209840f1f023df47c28269110e06dc7b442698b42021c3678745077908de02f8f74845f3dd4001822e820b000c082822fa9fe3e0a082d5db1ef601ac7bf81051ee6023c9b08f71045e3e12082c24d046e3df47bd81cf1d5e3dfc1d495db00063e0c03582691ee204149b085b7125e3e12134c023039e3abc14086a71eee08ee9f086d0846f576c035809126c23dc47bd8f851efe08be14481cf1d5e05344a0400980123db20bbc7a50bcd028e1d4872280bf0a3415340239f0a008c7b885411ef614dcaed84e4806b1c0435d40238a6e01ac14795db2b35000e001853729223dec29c8f848007000c44a800300ca018c2b2855c80073e1404a8565039e01ac0bb80031ee2157411d936701a63dcc02f8291010e1a647bc870710260d1c4b28f80800705dc7c280950aca073c757806b26c20fcc0118f7b0e3200d47bf8409081a24447be8f8100064aa47b780a304d1004e0ac814e8007073c757835500261d7c35e80890756025403586590366000c350807301be0564a078f6c806b0254006814d04d23dbc95482050cb2257a011c3f3051e0254006806b1022104c207839b1efe3e047be822f006a496411f8022845f02240e78eaf051e025403588111efe0eb42f7814d00ae1c8c35d86bd0d6e1f243c0857d0af6241c21484250cba14847b684ed07be0dec23184870aae05ac7b481b70da63de4179833c82ef02540e78eaf046e3dc40bb95211ede08bc13494911ef50aae107824484d3073c75783ab00760fcc006806b288601c47be86b308221d547c08397116a09664ae898c846f3e1404a81cf1d5e01ac144823b01a6017c2728f7b080a08da11dc289012a073c757806b01a20fcc11782371ef620447bf85ef047607fc7b994fb03ee3dba11bc3ab0d7d08be0e780a31d5d000e0e78eaf001a000c01d8f6f255208144af82d305ee249a0f1c27f0eb1073e4a3913a80ef06b40db8f6d00ee3da20d9c1b7037227620bbc06b02ee4d820c2c15f12b905de3ab80f91eda03f47bf80099eee0b4c17682e905de0b947b480091ef1051e174833c827b05447b440cb862226ba063c16f02a102a60b581508147037c7b680a302f63dda051c14d1efe01ac06f81b280bf3abc06f8f6d0e523dd40a68f7f01aa0344147828d1f0a3dc47b9853b0d321c343af805f1ef6004c1aa8f7d07d608ba03bc97f001a01ac0a8405f829a36b2012c5530eba0912010c7b1035e51c47b540138756531a007c1ad2a1900360128f7b06663e140068f81001e028c09e80c71ed600947bd80131ed2243c080801b0042009c03580a91eea4df47bf80cb1eda06a44b78eaf00be03d420880771efa056404492d08197003c0068f81004202a47ba80272bb653f2054c0251ef602a47b88541001a3e0400780a3027a004c7b4890f0042009c0c281a91eda05dc36c8eaf128a3dfa007c13d0152)))) (q (q (ReplayFast.packedGroup 6 0x4c21cdc29727c90e5e05e940c872b00b4018917f20960e021c9c05127b10dae33a87d686d319543494363839253821a3cc8503c231b21a2c321066233d219bc40907a90cd60df94d103dd0cce05b80c103dd0cbe2b28535126d0c963f986190a490c562d28739062d0c1e15b9607284d0bde1b383a085eb1154229922c85e72fbc60142e586424834358834e85c7541c72342c38586159c2b78aba85872af42ba8b12854b15ac58b42a3896a105c9859508854300c40b1825c853b1954327858c85270f2c2d9428f8a3a01da146c5730fd10a26016801b045109be33a912884d30dac1ed426780a6528a12cc32103ae28aa12ac2b7061604ac168423d83ae4eaa11dc1d72b3d08e630a8611097651f211bc63f15d108d625e85c30fe508ce8e891af062a4492117d44507e108362e1903683c712ec0f141fb8ffe19920f1c12328f9004e0098fef1f9609847f241cfa1ca421c0ae8f468387070c90185f12389070e2f785f3238d06ce70284c51c4506c60e39328834f189c3178302830b3ffc2858546829f12f4330414d819a09120a3ce6f1ce23b4209fc4af0b7a0edc1f190b280c7521cb4f85ae802f018c00b413d8502126a09cc63b20e504de2e58fcc820b172c04b84bd1fa103fe2dc912a8173093c88b40ab839a13a203bc3cb0b6901ae25d84b71bd501a631b94b280cb18b4312830080c317142e7850b04dd00961fc81b90f61008e07281e2804322b446e832d0662278a009c0132352099c8ba401384d6098c8b8400d81ce4fe2004c3c5287d001e1f6809e8007000c00389d71ee5001e0048f79000e3dc41069274801332a4001400780060a247c24003853a001c7b88009000602f403581471eed001e035800d1ede07dc00180bd0012001c9ad86b2800f00347b781cf1d5e00ec0308f690006035405f806d02be3db417180a3000d003600180b9001a004c01086b300461c3438392b70ebe009404380891ee65b0c7be4025839e3abc00180611ed2057c7b682e301aa015c3ac95a702723e044098f7b07524ed40514023800601847b481cf1d5e004c0af8f6d05c600843598053004603e47ba80091eee056406a823305a601949ca8f83125a3e12011c1cf1d5e000c05c80b7001a07d4002803301460d6c7bd40218012073c75780611ed2000c06a8057001a4b0c0108087010a002c7b98f6b0dee08ca009c0131eea00240308f690006073c757802300d206a47b682e300ee1acc96180ab004a3dea055c003017e02e405b800d00a60d6c01981f5282608d203bc00300c23da40d48f6d05c606dc7c080d5039e3abc03a871710263dea034c0131eea01847b4800301aa02fc0e78eaf00ae1ec43ac92c71df21acc383800500ea08d41c88d44804701847b4800301aa073c7578087010a02ac7b98f6b0dee1c2a009c00900c23da400180d5039e3abc07c8f6d03521c2c1698013010e021417a401380c23da400180f91eda06a407e8f7f01aa02fc0e78eaf00ae1ec435980750752001a004c0611ed2000c06a81cf1d5e3de40da80131eea03e47b6815f0012167c7b84013800603540e78eaf00ae01847b48f79036a004c3ac870725a61ec435980bf00123dc416b859f259604fc03b853700d2028c1b440098012073c757802300763dbc1028003016702f41214023801201847b48f79036a073c75780570006035400987b10d6602f4006806b258e26547b682e30f3e008c7b74013801201847b48f7900263dc416b886280273354004cf79002600247b8407189fa06c2011c1cf1d5e000c06a80bf00e2256c0114009801202147b5800d00d60622004c2d300c23da40da800301aa073c75780570eb24b4c004807780c23da400181cf1d5e003403582e31eda0c1c4c1400980c23da40da81cf1d5e015c00180d50f621acc05f80b9016e003420a800901fe3ddc17282ef002e3dbc01d895b269e008e7bd83ad034d005e102895e8013000c0e78eaf01f20022009c0611ed23de40da800301aa073c757859f05a601847b48f79036a000c06a80bf039e3abc0af8f6d05c603e47ba93c11ef60ea4011800100164ff4b234003802e3dec0018013082601dc7c04013802e001e9e08f7a8007005c7bd835b002e3dec1ce829d002e3dec00180071ee21ca42078f7d01120e8429b801311763de2009c29d0006001c7b8827b039e3abc3948057001a01ac97792cb000a0b4c16b92c700263da2030c00d00d6041200bc00d00d601840598017020b245c0a84061801a01ac03082d312ae04140e78eaf0006001c7b8827b03861ca435f806b036e06a47c08f6d1eee262ca02406585a600340358159026e263a030c10500ca3dfc00180071ee209ec0e18f8504721c343a2806102724b9c7be8409127a2cc42c993f082730564006806b027204f2030c0071ee201947bf81c3039e3abc001827b04721c343a281050e523e14006806b27fe3dbc0308f6d01523da40db8f81081a491c48985eb0d02179a082c0071ee2070c001827b039e3abc394800d00d6005c0ab815105a605644a540179f0a041429b81cf1d5e000c0038f711ed201947bf827b0e5201ac3438405054a005c24d846d1ee63e0427d840d09d2536cab641059ed2000c0038f7104f6073c757872900ae3e142a08405054a225c97792cb0f62001409d96c880cb000c0038f71039e3abc012c9451f09) (q (ReplayFast.packedGroup 6 0xf4a199121210e06448a881bd02ad00f602c91bb007a04cc872938d2716010c8bd82d1291a006c7a381cf0c5250948908099239a0cfc19a80db89fa1a3a04cc7250d664c040708763232221148d681f904c2094202cc03d0266439484392eb05a2523415c80432be2073c8d694f7239a256498b9190807b04cc8438ff5007a0b4415d9425023900f68438ff5007a04cc872810300b246eca7d80f9111a46b48c8809901b6473416b94290dae1b742fd92b706a61a9429b95db074a479c40e91d681b706fc14888dd067a0adc32b83048133056493281ce80b3421c7fa808321ca036c02c8207108a499c93a9191019a09dc8e691e7036a0b5c04c811d832e448204cc133210e4394081818b04024b342008407050501667fa90870266065c89081bb040204948d68263210e00f406d86c301320f7c09981972242509408d81bb03160474017801b04f2020c0f391d706920164298837e80b304cc100802f210e4394081863100b20b4c32b92cd036a06dc8e691e309fa4a621a4c40307fa0a0e8f1849d23bd01668d68059069247340da8283080a479a1a4c33f067a1a3406885b107ae12820f3c11b023a00bc92a942327f6104c0f3839f2271049635b8349024a3d1a1a4c1bb01e64e6a100c1592606073a099d08722a204cc0cc8ff4826745440218f47009a45ec168948d057204cc05e80bb01de095c19e91bb235a47341a482008267013416882bb0c5252348a8804302fe421c872815b013e2e6c0c89121285e071446c91cd0d260082026c04d013603b48a8908702664394a198c3c826702f405d80ef237603b48a8908701d63d1c0b0813302fe0e344f8819103be0d248908a05239a062cb0e8f0c871b03b40759151210e3d1c07791bb01aa02fc05d80bd009a0b1493391ad010e09e41c68c3d832244821c6c16100ae0624016802f023a0e3435992f3232208a4121917304890e360d486d50f6258dc1c6839d23ad01b601c80df02c201b2369c0fd08791b4636986d0980f10c430583f101de2e6a601c1d72881067e0cf84b729052fce7c68e68973702d41f84b31966237442e58bd2966317242e38b9894773d8c5e985bf1c991d862e485c7149d0ebe9358761075d27ee2b58507013927be26a869293c70f2ca1f49d98de6158a3dec44709824dc23b2c56b0f7a1d9480a920693af163ca32499b830625524cac6350b820daa0b4c16903d9263e31a820a8fbf1cd43cb83190c421f7a4c6c4450cea51f2399c3210e6625524c5c4bf2c3526168ce8ec12c3525ce1938972850b0a142cc898493071074731497f864225924bdc32114550d0e1a182910c1125ce1a69319262525be83f8aa492d712c463949658976060c22296592d0d258e06b93f292c312dc7e2495d823e0d624adcca3097a0dd425b8c9692af12dc1b5495586425a1a4a9d0cd0f5618dc20b8f9909f20664ac4494b83be56da4a3d04d2c7e42fa4a2c62d0bd1250e8e691b70be6474a4a0d42f24f2062249dc1df2cd524e625d8d0884a7166412949318862182a497d081229a056c86f492dad0a5b8a476c1c5285d239e47388ec924f190431d8c469247511c3268c6a923f130420b813e9237541c71c49178b8a496a383c5c70e0d0a962b782a4916b100c45a49158966116a488c64520ad0ed62bf83b48f3312b43cc43c7878e5b9203ac0e100e9243e31595fc8fcb1f94ab6490d896e516a1b1c3fd21810be617c8362815306f405448e38a2a551246fc0d72d2d183e01b860e91bb0a44a6948db805653d2465c66f1f8522ee31e94c2915b18dc78847ed8c6e1fb22fec6710bf9226e3288eb28fcb236c3f242bd857a426244ac5771e89221e6b18d7d098a35c242dd25527ee0fc2428c0ed013d06c624e81b0828306bc0a048338ebe1af40364819809e0d741f6837e9023127492941b983721a0caa847ef8c4a18b417b47db8c6a26823ecc6751d7112d625a96b08f9356dc98c947a8f47188418c47718f6e18cc25a95910b8e18643eb422b83be08aa2b3c5072c4e159c778809c8edb1314b1a475d86421c3a3abc3311dd11d0e2b487418b92198239fc4dd0d1d1ca62f991568e47459c33591508e2f077c37a4713847e085a388c39124f91c3e15a928c8e1b18dca3e470b8c8a0c9c98f88df251d1bf637e926a8e1312c40c192868e0f12e4a4d41e38c6e078a382c6331b311c0e2e287f28e030ad49e146fd9de2149237cc4bb02461ab4a5a46f783ae485c98c95b68deb441444046e9889a501a373c4d5203d1b6e1bd8381009e0fc236cc1831c6d1b4e3698e590bba3972369c5d10bae3952368ce5b1cc2173c72f46cd9f563d0201fc1f704d600fc37e46cb8b7617245b641ab835a06ac29446c981a61374363d423094909d604b84bd244209d235fc65706025acc18246b18c6a18dc6ab46a78b965b52350c0870e211a6628093308d0f0144b7943bd877a232c7c746238b0a14d22f4c303060a0a5c15545e1a26e432c0af8f2684970a5c12545a1a722502a1c4c18303ae0c841c494672d0d167e0f68ed88afb50cc181457b83065a1a2acc4b30c6e19d475c92712ac5155e744939c8aa719d415a87ee8aa301dc31596708a8f3f9c301449b864e1a22207c3f712dd102e28386490c450f8e32a88c487b71044a2243c5831206340e384a0877b024c46590c304d643421d1c01d005a) (ReplayFast.packedGroup 6 0x201c39a87511f9230547e5c65719553f264aa8321032a0d327e1cabb1df212eca264f9f888212827c7cabb0d623e3c6ae8d411abe12f47c14f8f95763be47c791611f3e3f0c6a68da11ed23f1e81b861522513f0e3588ef90b823f0c6a78d851f8b106c7314fc38d6245847c14f9f99c233cc7b88f9f19d13e3e77c8f8f1a9a368439d8f6929793e3e55d86b11f1e17043588ef91a9e12e43f987871f7f589c6b64fb3856e1bca7cfc4b9096a184c30a906901391c1e3838cc680d301a455949858a0e3e7a034c06915022adc54c8183157226142608ab49f3f0ad432593b112a901a65408069156e11f454c962d135d3deeaff86049de3081c2d84d758c5218b415c869124ea16c25bbcf751b0101a63588ef900d2354c63f8d571abe2ddc2e484b10f463dec6ac47a389621fdc97c81832b2e55b425f831f0f463bc23a1cef90fe6558c3ff84bf09b33f04acb8d5880d33e7c0348de30d623be426c8d731af6339c5bd8d710b925b540ef87fd0e86558a26cc6b11df211146ba8fb319e62d7c67485c92daa1c243fe84bf09b13ece85885c916fa060c4c284c116f13eaeacb868f0cae307a6bacceb1afe060c4c284c11acd1d0e25f8fc12b2e35d226cd5971f8233b2034c06906f60a74aa58ef91f563e8426c8d7b16f608dc25d86610e8615943f28d749f4317242dd8b8289b33be47d0429d8862058c30186091f6613641ce858d053a3ef628a96169f67140c34a868f0cae53da7d5cd731b1e10c43018d670aca18fc32f82030ff93e86256905a9f3f321c5a58c83095a3be42e4905a9f275224b43406980d22aca6c4cef91ae633ac5bf8c1d095a0c847d8406980d21ac46c48f931ae635e46738b7b0536170425d89950f564a2c80f831f097e1f64b0d81d71ae211f45014f939f263e845c285c91f3d3e9615a8ef90a12093c18e87370fba19346724fa18b823e7e2228ef9255a1c227c9c4ad1df236346758b7f2d2a219a7c8c32112c136266438c83191a31b42e084ad1df2219c5a54c47990e15cc646420b809e4e2a034cab30d6201a46238d731af235ec6bb84bb0ae6082a623c421158601a455d84ad1df2311c6cd85bb2b75311e3588c47157501a635880691b1235e46bd8f8f89763e0a6c4c0691b123e362e08f8b8b922e126c4c4211b113dfe611857318493dc6678857319e5362635880691b123dfc7b84f859df256ea7c1cef91db9311e77c8c469eff195c2228ef90d1e12fc3844f71895a111477c8f7f0fae19fc3fe873d1ee23e0c67986410cbd3e0e77c920d049a3e047d38d969f0319043304f71983e50fc1d98f711da13dfe25684451df2141c7bf82b50c9648a27bfcef9214630926c4cef9190632346478c47895a3b72034cd73190e36346238d892d2a3be40c18068988f35cc6c68d8f095a3be4a77863d2d2a198228dc51b052a0854623969c8a3716cc28d85b09ef355b432a85151ef250fa7bbc6051eee180a7bec56915793dee77c908b0fe53de691c8c472d5d22fe43986030c0a54dc45f85af268a18943484f7790e6195cad993450d1d3dd62b287e49ee749cc6aa406980d23dc625f95969edf0c8460f4f6d805a4c6a623c627188e1a3a7b5d49f02e93da62e185c71b193d961e5946909493d8e2c794a69ec318946554f5b8cee18647e085692b313d1643993929e632b04796c29b14991b261e886c89e371e9c96d89168a37146cb304f11849a592277cc67515013bc625892869dd733a426a8cf49da319cc9154ecf847e515a762c0fd26c13b0e308861b2a651c36221870c9d8317048664eb9896e4682759c44503c53abe283926b1de21b8a744c3212c064832738c32d11a50296052806e8aaf155c1a84e6d863e1a5225ac5c709691ab63568e6b897649aa733d68321d93996258836a9cab525431594849c9718d47674e3f896e198271cc5af1b9938de5618b190ad62c82711cb0f164e2bd45618b03123e2b52705c577151936b677793a7132d366692a94869afb144c10285349a8b0734acb833e9a6f02cca46488391063b12684cd09032e064c8244d09800606447df4cd59c9639347968e5c996f02347334883910606640c88fa0884f3fe40cc915488431084a408427162d10865958421158532a683583808093012491f8c7586b602fc1ce40b3808e48fc05f93c101651b4e0c18ce68167011c91f80bd2a2e081405993ef0da5319e087905c98a702148694c4789321044ae3430f8ca60c3a007c4ef001d18360c193108bcf174430643fb87f609fc2f985e6987f18d431b8dee924f18fc4934c3d8cb225624f0d5c32b6525760c5811e92b30adc99a430f861e0adc18148dd888e341a46cc631111b115422980328e531ca48a2481d98d234f41908cda8ec718ac4ae46dd8d2213aa369c48f26f11a965958a6105362ab22fdc3fb0be610a2200d41b01a21b4a1fac0cf07a90e7e21a8608871b19bc33a8cde86930e443d6428399e2077c6c142799eb63d9213bcf1b1e81094642292b30601039e042933c801f0fd4073800f26fd080660d8c53072230fa0f3c0bb019e10f20e7ce0b1c7d06d626184c11add04ce909921b1e010496775945f01fd02ce059923e823b12f46a3409989763f1a02cc3fb13c101368148002807b421c01e943322420164026948c80b300f4a199121210e016408b82d1009b01340cb8ff480b3))) (q (ReplayFast.packedGroup 6 0x12dc642433580d20cd423c8d770aca24dc62383e321a2415c66a8f7f1ee20ad41908f390ae6283c5c381d7049e0b9614d82e49aef0cd40348479029e23ac31a90ed1f1a43146bb8c6d19e6442425887fd19ce1f3426a8f8b28ea33bc1d9824f1e0535de23c90c521da438477784d509b6320c60c818b056a0c8479c829b261e35dc12681630b6616c416080910c561474165811f06ea00ca6bbc3211df24c3c1a5824f0e9259746bb50e18a06105487083eb28e943866418c19056a0c849a38f399b4235ac79c8a0c983312c460c4c838962320a862cef90fe656ec3978c8f141e35b461290c50e1d23ae6438d8f19d6281c12c8c1c866b01a43dc833508f611dc83c88490c6a2a0454c88eb217f0c847c2cef90fae1d2444c834c91d723ac6114ce1839a438419e4335a17e10843dc83350c6a43ccb4986631f0a1ff440387350ea212f463e8ce11f92304a879cef919e6361486289609ce739cc2b98282a1673be485950ed96962d7c5c38b3504b22722869ca0d04b2308a85fd47f00d142ceb2e8ce6a1335a4428143359df2363c76d8d46829f01a40a790bf216607b419a8657213143460b1839d2ddd42660b5817106460adc182820506ea08a219ac069213242cc86883350d21434632a893715762b0c55c8f8d096e3e12862cc8f19e60c8461250c389b216e46c550b380d211e485950c1872e42a285fc17b03da42ce1cb84fd215142ae05e9240829f01a484c87b90842053a854c695037e087a84cc47b08ee07b20a7cef915862ac455a863f029d3da605f80cf03d11ee67b487b91a8d20be41781ee831f574c0c7908b89b61a4a475c9db1df2306c4758c12a10f0ce4ab6507f86422554883870ea0f3321c6758d7f183a359c50390698642078482ed5bd0e1d415e64390571b1523ae0f088eaa0af36346758c1d10fe2dfa7c1c5c1191a36847c18c22988f311c64750539b1e33ac5158c1c93b318ac31789d8a09f33c4acf8da0a09b35fc6b392d51ae5412eb35927112c1410e077809e996f138c05f95db121121ce4398cb691b321cc46c488d90e622323b1c8730ec50bd643982f4872b21cc1ca435990e60d6281cc8732b0d40c64399628860f21cc183502f90e64b5a4afc87312bd40b6439965a921321cc484502990e6542a813c87328ed4076439962a9fdf21cc9764fe790e65af27f2c8732ba13f8e4399534885721cc2154fdf90e654ba7eec87320953f66439958e91b721cc46d4fd790e653f27dfc87328913eae43994549a9321cc91640d390e6034a019c8730065113e439844e96ef3be47c0901d16ed231e0ef87a68f73171c2e08d4c89b316ec2e08d9a87cb1354a42406995662aec03484d90d620f9437384bb15723e8454c8ef903be49b23a1c1c5031211544a0450989aa59bca5d84a487cb21cc55d850900d21364a9b83e5052658a42b2884709761ac477c87f30f721e1c43b8d4889b33eac6ab80690a1213641498d5b0b76357c3588ce3118e355425b87429f5701a428484d90526231c25d8a810d623be47ec8fab1ada367422185bb206d3eae25d8ef91f421fcc3eb87ff0f562ae47df863f1fae3eaa7dfcce513163efa7d5cef91f421fcc3ff8fc10c7e35443308fab0aca12fc3f2956303be33b27ecc06909b212ec77c8d6708860a4c5bf8d8b0b7e40da463c4d50862565c4634fd7812a1982149c3cb0526525410a86250d930a5434844d9950201a435886c91aae35042e38d5f19c612f41b587fd09b235543a1c1df0e85136626a84d890cf49542b146c995021ac47ec86c910cd3efe7e092131f55219e7eb84bb1f7d1b26358806915023f6425d95370d92219a7dfcef90fe640dc3c3861522523efa433cef9108e219c3f946c990e6034405f80cf0d91211e2e4884690cf1e1c4338fbf9f7e353a433c7870ffe484c7e088670cae3ecc7de8d499a92589c6b44fdb8d2a1a3c31386250cae128ca5f85b09fb312ec6c78d471ace18fc5bf85cb04dd3f5e2e385bb1a95305ea398caa90cf304cb138c168ab313546558f610d2a189c32b85b1297e59ba284cab315822a642848fd715021ac4b4a8867149a0a6c0ef855890cf12ec77c886716f93f5e28486e700d13f5685490229fa3075c9a44fc3897612f46a04f8f88821884ace966e8e77110c0f14509950201a43588abb1f1e1cec6d085c11abe3be467985091b0a12cc3eb87ab1316170477c8d5f1b0a12cc3eb87491f86309432b8693063e2e1c0ef96209f873be43fb92f9056a25549068181049a128c2a88d6d08823f546ce450999e617046af8ef909aa12ec4ca87f70a121d2497c86390c2e1a4c18f831904720644b108b869f1713541e58f61290a129403b8627297e1a4a284ccf30b823be43f987f725f214247e58c248a133be415a8955241a0604126966f0aa211046ce85090fb9354631f8443056a3544291d0370a461fb26a8c63f2c72197a39dcd510e7618fc6b5473b884235446ae86b100d22a0455d8f8f0e76360c2598ef91f1619827c1ccf106420a0c739473b99e21cec7e58c228e771cec90987fd0e6a25549068181049a59bc2a884411b3614242a94d519f062aec2b985c11df23f0c6aa8d511f9b18fc71f4fc39f8618fc7e684b31ac93f362b985c11f093f0e2b985c11df258f27c1c069157615cc54086b11f86338c7c18fcd0c7e35427e6c65f0ffa) (q (ReplayFast.packedGroup 6 0x24ae6118beb18322652433c6b11aae36346c48c868e031ac477c8d5f1b1e36846128c8f1af612ec2e08700908f309c6118c190b821c123d1c65f26261904613479b897612c46a9434590e22ffc438834518d91e56433943e866b093c19a4347842609720a7c1df028f025c0a3411d8c6a54f2034c069029e047432783470f3611343ca86e908f60c3415b9667291a160c09481510bd11e6e08e8069029e0d1c4238abb08f61e6c7d086351df22ae455b8ab511321304b35479b8c9e54dc348901f06760ce465b434780d2047432783471576211c23d868f097e1e8c149879a8f47053c08e864f108e01a41a387950d1e1a4419e80bd0522547c3044347908e2aec54087a3068d211e034847702390d1e1a38ab68f47565c670956c8f3718d477c8ab911322afc25b85bb2ac51e5626f8997038a0ec23a1d5971d7a40c21a3c183068d1c26271868e868f18d477c8a9914d22ad455e844713090cd61db844703063c5424b429d8b922e1a08ecac3023a33ac14e85c916bd0a7614e811d19d212dc77c943119c9047608e829d066a0d1c2e488471f422df45a5829316f62de4370c18325a90d1e1a38069025a18cc77c87d70ffa3f0437083230e1250c44b0956f1ad11c2632b80691df232146c087a30dd235c2370c14f0c663be43eb87fd1f821b844b0831f2ada3dbc64446e192562ddc60d4335853a2dfc6438d7f066a172c2df8d471b160a4c6b9818320990cd625b8ef92862359a08ec29d0c66047477c89f1140e28144e485c92daa1ff43198ef912c23f0418f956d14110a760348479023a01a4500863f140e350c4e489e5066a12c414e8a0314161354a3a824f0dc10cd6500863f04de279208ec159090e1c2425e84b102b2053c08e8d7b1a9e13548609032823b1c24258806909da1a0414e811d19de33ac5af8c6d19ce093c775959728ea33b41d993e31f810476384829d096219f4034814f023a0cd46b184d52b2e01546b4433583ae18fc90b8f090ffa0a643e6930d097a0cd463e8b751a961354127938528e90a760a78559053a0cd208ec1d70e1212c4034814f023a35cc6438f2308620a7422684d52c3a3074b3795970376195c4a0470999aa32040348c8f0e1235b45c387950ab21134b3784d51ad6565c61286570e851e560348c8f0e1233cc0eb8d6d170e05640a78d7b088e33c46ce8d6b0f3630946a786570862231411780931aee12fc3ca4cf19ada35ec2238c8f19e618d40a78ef9053a33c47bc86571b2e261461247438e861a4a6bbc6570d2640cc19d92fc990333546a18c808f371e6caa04c818c6a3be43eb87fd242e3f046408d690f4619546558d629a87350c0a74cd59df2363c6b3863f2252053c5bf85cb0b7e33526b5d07f0c6a0ad4276868119de3e941278447063a339c39b8eeb0e5e1a5418f870e9a87211c14e8fa099e3156414e851b8d22146c3474cd59a8e0a746c547098302060c4f78d7a868f12dc55c4335896212f46a1428383ae1e9a0a7c0691df20d1c23d8477029e33ac67889f119d218d42e081d9255a59aa0a7c069068e053c31a84771df20cd41418d831f1a412a19ac4771df22ae40ef84b7066917d60eb940a866b170431a95ed24e24d220a7cd8d2d2a01a41a384771afe077c0a783351d1612dc23d8f84868f3be41a385f519d633c46798ce519d23dc42e08fcc8bef04b419145f5868e3be42fa86350bee36846c285c103be43ccb3589610cae46aa2fbc421068e1c242fa833519aa053c33288050f5e17dc1418d8322aa413cb0d8587063e12fc1b445f78cca1ff432b80690c6a3be42e08edd2cba12dc6b88d65089a18fc2fb4cd599aa3be47c196931ce6197c33087fd100e35dc39a87511f9117de0968323056e18c410c92248beb3be46c78d8d1afe359c2fb81df096e18fca1885f51e111c262438347866a053c03484791e72195c55d86351df20d1c678907919e50d1e2108f390cae2aec1a38709141a075c2c891548e1318d42e08709096235ac7814f39957618d479c8cf118da33cc5ff94932212170415a87fd24fe42cc18f84d50d293ce655d9057188e3dfc15a83211e7215cc5078d6d03ae417282bcabb068e415c8698da0a0af2aec1a386350b8243142588d6b13b6280c190961d21da10549a34d6b83ae415c6b5434793ca0d1c0eb9057a476455219ac335061a415a7c2cef9101e3e143d7831f132e12fcb0d8ab8a0af0cd41859057090d335631a8ef9191a323c66a8edc8bef3be46c78d8d19d635fc33281df096e201440385f72b75415e19a865700d23be423c905719d633c4679863520f33b742588cab19cd415e210865715760d1c7c686350cae1c242588d6b1e0732ac5014d6baad6075cacf8cab1af527be226966e8e133be4add87d7141e35b43a481d7069a0c7c34984bf09aa35ec2238708868f18d477c8c8d191e279476e823b19060c7c4f7433580d20cd423d847720f22a646b586351df20d1c7818d770642258455c4d6b8b8232346b58d83141a41a46114f03a17e3be44ed8c1b03ae49b21a3cef913ca321466a834724d90cd619a8f03188e39cc6c78ceb1afe3c9460e4e738c6a3e0c7bf8f7121e60c847394f03866a3be47c586351f0643ccadd8cd51aee3c0c33287fd0e6a414e1908955032a567a7c5cc8719d635fc60e832103be414a781c4b719d135de25b8c1a99ab) (ReplayFast.packedGroup 6 0x159428b8c911a86007c164960e852332242b282909923159430285650a2e32246a18c911a8e49a4b12853106464afc0a842739f8615c41394d479fd6189431683090c0a0a4614882a7086a180a6a1cc891a8315948104307812a3e740298d41005e0d7c1834d418a1a15948108c9099eb172c7f64ced913213e44dc4c8b8616159429a82551915338e3c287d708c2467a645c0950aca322c0a4902684831964120855a99234f7429a4c8999c63224646863b0cc632444028a990f5e2ad465b8ab8992318ec2b88c9119da2bbc2628eb899e34ad494e4cef844e0952676c5711922105c5674c8b8c5a322a63fc66f15622af455f8c7f156d33ae04a85650a6a0de48134ce9812a257a645c6251915339e04a856519cb0dbc7ee4ce38a2e1974670c37308fd335693d8aee99170c146458302996f1314b0d4c918ae22c22646d5f91589322e6be95c29913197428b8f9d00a6143432c80950aca11fc1b88beb97d6156a643c0bf019e07ba642c1510605320e32b833b211532062e5903698ff16f41db900a98fb02542b28f768a2f145c44a4c6d8062007c1144c47897a36aa611cc231635309e0d382aa839f073c7104c258762104460a4c238ad22c8a610d5250a3a16c244ac8951efa225455d4c1d842a16ca60dd42b02fd3066b4483b0982b11341c54c13889e18c25ffc0bb26112fae11f8b7a96ff118c3184b7d889a18c25bdc44f20512de67d388452cbd2dde229845507ae509425248db803e236a475c65d08fd238e09788e28a2f23ac32c85650a2e15947f54b4b89d2281e0e384a6940315742ad84132c5d145e2ae855b0a2e48c430149c99c162a024cacac5130b15dc58d497d864e2a0249ac299126108e609182389267043c0c645238976148a495c4cb2581148e221852291d7197421042758b9609d2471c12900651836258860c90cf0afcb09455f847e157a405c32725c11f8644683068fbf19bca9d47158cde19c472746d3821a0c12350d6e309c516667ef8630899f238c170c8451f4d0b7e83a945285bb043c098429d9ee63502140cef920de2932129c3312c32130c0c187df103d07fe03b8c2500d2369467981ff1b0a1c5c2628d6c83ff01dc6c7829d00d236946798c8f0c6a309449989351df20a340ff8d7b0fc2357a0ffc4bb09da18d41988647051a232c91796bf0fe64b940e981db04fe101c3c3926b099d04f625d84b71aa901de034834500ee04f40ff825328f624ac3fe87fb100e1cd43ab87512d0e060c673894b1ae1094e09e8069068a51ec3fe87fb0e6a094c3ab96870da651ec3fe87352d0e1fec3ab8f1703ae060c23c8a0284a711e447541ff80d22b1209ec069184e2fac5ff87c903ae077c4ed8479183501de034834500ee219c320813d0cc61ff43fd88070e6a1e1439587510d42056438a881b25c2101c49582b50fe2445c16f82e105ba02140d7810703fe0a042cc82531e2e0d2c4a58191032a202ca5a8d5484a7190433187fd1df224e4671826f20de354412992a5028124ae6368f1d19091c5667a8e751b0d1a8603b8489027b219c3208069068a3be4495947b10364b843fe87fb100e12fc20387350e561d4409e82b50fe2445c16f82e105ba06bc0ff82810b321a8478b834b03b60654a8c826f20de1c5412946a19df2338c25d8d5119c91666a3d88070ea2206c97084070ffa3be46ab8ceb219a3c5c1a5859904ca076c350413d9df2321c63f8c6d219a3c5c2e381d1027924ae0348ef9192236446b084bb1aa235ba475cc6d1e5e2792433c069068a309c60e8beb17fe305431d881b09761f2425f826f03a2077c2e38c1b2066304a423c8870986132c6b2413da06631f203bc0691df201dc09e8da51b1e36846128c8f0c6a17041468d7b0fc31d5c3fb8c2519e612dc6c286f503ae11e450747578662486497c87570fc11ee609d8fa88eaf12fc38096868deb1bd439984bf0e0306041d846b189861bd209ec42102790a360c184b10f4504f60348345027a190414680770cbe1ff439a968703021ac43808529097e0ec43ab81831af11d5e31985c11dd204cc85947018e6a5a1c6d18cf5132a065451546b191d611e47c5413d80d230747bf834518461704613863b1df2211c33084bd02790a3603b8069190e323462385c119222fac77c83451f020a3429484bd1906174425f8c7d089a521464544d9acfa57ea09ece811dd2219a03bc6b100d23be438080771b4a357c6c78da1184a323c2e08647066204f439e87f1222e060412684bb2d7e175c2e88d971b3a14542a885b71a9e0ecc09b8b86827b3be4413867f1cd252b425c8d971b3a278c6a7407788421c04358813d125618ec98987fd0ff61cd490c87b909b230546ae8331222e17043ab94ad06d609346ac8d5b097a145403b8d4089b34c4c3fe87350c763be4383897d0fe2445c0c0824d130a3534866855109b1261698987fd1df23b023dcc7351df2355c6c68c1d0fe2445c8668181049a1ee42a890c292fb3be47608c22925701a477c8d91184e368c6b086410b8258f209ec069190e31fc6468c910b8212ec382413386620ad431d813324263c8c3fe87fb100e25f40d687350e561d44203911705ba4c7c072813c90cf308460f89e318251e8e3fb92f90fe11c062108069068a1c043cd8069068a1ac477c87a30ffa1cd43eb88670b8224ac646857b1af1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190432f87fd0ce218cc5518d811495255e1b88fe291d726ac4b789a6862f19040998d8b0cbe1ff439a8957062e27a412c8a8c862f31dc47589dd056a0c5c18e8d31063e06040c18d1d2cde1354692c6270d25255e6c581330c82197c3fe863313ea255c7918a8c92af1b2c692895718ed363625e8a829b1719040999072946b28d44aa4d89896e56ea6c2c12309763b0c8664b858b7e16e45b745498b7e16f45b044758d96433222fc5cb09722e1216ac4430c82142c22f83910a920b5423a4d8382aa3bbc0de85029a2b2d9468a8d818b7e5b526bfcc9b16ad2f761b98bdc93d3273c42e89e8946b064479149f5946a27d46924d7b912a38da2fdc0e90bf5248e31f8922872b00a41ca440f81be103a476c62911d935e628c8ece987f18cc61f43258c6a0c926bbc66f269135ce02b92c69ae312dc7994d6f8cde54c20c2c5dd030904de25e813680b309fc02c440b8c6a102a1cac01d072900360d6800c984b30541eb80cf29163092476c62f11da59ba1c1d33f00a20e0a6b6c0cf1831304e32a8c129ad718c499f84672c4935a647385c911c1359e19691d098270d646094d65896e37a265ec4b11979358e2588e269ac312c43304d5d897612c461a4d5b86da35326acc4b71a49355e2588b509aab12dc59e4d4d86ea3f8a278d20f09e21e9a682d0cd1a09237646e8d049a9712dc25e8dc69a8325540ca8f2299a333442b48cca847318cc11c966c997f12dc65f4d338caa2362626c4b1189934ae01783d69a23294414d8a9c98b712f462d4b7596ea3442686c4bb097a33de2588da698df12ec25e8dae98c312f45664c4784e629e2621c63f0c82310241dc4bb188e15cc25e8db0839f380c0e74831907620c261cd02b1f463aec8804c378cea19c45484c2d985a44a2618c4bb188d30be58e9128985b1854320863d187230c48328c58963b18f458e41b38366130c7064c2b954a15a45534c29896e12f46164c1f897612f46da4bd7897633da5c1c4bb096e30da5c0c4bd096e2b2a410c32d10412dd65ba8b628373101c0dc4b7598de02e468646cb8d96416469547d983be1f62563c4bf1251272625d84bd18511c5625d8ac68ae312f4568413d897612dc56e41338266350c2b88a4d027a2ac425e89c9157e2dd477c86330cfe1cf454c885d150104f62b2902104e604cc2b8871506e62e0431e813d1df229346a68abe970304f477c8c1f17024c525b5c4bd159d2c7631f8641188526562e585bd17ad15c62b8813304e62c7453a8a5b151e25bc55347158266225228bcd330b7e2daa099c1330e2a09cc32e81ff06e630bc38a89950a2e3be41399693225126561398565132a30aa424cef9109244a25bacc6116ea16f45c14c618b7e172c6a54c2f897a2ac2615c71504e601de32e8076981312f42588dc091db1354476498195a6260452f46d98db23372476c8ed0d251c5638a8d54942b555c7a383ab23ad1c5613985650e2a26564ca8f9c926b12f42588c2a91d72da4695824f18ed1c5609980950aca23ac3f284790aee24d432086630ffa1c546048d411b9a44a425e8a151e5e374a604c7351a6227765b48d2b017231da49ac57704e615946048c6113ba18ec0eb8c2f126a3c2262dc4b11b7d30be1398577167e316c2df8c2f097a5992475c57714b223ac58a8b070b7e19043389576826704cc6ab8ab2826704cc6ab85171df209cc53486412cd9355e0998d5584e615e45558a5f14f22c944b78a92970b31f47e345178a2e366c2df8b84939309cc53445178b7217145c141338a2e272404a901d0a6e09cc54e8ae714da04cc54249c984e6145c04a901d124e198c3fe87850976272463ec61b08b527267e3926b14a616fc57849958c0a4aa44ca4335856a0cd24cac60327ee15724b7c24f10b1145e32e84210a2e02547ba48eb84e629ca28bc9950a6e25bc139865d00ee15dc4e4813314e509ce63e88eb04e6195c28b8095056e32261128227089e14c43184c7d8a2e32246a18c7d04e5322e2988b7e929b0cec4a648eb9916350c47582730a2e15941f186571f66123a6a9d4e3026133f611f830099d314342ad4c8b812a145c13986570aca322c1128feb056e33a40178c9119f9351e53f81831541322e28b809504e640746458cfd8cba1212222c4451a8d2db667e8a4f0b7a2db26a8c3392b6531fe1b88c7e99ff33fc2e58b6e911b22342504d4d8b7e44a2222c5b90b8a2f5a139c2731a86111428b850d0cb202542b283710ab608fc63f492b9ffe12fcb454445888a09cc6a144458a2e159428686590a6a089415b8095044e236422285790f363be45598a4d156e171482d44458a2e159428686590a6a089415b8095044e23641398b01165a2b8c25d844508b61e0c90c8d4d15e624ac5494ac7897a2b1a6a6ca990af22aaa6a3ce530b7e2f626a1cd430cba11226a1c5790ae22c7a648c30b10ce3522646d58d14c53226286954698ff14341bc8b7a97d73da4281489fa872140a139c5650c0632242188517082a09cc44f8c8d0cde18cc6a68ab1130229325c0cd930b7e2e0244fc56506e2025432c8f9d0a1a014c5f5430785ce500a148c7ad07560e9c44f8ee084e7145c2b28d432c1a159430285170aca32442888d43294e32241838feb04e6523c646866f0c660a446a382ff0c061054a198d4d094e31fa6a6c6330ae2296c4c08ace9a8f) (ReplayFast.packedGroup 6 0x246e2e285c91ca10b8ea8382e31236130470f4a3d8b8a172451e427784ee437a6c5cadd09862b6a6c4c5330b192ece8ff8bb31ecd361e689803c9b0b11a4b184d6596ea2c9a443c053110d35668b383a922c5251e4a3816102be408a45dcac3157a2ac445d8ac09a97352c0ae800320f6098c8384d4b9f2e435413190da9a673c8479e82611e6d346658c8b0314c22b545938971812e0edc4b84d15805e0e02689cd13082e10745694d13961a10645654d0b9a0a2ae2683d63f1df52e96275850289b350fc26c8fa6946f270c5d28a7a941b28344fe841b1409286e25e906e9427286c51b8419142516de92a85b687730ee47d34d05898a2b1267cd67d2c91325e64b8f2699ef36ec6ef84cb1b852d969828be689a72d942694a1b882e107450d4cd599aa14ec29e91dc99ab463429c919699933f949e94cc19f4e59242c64cbf98ee023c1dc8f451a6257d249fc3b918ed00d601a893e992f46341d4919098ef16c42d980911e8931260288d528f7b142c15a87bc97c301441c04adf96122b7c66a8b22979f14cc44342d7a39e439c16b919297932c7433047118c9a1c42443cf290701007e017801f026101ceaf98072908f0d9c92c86f2836b211c44381b51b0d2efe01c803700052d9629f8b649773270c57a8a7b176a04ec87a4bb595ea0e445904bb38752481250aca151e9647941d491da975f17442e78e16975b4f5480f4ba582762bd25cfd3a7170b3bbc3494b7595aa0edc5814b678f0a55c25b2cd951b452d8e1278ba896af034497a4b53a3ba465c29e91ea962b0144343802f026128d631b87f50f76149430e903689a7134c6cf49cba1d643942f990d8875f0e441d7497badce33da4b8c5bb203125be25e84b117191e3e25e84b11929165e25882368a9312f42588cf888bf12c4683432ba01a12c44b84329830638a216fc4b115f10966a668359205103a60748a7704b20b7c07484bb14d90b7e5b182de864b12c462442df826603a412c867d0ce22d9a12cc0e9026619c4add85bf148d03a607482df064a09641b98596864b0b7c12c8373064a03a457086410266197c3fe87850e6a2a441948af084b3152412c80e9065611e432081330cbe1ff43c28ae108be2b422a4c32b04b203a423c86410266197c3fe8785172a13e65d2962717650cae16f80e90656352c1b984bb1ac90cae074864102660c9432f87fd100e1cd43a8832b1f0213e46608bc906421e3c90644f983be3c8c54842df81d2190412c81330c660c9432f87fd100e1cd43a884f905be2f3c2a48cc9064248341b5878f84ca0d2a2a4c4bb08f237b216fc0e909f20c9412c82df0a9211e42cbc4bb15c10b7e32081330cbe201c3a887fd0e6a17246e690a716ae10c4190895505be0d340c18be103a258745df454981d204cc1958f8089f30c940748b150c8204cc32f88070ea21ff439a854909f23f2425b8cc08a9304cc2e48bc916ae077c4bd44f98c8204cc32f88070ea21ff439a8c772a550cae33a8a90864b03a4554431d8cbe1ff43ff87b706490496127812485ab060c76340e981d20c7416a84bb14a225bc54240e9863a190416a81330cbe1ff43c2873501d2272c2df85b90b2e2ed4a5a8a3516b103a6074831d0c820b54099865f100e1d443fe87850e6a19c4195843105be3e042df8a5109f22d741948bb889f316fc320865f0ffa1cd4524832112aa15240c184431f1e2eb2195c1330ce21e3c7c04329946a52d2074c31d0c820b54099865f0ffa1cd40748d41194503a6320865f100a1ebc3fe86ed0ce21984b6c85bf16ca2d4c0ef961b28ba3c8cacf8f0909f20fe4457832b065203a49574b538b7e2ebc5a984430a912d965a78f25173d152632086330a912d7e2868d3293d30aec15c836f06ee00ca3c7c6410266197c3fe86330b7e16f48cf8b8b169a110c2a4c8590b36154a28bd4bf0d290c7612c8479063911d62de8b4c863b0c741b982d508ea0b5409986711f02190432f88070ea21ff439a86331b125b9c7e48c9688eb16fc2de914b1e4a2d3218ec2d502660c7423a85bf178e3c945aa44758ce23e0465f86710c6625bc1908961178d0b56320854905aa2d8c099865f0ffa2e144f442d58c82345423a81330cbe1ff439a82d5076a2dd428b8d1916c9145e3c28e6a85ab1904099865f0ffa19c416a8b650b7e341216ac6410266197c3fd878f10061f143388a9d0976198409985bf0a2e0b545af44759b16345468581330c82197c3fe867108e9237668988dc9a2b15245b1c47904b115263388641026618cc32f87fd1ab2152449c8d150cc216fc3568b628a9336042a48671026619826c0c37319f515261b985489ab3190433881331ab21b2c3304d59a0e635626a3c6711b01346663880b91a3134c61b78d4919c9347622695a30761272e32086710cc10c5e2df85bd1395096618b8a77062e26fc18b8259062e2aa212cc13304b22a4263bca5d1d122a4218bc3171a3a04cc33287fd0ce218cc52385bf2dce31dc1b98a6a9a3b04cc33287fd0f6e564c5394c77a19a29b25b3cd8914e127be0ec8b6693d319c44eed0cd153923ae76d8a82863b1904839431782660c5c18e88eb0c82197c3fe86332dce19c412c8a490b7e4334542837315050c7609986410cbe27743fe8735135a292c2df831d1b0a2a7218eca7f056a02e4127831d155e06044f78d4693bb)) (q (ReplayFast.packedGroup 6 0x19cc33a861b196632546e78ca0908321047c3884296ef4d245c2881c91d3549c78c89031f0e23a24fcccbb1876379c6f08df51bde329c4e4843308170ad439e840a939330ec6fd8ba910ba329a4ccd5cf1331092e1258690829f053c4fc41479b2a372c0f681d7028d142626a8f6916ee14242508d2b284922fe45f851b139218942d84a3980063ad40ae8f88943b2dc46078d011a2e31ec2a48d21066a34e24eac7ad075624920a7cdcb13aa28740a78a38948b13545224c099cba37746348e1d17c6302471a833519b532960f6863513ea3a52651c6272cdd31c633a867119ad2916638947490ef4acc34847658eca21da4f6c33d0d21277e4f68a4513aa277c4fc887f1481324e7778155037a426236ec18b0376071c84c469784ae49d406680d10dba1a5a5c2c67f26921d443d38b5b06422d12349cb7116b627545a283891785145e9d48b84838b062c0e281c70d250fd628b84a2852b49d414a833d00620fd262cc5cb0b8a37721e7c3cf0b5d30d69f2868e94273b5c81f8f0502ba42d2506ca13141925ee31986610cbe31bc25d897b0ff9028e01d80a280e740247659005075201ca616c04d20a11ece99f87b297db18a42d788ed2d421a3a5ecd6a10d292f5632b93d8892f111c24b4bcb864e152247cc8f917a92f060b88502866f0cdc28d86090c4a57c42d84bbd886210b45d585b10c4a1a449d7868e9757499c93a80cd114b138c34a43378a360cdc4524ba79e8a2e9c318803124992e9e7a280331747403c2d74b4fa01a37b2405c80b0ff6486440186ab09762d3a5cec5c10b922f62405c4bb1c02088c4058ca4969f088c48b8b4f1746532c5d54329865217145de483b8b8217240c18bc08c7b12ec2588b9c8b0f03a4319858710760f945c1867d11a22d6431e86630ffa201c3ff87350ea22e9c5e38c5d0e062cfa5e3c859064225541a58265177b060c5de4ba78b8217245d3820317812e0e074883b07ca2e0cb708d5d08be484c79187fd0e6a2f2a5c1c63d225120ee5c8883b18592dbe61a8bed092f060c24b4b59970617042e48b588d471a8c31e866322521ff44688b6f178e3c9462c46a38d461994add87fd11a22dbc5c14c638ce619d465988c72d9a32d2620cb1d0b0e24e631986630ffa1e5c49c8de30fae23445b78bc717063c9462592a3188124e639a80e90c6624e43eb88d116de2e0c62c855192aa15449064b8396aa17146654939994624e46a08b828b0f197433a86a30b0e3aaa463c6750ce6333c5a88c73118e32c25e3ce3b0b8a2f1a4b7cdc512de33ea351c6a319a1272630286032be200c419b496f92de30243c789c91269316659f85c518b92f5e32e857703fd272619087ea90772f5c41d89c90cca1ff439a8d41097612f46494bcb832a25521f2c4d507ca3d946924b6f8b8241bc4e98b591e462d0a31ec63d0c823164308863d0c82513463149d383be2f2a4e7c9cf13a5234646885c50b9234b2468cb6f0b822da2432c2990c09212e432884b11a1154612681810aa12f566e985cb17a937de84b8ee498a331446ef8dc91a0237ce33789609be318d4b624ded9e8a2df2664c50f042e33225fbc29b122e4c7ca2985d717ed37a686687489bb312fc72a4dcf9dee02725f2c65f0ffa198483785c117c902e60748d39181e2dc405c8c7a9b8f37ec5d48ca7187621746874dc198121e3c4b7893510f21522356c86b05e61ab446b4dbf88d22c52683c3850b5d31466198d01065a377a1dec3bd02ba3ada4b5c4b112d6348c65e832118a125ae683832d066225aa683d32d18091e5628a87949237246c5f185c117a5251e4a38d071dc936c67aa915d02c2423a496cc71125936be91b8602969b06d45a64dab830e047a66fc95f05a12fae9d1807b17d51bf637e834498d720c446b88e71ad221dc89a922297d710d43054bcb8b9217045e54b4da11a456c0c89126947b03a45f380e91cbe337c69f885d18d504d69ec813506f5273e51e85c1139d1bf647388311b2621ac6b48b4d05e6141c37e495786f2255a1edc35d127a0f6c5f583dc9b4f14043664da38cc2117c6ae88592dc135b6666824f17a504d61c08625026933166438ee680e700ec0394c9d868a0bcc1a488309743288c5d04c71a15a59d46b6883698af32746808c33173221746ec4befa3f247cc1d58f5696c737ec5b18ca68447368c6f98df0843b14ec29c9198800b0874002822290cb3314694832118ad0bce43282f306622fbc6384da39c0237dc6fe4d8f8cde492a0d9c1b31b1d123624683ad2bd23d625c6c66f0ce631425c4cb8d0b8e17245c44c019eaa47dc1d491f097433d4c8f783a923e92e365d085cb1b552d3625d886a966f12ec2588de688bf12ec22f486b90d63004193832d17d90f4e33786751cfa327c04b8b5c84a7172447c85c7169a2cdc5c7825317190b8e17184e1224e42340cb8ffc879b0db41e996e3079a20da480c5c9120136860ec81d71a4d366e51c81df13f1365664e8c331b860e246804d93906215ac4734c1d874a0e140688c1c80c73f9403143d3805e0f4a6c8d1470bf245622dbc4e52b9616da65dc6730cea32ea659c6730cea32ca667c6730cea32e21e9c3d32dc52f468a484a2972f19d46674b91972e17142e185c117212e5e5cb8bd10b96373a5cbc5c70b922e5a0d9c1b31c5e130470b4d8f8366390a4e9ca3d13a5) (q (ReplayFast.packedGroup 6 0x12fc002865f08be23743fe87850f2e116c2498ada800b197c3fe88070f0a1d441a580051b4619cc33a861b0cf2116c650400581d2164c4418073000a1bfc2e64073910609b400180730082400414582210bca1d9c37d44f1a90e10bcb24416f82de13c465d891b0c7a42444cd8aad00d224dc595891b083a1a8c3ec934717a51a8e31a81df16ed18f6278816f040e11e42058aad166e30fc48d8cbb0cfe1cf438644f182de18f4100c937163a318c19480e91076058c32f87fd0e6a16241548c1d040213c433096df20a63132278c67d0d450ca646896dd0cc1080658e865f100e1d4440186ab0ffa1cd419486612dbe414c6aa84f1053608048e1483b972225bc330463d963a081c0b789370b120aa423c863d1bca333c41d88d1185d20ee6678de50cbe19843fe880716b21cd43a8885d0b9220ec4aa8b4290bb2f1c62e463d8c66197c3fe863d12ee117c46887d68c7b197c3fe87350652217431e86610ce619d45a8485d85363a945c1432996b2170419485c512aa2cfa30ccb1d1a1a197c33087fd0ce6186433a8cb30f6e027464a47cb961e2b945308a950d4a18dc2e289a087eb03a428785af0766350c58e865f0ffa1e5c1fa8af31602482c58643f5963a378c32f87fd100e1e5c3a888c70cc2171452b8a5514a64a8c5244061964e2c845308a950d4a01820b7c2c9040e0fd44eb80e91192375c848816f06e61ce4833903682df0fd44eb80e92122375c4648855143a30240b787390c6e19fc3fb8b770e7a1f2c658885d16ea223a42ec1df1c8905be1bc858f0a6a18ac3129027038a05bc08f442f852a2f621fac2a913ae03a423c83f50b1e14d41ca862b0c4a1a5c5e181c502de047c6728ce70116004a1fac9d701d211e439c8637166e375c4648a1d0cfe203c39e878b10ba315a103c9c9040e0c4c168842f07e91426144893e885f121c26a842f051214248198cab13bf509465145098ab22914242442f89aa0bd425082d90ab2142441b842f2c390fd618982d11392081c1fa84870512054c26a925f07ca277a1fac48706260b444e4820705ea1354b3794c107ea277e07489df21825874b408ed887eb0c4c16889c9040e0bd426a83f52c91224e8d7908921d246547a5889323a12726046808b016e03040f4831311e5267662c8b990b862f8a4cdccbb1c1e38942238c551c82330c71e864b056a559a4aec5c50b86293a103c207090d14761e7828918da257428e8bbd003a163465f451d8c1253ec0298c76879f089428796490a3a0f3c5d5495d8a360cdc3128ef08dbb0dc46364207840e0c4c1688c6d06e21212103c485040e0c4c16886dd12ba0a240a980e903fe35ec2c683a117712576074831305a208941138d4906e6113c03e90110a662574280899b2baa23ca4cdced9138525763058d83257e257236ec0e906260b4415486dd126e162435291bc8dbb08941138d4906e6113c64986dd023d081e10384848a3b0cdc5de85b122d2499a103c31305a2081c312850f0a3a0a2466f420786260b4410382b106260b441138d49089e14cc1b98631117e324c36e9610840f0c4c168801d005a081c63b498d8aea28d2172ce5117a6309471e8d2f199a317c0ef82e4929b31c4407878b24d632b21c4ccd714ee29041c48e3090f319cc33a89e6885710ac1f84739994e30ec6878ba91bfe2d8c43c40ff9a5e267439c80fe91d358146d248858cae2532436c3dd180d092e15c824b1ab5207651d8c3f18e201ac6538c3b1a1e2d8c5c243dda4a60f7481980d12151092e12588e88fb331cc697457b997601ac3f9857b101d1eee65d87f50cfe1eec39e881c8a4730fc48d87f50f76148c6978d35110a34f2291cc3f12361fd43dd898d0cfe1cf4436899b0fb2396470e8c69296e192415a85228fb322146328bdb1c820c8414d87d89337317c2a888fc931b334c666888519b521b66538c3b0aa227222bdc7870f3a15ec4cd898d1c1221b4712499b9bc2379c9518dea8af7329c656886d1985102e65d8e591c3a336c6ff8e5118d215ec221840a8e1b32c459b8cbb1c961c3240ec57b103a487c697481d933632c22bdccdb103a31a42bd8e34933722143864933926e2cdc61f8cbb0fea1fcc33f87bb0f0e1cf44998d1724d6343a499ccb1296e1c366668c5f133638aa1c5c4d502e2140c1f5946b071510ce4998121166e52445b7843319761fcc33f87870e7a371c833845c886752444998b6f02422cdc65d84331a2e1c346874b6f8c6e329c6fa8de11bce357c1c881831d0d10ce59b8cbb0fe6203c33f87870f3a1cf4a43964907660934627843308ba54045b74bc3966e2d145ad8b7117522edc5e1832124d6060c7c94c359a1e1e6469046c98d9230d2495c92b20bd332e7da8630982b0e2c1eb9235019e522c25149fb9bc237d41c88d5e9087186442147898132287460a89f920ce11743c487830f764be462b89fb196132d6313838b22fe3f9261acc350d2132c66698e2d13363192639cccd0642317a07fce4d1ca2392461280fe8547077c15148fd9a5e39346668c5f11fa2f4a612cd6d1c9921764e496271c322174622499d933a317a496c44d125921765db885d195930566e88e4d199a317c7158bd3066a38424cece4d199a21745e949778ce619d4639494f984a403c60a414f83da053a42ac99d120623344a7885512ed2e167d787f69087) (ReplayFast.packedGroup 6 0xa8a17ac207026a001409082f5133a0e2e2bd863715c90bd610380e90a1e3d8c2d742d9840e04d424142a38b1e5292103c005026a04b42434135840e001415184d5026a11a42428bc108620dea151c135000a0a8c0968207024207fc2c69021117e03a43c44135800a0a8c09682070926001410382a3025a04ac09a42a3800a081c6df42218026217a103c0050442081c1c582a305b210c45e083c127ea182216cc2a301d200141108207071604b46eb8432854700141038221059e0e2c0938ce7025a04ac09096db174e519431c8cf90b1e332421887db049a2f041d984bf054630d459b8ae508c21e643c192f9189d0a8e66380470f0a1e5c2308adb150a125c56c4207800a0884093812d0256081c2f28f61196a35aa110c2d91b0a0012103c50f0ab21f6c21785b084030b2c002417d96b619d442e40fd9c7a077c6974061946e298454a824f21ad011e25884bb15b50016103800505a205f403080fd040201cc144851d1fb6142426f804702ae05fc855886125021822100cc3f0432162449b82011882246c03587bb1d56148a100c9370b1208045728b2b15aa2c8458c856715e908066d48b91163a3aac33040fd851203f492f858d0df61134b7183eb0c0503f6144821924be03f422696e307960fb207ec201155a246c65d85cc80c305f400282d100c203f4039850f079e525439840fd80c20014168822502fa081c1b9837104423f4c22f94750f7a14cc39c86030c0a03f460d42218a1e16c412b8533109d01860be800505a208841b982a304320184556949709e10a8e074949707e908860be847f000a05f41688219191618e411083b3290e0fb2110c221133a2c3c56a8aad05462b0a110c633044210dc6c38848844319dc33e895d1176344c4c0417d800a0b44103817d051231b417a83e50862088465589df2c390886218822107ba11e436d43e5840e0014168817d05ea31b414483e509aa15647e9946b2dc50f96103800505a205f431e82f584320bd42c383e507d9161e10c84790b0e246c49942f584320bd423c861901d203fc04c8c71172224dc92b46199ec2135414485af07a232ac313966f284a062405d94b885eb2e4449b821908f21864499417d800a0b44103817d05ea0cde21885330c050bd680883372a92135417a8559094203a4aec83850dfd0cde2f28479044a143c19b9649005e215c1158695017a03348b492dd02ae13fc0bf417d800a0b4410c817d07db03a4030c061165505f610384790a1e521c0be83e51ec505f600294870766081c23c817d07da09b42c78d4321123fe4213819703ca062c892417da90e143c10384791ec505be16a8aac800b081c002870d02fa05bc14980e91af613765938b0f163212dc4c7416f82fa05bc10380050e1a137425a485d968a2d6c5b88f91179920ee82186c10c1112d66d484b50e0f2c6457a8a9515aa2b94221867520c912d658e87070cc6201440387af0ea220ec6158a9b154a12d454e483bac36077c25f8e6d06991c1e5838acb15ba4e8438347db8b6616bc31286c889bb24b47ed858d09ba1f6630286030f9703f421c417d82de081c0be80048f7b50cc25384a509be5a3a39cc8610c051cc62879649290e08ac1e8868c82fb1c340be83730dc70a4c039c0e9186e2c9c5568a6100d616fc039417d8e1a05f45878aad14f6298454a8ad503be19d419085cb0e6625841a681810c6e1d3c57287af13160ec20bec0e9163a143cb2494872cfa1b241e8817d04561a3605e843922d108ae8bf825682fb521c1d99649049a560c2908fdb02f605f416484bf03621a34a3285650cbe1ff440287730f5e08ac6c08a9b19ea292a115c88318722494357961b00760a1c0648859151505be10380050e1a05bc0ce80e91bae08aa0cec19d123608aa0cec19d126e2c7432f88050f5e1ff43db858905521b8c49c86751d4a2a4c53f829b14911b8e1e5893728ea07fc25f85af0a0a1b8c25b961b0e622aaa371cb0d0dc62c1a0cecb91033a08ae5878b19155a2a5435287da833b24dc58e8589172205ec0ff84372b06344c756900722ce0674894416f840e0014386816f01d208ac1b98710845703a45878aad0d4a2b0c689822a8e232ab43e58b2a8e1b156438684d5127a305a386c17b2c391bfe5938a61152a2b545618bb5049e025c7f0449381d203fc39c8c7116562c8425d8e4a82df0b244eb400582de001424986fa8b9b2c0c5878b1915ea18d42e646fb8b1a181430195db257e03f49f088a48d47179414ac51b0c4a16c42d782950d2a1044b3084e3006219e60668256892700140b7849302de001431ec2210bcb03a419aca61160612c419a42218442124e2c690208443163445f4005800a088407488c909260dcc2788d211a1e303c69a8d1718f6349c6798d390c6e1ef22e6c4c1127513c65818b0f15ea130416a4493800a088422f433596062c9c57a8a7b152a0cd456a445f81d2388a110d649290e3384217400582de081c002822106e62cdc0bd9033097e0b546878c0f1a6a345c3888cf285ab2c0c5728a7b12fe2a52136cb0315ca0b5454a4221840e05bc00284f108f2298459b8a1d219e32ec039cb2715ca29ec54a824f0c6e2e12002c5210bd6056434080e9163a143cb249487049a0ecc1c2847909e20f7c2189021059245a4304856504ae0a6494092bf11aa50b40fa90330316)))) (q (q (ReplayFast.packedGroup 6 0x9441548591044203241eb8005064604b415b8255024e195c1ac87b287db001415b80c906160f5c19183db82ce4112128c65722e614343d983ed28063f2c12891430e262d7a1ebc00507ae0f6c3f395b287b7001406483d707b60c8c096840a87b70c8c096865707b60be434843db86160adc4ac85e91eda570a108c211204e030c12243d7800a195c15b80c906160c140b3800507ae102c064800506460f6c63683d70616195c433842b88ae501a1edc3d7000a0f6c205cfcb08fd0f9681388d887b7001415b865701920c2c433832307ae14c43d943d7800a0324191805307ae001406483230cae118c9dd43d7800a032415b83230cae322a110c09504410c5e18b89be879f140430540c9819212121b6cf7b0fc9032600283cf01920adc094812f07ae0b2c35f8487000a195c1b6954b0066118c10743d7819204bc0948005079e354432b82b707ae253c1f295972ada236c19d83db047e238c92c80b709c60a9c1fac4fb0c110f9606480050cae35441ed824508ca083a1edc005056e195c0648129059650721ebc12f02522d3c28d43cf890a121c00282b70cae03242328631055204bc09483cf0a2a42548b98c1310ee08a421085910443022c11043cf819204a40028c8302a2119432b82b7059617a21e4c0270056115a19cc1e90026251c41f40c9890a118c06442e9acc65b8c0c480cf07ad0b5606984e3054e031448442ad8b1a1812143ca5114a6269c37c8a6081a702ec89140c9890e03240028657280e523406982e92b65034e06480d3050e0f8c9e0855c850f001432b82b7267e44ec0648069190618c41e78d7b29220a1c93b851f1282054401493bd2cde0c2443683db0672429c21582d5041618cc33289470ffa26ac73289b6850f001432b8f61050e0f9415442878c0a0a1c0098d3304164d5c84b8d5902c221e44dd89c3136e2704258944c850f296452f8a5514b629847ad84b11c95034e0028657056e4cfc64185650b1a16443ca908707c655b4acb8fcb063e494c1e488c90c120a64aff82a701de10ac06980731a31034e0698c5b0b2e41cc2b840d39b9a0ab45528a4b15362a844b88aa88193001415b86570c62144c8b989e1090e00147e58005056e195c3188531090a001415b83f50cae18c4288850f1906062c205886d2b0644ec1e783790192009c05b80952bfe054441789470026269a064c0050cae0adc46286310a22143c43695831aa25234641818b0a420b4c81380d3023e10d4175860b281e30e4357892511060a1c5df80c8881723241e782d5090a04cc154837317ba560c0098edb149d0fd600282b70cae14b431843edab2e1264a1f43e5a042146a1e7c005079e0f942268fcb09050f9600283cf0cae1a5c016803108c6115a1eec46309090f3e32b969d2b650f0656a809714c10e2e6e88e2b076e39321c4c127025600ca17acc8724910b964d9823b15390b665668b072c122bb2125cc7b12c2330a103caf5227a2b920b7ce3d18be38ac0c180ff1a5d01ce25e84b11b8501ae3168762800b092c002865500e6565cab686c91e320e6c7d3901d01d205bc40e806b1402159461f80e911fa28ec6388a3482df565c32a86c91f4e03a425f84d502dd01ce12582d9040e01ca151c5c50b822962125c24b05460b94002956d1e324074acb865507360bd4500856509b90bd623c80050caa565c26a81c505460c4c5cf8a95160628dc0c190ae85cb0b6412582a3000a1954172844d068e0bd219ad00d0a1a255c5be42f58552375c6388a6116562c3c5938a95155a1a94561841d049e3a7c73142e585b2092c1518dd718e20cd455683730b990b660028655049621dc1518cab038a0b561548a61164e2a543528b03049e060c88842a381d2092e00286550d923e9a103c0050caa133c2c89487040349547de40ff83be1cca030cafb151a2bb43708b06800b00143178201054601841258005040e080415180610df618bc07f824b878e58546a6807281ff03a4172863518e228ec8488b031336203c3ce8a9525462bd2030c2a301d20804002862911da0184aa580db1ab640cc55684bf05a9018600282bb11da0634151820701d228ec1548589126e03fc5568b030c6a298403089f908162cdc14d894d0306446a030c00511da081c15180e9155a24dc2c482b904ba08041258121025a4e440308388849718a406d824a8403001431482a304021cfc15d862f106e5b8a100c2010d450a8e6ba8004840f001410382c505760ae431686290c5e14d41bb836f1fca3f8c92c858f011a0304aa584a70e11081e10080051aea081a149c35d1fa5051e07481471439081e03980e912ae403442a4201800a080447685e4840318b45f64135adb6255a025cbb7012e36ea002c1350096081c371820704020014090813500960a4c5988b0f152a58cc572429381d20a4c25a42958b92172c6db4201840e012c09a8005040201cc14987308403048438880e90a1e525458e8da9029e198c89487fd0cea186c3c2845d1509053e4ae8a5f0b962b4a025c04b026a11fa0a3c0e909e1012e1008135000a04b402583730df5012e090804b052a03a450e8693219e051c0a74201826a08040028121040e0a8c49b8c3f05b2310448d857a85b330fc6f18b9110862f242bd42a3840e04d4002812105b204ac09382f5054603a46eb838a85475b6c0b18ba71a92) (q (ReplayFast.packedGroup 6 0x142c2ee95030b4a46149bb91c8852b1974a32858f03fe0dcc2fb820701721974064829504de1c1417184bd15350b8e337832711d50b665e5878e852b4c4c3fe87350a5212fcb24824d052a0ec40c0831b14fe08ec4d54295a90e08ac30495db2b7109be9b685cb15060c9c54d424b8cb214345bf420786e602e4103422ba466521a103c65d01922a5c56b8c8d0cea3b6a0ffc65d03fe00bc074850f06e602e411593130ffa1cd43c280e914ca16c4a4a824d0496445c103831a84972a140ba8a88845702e432e81ff005e0dcc32e80c9155e298c53e8a9715ce12ec32086750642198420f826510b1081e0c18a6e83ff5b6c074419d8b92293a0b7cc990b962d52097c761025d03f66bf8c9b08e902e62b29465026500be05c81ff005e0264383402f83fe067405c802f05760acc06480fd1b9611e410340fd8192235c5989447071a081c23c822b0c6a317c6668d2f02de03f437a422b8cfe4b94125873d097e541c3808318840f235c19f8153062628dc86f4201abe259220ffc0b903fe00bc3168201019202641c68206842736cc04b8ba8840303241c6867b219e16bc1d98ad5026e29820ffc957005d067605c817d81922cba04ed3130ffa1e1433e8b89013a187422e40b9817201841bd41478e2a1c1209ac56509b104be52c85cb1599018605c8061019200bc15c862d0c5203a423c81ff025e051c49381350cde2e0416c85770e09051e1008e38826b23e43e1826f152d04be0748927048e16dc6bd812f026a2e043824135867e35a40ff858d1af647c48cd865f0fd215043fe8b13159e1dc4584412f91f2308c3e182930cc102e601780b901920aec15c862d0c5e03a4a3285650b5e0ecc09780e90d5a14a425f9649033a08ac0668189094504be4938c1f191a051a05cc13501d101860748061005e02e416382b90c5a16bc18980c9067e0aec0a98629227649547de82470b1a0bd46bd8892817303a4030802f0626032419f862d0b5e10842c8925523a21c646354061805e03a409a8484805f01840179268813b197c75887fd052a1edc5d8809d171500be030801b014200bc01680c902521144168831308f20dfc05c817d1f3a196c17b86310a1e097437f40b981920b441898479124e03a4331850f28ca1ff431885650e6a196c7ce94870766053c0a38d811852414c6c6406180c204bc10982e905f204ac1bd80c911ae0cfc1c680991f3a0b8c15486a5133a3a8c33f873d147a48bc05c42f980a204c2174c213025e018424280e902560b8e8bf8fe5287d0b562588b04842711a4097c061025e084c1bd42938cea2a5a129c60504a3213c2a3421381920cfc7ce82a92b061ab41e9821301321a944ce8ea3245e343c89e8d1684270324ac1833f0d5a0f4c83585650c66249c32f87fd04261c543eb42139f3a053a0e7c57316590676b24948704ae0344adc412f85a20c4c03080c9025e11e422695832dc606740be8f9d05263e9c9de851507a21a3412b417d91ae0cfc15486a5133a3a8c7f48c51012e05f20cec2d106260184097844d2dc60ecc1e680c908f2249c33187fb243206740ff837f039e084c61487c30eae256a109c1472cca26120e7d3bd01d235a447c929f1f4e12fc12b80cd183106767ce8ceb029e2e040a3c6630ffa1dcc33096650cea2d747f68c9e825f032419f82d10626063409788d708f2560c171412f85a20c4c06480e9025e051c49a878f0a923e9c1268858828f249cab48479225235a447c8253039e206a097c0e90192249cab48f9d19d633e41bc8cc9049a053c6e0866080c3051c064865b00c204bc1c180c90cb601840a3812f22fe01441f2412f825e2df47a2894e828f0184168814706f6018416881470192196c0ce80e922fe097417b95830dfd067606482d10cb6560c28786310b5e0bdc24f833f062605ec64e86ae828f0c4c064865b08f22df4226933f2dc60ba41e885ad0a1e067466087d880c30184064865b028e121409585e51e8a0be20a3c061025e032432d85e51e8a11943184061831a032416a806105aa032432d821304a2051a109c2d504260dc41bc8033223e33e422f421385aa0634064821300c30cfcac1806111ae0b8a030d56900c2094c5c0946c85eb16349de884f04ad084e064865b05ea032432d837106f200cc231821285ab0cd416a837a866b032432d82d504a2179217cc6311746115a17ac25122fe097216ad47f05a1094628787b28443292c2df8aa881930f5c002865704a20bd411080c907ae565c0028d51056e0c2c442865705aa08841eb80c9076a094463680050512195c23c842a84a3088406483d7076a001415b8323025a09545ea4221800a195c1eb822104a20bd620583350dd1094611082510166001406482cf0616195cad9868f05f205fc27e82f484a30944002822107ae195c1ac8029003233a41144359800a032418582b704420f5c128865710ce156c28c895e84a308841eb8005056e09441ac802900320f248b9822886b316441eb8005056e0324185865710ce08846a483671df909461108251005200649f74251800a032411086dd0cae32442c8422187ae0014064832304aa049c154835907b608fc422825104421f82128c00501920c2c15b83d704aa0c8c096812704a216421edc00501920c2c19182b707b50d6600280c906160fb442282b707ae0954191812d024e) (ReplayFast.packedGroup 6 0x525431594852ce212fc0e3852906ce38fc42541638366148410d866f0cba001489a865f100e1d443fd92190b120184074833f02c6307418b832d28a622047808d67145647c420181ad01ca0f5c8cd83db173a225ca878f812302066c166908e862f086c18b865d000a06cc89a865f100e1d4440186ab028e19f46268bf700aa2d0210dc3170cde197400281b3226a14842c488d114ce0aa432f87fb243203a419f866112d6086c8df84b12542347a18bc06101d206cc32e8005292a18aca4284bf0a52141489a865f0ff648643fe87b7062e22040a3867d0a490c5e18f80e900c206cc32e8005292a18acb3894c10cb65944290858914ce5ad418984790df906ce0d9852117ad06ce1c185eb0cba0014074806103663e9c126831707a2093407485150a6e197400283b9064a358c32f87fd0e6a0f949068b5d2ad241ba1f2cb8d20de2d1a1dcc0e90b2619bc98987fd0ff6201440392190f5e1d441dc9453025e0cb44408f0104fe0d3420381ad0bc603943a283d3115e22c436743d3832a41ba1dcc66f05be41bc1dc43d1adba197400283d11a462dcc19286730e810f46b6e93130e0a1ff440285c90e6a1ebc1dc911716910c5e28a843122d21824940889f054d06ce1c1865d000a44d432f87fd07a606cc32e80051ac655a48378a6283670e0c1e983d10cba001489a865f062e201c3a887fb243214842c680e900c20cb44408f0128a60a640b195a507ae06cc32e8005067e0f6e8f8854123350f5e610824687a3197400291350cbe20143d783d107722d1a18bc65d000a0c5c52543d38a4219742c6902100c10e0e32e800501d201841e5943f226a0f4c1c180e900c20f2c32e943f000a44d432f87fb2432292c1e48a6287a70f2c290865d287e163460385c900aa2c8c3378e3f16110c5e2e48aaf062e2a8a1c1c0e900c20f2c290865d287e16346038005226a197c3fe878514ce0f445a08b35168e2cf46aa838303be2ce421f8915097e3e7a1e8c65d000a172453e831714e10f36ab48bf917fa2fc42e0863b1ac1086e5b98b490436145409743c99bb222021dccb3d16662cec261961a870703a42269485097e238429443679ad25734363432b830259c2192c64114f90c5e25b870485bf12dc1924195896e0b7a0b7c4b1096e2eea0a3d3130ffa19bc83787050b822d0a097d3130ffa1cd48b79116813b1134b6840618a420d9c1c18367005e0864074865d019204bc03090551baa014c1dc4061805e086498987fd0f6e14aa017c02f00c6051c566402f80c6051c630806104e6018c0a3865d019200bc3828e130c7e065433040618cba051c031809d18620cac030409d80c619740a380c9032a018c0a3802f188644a2017c02f0cba03242e5814700c62da447c863b028e09cc0318bb102de1bdc18b85f70646048404e43b5876609342da431d900e1d44432834a805f1974064833f00c6051c473802f11860676aff96f6832b19bc5cb41478cba032418e8ad7028e06542fb831d04e62a6c541897303ae26c20a3c31d032a067432e80c904e6051c6da8c1f193e19d44568dbc833b067418ec4bd032a171c139831c832b0d9c0ca83838aee2ac20cac367070629ac3208a9b0cbe201c3a887fd0e6a19740028ad70e0a56140ca87f115050e0e031812e86cf171c1b38577097a19740028a69158a19bc98a4367897a171c32e8705000a29f41498f8085b318cc33788cb065a48bc0e981db05b2205c13f84072a9d0c76319831d0c261844a9e43598a0e1ed21abc47d01910a3633a828c851712e44a941b9851606e219ac5751d5d06be0d78c52863719143b641858c8606120e7c1cf16350c6652c857314bd0ba6319870505d21f5a18bc905120223da17cd00d089a40a2103c4b9040d0bde7f2888c85eb17142e18b6085d319cc5e242078c66081c3fe865f0c2245e2103c785040d0b96068926e85c718ac4a2425b8cb20d5c12d834701a22762092c34102490b66319863b2a750a560e583b0850f1c1414995ba84df12fc94d4239ada6258a110c4bd07cd081e63e87d683ff118ca7840638cba03240ff82b700c61964286828706160c8c8b9933f02960e24b7681671879052e11f8713208a31e40a59478824b50b430440b9abb61822031c12500c607fc10380b904420a1c19181210cba032466c863326261ff43c2823904de1f5c09e8431178212fc29490cd11de2a72137c67d08c229442df8ae084731c5467142218cba032466c8ae714c62ca459185bf0976428a092c063040e049405c865d0192336431993130ffa1fec90c82210fae202c4ee4221a422088422294cb0b722a42092c65d0192298c54b8b29164604945964063840e02e411c850f040e07fc05c806304de0a1c1918295292e011a14ac12126261ff43fd87852432118454e8a85258212fc5e094951b150a1e32e8207090909be1f59486847319740648ae7164612ecaca87fd0f0a49ac57b406383fe1974064820701721c548bf926900c6095411c870504de0a1c2e582e52cae2b2211cc65d01922b9c54b89c5191a19d411c4207840e07fc125c2b70495081e10380b92626201c3a887fb24320a540ff83710bee0dcc17182d90e0a088407e95b703ae0c5a16ccb6b0ae21a142ee95031fa612fca3a82d885c7081c05c93130ff648643fe87cd06e6197406482a917ba163c3828b6b0ae2))) (q (ReplayFast.packedGroup 6 0xbcc4738d6913aa1d92148d147111215ca0f9c33f0c6207b40f9811f24ee06040c58593019a4afcb5188990522251c50988891b2615ce89f92d9226107ce0f683c503e515c69ab92372d0a4ad40a9818903da07ce0f981ed0a49159e189866b0c060b0a2acc4e1067e00845d045518a8e11dc18945478a8e12022a4d2bf29aa4a2a2a3c3130586063c335866905820dec2188931180e50241ca85030fa22544665451f831e0c4c161851f06f619ac81084808a3f0c4c222c477088914760f684e116990cd65608a99157a2fcc56242c3831e0b0c11194912276162c18982cb0a3a14ac0a9851f128e0cd228fc51f03d914ae00d8d14866b26cc15289b5137a26ec19a89c08a3f14ac19f85011bee147c600452b8c9e036a28ec2230b160c4c23b8ca503da147419f85231096008441888e71ad212dc0ec8e972d89148e0f6889922b9147665281ed1b5a251c4e789b9063226b2161c18f00d22b044d78a6915322af456281d7065a2fca152c4bb1365088e15282c3163d063e1898223031e19a4165851d059212042c294912276519429a9003204218ac9ab893d0a0249a40a983c50a4607cc292c9d5128d148e19f83450d5d14762c2847712ae0dc41bc837308c6322c3189465204e400c7e992b502aa505c28dd423023d14264e284c51369097692e8ee684470c4c335869b06260b2c335818f0a120b24a48913b072a0cfc12e852304462fbc010883110d60bcc0918e828447088c28e93630886146a291c33f0552134c1a28a4d230646cc13091c08a13524489d847706e614240f68899088a344caeb451f8042048c435451d844633641f384bb206d146e5d78af08a2f02f49f3450988ee0dcc21b44f3934e26b49a389c0888b11144d744dbacaa0d2207fca0301fe060c4f2434995822a6478d8a4c83e726bc4da834913790716533813b153d063e189913b031e071427d901e838b12041b98fe7086d063e189866b0c9e145c0c7848108c6255c1bc837308d207b405086310a1e409c08f912d030207140c3942303e6226414884451a264124787815d2175111655c8a6915322a048348ab483e712fc305829903e503fe4ed8a0513e203fc4f241f383da2e0444c8291147211140f98a9b012e292a222ca57012e2b2a148c9a9135a26ac07f89b8831f0c4c3358603031d0836492844507521eb20c7c31308ee0b2c0c783130c9e1a3c25f8a69135e2ad44948ab2831f0c4c335864f0a2e32ac0c78d31038a0aec1649561023d063e189864f08ee32ac06d866b0a2e2eb4934818f041a251c26d89ed017a027c14844db89b6407a106c879136a26dc4e089b11366111c10644f19dfe44841d4911c89c73fcc75f83a91fe9137e02b805d1e8513769ea868e852b189c14a44c3a31a100c8c944b584e61fa224fc58d1af6004a24cc58b0cd9125e32c84938b0219b2246ca5905362c5a241c4130a0511d61f387f288bf27044d3829b1359115e5728aad165e2a545908a612a3a2c9a109c9fb16c6084c7f04451897649f205cd23701721392194cad515ca2bd4530844319010c5e23d8477062e194c15b8c8905a1053615b865306ce053415b832887173334715838b184a060c88a42e38c4a0b8a106c4b904191116684910d1a123eb481a43af954e2a741d78a9e887f570c94543d38cae14b41e942f585ea33fa219d2bf2bb613aa1d0cbe304ea37721b2d3d5070a0e841b284a0885f19d40e3428b8b960a2a215c64326e5107e24691fc838f171431b880f0f26071a205c4c509e652c46fc43ed8bae4dd2155c2451eda0aaa1f3d2110b8a16e452e43e586de0ddc7ef43d78ca60f4e1bc846306e216620cec9030192269448e96ed064e067446643d1a82e12820b1c65902c50f3625b8b0e877319645bc414788ee403406280c10ca6051c271901e870758b4549412f856e04bc4ac4367856e0ba4194c2d105120c96a0e87e72a2e0c0c0668150863327044d5867513050a4e3378292862f0adc3298481029b05340948465041e5072174c3a3029b0534ae186d3283905361818301029a4f4216fc5c10b92297a026c653184e0bfa001c003009a09ac83642d989862bda16ac32705a90a56315862f2abd066eaf3829503350b563f18916859b15ac51a426f8b82263210dc3910c92506493e41c7a03e110c13741b391d2396a0cdc44d17a104c6098948c82df12c44db4163a08a0434a0e4147856e009c06096ed190904be3f3830480cb5bb42a6806480c33764294400580c2197429080e90b2600140d9812f0ae615a40e78c47155622744508147160212c416c85c90631051e32e852113c624da097c1c70cba001409781b30c6a55a40a381630c82197c3fe873502de170416a87d682df337436c895482c704bc32e800514f9051e32e8005155d04be0e3863b01d2058c28a865d000a06cc2908147025e2d64382896b1aae14a4a7384b10fd632e20a3c1c726261ff431d81b3028e05bc0cd8c4d0fd6291a0e3c0e902c61454a4a806082c719740028163036644d432f87fd0e6a03a40308aaf14fa071cab48be520a632f20e3c65f0ffa1cd42a88a968337197400281b3064e0f320b7c635180a30345f485c11cc9051e0d9814682c7058c337865d000a06cc89a865f0ffa0184290819b0652071c1968a2b07a6274c0b782e8838f06cc16f8146833719bc89a80e90796) (q (ReplayFast.packedGroup 6 0x143ca3283692b720d7407b84350956213c1d8902f030e352207bc93d28ca1024adc83690a1e02442558517266210e422683b101ee046c1a28205205a043c08a879f07ae0bbc0bf8486868b24f4a328369081256e428784ab068a0ec4112902d022a0d9a1a2c93d06ba102428794652b7212ac22683690762046c1ce855d087203dc99883452982196c1b684690cd211ec1b5436d87625304234866908f63b6428489b886d70b5c76c89a8823718c4104811b20590da6048850f06d20d14a0b884f1f550da620495b909ae4ad21b3c2c905fd0d3e5568a95064e2cba1a2c6910c9e032219ec58501910b066cb8da50bba367214fc05d01120ff43ac41f781ca09ac0eb829e807f07dc01f96ca855f032415782c1067a57bc2678311135226fc4d689ab138221fc4d3433d819219ac064815b05820b44317862d05760cf49458eed203e351420992550d410cf60648357135203fc4d642c181920b040ac864f003236b424080db22763b62160c1590192006423b8dad2276167a157c58306d90a46188801884c30c34a4642479f4e3732117c2731eb906d6099863b0cc1063e05e80bb067903fe16986670cd611dc07f81d100f2140406d93971ed20cfc035818f04ee3d048e690df003e04ec1ce8ab503370ea48e5418f85a601ac4da89ab13660a944e2819b0e920d3c14c89a72c4218244e040ff88ee199c07f89af136a26ac4d982a50cea063c4d381b51382160c10d89bc836b09bc0e389bb0b0226f20c7c63713560ad433a84430c9a27140da819b097e132c40f89b71e0208bc12691170e6e1cf43c387dd0cfe589c2828595031d08be31b89ab06420ad433a822f0302255439b873d0fba19fc28285950b6226fa117c6371356128c31585b1137e546c4d3419b836a132c4db86370886193439a878506d6154c88b96270a0a066a0dac63706420ad4221864d11024b944b28d6f103e26dc28287350f0a445cb13819b8b36063e4d89495137d03fe23b82d301fe0c7c190806b132e2a1c5638a8481ff11dc169866b031e36b407f85f515b103fe0eb812320824f2c07f418f85a60cfc0eb914c81ff0b4c0eb90b702762a1c56c961f06422ba436686e7067d013607f819b009a15fc0c78abd0a1e16c4a9281b5226d087e3a8821e809b013456180ff0aca01a45629313100e1d4454c821fab6e2a020dad157290e0e142a0914e831f2afc026818f026a2af42ee9156831f2afc07f857f1582063c56285d122ad063e02680c8826b032456240ff809a2b0c8aa8273026604d40268ac301fe2af2026c18f157212dc02695ef158a2ad4262864526e625f454c418f809a11f423b952d135e2acc0da818e809b087c026847d08ee199c4d78ab3024641040da83670b06066a026cab9009a2ad210fc58503372a640cd8ac0836b29a44d785a11569066e1548a4d053645120c7c123208103fe2b28273026635eca3286e50a1e341c89b853d229d0136276866722ae03fc0cd804d036a13a4066818e836b455c034882b157a1394b2a914f2c921504a929136831f2b0427684e917fe079c0c79150809b16142c18069157a139427480ab229e03340e58541009a092489b419b8cce03fc8ab80d1017e1034209841122a2453c0c78ac10b0a160c0348abd158a15042ee9137157e54942d9418f8bd60abc39440ffa2a61a3c68240118daa1d542368403002220b2058c1bf0382265a035ca652a2900661648018804313f4a1284a280330c4c00c806b2cfe0082035c3130cd602c400c4021836a0c4c33582cb00320b0423b865108c618c428a834700424954379896d1026034405f80cf2bb6180c10f94752b2e2e6c0aa80ff2b06063a010c4630ca218c423b8445048e00840ad855c804314541a3806b004224f40f383d08043066c19f82a9068e07b444c8261004227046c8852280d71454117843703ce0dd48a18155031601aa117c2a903da1564130815302aa006cb4280bb019e026c11742478ca218c428c909b048d063e148818e836b0c4c3358019036a02c603f80b100fa02f400e8247848615720dac2c1036907765808aab07062b8a0dac31300320b2c335824703ba1204328837b0a564cfc9ec8153009e216c90a86310a2a06d4241839b07c613cc20a84fb127a0da41e2831f0a4a0d12279ccab045d0e6e19f839b127a0f1429280210d5d0e6e1cd8502890740cc218839ba02e08321a2c9c1137615d427942f38de625b424142478ca233a41ca824301a24f0476941dd85820b2c0348345067e1204189866b0032194499f837b0a564f64027885b242a18c428a81b503ba140c49e83c50d5d07761a2833f202e1aba0dac52b1ed2140427e942503ba1b6a0c7c021144628348fa415ba5160e6c80f401982b60304061833d004e054c00c807d0052091c04a80b7062607a416588410cd6251a0adc2c9031d03fe0f68069068a0bcc0da833f09c203fcaea90f1211a056c8ad42f380d20d1419f851c84c3251c50981f305e626648a0826122650bce1d683a71e6a098478f42c3875a0e9c7a7429183e6004c75b83ad1a9507ce52b8a53148e292c8348a48831f44ec2a3851f06260b0c0c785510cd619a42b382cb26ae118c2b88d5b07d607cc7f7860483e718c491b85eb052207ccb7194751b56505a148c33f03da17acaea815302aa49dc06692bf0b265a8c44c82911062) (ReplayFast.packedGroup 6 0xd742ce918f091652541b187530ef210948cb8f490a7d03b68c6919101be11fc02c9003158203c4299916b2d561acc35b875501da463ca5481b10ace3f3a076c29f2d3217648cb403b801e3c9c234848102e244dc06f8167219611fc073918d00ba014409e812100b23a74b12837b06a60d748c7808907fa03b48c88c97081e11b4237846b20062b0414e84610f064a1407884ab0cce45aca01803b2d560acc35986b50fda1d543a981fd10121a742858107092a0efa078d1950bde465a076c001086e547c2c29193232a11b41d58ab4806f3c9c02c83ef1f9e0fac8c7806707560ff41aa80d710f60f7c74d8e9d006e0e644b181a90d665a9436a8753101a05141dd81090216192c28585df0fa900de79380d7006e016441940eb88d214ac0759269021a432c087811301ce4634240847f02e63c9c07694e30a5a19b2076c6670c9e46541d58ab508da464c27084a72ce224f430184d3232d03ae23480ea81cf0144234935501ce5244075c50d29c6194423f40e781ce01449aa835b06fa0004698851725565ba42c0857f0d4a0e6a073c35b018a0e7206cd0fb144102ae5039416814f09ac11c4067a6d6237a02cc059226e056403393872321019e05580cf2782029c03390cb00b244dc05581c1232610548c68c9708da2ad2055c059226e056400081e8814f016489b815900024e3a03ac0a92195016602c8f2700cf0564000807e80b307440ac806702c21784830810d00ea01640a9815102c6029a02cc06703a201648c9816120c2178426180ab0392462c06681ad01be019c00082cf25560a9c7e7918904fa07da055c16120c205640e880670b31028e2348c4880eb019c0e8816120c217840ac82b72721009608b80a8801f05cc9e5400d822213da000c57300ea3f3c0789191004a46341fb80010af602fc05e80b71e4e003c89b8fd7231202ac00680e7231245ac051932701b1039e2998069122502ae03a8f271f9e15ec2cd800100ea03c48c880b7017e02f4012918d001e44dc7eb91890af61df42c4841b0c122b02007cfcf1e4e03c48c883f70af60354007876b0efa02ac211819307be0f8488790a5231d02ae078919109da034c24580ab07c2463c24e8566815702ec0cc83630ae101d6000857b01d603bc0768f272312016403a80f123220004012918d01da44dc077918907ee15ec06a80bf0d661aec35e87670e4e1e04073842909da03d48ca88f1231602ac340919719aa0fea07ac0ed226e03bc8c480f1232215ec06a8ac1232e03d48c788190a66018c2c28ac281eb09fc02e944b03aa259a073c0ef231203c48c885f3232d016689b85591e4d00964098000801b15ec078919101aa465430785f926850006000800d18ea4632006c0bb017a02fc0789191232613bc89b8fbf1f9e03cc793803701f246242bd800d0836465c13f80972671003605d80bd017e03c48c884ef226e3efc7e7808301e63c9c02b80f923120fe42bd800d04d6098c8b5918704be465c2c9827f0be601644a484c9275a1dfa006c0bb017a02fc078919109de44dc7df8fcf01e63c9c2bd88010b361b0a000d19318ea4634000800d1f9d003e03381d10af602ec292400d80ba03c48c883f90af603548cb8025231203e407a91371e4e00348c7835507c2108c007877d0ef6039c3b48492801b465c012918901ea3c9c07c913700ba15ec07891910176003426889070efa149635b855089a300948c480f9226e06b407a8f2701e246441fc857b01aa02fc2ec85db01ce1df43d0842309a20f7c24595b881cf15ec05d92e90d6e22d446f90cb02b21492006d137010603c48c8857b017600343598552804b020c02e80f123220fe42bd80d504fe17ec3bc87b1004a039c0db918b0a8e443a000cc75231a00048c940a39e4e028c8b5400181de462407891910af6161c076913701d63c9c02e80f123220fe42bd80d50ef2165c000459b8d6e183a2ccd3d10bc1165e0778595a31209fc8cb40018002039c0ac85e12bce443a000c0570efa1de435b800d000201ba2c4c57b01e246442c3c5fb232d15c68308571231d15ee63a80f1192e15ce0758fcf01e644dc89d81730a4515c60c98c67221d03c607d913701e23f3c0cc90610176064ca45910e8acf064c88744f780a213da2acc1590bc2058499590608aa73c9c89b855191be05642f0852582c214922a3c921219514969e8906083ef020c79380570f621c8401b918922d607dc6b945238332418228fc64f203e4f9434845098b02142228ec64b065a175c86445179a92018a284c6530a1a0ddc1f2863111b235f44874499861a1262279d03d295d13a63288484823f3da41cb887326f6047a26bc5c31f89133e3379076895714cc1bd44a3898a3cec48843bd88c60e02001c3bd000630b20c3c18709460eac1d38f0e8947457c1d68f0a8337066c8e6449ba3ce3d341d491dc8927177c1dd448d83263fe2241c1330fd111164d7847b156510463288492881b14342c086510ab61e7c068839d1da5100eb21849a87af48fc12a807e87a30b2403143b1861a0a421cdc2a923110c56198831487071944812858306cd0dd628a943f24aa3b221b6c5b902664a521b5c82b00d10da66cc8ed286cf059400c866c86a3123455243459e620d42102c5bd1ffd06465df806e830f3564789411ba11244940c8915481ef180c0488409127a))))) (q (q (q (ReplayFast.packedGroup 6 0x42401084310a1e45a4153802108620fc41e590332db600aca1c4111880a1504aa74109a61a008207cc85309c6064c278402181f2089c010860901f2143c027805104ce0084af28063003a006c7cd84e52c920424087c10b0cf20622084c50f2c9210d407c837904ce00840318f9b09fe3f6434a8108821703b43d6410981320e341944107897a172c3f9410189962cba07cc0210c1208ac07c85330a1e56b41be847901f2161401095e500c62c847cd86090a0252ac272805e81f31814010c021003a0802010c0f92c921614064857f2dae521c28796db29f6018c590835d1fc60df495f95f12bbe11e423481ff005a0084ad540f98a1e094207ac3270c7604cc241865f12e614a43fe831d03a212fc3c2857f206603d407c85bf15a103e65ca85dd172503d62de85cb03ae274423c84f881e34494246915481db2c8457a8391158503ae077860881cf438c30240e38a2a45ba070ce7720223a6206ed0230a7a404a06bcc01058647b41d58f50812712cc1e583f108b6024c220832b12190186193806080df3a549364059849601640378b2101920e34ac1949115ea2b545618aad0782270c1a784bd072239fc7e840ab970e353c50790a119e50296679870b191d0086a48958306e200b428985350b1e118c243863105de085c010850100bd027e04f8391141e075c679409f9452075c68b405f95ea2b0c55683c113860e447dd4021a276560c02f80212dc6140c852820d1585017e02f8f69072e0f5410a405f8a0650e402f860880f30f0451c406f861a051cb3f831680b301641868147092e0c5a02cc0590592089429988a918fe2c8405c8feb00cf001c0004059843201646ee8be30cde0b2480880971cf61a941d040598192398202bc66528f6073a020d67f1da6014c9df403b864e12d2012c50b0bba0092015cfe7019100962df824f056a0c52008d155001f42240cc8ff8800f594c5a9400180020d6c1ce841323264fdc8c89491001e3c9c0159137000e463c02c803b002200940b595e7272e0a54887854b095212448ca83ad1405004600084132326003c79393f72322038c8cb83f30a6e015c003918f0112016486581b7002246242f9827f0372554c966918b0d020b4c5ab4011a32e00042099193001e3c9c071853700ae00ac89b8007231e02249f4918b037217ac87e400f8056004489b4001805644dc020800f000202a40b580270232045c08f4041a31a00ac89b8001219601bc020846d03d6464a020c067000e463c8c680410dae1da41b1848b00f2464c248910f005644dc0dd818a80f300ac89b81c1000256d2020c007231e4634865806706aa0ff4037800f20c2040c02e808900b200040a181412d8e0b4c887918b25ba45ac020807907761dac34f81f9297e461a03cc007297e55fa037d0cb231a001c8c7800f20c20164793803900de01e404f964a80f301bc00790611e4e00e403390cb0206001c8c7918d06aa0ff402e802b226e022402c8c9707564654280919700f2464c0db882d002a1b5c36f81f50ed21d7c1dd83990b2655fc2ef92d101c2438c8c44079805644dc02c800100f2491c1f780e71f9e035c77980aa80df3c9c03390cb000e463c8c683fd005644dc2369193038213f40378c9707220eac92386c5282e46542f5848b0d02039c1b1919702ee1dba037c00f20c200e4003918f231a0d541fe8059014a4644071806f0d661af43aa87530f025a641dd80dd084902968c6802b226e001c8c780590d8a029424583ef06c63f3c3b586b711bd03762e79196814b00ac89b800100f1027e3ad875f0a9e1af405295c880cf432c075919107be463406e80671f9d01e627f951e80cf00ac89b806700f23c9a033c0d7001e41840818007231e0ff40159137011201640008501086e547c04f919300ce06dc1d592d101ce465206ec0dd01d70f7c003918f005644dc1f088511f9d00ae0158fcf009e000404d40e78c02165206ed357232101d65a584e080e3160cab2403b801e4184080810300e900460008bf4800f003c8308059000e3f3c92a918d0076464406e8199032e44dc88780791e4e325c0c886b301ce432c00880712325039e08a80a88157264488740078002001a01dc40907d600ec34c9136813f00049e3951f2c8100ee007906103321b047e74037820611b47fb882c8057148c007c00f015611a41ad885b2c49003e000800f27d63c9c2768059231a00ac8c88c9707ee038c234803707be108c3be86b7007500de071800f09da0164000809f2c4a3f3c1ae88df231e1af41f081a480574634000800f27d6140427d9137232601449ab84691f9e039c0b390cb08da00dcb12926922fe00ac17b818d0acd039e9ab8fcf08d201440078501226e0b742b340ab80024aaa01dc8df25563f3a007c4690002120423f803b01da0fac078800f248a1614af7866d0c4e02aa007c03b01e20dbc07683eb08d212040b390cb0002003c793847f01d6039c8c68051232611b455a83ab232a1614333852d087a079c92c82b90f66522c25240f181ce4634234848102ce432c0078f2708fe2f8407a919308da2ad41d591950cce03c207ac46917c20d7c01d80ed07d6120423f80ab0c9e03c6163933e815702ac2ce40ed80760f7c234848102e244dc0b390cb0352003c79380df08fe039c8c69191192e0fdc207846d232603b45f0806906c2) (q (ReplayFast.packedGroup 6 0xcc498840d9853629e435280e901b2053c06e8d432426278c3fe82031601037635280d904ca0a6c53c86410cbe1ff439a920d1525036614d8a790d4a03a406f80d90d4a12e438280dc81bf0a6c35280df15a6037425c966481bf03a46a189e321622c0206ccad301b203760648b2c81b3190432f87fb24321c141e484ad1601031614d8aae8157251c1758db0814b140412e409fa1ba3cf40ae907c81372b047968a9881334bfc9e5826080db1034835405d8bae15b48634059800e10ea01cc4d50057407c06440238ba2128a010c40b0cfa0fb2003c0390b0a032400380390b0a026c01180990042490c19440078136001c01180390b0a15fc1b2802b00b211e402e883b015501760108023007216142bf8b2108f2027c08940598042008c01c85850afe2c840778059072223a470c85dd08f2345c5148c031959016601180390b0a2cbc01080230072161459380390afe008c2c28b2101de142c2b285dd0a8a1f1441187c10f9a001c02c809b0042433c4954059800e00e42bf80230b0a18bc015862705e6114c226809b06fa013c010845522fe014408790cf0132110492181428073026c00380390042180c49e84fb094100e6226948e80470084099809b00c6560c29980c4802b197406480630a6600840748007002a018c029844d201a04cc01583711fbe45cc1b284790046367c72b8e1b148634ec1c8909c8047008404d8015000e0dc468e95e700c62fac337844d026600ac60a894713ee28644f580f51db500560038021002a3f2c074401581360084637813319b256ec010809b1bb6008c5b64007800e00dc00a402381ea03f200ac0070b0a008c00a809b286e15fc590802121ee00e402c8e311bf618dc7b580070b0a008404d90ce80b32b94a1b85bd0bba142c6b28b03040a4c7402c87d3032e1dda02cc3b72a8653941024039800e161404d8ad48047001c2c28b2f067a001a00ac0070afe161409280a5013600ac0108503246e10541ec860108f2005401183130a66018c0a08b03164e2b5457a83d3020204fa011d1d509be453c7a191d923ba46e404483ff035a008c35b806d08d2420a01bc53300c50056003857f0b0a14cc03180ec800f01640c8847700b2045404d8feb00ba001c01090ad01d600dc00a8177024a0294015818d01b200e406e83ab15790376771846d1d9900e629e839101ba40ec76a815f0071036655a83ab1dbe3b5429e814480bb3fac02c811501d60494003809b004242b401b80df032200540bb8ab50756017406c8a250a7a3caa02ec059022a03ac003809b006e017206fc01502ee026c01090ad00b2001c092819101be0eac1d3839100ba28fc5178a17027e0edc2368ef480bb016409081250056017206fc0590322048404d801502ee001c092802b004200e402ec1091db100e608b8a09140627fc50589fd0a1614e425785bd1312168a00ac177070e0454075809b004242b402c8007024a029401584ed0322063423b837d06a6064c01b8947002a09e402e81170072480202ec391075228fc5178a17027e0edc01cc46d21f1005600a8ab4806f49a40a9952d0ca60c1a00ac05d128e03645128a27109a284490091651ebe43e41c785bd035a00e406f810325a200dc0c2822d0029064e93490ad213e422433494030332251c0c9419985ce054a0c9cfd501b1064604d819082ef016404d8177032311dc020417780b236bc0c681770212049408a80eb013600848568007005647548a78f4302c2045c50a94ab03323fca0c6c059022a0b3c311417780b236bc0849082822b045402c41459c2a38141db8db8822f280c50583b713f9016604d805900c600840999011018b00ac16482cf002101660648007014a026c01580210bd6045c28190cf0d820164189833f11ae3fc406291ce822f01cc0648e33219e045c5188de7023f048c7cc4117a19e045c8588a1e822f2b948678eb2800f045c312853505923fac0a2800108fa045c32b8629013611e4a4791730c4a14d4075837d06b60d4ca538639004217ac302800723d22c84099811f23c246bc8f589950509051623c809b08fa0084074943721ee0ca20a1d0370425045e0a1809b08f2523c08b414388f2026c0a1862d2805050e23e809b00a6013c28884792c4a006c015802104d2523c1e280630a1a1fbc08540eb80a614d2062cb65012e33da052c0a509f6400a052c0eb018a0304052414180c622a2075c3f501d6032421983f4822f14d4162863081d7400c7f392bf26bd029606484ea8137026c19e9020813710c48018431014a03ac04d40a5866e0dcc0158431206600842428f9d07e2180c296812506ee0d74408895127aa12fcaa586091f3a0a6403190390cb60c2c07c80a4805700ac2998116823f38cc139897a822f1404301402b8056188c2c281158c4a19b4084d667052100ae0848f9d00c62c84064802b03ca074401081790a0205ec08983431e8202e40cd41138582369467988a3191d042603180c9069d03be32186491c3d029655a80a51b4900aea04860909fe0e7c1cb81e9037e06f434a843100c65a047ce80210bd6433c015831300b2026422b402b80c600ac17f824500b245fa015c8d71b4e270a010c021086203bc015820b07e20f2c1d989310a660dcc2c2806304d903be01580210a1e10c48b4928080570424010802b01de026e1bb809a8057) (ReplayFast.packedGroup 6 0x10544df8093136d03fe06489c481b3036423b82a481c30e4400a40d98cde11dc00a89b3059a02e62e489a6816311ec1c18077861a0532037c05d0b0a599c02e804100ba01dc09e806f0b0a00540588b2315ce2abc32483910c6e077c1b3862514c6114493584c10f161e1458292e30f562ca4a89949515ad02c602e858501c1026e0ef8a6680ef01bc2c2847b002a44ec03b94912d6e0dcc0f68899030e4ad40aa80e1164629f44e28391027642e203bc01506e214343a1837300820dd41bc8ad716520be448f8b0480df01bc7ce86510a1a014c04d837106e6118c02080772005026e03784f3008101be2c2966700dd01de3188209057e3f7c92c80b7087101be340858500de11ec89d8015017207b444c818706e610545c0806b063501be2628585027a406c3c2926b14da1c5c54e4061816207ba02ecaab00de29e403089c100ba2c34549906915e501865498061165601dc23d8ae280ef297c0378a79056a2aac190867500ba2c3425b8ac10c6e0a2ca8d8ad3164a01dc58b9497290e2c041d9818328a24a24b434077955601745868ac114be0a2c569863703be12dc16f966b206e42c425f8441290a2c02037caab15e6017458681df00c22cac037834d0e8e1d3c90c87af0d12586c9568b2c80df0c7c54983272b662cb2030c05d161a19740648b2d15e6131403081010ff6486455592c11525018632e80c9165a2bcc53c805d161a2084555405d80c22aac53c805d00de270403b8b0101922cb452f847915c60364aee84cb15e5017602e8b2d06ae018453c8aab0c9e006407f866c80bb018453c8aab00ba270404d8a92822b164c1b6411382da4fb2087c35f07790426286821081bf12f406f41058a32157a081c1cb2d1d03d6317814a81db056424440df8b960fa206ec5c504e1032e0298bce813701dc58081830962018453c8357165a0374579407788f22b8c03b847d165501de31b8aab00722cb433780610cba00140748b170a1e52540318ad30432297c06c827480c301dc01c8b2d0136270423e8b2b0202201c3a887fb24321ffc139863315e62aac33788a1113a2a4cadb803b25824c7c0e981db099a09fc9578479020e2b8c56984bb00c211d204dcaab00ee00e4596806f03ae2a4c57995b708ee1d245b38ae280ef01dc59680c906ae270423b81dc80ef2c042588aab1526060c193931115e501be59580c9165a01dc0378ae280ef03245968b2b00ee2cac064809b242e2bca04dca5f165a19bc31987ff020e0dcc5694077962e00141398aab03ae25cc549406f897651ec3fe87852cd101760eb805c80db56dc949875c80bb2bcc19695850e961cbc3878a92809b1e343a89584802b005455c8a9903be0134562806d1569005600a809b002a017423b8ab280bb2a640eb804d158a2ad4ab8821f0f19013603b8ab9096e01a402e80151df22a64026806f02b207b40658ac101be19aca328373157e2acc2dc811e81bf2b0455c81df002a193c77c8ab1086e106c2e18e932ad62582065c04d00d200542c2810880df01340658014809b01dc55c8a9903be01a402e801510ea3be40378ac1009a07b40b88159088a18dc26b8ab113d20b4203bc01500722adc23e8477135e2acc54c962d150101be03485852bdd017602e806f00ee00542c28a4d0b8a2b0203bcabb0b922932037c2c900de2acc06f80152bde01dc06f804d002a57bc54c952d08fa14043368871072e13a4940860b066901de55a8ac5009a2a6400a8ab903da39c44698a69063e05ac187406f81be2a6400a83b12bde11dc5628ab5157201b62018a8080bb0054036856500de017406f807715660ec45628ac1002a11dc0268ab5157220546628c8729be191468584b703863aa46c740df81be2a6203bca991df201b42b2806f219a1d241a2405d953201b42b2806f1582086477c806900ee293402e83730f4e37a4559406f802a599c0378ac501c3193c1b3406f802a3be4340806f156a11f423b89af0e762aca037ca991572077c076406d953208640368ac500de037c07080ed957212dc5628a99002a3be455a8d0b1f2a1c5c31a8a692d6e2aea070c01501c20e0c55e40e1800e2aec54c80df296e087c3df40df81be0052037ca99002a01bc06fc1df03ae2ae404dc47d135d01be036821915822a645628a4d06920d142e885d70e922afc55e871b0a2a45bc904406d953208640348a4d00da2b0403b87a700de03b43a440779532077c0eb8ab906ae26ba037c01506d6136a036c069002a193c54c8ef9000e161455c816503be12dc0f6806e80bb293455880971df2026c15480e104e9005677c8ac3002a2ac402e8abf0b7a12f40da813480bb0054561805d043200ba02ecac300ba2aec00a8ab10b8e415455e851500ee0adc1178659097212bc3188ab3089a2ada02ecac3002a2ac43198ef90a1e037c526401595862a640368ab901922b1400a93130ffa01740038abb050212ec559847915022ad437b89ae80bb4c4c3ff8a4d0c663be4560809b0b8a1c0c02e929509622af455f89e3156d005652680c900da2ae454c8ac30c663be41398133000a21c42c98abb002a2b04224837313c61e6c7d8406d89da2b0c0648ac515722a640ef87c9150101062c080f500da0dc4020410184e64c4a07ec57f09b103d67ce836f081903be32f87fd01db1c6c788920881bf04141da813681bb))) (q (ReplayFast.packedGroup 6 0x34015864f08ee00e403082c729c61eca030c0c90a5a57ba015c0c9001a0d5c3278b9f01b644ec049400d8192193c0068311005605cc030942b017a02ec4f640619a6e0262015c0c9001a193c23d802b017200ac064800d0622193c2088061005a10fc433406180c2032400683112bde11ec065406181920034188803d0056193c20884dd056e22141698061023e57bc2b2847b02b209840c4816712b20c1418f8297087e5494155917f051e0f0cacd80d5055204f400a80a707ce30dc0348415075e034c750922e80d3272c24d84f10baa174c0d7402b80c20744064800d062257bc327802b00d2026c15d812702fe0b4408193cc81370324006831100c2026c00a8069082200ac08b811f2bde159423d813d007a03fc20a81e7080249141d78157031e034cabd40ff8192003418880692bde018400a8411023e159423d813d007a0aa407f841d15ba2bac52b8b09085e2a2a07fc13d075e46ec069c1df01fd01a6006806902560324188803d2bde162c08b864f08f64d541c9862d0ac501a601e80c9001a0c44af7858b005601840e88069055d029e55481df1615026e04d8a7080c3018400a406982fe0a244ba4035806a1c92030c0c9014e01a4030833321560324006831102e257bc327847b203e147c06982b7022a098405c8509267e25e2053c813203d01a608f80c9001a0c44af7864f08f600f4053858b017201a408b83610ac5029e2b2831102b214cc89780a710a61c8c0b9942d2856107420c82d1228a02dc92789e9171d029e21b840106820fbc1ef91451e0e029c7db411f807a017208ac31102d605c40978260801b003408f80188163251c010409f813e0082034d0630d0e0aba006c115019257bc006858100d200f402e841d0042047c0588565026a078409f8141027604e457641418192047c00695ef0b0204e4539413fa1ca0974b224139807a01742e081150042032408f95ef001a16040588069083a04d40f085650bfe0a6c0f9413580ba07145528a7f1d0a17046b8411782b60322006c117023e02c409a913b03da00840068ed8826b0324af78481026a11a416841358192193c11282270a5e18c42278ebd203d047e064864f061a0adc08f81250822523409a8301060a0cec9e8411f89020324327803d09320adc1868147023e032415b830d0c9e051c14480170d7d045608a8aa2826b0324327843f041e11941d1412581920c3420895ef056e193c112852f087e557a08fd48d11b6058c11f88e2822f0324af7803d0b15045608b811514e1045e01e805d01920c34af7856503da2264945831f069a1d3435582a914ae1ca49074115951600841908899069a1d2c397875d15d503fe9278a5681b303644e381df139903660eb89ee807b03241d8803c81330adc182816d013102c66d680c8807b0324af785850c9e00f405880b8807b03242a4803c81730adc1c994eb04c100f680a80c92bde161432780b908f600f415b8393019257bc05c803d08f616144438260807b02e406495ef007a407c94581cd098e21842c2847b06820dec29583c7195e2f840bf40b9807a0324af7901f251607342c2807125ee5a0403b8eef1b7e024e76c8020807b0324af785850c9e00f423482c7072500ee672849e804709cc32f40218076024c1c18023054a00844dd89c3019200144e282730171024e01182a5004226ec4de8093138603242b489c5017302e43824093937a005401182a51366024c4e2864f043626d2049c021137615ac01182a50cde02e46f8403b804226ec02e803b113207b44d685c100460a9431a845f0552155a01dc0211376017401182a5136600ec4e2866f04de0052037c575002900ee02e8023054a00844dd85c1136600844dd8635007226dc339880f0f1649ac4da4023804226ec31a8015004619742bb800501920adc4e2866f2626200c3ff87c5007601742e087f302de26d41ac89bd0cb22df428a8139137d00ee01089bb002a008c2bb865d0192271498988070ea21fec90c87fd0cde26b40028839106a17ac03789ab00764b044b9931f097e101c0e881d303b609fc81992af143626c2037c021137615dc98988070ea226b44dc894b1355008e4d6802113860ec4011847703da226474680b100dd008e4e189ad002a00844dd8635004601742e08477063226e2037c021137601742e080150c6a260c23b89b8804726a41d889ad002a00844dd8383136a26f41c88023138a0cb406c89b9113212dc262842a8047193c23b84dd03da22648a740218046270c010800700ba00542bc89b50c7e018c0648219134e117c4e289ad01de04544df4023804601bc4de40238042005401189c5007226dc33989b5000e017423b89b3095a071c4d34023804226d4322800700ba008c2b28581137a175c010800700ba269c4d682d51355008e011806f87621042011c9b5002a0084003805d137a52441c8856f0bae47fa010c9b5012626e425b806f01fe27140498015137210740108023137a0da44df4021883a1914262802081ff024c3278015137226d403780ff076226b444c81ed082226f426e83911d1e3a444c140ff8b8a269a049c0ff138651ec3fe866f012626e44e18633134e1a9c1b989b08127024c09e80ff1362269c4e185cb2cc9024e4e180c9138a51ec40287af0ffa1e14376813d136626e431989a7135a22646768d47293a) (q (ReplayFast.packedGroup 6 0x1745d9936d0d060312019c01f005a008c89d8027001a00cca04820b072e07b412b850100264db406b403388d244ec058402d802e0c340118484803f0b2400bc023056e00340168659208a0c0c11f96ed0066005c01d8035003e54b2019d33f05a201444718d5300661434295403b847e196415b8017090a00d663f8288805b008c89d8027056e00d418181a705fe194ca92803b00a63624a8b8a15018602f406680d126f200b4b24893d090e508427d851a80775084168403580460adc01a803b0b1a163c6c48007286a0b4201dc2e3056e194c18295c30fce007416884691aa500d6a96802322760034aad80212666508476c402d9a62016421c4023801a02bcaad8023061600b417d80012dda19643298625004e577c05a80db142a00d4167817f29a6140485540358616056412a85350bee14ac6bd838106f63d2c8be91bd054200ec01a40af805a196432980af01b716342c78d89000e17dc23f40af86160bfc01686590ca618940578341285a003c059860b065d02be016865906160bfc32986250c4e009c50a9357015e05fc0968051024e0b3c1ca85351fca35ec1e280f0815f05c428083232156545a024c273015e2c82016c95906160adc1828297001a5bb4013955b05ca3c34a69802302fe04b40288393024e4cfc1be81091a9200cc698863101ea02d4016847d0c4610f407c402d8b1e00a6003847e804f0adc006835b0ac20124014802d004e0c2c4ac83052dda0a5c1c4960a804f00b4014802681a702c413980cb804203260018a60804f009c1ad8561056e4f049e79231108e014c02882611ed2140c243402786b6158415b800d004e006c9e0949105ca0c241818555061a02e65bd8484805b00a41ad8561056e00b405c955d019502e61ad8561056e02e2016c02906b6158415b802d01730524423805304a900b61ad93c12922495491880cb017e14345cd968480530d6c00e8029005a02e428c9027070a0e94a0093bd017e2e6a05cc02d01720324065d3c1019e0542064c35b0ac20adc006830b278252441728cfc817300b4014801d06b6158415b80b902b22dfc1c08d4902620c3424240b9a7820d6c2b0800d05ca256401040af8ade35ec003805c815b4ccc05840a781da008204dcfa71641026633787a28113003419f4087810e07640eb8d1a810f27cc0ef8a2c810b15ac57e4083a5422952022c0fb2789003e89d804501e6003c8aa4045a47e0114844807f008605e4213408194ea2c8c5778b0902761ee4262862108e5003e0218173001d008e96e83d6801702e404087fd00160404064400b819202043fe80b910d24c4c2b2800b010a021c43780b90c76261c0408749263e0a642f8860511c9002e042808710de02e431d898701021ff439680230b26002c05780ad2c764c3c04c931281030034434873510de021404394991155008e01180b90266020c040946081070214043800d133e21bc05c808301d1008e05c886f01d2008c0428087001a267c041c1010ffa1cd404d4023817204cc011808183f61f3a011c00d017221bc07480890106021c04080cb0b7216a430980230ffa1c6c06e88ce810302e443780e9001a036c44b8085010e020405380d3132604043fe8735293223d2069c0b901d214347ce857f048202e40998089010e097c8da8c0b1e1a03da053c0b901d200340534081817203a40068081014f268c08087fd0e6a029a040c0b901d2003406d889701a6184c30f80230ffa1cd4040886f010e264c9ac88f481a7003406d88970112021c2d485bf1182020605c80e90cb202042868f9d0afe0904075855b1af2123c1f293f711b2034c8f4860681b70224043850b0b5616a42df88ce81ab16e491340d3817204cc044808724c6068c8da40cb8172022404385a7020102e643788a7010a021c05c800d119e034c23e80cb1179034e05c883d03ae229c042808301a622f423b88b7117212ec091844308ba1bbc0d040d3817200344678085010e032ea2e86eb25f2526445840b98172077c0eb888b107211f445340b9914e021404180b928ba068444584bb08ee21f205cc6f10e9e02e443195850193003445540b9914e021404180870ca602e42f5829b01ba0aa438e874d06960c7c18682b70afa446205cc0b90432229c3298085001a0c3415b826102420174b5b902511220a4c31a85c9033e222c23b847d05d102e602e88a70106021cb5b90252cce225c2b288910b92141c38f8526814f021404388ff2932246204dd49911f502669eb853b0f8d023e90687f92c75023600285c9011a09cc10c808f001a0a1a049c00d1621023e139813d096e00342fb8b1111322a8c4b98a8a811b1484046800504e617247ae84b7005e023c3fe87b70a86149c2828195292a2c2a047c00d26262c42046c5c9000a09cc7ae84b1027a4154636808d0cbe18e43748236811b12dc2e487fd0f6e149c282813d032a2c2402982f880d32ab40ef8b0e80c32ab45978df3161d00f66d08d9a80730254045808f011a08ccaba88b28057511c4918e1e803f14cca75400d819200341ab801f061a006200fc00d06ae00e4064864f2bde11dc01582b7007a098400f82e902c64934b4d403d801a0d5c064802b08ee193c09280b880570324006864f005611dc030803d0c5a0e4a01ec00d007a0324af7858b07c611dc1ab802b022e007c44d40618192) (ReplayFast.packedGroup 6 0x5c001800d160a2c0c02e8a6f1542020c28e904715fa2bfc2c08651003d007600b80231605005e0018005002e004c6254017803a17ac00b401d803a00c402e800d160a18ec00a80030af200b46258c0500c608640778b3a805b00542bc800d160a18ec009806304322a840778a54802f000c0068b0500ba001c5508af91e3a29ba009c2d3000a2a9416980050026003458d401385a603a400985650cba35ec16984d8802700ec19682d3000a03a432086330cbe1fa429487fd0ff6201c3ff872b0ea20d2c13f84bf080e0cb433785932b0a06b407280130bc617b411a802d159a395457d40138e8a1e94009801700b60b6a01dc65d0a6e00ec14c82ad00760b4c002835080770cb432086a90a6e225201cc17302f2010c479403583ae01b2019c1d7009a55c2018c00301d100b6339965c804b001c590800d165e29ec196806914c200b4581833f152a0094593850f292a562c1e095831ff633c47dc402d80d2003459786b1161d009e28782528047000c0138585001a00b40208603082a11ec6d7942d2d724afca2c8007002a00bc0118bee805f0034035402da006009caed80070f960dcc24040278b0a1812011cadf043a0f6a00fc50d19f2156a00ec0030009002e0058110802f002cad3401380161b3a008cb2d018a298a001c0150006004400e80110006059c008830b0006004c0298229110e50cc23d816b021e0af42c68d7b0235004e008830b19de004c1b780a100060adc99f865306be0d741b88017029200341e296e32ad2343400f8d89059e0ca413991251ff2065c844401f8006004415b8013267e194c1b8836f02920d7c1ae96e31a1a0034ab480630651004e001801106160524009801d82ce0c8a00bc30b02920adc00686590a1a45cc99f841100260c8c03180f5033a0e22009c00d0a66005c6a4401180260044001801d056e45cc18683dc803b143432c82b722e64cfc08c801d05a214cc6a49433011602dc060809503d203c200ec4671891005eb7695ff0071004e00886590006009c15b800d0026007c00b948d00a204341c984670c62019412c40178006004c1868591002e033caed8609085a5a140a84017804e000c0088013061a164415b86590046145489d802d0122206449e801d0c1250cc00b402d804e000c0088013003e008c28a85050c56196418685910aca00340168cd92866129c1a384870862091c017838b00e60472016c0030026008c315830d0b22579c0068609283e121c25392bf1749008e0088659004e000c1768562803f014c4148228802f502410640138022009c00182b7020a196499f801305da1572009c68705620b42008c01700ee004c00b858b044644ec0018027001a5084008802100ba007c17580d7008a02aa00fc2a326da0d3c02b88070ea2007c02a8283154d007e1a88b1b154a4c7c5464011a842004c00b858b044644ec0138a1526ae02940084017802644ec00b80032cce007c175802700460034298850f00c61b441a78bee8047004c00b94a1003f000c00980172cce009c006801f05fa019c0108aef16422a9c59186f7151d007e15b801f05a214c4001863102320c9200fc013002e599ca1040178b1e14cc296865301460982009c0030026008c00b8585003d008e00980032cce36fc00fc0072695004e89d8003004e004cb33801f000e07b4011802d142a50cc9ab88f2805b0bc41128531056e1ae44af80c1018d008e0f682b7001a0b4403182eb286600f40c39357069e1aba00fc003003e004cb3380272bce121c1649021005e5a14ac180a90215007e00996672276009ca468a1524be10c424340138026005e03b858c8027000c15b853300c6161400382d1164205a4244802706e60de4050805e8007008c00b830d0026000c2c6858f000e121a00ec51906c2238c1c94003802e0b2c32c8013002e0c3401182b7001a000caef96c10a9a0f743184003803a007c32c8013002e0c34011913b004e000c01680211f7a096c064402d801a0c7c32c8565004e18cc031802f0b223ef466c930d005a1994acf87fd0d965b54551402d81b202344fa4003803a007c15b86590026005c186802322765b04422854d0c62000c30480cb005e10c423180a68007007c15b8659002615343188441001a0b8466c8845047e007400b830d004644ec2c88063004222a46eb800318fe078c5d4401d856e196499f8013002e0c34011800d0116013c05a955b2d8208fc2a680b88027007c00b830d004644ec15b800d003a1964019933f006a00c4b608845005a004c10580b0805b008c89d801f00660adc00b830d003a196499f8035001a00c4b608845007600b41544013801a004c0108a6114964db411d403b811602dc06095ff067100d60288469195100ce04a801d003e005c1868033006a41ac210403580a2007400f8023056e3e7458a812908ce0962019c017061a008c04a8027003a041400f906b08420ee4073802d805a50241e781ec805b0adc32c913b001a00b4184955b2bbe02d4069402d8c0a180caed92bf1d89007600b830d004644ec0168469003a09cc6bd8379009200841b981ed007a028403c401d804600b4234913b001a00c400e80328063556c056401d805a118c00b96a70062007400f82b7005a11a400b830d004644ec01383090c4a14d4243837f01620034a0484fd0a02027c498841f01ae)))) (q (q (ReplayFast.packedGroup 6 0xc016802700be001401e85c9006100f6039807700f21c5c02a4031801a00ac016802700be19cc05b8009000a18d43eb809f0f2211c2013c0050c6a003401680f1001a0094062802d0012015c01392991af652442c691f0805b003400286350052006401880830092011c2e4802c806302ac21085912d5900a623c80248013016c06480090027004c33780a9016e001431a80250fea1dd40148a9f0116191479f809725ca12fc00883b3044100a605b80a9000a00f40eb8021000a18d4006802508f20182009c66f0152001431a802500ee02444b0823d00f211e40104009816e0034002805b001200a40098031014a013402e806f01ad013600680050c6a019a009c0290162001431a80c9004a19bc0098a9f1f620282009c6451e7e004c9724029816200340028635004a013c03986451e7e4b943ef84bf00ae00a2004c05b016e0034002863500da0024057804d00ee48bc4b08299261a01e2026c05b001202bc002800d0c6a0184041802d008d0026006806d016e01d400480c701c20132004c0050b92003431a943f00120ecc06d805f20de3b4440f8615088e4a3c0314075809e01cc03a80e10c8a1ea40639219287e0024947805f01b501d603b804f00e6038465b80c700f20026218943f0a2a00248b4930d01b64afc94080e50a0501b63378673014a03ec061405b801a031202cc60d0099009e004802701b601d402bc0db0021011609d805a806f033494b402580b2017401b80b7004a011431b800d00da027400180a701720212022c00d0c6e015c2c980b7004a02b4866867f0e5a207c39e8003015a029c7d8808300a601147348647011d015e006803100ae01b401b8637004a174405b809d2d7e026202bc037006218dc02b85d10105015e04180b701aa207c78080e30006015a071c0b7004a19c433f873d01aa207c19385e70fbe1a2c1d98617097e58040c08183002d02e632380b901f21f7a05cc6470cea1fdc3ef92f90ba2445c071803080b3003404180490172001c61f8059008e0094016c00d015a001c00280b720de1fdc40f92f9000602dc0538053008a518c01640b988b200da04cc0030109016600680830cde00dc02884b9017100b615a80992bd60a340c080eb0061009601280050b920122012c02d0006009401885bf009100b6016805c804b03f4012402d8bd6003407b80ab0b8a01dc2dc80310006015485e802d049a4c3c02c40ffab0639e207dc0db287d03d68a68f410d9a05849cf908080cf019c7d8806c813f03d404f40f98bae031a02dc055012e025202cc05b0b8a016207bc0730b8a019a07ac063210a2a7a079c065012e01ca078c0310b76031403040ef83be39ba076c47b0041028e53a803b8076017202fc0a300be1304031402580460092008c027002103ae06d8016802b0e9c00a40e987520052073c3ab0029039624584ea81bf122c27340dd8916062a00bc4a5002d036e1e5801681b3115400b400b86be002a06bc5d10bf902de06b80b708f200d600680030042020c029804d008e00d402240d7897600da069c4c5153d00960128046819f105c00a40cb801a017c4b0806c800b001458c402d800a00b2064c00502f900960028024805700140154069800a01a2030c00500c1012e002804a818f001459040c5800a0d3a061c0050365030600283c08173001419440b7800a0f3205ac005133902c6002891a815f001451d40ad800a0e32055c0050d4902a60028b30814f001446b40a5800a490a051c005212502860028e1c813f0014622409d800a31ea04dc0051a4d02560028c32812300145cc408d800a36ea045c0051a01021e0028dc8810b00146074083800a2cba03cc005179901de0028b7080e700145f3406d800a34fa033c0051cc101960028dde80c7001470f405f800a391a02dc00516b501660028cda80af00145fd4055800a2d12029c005152901460028ad4809f00145db404d800a2bd2024c00514c1011e0028aac808b001453d4037800a2b92018c005164d00a60028be317be17445f34027889a005a009c09d002d004625080168017119c5f040058006001403185330022002c0028031004e0dcc0068063124e197c3ff82190c6601740098029155e292c54d866f020d00a602e89270cbe1fec39592190ffa1cd410c8593008e03bc225808f1491004e53380ef148d00460188005002a15942bc802700b9002e00580050062583401b8004801700a400280310092004c00689270cbe1ff43c280450b2633e40008d9900b6197c4038751067e21ac8e5946f069603940088d1104f64b840d5800a808b01340184013800a00c400680450cbe1ff43c28013153a0136287949502ea005a014c0050cba00a2009c00d008a00540028a9d0cbe1ff43b9804f000e004c0268a9a809f0bd41038a9a809b4c4c3ff866f0c66041c525404987a20012023c05d01de298a009cd0316e634a420b80de800b001400940458c7619046084013802629ca020c02100d61b3201ec6350b9235da01dc56f002900660018018805b175c04d401d8832005200bc017160600b456d803b062200b400a800d160a19bc00e804704de01740388085146a172452a401d803a2bea01dc02d000600345828aa115b6011c537802103ae048c7039584805b0ec423d8477001a2c140f684e1010e454ca7c8af8803f0cfc751401d803a) (q (ReplayFast.packedGroup 4 0x132c049400780120d04003400987620012003c043000e4f2c03e807f0462006c05d818911e5001ea1580050176001c333817300120b4401c80dd031203649e68288801350bc01c4007800a05cc00386290cd9001e002847d0006003416880b325ba01ec305866d017e2ffc089865109ca001c051800e800f000c006833f2d6a0b5c01d8aef1062399c00a846d21dd00160068083009200740128035002600140048007001a19bc00f84bf00be00441d9958302f600640438097026e01a473740198032012400e8035003e05ec00995830cde1314046804b019e03bc4854019803e001400480070031007e00680c5000a0024003800d000600ac9478827104a1d443d78069000a002400380b7069a13d404d401d802601440068005018a000c19f8ea70012001c2e580608033034c04d4013800a0dcc0124009855202ac0068005004a0dcc004866f01e603fa004c013000a00941b980b50156002402e4013855202ac0068003018a007a004c00d016e000c004808b00ca133c04a4009816e00740609588800b0024013800d015a03140098027001a001431a80cb0b8e0192004c0250012003400180c5067e00b4014801923964954008805300b2020a016c00d004e000c19f80c500060094ac18479004200647778ff121be01140254027801a) (ReplayFast.packedGroup 3 0x2240668013001e005400381f101ea008200ac00508f6005406880cd017a004c007800d000e3d0401b8017087a473407493c12395005e0028013000e3d04011838309ca472c07491cd06f614ac1f58189002d005606880cd0026003c00680df011200248e7400f8026001423e8003001a0cfc010800f00060b3c00a93ed272e28ca00ac27729e624ba007c00508ee003a009c003005d003e001800d00d6003c0038003001a0cfc00982d10576054c13b80208027003c0038003001a0cfc9c88041072e00841d1800d067e5024983825712d2294c5318a4b14a200cc523400f88fa0012004c00d00120b6457540098982))) (q (ReplayFast.packedGroup 2 0x505c07391cf23a200242c08011110d0006000800500e20174007801d283610dc1f7801a803b004c0038f41239a03a48e593c121fa250a00dc0131fe246dc01f91768033022400980192922472a00cc0890026001c7a08017001e03a4002800d15be02040764017802a004c29b824900020224a489322802b) (q (ReplayFast.packedGroup 1 0x1400a80190ca200043cf82432b5e104415c800b05a1000600c8089002e0054000800500e2004c0038f41001e003402e801d27ee10dc0f391cb07d6) (ReplayFast.packedGroup 0 0x283b10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37941 : (runProg 6 (evenMask 217) (s37941,get4 s37941 0) p37941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h84 h90 h94 h98 h100 h107 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s37941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7017,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z4840 u100 100) u107 107),Z7840,(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),(R Z5433 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2923,Z5787,Z2923,Z2923⟩⟩,⟨⟨Z194,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7128 u28 28),Z194⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3211,Z6149,Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4412 u93 93),Z7294,Z387⟩,⟨Z1389,(R (R Z5169 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2498 108),(R Z5606 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3495,Z6779,Z3495,Z3495⟩⟩,⟨⟨Z599,Z4658,Z7537,Z599⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5253 u86 86) u100 100),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2694,(R Z5688 u100 100),Z2694,Z2694⟩,⟨Z3696,Z6898,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7050,(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4868 u107 107),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2049,(R Z5450 u100 100),Z2049,Z2049⟩,⟨(R u57 Z2947 57),Z5817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4179 u20 20) u84 84),(R Z7162 u119 119),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1205 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5543 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3322,(R Z6493 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4472 u100 100),(R Z7357 u28 28),Z440⟩,⟨Z1554,(R (R Z5185 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2560,(R Z5630 u96 96),Z2560,Z2560⟩,⟨Z3545,Z6804,Z3545,Z3545⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4720,Z7630,(R (R u14 Z676 14) u30 30)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5271 u86 86),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2735,(R Z5705 u100 100),Z2735,Z2735⟩,⟨Z3753,Z6918,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R Z7072 u28 28),(R u1 Z43 1)⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨Z2083,(R Z5475 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z5845,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4231 u86 86),(R Z7201 u119 119),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2402,(R Z5568 u93 93),Z2402,Z2402⟩,⟨Z3373,Z6724,Z3373,Z3373⟩⟩,⟨⟨Z515,Z4524,Z7429,Z515⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5217 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2632,(R Z5653 u100 100),Z2632,Z2632⟩,⟨Z3610,(R Z6839 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4765 u20 20) u84 84),(R Z7704 u119 119),(R u71 Z740 71)⟩,⟨Z1898,(R Z5289 u86 86),Z1898,Z1898⟩,⟨(R u62 Z2783 62),Z5729,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3786,Z6943,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4130 u20 20) u84 84),(R Z7097 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1077,Z1077⟩,⟨(R (R Z2162 u34 34) u44 44),Z5498,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5872,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R Z7250 u28 28),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R (R Z5153 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2448 u107 107),(R (R Z5587 u96 96) u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3434,Z6743,Z3434,Z3434⟩⟩,⟨⟨Z557,(R Z4594 u107 107),Z7471,Z557⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5236 u86 86) u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2664 u119 119),(R Z5671 u100 100),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3653,Z6875,Z3653,Z3653⟩⟩,⟨⟨Z777,Z4812,(R Z7757 u28 28),Z777⟩,⟨Z1928,(R Z5309 u86 86),Z1928,Z1928⟩,⟨Z2839,(R Z5759 u107 107),Z2839,Z2839⟩,⟨Z3825,Z6975,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7030 u119 119),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4844 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z5437 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z5794 u107 107),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4162 u20 20) u84 84),(R Z7135 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z5527 u93 93) u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R Z3234 u64 64),Z6307,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4428 u96 96),Z7300,(R u1 Z401 1)⟩,⟨Z1393,(R (R Z5173 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R Z5610 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z6784,Z3503,Z3503⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4674,(R Z7578 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1767,(R Z5258 u86 86),Z1767,Z1767⟩,⟨(R Z2714 u84 84),(R Z5693 u100 100),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3712,Z6902,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3895,Z7054,(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4874 u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2055,Z5454,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z5825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4184 u20 20) u84 84),Z7170,(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z5123 u20 20) u84 84) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2347 u125 125),(R Z5550 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,(R Z6557 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z476 90),(R Z4486 u100 100),Z7380,(R u90 Z476 90)⟩,⟨Z1558,(R (R Z5189 u20 20) u84 84),Z1558,Z1558⟩,⟨(R Z2584 u34 34),(R Z5637 u96 96),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3551,Z6809,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4753 u20 20) u84 84),Z7641,(R u7 Z710 7)⟩,⟨Z1825,(R Z5275 u86 86),Z1825,Z1825⟩,⟨Z2744,Z5710,Z2744,Z2744⟩,⟨Z3758,Z6923,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4008,Z7077,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2097 57),Z5481,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z5855,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u86 86),Z7212,(R u71 Z328 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2411,(R Z5573 u93 93),Z2411,Z2411⟩,⟨Z3385,Z6729,Z3385,Z3385⟩⟩,⟨⟨Z522,Z4534,Z7439,Z522⟩,⟨Z1614,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1614,Z1614⟩,⟨Z2637,(R Z5658 u100 100),Z2637,Z2637⟩,⟨Z3615,(R Z6845 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4772 u86 86) u100 100),(R Z7732 u119 119),(R u71 Z748 71)⟩,⟨Z1903,(R Z5294 u86 86),Z1903,Z1903⟩,⟨(R u62 Z2790 62),Z5736,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3799,Z6950,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4135 u20 20) u84 84) u93 93),Z7105,Z156⟩,⟨Z1083,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1083,Z1083⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5506,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u108 Z3107 108),Z5971,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4364,(R Z7255 u28 28),(R u7 Z344 7)⟩,⟨Z1372,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1372,Z1372⟩,⟨(R Z2452 u107 107),(R (R Z5591 u96 96) u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,Z6749,Z3446,Z3446⟩⟩,⟨⟨Z578,(R Z4618 u107 107),Z7486,Z578⟩,⟨(R u65 Z1703 65),(R (R Z5241 u86 86) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R (R Z5675 u100 100) u107 107),Z2668,Z2668⟩,⟨Z3663,Z6884,Z3663,Z3663⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4820 u93 93),(R (R Z7767 u28 28) u119 119),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1950 u34 34),(R (R Z5418 u93 93) u96 96),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2851,Z5770,Z2851,Z2851⟩,⟨Z3830,Z6983,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7039,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4850 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),(R Z5442 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R Z5805 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4167 u20 20) u84 84),Z7152,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R (R Z5531 u93 93) u100 100),Z2310,Z2310⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6323,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4448 u96 96),Z7332,(R u65 Z421 65)⟩,⟨(R u90 Z1436 90),(R (R Z5177 u20 20) u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2541 121),(R Z5616 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z6790,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z653 14),Z4686,(R Z7592 u28 28),(R u14 Z653 14)⟩,⟨Z1773,(R Z5262 u86 86),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5697 u100 100),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3718,Z6906,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),Z7059,(R u65 Z33 65)⟩,⟨Z935,Z4881,Z935,Z935⟩,⟨Z2070,Z5459,Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4199 u86 86) u93 93),Z7188,(R u7 Z314 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5559 u93 93),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3341,Z6714,Z3341,Z3341⟩⟩,⟨⟨(R Z488 u78 78),(R Z4504 u100 100),Z7402,(R Z488 u78 78)⟩,⟨Z1566,(R (R Z5208 u86 86) u93 93),Z1566,Z1566⟩,⟨(R u98 Z2596 98),(R Z5642 u96 96),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3579,Z6818,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4757 u20 20) u84 84),Z7654,(R u7 Z719 7)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5279 u86 86) u107 107),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z5714,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3763,Z6933,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4022,Z7083,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1044,(R (R (R Z5063 u20 20) u84 84) u86 86),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5487,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z5860,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4252 u86 86),Z7227,(R u71 Z332 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5144 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2425,(R Z5578 u93 93),Z2425,Z2425⟩,⟨Z3412,Z6733,Z3412,Z3412⟩⟩,⟨⟨(R Z541 u107 107),Z4552,(R Z7448 u28 28),(R Z541 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5227 u86 86) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2648,(R (R Z5663 u100 100) u107 107),Z2648,Z2648⟩,⟨Z3619,Z6851,Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z4780 u86 86),(R Z7739 u28 28),Z758⟩,⟨Z1911,(R Z5300 u86 86),Z1911,Z1911⟩,⟨Z2827,Z5741,Z2827,Z2827⟩,⟨Z3806,Z6965,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7113,(R Z164 u20 20)⟩,⟨(R Z1100 u30 30),(R (R Z5095 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2210 u44 44),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6043,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4394 u93 93),Z7262,(R u71 Z364 71)⟩,⟨Z1377,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1377,Z1377⟩,⟨Z2469,(R (R Z5595 u96 96) u100 100),Z2469,Z2469⟩,⟨Z3456,(R Z6754 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u108 Z585 108),Z4628,Z7510,(R u108 Z585 108)⟩,⟨(R u98 Z1746 98),(R (R Z5245 u86 86) u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2674,(R Z5680 u100 100),Z2674,Z2674⟩,⟨Z3670,Z6888,Z3670,Z3670⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4826 u96 96) u100 100),Z7780,(R Z809 u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5423 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2885,Z5779,Z2885,Z2885⟩,⟨Z3837,(R Z6992 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7043 u28 28),(R u65 Z20 65)⟩,⟨Z864,Z4855,Z864,Z864⟩,⟨Z2042,(R Z5446 u100 100),Z2042,Z2042⟩,⟨(R u57 Z2942 57),(R Z5812 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R (R Z4172 u20 20) u84 84),(R Z7157 u119 119),Z270⟩,⟨Z1182,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1182,Z1182⟩,⟨Z2332,(R Z5536 u93 93),Z2332,Z2332⟩,⟨Z3317,Z6357,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4459 u96 96),(R Z7343 u28 28),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5181 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),(R (R Z5624 u96 96) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z6794,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z663 14),Z4706,Z7598,(R u14 Z663 14)⟩,⟨Z1791,(R Z5266 u86 86),Z1791,Z1791⟩,⟨Z2723,(R Z5701 u100 100),Z2723,Z2723⟩,⟨Z3737,Z6914,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3979 u20 20) u84 84),Z7068,(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z4887,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2078 u100 100),Z5468,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3018,Z5837,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4219 u86 86) u107 107),Z7195,(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2365 62),(R Z5563 u93 93),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6718,Z3355,Z3355⟩⟩,⟨⟨Z500,(R Z4510 u100 100),Z7416,Z500⟩,⟨Z1597,(R Z5212 u86 86),Z1597,Z1597⟩,⟨Z2619,(R Z5648 u96 96),Z2619,Z2619⟩,⟨Z3594,(R Z6829 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4761 u20 20) u84 84),(R Z7690 u28 28),(R u7 Z725 7)⟩,⟨Z1893,(R (R Z5284 u86 86) u107 107),Z1893,Z1893⟩,⟨(R u62 Z2774 62),(R Z5720 u107 107),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3778,Z6937,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,Z7090,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u86 86),(R (R (R Z5067 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2136,Z5494,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z5866,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4330,(R Z7238 u28 28),(R u7 Z336 7)⟩,⟨Z1361,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1361,Z1361⟩,⟨Z2435,(R Z5583 u93 93),Z2435,Z2435⟩,⟨Z3425,(R Z6738 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z546,Z4570,Z7456,Z546⟩,⟨(R u1 Z1675 1),(R (R Z5232 u86 86) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u119 119),(R Z5667 u100 100),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3645,Z6866,Z3645,Z3645⟩⟩,⟨⟨(R u14 Z771 14),(R Z4800 u96 96),(R Z7751 u28 28),(R u14 Z771 14)⟩,⟨Z1921,(R Z5304 u86 86),Z1921,Z1921⟩,⟨Z2832,Z5748,Z2832,Z2832⟩,⟨Z3821,(R Z6970 u119 119),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4148 u20 20) u84 84),Z7122,(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2281 108),(R (R Z5516 u93 93) u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 Z3182 62),Z6059,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4404 u93 93),Z7281,(R u71 Z368 71)⟩,⟨Z1384,(R (R Z5165 u20 20) u84 84),Z1384,Z1384⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5600 u96 96),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3472,Z6761,Z3472,Z3472⟩⟩,⟨⟨(R u108 Z590 108),Z4650,(R Z7524 u28 28),(R u108 Z590 108)⟩,⟨(R u98 Z1758 98),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2683,(R Z5684 u100 100),Z2683,Z2683⟩,⟨Z3689,Z6892,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R Z4836 u96 96),(R Z7796 u119 119),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R Z5428 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z5783,Z2897,Z2897⟩,⟨Z3854,(R Z6999 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7019,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4841 u100 100),Z7846,(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),(R Z5790 u107 107),(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7130 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R (R Z5524 u93 93) u100 100),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z3231,Z6151,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u93 93),Z7295,(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5170 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5607 u96 96),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3498,Z6780,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z609 14),Z4660,(R Z7538 u119 119),(R u14 Z609 14)⟩,⟨(R u98 Z1763 98),(R (R Z5254 u86 86) u100 100),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2697,(R Z5690 u100 100),Z2697,Z2697⟩,⟨Z3707,Z6899,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7051,(R u65 Z26 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4869 u107 107),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z2052,(R Z5451 u100 100),Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z5818,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4180 u20 20) u84 84),Z7164,(R u7 Z302 7)⟩,⟨Z1206,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1206,Z1206⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5544 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,Z6497,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z453 14),(R Z4476 u100 100),(R Z7359 u28 28),(R u14 Z453 14)⟩,⟨Z1555,(R (R Z5186 u20 20) u84 84),Z1555,Z1555⟩,⟨Z2561,(R Z5631 u96 96),Z2561,Z2561⟩,⟨Z3546,Z6806,Z3546,Z3546⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4727,(R Z7633 u28 28),(R (R u14 Z678 14) u30 30)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5272 u86 86),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2740,(R Z5706 u100 100),Z2740,Z2740⟩,⟨Z3754,Z6919,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u93 93),Z7073,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z4900,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5476 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z5846,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4232 u86 86),Z7203,(R u71 Z325 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2404,(R Z5570 u93 93),Z2404,Z2404⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨Z517,Z4526,Z7432,Z517⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5219 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2633,(R Z5655 u100 100),Z2633,Z2633⟩,⟨Z3611,(R Z6841 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4766 u20 20) u84 84),Z7716,(R u71 Z742 71)⟩,⟨Z1899,(R Z5290 u86 86),Z1899,Z1899⟩,⟨(R u62 Z2786 62),Z5730,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3787,Z6944,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4131 u20 20) u84 84),Z7100,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1079,Z1079⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5500,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5957,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4350,(R Z7251 u28 28),(R u7 Z341 7)⟩,⟨(R Z1366 u28 28),(R (R Z5154 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2449 u107 107),(R (R Z5588 u96 96) u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3437,Z6745,Z3437,Z3437⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4602 u107 107),Z7472,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),(R (R Z5237 u86 86) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u119 119),(R (R Z5672 u100 100) u107 107),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3656,Z6876,Z3656,Z3656⟩⟩,⟨⟨Z783,(R (R Z4813 u93 93) u96 96),(R Z7760 u28 28),Z783⟩,⟨(R Z1945 u34 34),(R Z5310 u86 86),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2848,Z5761,Z2848,Z2848⟩,⟨Z3826,Z6976,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7034,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4845 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z5438 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z5796 u107 107),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4163 u20 20) u84 84),(R (R Z7136 u28 28) u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R (R Z5528 u93 93) u100 100),Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R Z6309 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4432 u96 96),Z7301,(R u1 Z402 1)⟩,⟨(R u90 Z1423 90),(R (R Z5174 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u57 Z2518 57),(R Z5611 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6786,Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4676,(R Z7588 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨Z1768,(R (R Z5259 u86 86) u107 107),Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5694 u100 100),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3713,Z6903,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3903 u20 20) u84 84),Z7055,(R u65 Z30 65)⟩,⟨Z928,(R Z4875 u107 107),Z928,Z928⟩,⟨Z2058,Z5456,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z5826,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4187 u20 20) u84 84),(R Z7172 u119 119),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5124 u20 20) u84 84) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2351 62),(R (R Z5556 u93 93) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,(R Z6563 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z480 90),(R Z4488 u100 100),Z7398,(R u90 Z480 90)⟩,⟨Z1559,(R (R Z5190 u20 20) u84 84),Z1559,Z1559⟩,⟨(R Z2586 u34 34),(R Z5639 u96 96),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3572,Z6812,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4754 u20 20) u84 84) u93 93),(R Z7645 u28 28),(R u7 Z713 7)⟩,⟨Z1828,(R Z5276 u86 86),Z1828,Z1828⟩,⟨Z2745,Z5711,Z2745,Z2745⟩,⟨Z3759,Z6925,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4014 u107 107),Z7079,(R u65 Z66 65)⟩,⟨Z969,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z969,Z969⟩,⟨(R u57 Z2099 57),Z5482,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z5857,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4244 u86 86),(R Z7217 u28 28),(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5141 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2413,(R Z5574 u93 93),Z2413,Z2413⟩,⟨Z3386,(R Z6730 u119 119),Z3386,Z3386⟩⟩,⟨⟨Z525,Z4540,Z7442,Z525⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5223 u86 86) u93 93) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z5659 u100 100),Z2642,Z2642⟩,⟨Z3616,(R Z6846 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z4773 u86 86),(R Z7734 u28 28),(R u71 Z749 71)⟩,⟨Z1905,(R Z5295 u86 86),Z1905,Z1905⟩,⟨(R u62 Z2792 62),Z5737,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,Z6957,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7106 u119 119),Z159⟩,⟨Z1088,(R (R Z5091 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2204,Z5508,Z2204,Z2204⟩,⟨(R u108 Z3117 108),Z6029,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4372 u93 93) u96 96),(R (R Z7256 u28 28) u119 119),(R u71 Z361 71)⟩,⟨Z1373,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R Z2453 u107 107),(R (R Z5592 u96 96) u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3451,Z6750,Z3451,Z3451⟩⟩,⟨⟨(R u108 Z579 108),(R Z4619 u107 107),(R Z7491 u28 28),(R u108 Z579 108)⟩,⟨(R u65 Z1704 65),(R (R Z5242 u86 86) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R (R Z5677 u100 100) u107 107),Z2669,Z2669⟩,⟨Z3665,Z6885,Z3665,Z3665⟩⟩,⟨⟨(R Z806 u78 78),(R Z4822 u93 93),(R (R Z7768 u28 28) u119 119),(R Z806 u78 78)⟩,⟨(R u98 Z1951 98),(R (R Z5419 u93 93) u100 100),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2878,Z5772,Z2878,Z2878⟩,⟨Z3832,Z6987,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,Z7040,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4852,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),(R Z5443 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z5806 u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4168 u20 20) u84 84),Z7153,Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R Z5532 u93 93),Z2316,Z2316⟩,⟨(R (R Z3260 u125 125) u128 128),Z6329,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4450 u96 96),Z7334,(R u65 Z422 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5178 u20 20) u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2542 121),(R (R Z5617 u96 96) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z6791,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z654 14),Z4691,(R Z7594 u28 28),(R u14 Z654 14)⟩,⟨Z1787,(R Z5263 u86 86),Z1787,Z1787⟩,⟨Z2719,(R Z5698 u100 100),Z2719,Z2719⟩,⟨Z3722,(R Z6907 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,Z7061,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z4882,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2071,Z5462,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5834,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4200 u86 86) u93 93),Z7189,(R u7 Z315 7)⟩,⟨Z1235,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1235,Z1235⟩,⟨(R u62 Z2360 62),(R Z5560 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z6715,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4505 u100 100),Z7406,Z493⟩,⟨Z1574,(R (R Z5209 u86 86) u96 96),Z1574,Z1574⟩,⟨(R u98 Z2602 98),(R Z5643 u96 96),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3589,(R Z6819 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4758 u20 20) u84 84),(R Z7659 u119 119),(R u7 Z720 7)⟩,⟨Z1871,(R (R Z5281 u86 86) u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z5715,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3764,Z6934,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4026,Z7084,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1046,(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z5489,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z5863,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4318 u96 96),(R Z7228 u28 28),(R u71 Z333 71)⟩,⟨Z1341,(R (R Z5145 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2426,(R Z5579 u93 93),Z2426,Z2426⟩,⟨Z3413,Z6734,Z3413,Z3413⟩⟩,⟨⟨(R Z543 u107 107),(R Z4554 u107 107),(R Z7450 u28 28),(R Z543 u107 107)⟩,⟨Z1659,(R (R Z5228 u86 86) u93 93),Z1659,Z1659⟩,⟨Z2649,(R Z5664 u100 100),Z2649,Z2649⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩,⟨⟨(R u14 Z761 14),(R Z4781 u86 86),(R (R Z7740 u28 28) u119 119),(R u14 Z761 14)⟩,⟨Z1914,(R Z5301 u86 86),Z1914,Z1914⟩,⟨Z2828,Z5742,Z2828,Z2828⟩,⟨Z3808,Z6966,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7116,(R Z165 u20 20)⟩,⟨(R Z1101 u30 30),(R (R Z5096 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2212 u44 44),(R (R Z5513 u93 93) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6049,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4396 u93 93),Z7275,(R u71 Z365 71)⟩,⟨Z1378,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1378,Z1378⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5596 u96 96) u100 100),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3458,Z6757,Z3458,Z3458⟩⟩,⟨⟨(R u108 Z587 108),Z4636,Z7513,(R u108 Z587 108)⟩,⟨(R u98 Z1755 98),(R (R Z5246 u86 86) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2677,(R Z5681 u100 100),Z2677,Z2677⟩,⟨Z3672,Z6889,Z3672,Z3672⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4830 u96 96),(R Z7781 u119 119),(R (R Z810 u78 78) u96 96)⟩,⟨Z1977,(R Z5424 u93 93),Z1977,Z1977⟩,⟨Z2888,Z5780,Z2888,Z2888⟩,⟨Z3839,(R Z6994 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7046,(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4856,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2044,(R Z5447 u100 100),Z2044,Z2044⟩,⟨(R u57 Z2943 57),(R Z5813 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4176 u20 20) u84 84),Z7158,(R (R Z294 u78 78) u86 86)⟩,⟨Z1197,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1197,Z1197⟩,⟨Z2334,(R Z5538 u93 93),Z2334,Z2334⟩,⟨Z3318,(R Z6409 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4460 u96 96),Z7351,(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R Z5182 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2550 121),(R Z5625 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,Z6795,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z665 14),Z4712,Z7603,(R u14 Z665 14)⟩,⟨Z1803,(R Z5267 u86 86),Z1803,Z1803⟩,⟨Z2726,(R Z5702 u100 100),Z2726,Z2726⟩,⟨Z3738,Z6915,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3980 u20 20) u84 84),Z7069,(R u1 Z38 1)⟩,⟨Z943,Z4888,Z943,Z943⟩,⟨(R Z2079 u100 100),Z5471,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3019 57),Z5840,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4224 u86 86),Z7197,(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5564 u93 93),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3357,Z6719,Z3357,Z3357⟩⟩,⟨⟨Z503,(R Z4512 u100 100),Z7418,Z503⟩,⟨Z1598,(R Z5214 u86 86),Z1598,Z1598⟩,⟨Z2620,(R Z5649 u96 96),Z2620,Z2620⟩,⟨Z3595,Z6834,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4762 u20 20) u84 84),(R Z7692 u28 28),(R u71 Z733 71)⟩,⟨Z1894,(R Z5285 u86 86),Z1894,Z1894⟩,⟨(R u62 Z2777 62),(R Z5723 u107 107),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,Z6939,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,Z7092,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5068 u20 20) u84 84) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5495,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z3069 u107 107),Z5868,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4334 u107 107),Z7243,(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R (R Z5149 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2437,(R Z5584 u93 93),Z2437,Z2437⟩,⟨Z3427,Z6739,Z3427,Z3427⟩⟩,⟨⟨Z547,Z4572,Z7458,Z547⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5233 u86 86) u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2661 u119 119),(R Z5668 u100 100),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3647,Z6867,Z3647,Z3647⟩⟩,⟨⟨(R u14 Z772 14),(R Z4801 u100 100),(R Z7752 u28 28),(R u14 Z772 14)⟩,⟨Z1922,(R Z5305 u86 86),Z1922,Z1922⟩,⟨Z2834,Z5749,Z2834,Z2834⟩,⟨Z3822,Z6971,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4150 u20 20) u84 84),Z7123,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2284 108),(R (R Z5519 u93 93) u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 Z3188 62),(R Z6061 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4407 u93 93),Z7285,(R u71 Z369 71)⟩,⟨Z1385,(R (R Z5166 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u108 Z2485 108),(R Z5601 u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3488,Z6762,Z3488,Z3488⟩⟩,⟨⟨(R u108 Z591 108),Z4652,(R Z7526 u28 28),(R u108 Z591 108)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z5250 u86 86) u100 100),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R Z2689 u20 20),(R Z5685 u100 100),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3690,Z6894,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z819 1),(R Z4837 u96 96),Z7824,(R u1 Z819 1)⟩,⟨(R u7 Z1987 7),(R Z5429 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2899 u64 64),Z5784,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨Z3858,Z7004,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7021 u119 119),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4842 u100 100),(R Z7848 u119 119),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z5435 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),(R Z5791 u107 107),(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4158 u20 20) u84 84),(R Z7131 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R (R Z5525 u93 93) u100 100),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6193 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4420 u93 93),(R Z7297 u28 28),(R u1 Z396 1)⟩,⟨Z1391,(R (R Z5171 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2507,(R (R Z5608 u96 96) u107 107),Z2507,Z2507⟩,⟨Z3500,Z6782,Z3500,Z3500⟩⟩,⟨⟨Z625,Z4662,(R Z7566 u119 119),Z625⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R Z5255 u86 86) u100 100),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2703,(R Z5691 u100 100),Z2703,Z2703⟩,⟨Z3708,(R Z6900 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7052 u119 119),(R u65 Z27 65)⟩,⟨(R u90 Z899 90),(R Z4871 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2053,(R Z5452 u100 100),Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z5821,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4182 u20 20) u84 84),Z7165,(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5548 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3326,Z6527,Z3326,Z3326⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4478 u100 100) u107 107),(R Z7360 u28 28),(R Z464 u26 26)⟩,⟨Z1556,(R (R Z5187 u20 20) u84 84),Z1556,Z1556⟩,⟨(R Z2581 u34 34),(R Z5632 u96 96),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3547,Z6807,Z3547,Z3547⟩⟩,⟨⟨Z705,Z4732,Z7634,Z705⟩,⟨(R Z1817 u107 107),(R Z5273 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2741,(R Z5707 u100 100),Z2741,Z2741⟩,⟨Z3756,Z6920,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u100 100),Z7075,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4901,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5479 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z5848,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4236 u86 86),Z7204,(R u71 Z326 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2407,(R Z5571 u93 93),Z2407,Z2407⟩,⟨Z3382,Z6726,Z3382,Z3382⟩⟩,⟨⟨Z518,Z4528,(R Z7434 u28 28),Z518⟩,⟨(R Z1604 u96 96),(R Z5220 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2634,(R Z5656 u100 100),Z2634,Z2634⟩,⟨Z3613,(R Z6842 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4767 u20 20) u84 84),Z7724,(R u71 Z745 71)⟩,⟨Z1900,(R Z5291 u86 86),Z1900,Z1900⟩,⟨(R u62 Z2787 62),Z5732,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3789,Z6946,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4132 u20 20) u84 84),Z7101,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1080,Z1080⟩,⟨(R u108 Z2166 108),Z5501,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z5959,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4359,(R Z7252 u28 28),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5155 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2450 u107 107),(R (R (R Z5589 u96 96) u100 100) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3439,Z6746,Z3439,Z3439⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4610 u107 107),Z7477,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R (R (R Z5238 u86 86) u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R Z5673 u100 100) u107 107),Z2666,Z2666⟩,⟨Z3658,Z6881,Z3658,Z3658⟩⟩,⟨⟨Z791,(R (R Z4814 u93 93) u100 100),(R Z7761 u28 28),Z791⟩,⟨Z1948,(R Z5311 u86 86),Z1948,Z1948⟩,⟨Z2849,Z5765,Z2849,Z2849⟩,⟨Z3827,Z6980,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,Z7037,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4846 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z5440 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2933 57),(R Z5797 u107 107),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4164 u20 20) u84 84),Z7142,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2304,(R (R Z5529 u93 93) u100 100),Z2304,Z2304⟩,⟨Z3256,(R Z6311 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z415 65),(R Z4440 u96 96),Z7302,(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),(R (R Z5175 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2535 121),(R Z5613 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,Z6787,Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4680,(R Z7590 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1770,(R Z5260 u86 86),Z1770,Z1770⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5695 u100 100),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3715,Z6904,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,Z7056,(R u65 Z31 65)⟩,⟨Z930,Z4876,Z930,Z930⟩,⟨Z2059,Z5457,Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z5830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4188 u20 20) u84 84),Z7173,(R u7 Z309 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5125 u20 20) u84 84) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u62 Z2354 62),(R (R Z5557 u93 93) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z6683,Z3337,Z3337⟩⟩,⟨⟨(R u90 Z482 90),(R Z4496 u100 100),Z7400,(R u90 Z482 90)⟩,⟨Z1560,(R (R Z5191 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u98 Z2589 98),(R Z5640 u96 96),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3574,Z6813,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4755 u20 20) u84 84) u96 96),(R Z7647 u28 28),(R u7 Z714 7)⟩,⟨Z1837,(R (R Z5277 u86 86) u107 107),Z1837,Z1837⟩,⟨Z2764,Z5712,Z2764,Z2764⟩,⟨Z3760,Z6927,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4015 u107 107),Z7080,(R u65 Z67 65)⟩,⟨Z1023,(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z5485,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z5858,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4248 u86 86),Z7222,(R u71 Z330 71)⟩,⟨(R u90 Z1328 90),(R (R Z5142 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2418,(R Z5575 u93 93),Z2418,Z2418⟩,⟨Z3388,Z6731,Z3388,Z3388⟩⟩,⟨⟨Z531,Z4544,(R Z7444 u28 28),Z531⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5224 u86 86) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z5660 u100 100),Z2643,Z2643⟩,⟨Z3617,(R (R Z6847 u28 28) u119 119),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z4777 u86 86),(R Z7736 u28 28),(R u71 Z751 71)⟩,⟨Z1908,(R Z5296 u86 86),Z1908,Z1908⟩,⟨Z2795,Z5739,Z2795,Z2795⟩,⟨Z3803,Z6960,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7107,(R Z162 u20 20)⟩,⟨Z1095,(R (R Z5092 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2207,(R (R (R Z5509 u93 93) u96 96) u100 100),Z2207,Z2207⟩,⟨(R (R Z3119 u122 122) u128 128),Z6031,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4380 u93 93),Z7258,(R u71 Z362 71)⟩,⟨Z1375,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1375,Z1375⟩,⟨Z2454,(R (R Z5593 u96 96) u100 100),Z2454,Z2454⟩,⟨Z3452,Z6751,Z3452,Z3452⟩⟩,⟨⟨(R u108 Z581 108),Z4624,(R Z7502 u28 28),(R u108 Z581 108)⟩,⟨(R u98 Z1743 98),(R (R Z5243 u86 86) u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2671,(R (R Z5678 u100 100) u107 107),Z2671,Z2671⟩,⟨Z3666,Z6886,Z3666,Z3666⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4824 u93 93),Z7777,(R (R Z807 u78 78) u96 96)⟩,⟨(R u98 Z1957 98),(R Z5421 u93 93),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2882,Z5775,Z2882,Z2882⟩,⟨Z3833,Z6989,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,Z7041,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4853,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z5444 u100 100),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z5807 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z263,(R (R Z4170 u20 20) u84 84),Z7155,Z263⟩,⟨(R u71 Z1169 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R Z5534 u93 93),Z2318,Z2318⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z6341,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4452 u96 96),Z7337,(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5179 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R (R Z5618 u96 96) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z6792 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z656 14),Z4700,(R Z7595 u28 28),(R u14 Z656 14)⟩,⟨Z1788,(R Z5264 u86 86),Z1788,Z1788⟩,⟨Z2720,(R Z5699 u100 100),Z2720,Z2720⟩,⟨Z3733,Z6911,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3977 u20 20) u84 84),Z7063,Z35⟩,⟨(R Z940 u20 20),Z4883,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2076,Z5465,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5835,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4204 u86 86) u96 96),Z7191,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),(R Z5561 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z6716,Z3352,Z3352⟩⟩,⟨⟨Z496,(R Z4507 u100 100),Z7412,Z496⟩,⟨Z1578,(R (R Z5210 u86 86) u100 100),Z1578,Z1578⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5645 u96 96),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3591,Z6822,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4759 u20 20) u84 84) u107 107),Z7676,(R u7 Z722 7)⟩,⟨Z1874,(R (R Z5282 u86 86) u107 107),Z1874,Z1874⟩,⟨(R (R Z2770 u118 118) u125 125),Z5716,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3775,Z6935,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,Z4028,(R Z7085 u28 28),Z88⟩,⟨Z1049,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z5492,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z5864,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z334,(R Z4322 u100 100),Z7233,Z334⟩,⟨Z1355,(R (R Z5146 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2430,(R Z5580 u93 93),Z2430,Z2430⟩,⟨Z3422,Z6735,Z3422,Z3422⟩⟩,⟨⟨(R Z544 u107 107),Z4564,(R Z7451 u28 28),(R Z544 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5229 u86 86) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z5665 u100 100),Z2655,Z2655⟩,⟨Z3642,Z6854,Z3642,Z3642⟩⟩,⟨⟨Z768,(R Z4782 u86 86),(R Z7748 u28 28),Z768⟩,⟨Z1919,(R Z5302 u86 86),Z1919,Z1919⟩,⟨Z2829,Z5746,Z2829,Z2829⟩,⟨Z3813,Z6968,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7118 u28 28),(R Z166 u20 20)⟩,⟨(R Z1102 u30 30),(R (R Z5097 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2213 u44 44),(R (R Z5514 u93 93) u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6051,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4399 u93 93),Z7276,(R u71 Z366 71)⟩,⟨Z1379,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1379,Z1379⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5597 u96 96) u100 100),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3469,Z6758,Z3469,Z3469⟩⟩,⟨⟨(R u108 Z588 108),Z4642,Z7520,(R u108 Z588 108)⟩,⟨(R u98 Z1756 98),(R (R Z5247 u86 86) u100 100),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2678,(R Z5682 u100 100),Z2678,Z2678⟩,⟨Z3675,Z6890,Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z4832 u96 96),Z7788,Z811⟩,⟨(R u7 Z1981 7),(R Z5425 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2891,Z5781,Z2891,Z2891⟩,⟨Z3840,(R Z6996 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7047,(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4857,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2047,(R Z5448 u100 100),Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R Z5814 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4177 u20 20) u84 84),Z7160,(R Z295 u78 78)⟩,⟨Z1198,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1198,Z1198⟩,⟨Z2336,(R Z5540 u93 93),Z2336,Z2336⟩,⟨Z3319,(R Z6411 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4464 u96 96),(R Z7355 u28 28),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5183 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2551 121),(R Z5626 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z6796 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z667 14),Z4716,(R Z7622 u119 119),(R u14 Z667 14)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5269 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2729,(R Z5703 u100 100),Z2729,Z2729⟩,⟨Z3739,(R Z6916 u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u86 86),Z7070,(R u1 Z40 1)⟩,⟨Z956,Z4891,Z956,Z956⟩,⟨(R Z2081 u100 100),Z5472,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),Z5841,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4227 u86 86),Z7199,(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5565 u93 93),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3359,Z6720,Z3359,Z3359⟩⟩,⟨⟨Z512,Z4516,Z7421,Z512⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5215 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2623,(R Z5650 u96 96),Z2623,Z2623⟩,⟨Z3596,Z6837,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4763 u20 20) u84 84),(R Z7695 u28 28),(R u71 Z736 71)⟩,⟨Z1895,(R Z5286 u86 86),Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R Z5724 u107 107),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3782,Z6940,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,Z7095,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5069 u20 20) u84 84) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2159 u44 44),Z5496,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z5869,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),Z4340,Z7246,(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R Z5150 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2441,(R Z5585 u93 93),Z2441,Z2441⟩,⟨Z3428,Z6741,Z3428,Z3428⟩⟩,⟨⟨Z548,Z4580,Z7459,Z548⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5234 u86 86) u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2662 u119 119),(R Z5669 u100 100),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3649,Z6869,Z3649,Z3649⟩⟩,⟨⟨(R u14 Z773 14),Z4807,(R (R Z7753 u28 28) u119 119),(R u14 Z773 14)⟩,⟨Z1923,(R Z5307 u86 86),Z1923,Z1923⟩,⟨Z2836,Z5750,Z2836,Z2836⟩,⟨Z3823,(R Z6972 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4151 u20 20) u84 84),Z7126,(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2287 108),(R (R Z5521 u93 93) u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u62 Z3191 62),Z6067,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4408 u93 93),Z7290,(R u71 Z370 71)⟩,⟨Z1387,(R (R Z5167 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u108 Z2487 108),(R Z5604 u96 96),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3489,Z6764,Z3489,Z3489⟩⟩,⟨⟨(R u108 Z592 108),Z4654,(R Z7529 u28 28),(R u108 Z592 108)⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5251 u86 86) u100 100),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R Z2691 u20 20),(R Z5686 u100 100),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3691,Z6895,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z821 1),(R Z4838 u100 100),Z7830,(R u1 Z821 1)⟩,⟨(R u7 Z1990 7),(R Z5430 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2900 u64 64),Z5785,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3859,Z7006,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7029,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4843 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z5436 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2927 u118 118) u119 119),(R Z5793 u107 107),(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4160 u20 20) u84 84),(R Z7132 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R (R Z5526 u93 93) u100 100),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨(R Z3233 u64 64),Z6265,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4422 u96 96) u100 100),Z7298,(R u1 Z398 1)⟩,⟨Z1392,(R (R Z5172 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R Z5609 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z6783 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z638,Z4666,(R Z7568 u28 28),Z638⟩,⟨Z1765,(R (R Z5256 u86 86) u100 100),Z1765,Z1765⟩,⟨(R Z2713 u100 100),(R Z5692 u100 100),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3710,Z6901,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7053,(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R Z4872 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2054,(R Z5453 u100 100),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z5822,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4183 u20 20) u84 84),(R Z7166 u119 119),(R u7 Z305 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5122 u20 20) u84 84) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5549 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3328,(R Z6533 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z469 90),(R Z4484 u100 100),Z7367,(R u90 Z469 90)⟩,⟨Z1557,(R (R Z5188 u20 20) u84 84),Z1557,Z1557⟩,⟨Z2582,(R Z5636 u96 96),Z2582,Z2582⟩,⟨Z3550,(R Z6808 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4751 u20 20) u84 84) u86 86),Z7637,(R u7 Z707 7)⟩,⟨Z1824,(R Z5274 u86 86),Z1824,Z1824⟩,⟨Z2743,Z5709,Z2743,Z2743⟩,⟨Z3757,(R Z6922 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,Z7076,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5058 u20 20) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5480 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z5852,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4238 u86 86),Z7210,(R u71 Z327 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5138 u20 20) u84 84),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2408,(R Z5572 u93 93),Z2408,Z2408⟩,⟨Z3384,Z6728,Z3384,Z3384⟩⟩,⟨⟨Z519,Z4532,Z7435,Z519⟩,⟨(R Z1605 u93 93),(R Z5221 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2635,(R Z5657 u100 100),Z2635,Z2635⟩,⟨Z3614,(R Z6843 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4771 u86 86) u96 96),Z7730,(R u71 Z746 71)⟩,⟨Z1902,(R Z5292 u86 86),Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z5734,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3795,Z6948,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4134 u20 20) u84 84) u93 93),Z7102,Z141⟩,⟨Z1082,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1082,Z1082⟩,⟨(R u98 Z2171 98),Z5502,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u108 Z3105 108),Z5969,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z343 7),Z4360,(R Z7254 u28 28),(R u7 Z343 7)⟩,⟨Z1370,(R (R Z5156 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2451,(R (R Z5590 u96 96) u100 100),Z2451,Z2451⟩,⟨Z3443,(R Z6747 u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u108 Z576 108),(R Z4614 u107 107),Z7481,(R u108 Z576 108)⟩,⟨(R u65 Z1701 65),(R (R Z5240 u86 86) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,(R (R Z5674 u100 100) u107 107),Z2667,Z2667⟩,⟨Z3661,(R Z6883 u119 119),Z3661,Z3661⟩⟩,⟨⟨Z802,(R Z4818 u93 93),(R (R Z7762 u28 28) u119 119),Z802⟩,⟨(R Z1949 u34 34),(R Z5312 u86 86),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2850,Z5766,Z2850,Z2850⟩,⟨Z3829,(R Z6982 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,Z7038,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4847 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),(R Z5441 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),(R Z5800 u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4166 u20 20) u84 84),Z7143,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R (R Z5530 u93 93) u100 100),Z2306,Z2306⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6321,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4444 u96 96),(R Z7322 u28 28),(R u65 Z418 65)⟩,⟨Z1430,(R (R Z5176 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u121 Z2538 121),(R Z5615 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,Z6788,Z3517,Z3517⟩⟩,⟨⟨(R Z651 u93 93),Z4684,(R Z7591 u28 28),(R Z651 u93 93)⟩,⟨Z1771,(R Z5261 u86 86),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5696 u100 100),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3716,Z6905,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3931,(R Z7058 u28 28),(R u65 Z32 65)⟩,⟨Z932,Z4878,Z932,Z932⟩,⟨Z2064,Z5458,Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z5831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4197 u86 86) u93 93),(R Z7178 u28 28),(R u7 Z310 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5126 u20 20) u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 Z2356 62),(R (R Z5558 u93 93) u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,Z6713,Z3339,Z3339⟩⟩,⟨⟨(R u90 Z486 90),(R Z4500 u100 100),(R Z7401 u28 28),(R u90 Z486 90)⟩,⟨Z1563,(R (R Z5192 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2590,(R Z5641 u96 96),Z2590,Z2590⟩,⟨Z3575,(R Z6817 u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4756 u20 20) u84 84) u100 100),(R Z7650 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5278 u86 86) u107 107),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z5713,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3762,Z6932,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4020,(R Z7081 u119 119),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1032,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z5486,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z5859,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4251 u86 86),Z7224,(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5143 u20 20) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2423,(R Z5576 u93 93),Z2423,Z2423⟩,⟨Z3390,Z6732,Z3390,Z3390⟩⟩,⟨⟨Z540,Z4548,(R Z7446 u28 28),Z540⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5225 u86 86) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2647,(R Z5661 u100 100),Z2647,Z2647⟩,⟨Z3618,Z6849,Z3618,Z3618⟩⟩,⟨⟨Z754,(R Z4778 u86 86),(R Z7738 u28 28),Z754⟩,⟨Z1909,(R Z5299 u86 86),Z1909,Z1909⟩,⟨Z2826,Z5740,Z2826,Z2826⟩,⟨Z3805,(R Z6961 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z7108 u28 28),Z163⟩,⟨(R Z1098 u30 30),(R (R Z5094 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2209,(R (R Z5511 u93 93) u96 96),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6041,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4392 u93 93),Z7260,(R u71 Z363 71)⟩,⟨Z1376,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1376,Z1376⟩,⟨Z2463,(R (R Z5594 u96 96) u100 100),Z2463,Z2463⟩,⟨Z3454,Z6753,Z3454,Z3454⟩⟩,⟨⟨(R u108 Z582 108),Z4626,Z7503,(R u108 Z582 108)⟩,⟨(R u98 Z1744 98),(R (R Z5244 u86 86) u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2672,(R (R Z5679 u100 100) u107 107),Z2672,Z2672⟩,⟨Z3668,Z6887,Z3668,Z3668⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4825 u93 93),Z7779,(R (R Z808 u78 78) u96 96)⟩,⟨(R u98 Z1963 98),(R (R Z5422 u93 93) u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2884,Z5777,Z2884,Z2884⟩,⟨Z3835,Z6990,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,Z7042,(R u65 Z19 65)⟩,⟨Z859,Z4854,Z859,Z859⟩,⟨Z2041,(R (R Z5445 u100 100) u107 107),Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z5810 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4171 u20 20) u84 84),Z7156,(R u14 Z267 14)⟩,⟨(R u71 Z1172 71),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2320,(R Z5535 u93 93),Z2320,Z2320⟩,⟨(R (R Z3263 u119 119) u125 125),Z6343,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4456 u96 96),Z7341,(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R Z5180 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z5623 u96 96) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z6793,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z657 14),Z4702,(R (R Z7596 u28 28) u119 119),(R u14 Z657 14)⟩,⟨Z1790,(R Z5265 u86 86),Z1790,Z1790⟩,⟨Z2722,(R Z5700 u100 100),Z2722,Z2722⟩,⟨Z3735,Z6912,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u20 20) u84 84),Z7065,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4886,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2077 u100 100),Z5466,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5836,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4215 u86 86),(R Z7192 u28 28),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5562 u93 93),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3353,Z6717,Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4508 u100 100),(R Z7413 u28 28),Z499⟩,⟨Z1579,(R Z5211 u86 86),Z1579,Z1579⟩,⟨Z2613,(R Z5646 u96 96),Z2613,Z2613⟩,⟨Z3593,Z6827,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4760 u20 20) u84 84),(R Z7688 u28 28),(R u7 Z723 7)⟩,⟨Z1879,(R (R Z5283 u86 86) u107 107),Z1879,Z1879⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z5719 u107 107),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3776,(R Z6936 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,Z7088,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5066 u20 20) u84 84) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2131 u107 107),Z5493,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3057 121),Z5865,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4328,Z7236,(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5147 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2431,(R Z5582 u93 93),Z2431,Z2431⟩,⟨Z3424,Z6737,Z3424,Z3424⟩⟩,⟨⟨(R Z545 u107 107),Z4568,(R (R Z7452 u28 28) u119 119),(R Z545 u107 107)⟩,⟨(R u1 Z1674 1),(R (R Z5231 u86 86) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2659,(R Z5666 u100 100),Z2659,Z2659⟩,⟨Z3644,(R Z6855 u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u14 Z770 14),(R Z4799 u93 93),(R Z7749 u28 28),(R u14 Z770 14)⟩,⟨Z1920,(R Z5303 u86 86),Z1920,Z1920⟩,⟨Z2830,Z5747,Z2830,Z2830⟩,⟨Z3818,Z6969,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4146 u20 20) u84 84),Z7121,(R Z188 u84 84)⟩,⟨Z1129,(R (R Z5098 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 Z2280 108),(R (R Z5515 u93 93) u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3181 62),Z6057,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4400 u93 93),Z7278,(R u71 Z367 71)⟩,⟨Z1381,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1381,Z1381⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5598 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3471,Z6759,Z3471,Z3471⟩⟩,⟨⟨Z589,Z4644,(R Z7522 u28 28),Z589⟩,⟨(R u98 Z1757 98),(R (R Z5248 u86 86) u100 100),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2680,(R Z5683 u100 100),Z2680,Z2680⟩,⟨Z3677,(R Z6891 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R Z4834 u96 96),Z7789,(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z5426 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2894,Z5782,Z2894,Z2894⟩,⟨Z3841,(R Z6998 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7048,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z4866,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2048,(R Z5449 u100 100),Z2048,Z2048⟩,⟨(R u57 Z2946 57),(R Z5816 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4178 u20 20) u84 84),Z7161,(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2339,(R Z5541 u93 93),Z2339,Z2339⟩,⟨Z3321,Z6449,Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4468 u96 96),(R Z7356 u28 28),Z436⟩,⟨Z1553,(R (R Z5184 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2556,(R Z5629 u96 96),Z2556,Z2556⟩,⟨Z3534,Z6799,Z3534,Z3534⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4719,Z7625,(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1814 u100 100),(R Z5270 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,(R Z5704 u100 100),Z2731,Z2731⟩,⟨Z3750,Z6917,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u86 86),Z7071,(R u1 Z41 1)⟩,⟨Z958,Z4894,Z958,Z958⟩,⟨(R Z2082 u100 100),(R Z5474 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3021 57),Z5842,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4228 u86 86),Z7200,(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z5566 u93 93),Z2401,Z2401⟩,⟨Z3372,(R Z6721 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z4518 u107 107),Z7425,Z514⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5216 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2629,(R Z5652 u96 96),Z2629,Z2629⟩,⟨Z3609,(R Z6838 u119 119),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4764 u20 20) u84 84),Z7703,(R u71 Z739 71)⟩,⟨Z1897,(R Z5288 u86 86),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z5726,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,Z6941,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7096,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),(R (R (R Z5070 u20 20) u84 84) u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2160 u34 34) u44 44),Z5497,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z5871,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4342,(R Z7248 u28 28),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R (R Z5152 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2443,(R Z5586 u93 93),Z2443,Z2443⟩,⟨Z3430,Z6742,Z3430,Z3430⟩⟩,⟨⟨Z551,(R Z4590 u107 107),Z7469,Z551⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2663,(R Z5670 u100 100),Z2663,Z2663⟩,⟨Z3651,Z6872,Z3651,Z3651⟩⟩,⟨⟨(R u14 Z774 14),Z4811,(R Z7754 u28 28),(R u14 Z774 14)⟩,⟨Z1924,(R Z5308 u86 86),Z1924,Z1924⟩,⟨Z2838,Z5752,Z2838,Z2838⟩,⟨Z3824,Z6973,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4152 u20 20) u84 84),(R Z7127 u119 119),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z5522 u93 93) u100 100),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6073,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z386,(R Z4411 u93 93),Z7293,Z386⟩,⟨Z1388,(R (R Z5168 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2489,(R Z5605 u96 96),Z2489,Z2489⟩,⟨Z3491,(R Z6769 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z593,Z4656,Z7534,Z593⟩,⟨(R (R u98 Z1761 98) u100 100),(R (R Z5252 u86 86) u100 100),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2693,(R Z5687 u100 100),Z2693,Z2693⟩,⟨Z3694,Z6896,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z823 1),(R Z4839 u100 100),(R Z7832 u119 119),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2904 u64 64),Z5786,(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨Z3860,Z7007,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37941 ok37941)
