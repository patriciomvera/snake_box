import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s12775 : Store4 := (node (node (node (node (node (lf 548883) (lf 4228309015) (lf 1974503) (lf 100067638165556)) (node (lf 14161191059) (lf 1468229559387799623) (lf 8121147495) (lf 8265105231896812109908)) (node (lf 4228128799) (lf 14430150867) (lf 3342663) (lf 6494001593950499291158)) (node (lf 401445) (lf 6510321693) (lf 100065759117336) (lf 7674755349754201849888))) (node (node (lf 11074183301) (lf 8120623129) (lf 7315742765) (lf 117659958689846)) (node (lf 117110136316053) (lf 129206375243971) (lf 892989) (lf 136355146301546)) (node (lf 53328528777241) (lf 9003002018649834291348) (lf 3490133) (lf 7305793441184017317910)) (node (lf 95119232770189) (lf 123160269340878) (lf 8265105198911463276568) (lf 7969930282029413957674))) (node (node (lf 918828892453707908) (lf 12819292319) (lf 131407411994831) (lf 136353133035596)) (node (lf 118209782210711) (lf 8707854107422429315212) (lf 3244301) (lf 8781325796003048243212)) (node (lf 11476983971) (lf 48934106603545) (lf 3506533) (lf 7674566195271317061658)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 1277980) (lf 8191291225207982391364))) (node (node (lf 5435957261) (lf 46734412128261) (lf 2007251) (lf 131956831289446)) (node (lf 1269787) (lf 16040714443) (lf 3326241) (lf 8781623033578455236620)) (node (lf 810742502000967812) (lf 16711885013) (lf 3449251) (lf 7969930273233320935450)) (node (lf 12148170915) (lf 1876069) (lf 1409068) (lf 12148170915)))) (node (node (node (lf 1597573) (lf 100617327796375) (lf 2040049) (lf 123157382692916)) (node (lf 1220629) (lf 127008023044291) (lf 7986798647) (lf 128657088397396)) (node (lf 6375596059) (lf 14430134419) (lf 3342667) (lf 7674611229068567592982)) (node (lf 11745468587) (lf 15101305045) (lf 123155503644696) (lf 8781587015776552484896))) (node (node (lf 83572548509828) (lf 991257) (lf 7315693645) (lf 1490998)) (node (lf 117110136283269) (lf 128656686538946) (lf 2105565) (lf 6124994647185017716744)) (node (lf 123705863938201) (lf 103367511432038939215151174) (lf 3391835) (lf 7453376400973216923670)) (node (lf 1062946280693907596) (lf 1008928926440472734) (lf 123155503644696) (lf 8781541988576371720240))) (node (node (lf 647215) (lf 5033730115) (lf 1080995317645164718) (lf 128657088397396)) (node (lf 2214797335) (lf 5436465223) (lf 3260687) (lf 7231844329804901122060)) (node (lf 15235113123) (lf 66526963769429) (lf 3424615) (lf 7674611231267590848538)) (node (lf 16040452263) (lf 6913040483) (lf 9150666010240467468316) (lf 7674755370644922777670))) (node (node (lf 9731940489) (lf 117111747289283) (lf 1859795) (lf 136355548954736)) (node (lf 1286173) (lf 12396644407632502292496) (lf 3309873) (lf 5903651740395191353366)) (node (lf 1026919682631049348) (lf 15101272217) (lf 3375485) (lf 7305703374689027883040)) (node (lf 12282388627) (lf 13134604257418382180388) (lf 9150503889449974857772) (lf 12282388627)))) (node (node (node (lf 106663500726404) (lf 1107989974220161174) (lf 13355938164705535475754) (lf 136351522422836)) (node (lf 99516071190675) (lf 1613961) (lf 16577781975) (lf 128657222615126)) (node (lf 12819112095) (lf 102762974726248130400632900) (lf 3244369) (lf 7305703369191469744150)) (node (lf 15771984035) (lf 14832803997) (lf 7822338305145354944536) (lf 7969786164642314584102))) (node (node (lf 9887797121270329483268) (lf 12752076954) (lf 15906726093) (lf 126456051843126)) (node (lf 47832447000599) (lf 42336231399437) (lf 17249018081) (lf 7969741112153366380552)) (node (lf 1008894837687255184) (lf 8191327264458147414166) (lf 3318163) (lf 7674755344256643710998)) (node (lf 4228259887) (lf 53332690018337) (lf 94568469331996) (lf 8781623053369664536624))) (node (node (lf 1695889) (lf 15235326147) (lf 16175177937) (lf 123159664394326)) (node (lf 119307280507029) (lf 7449731147) (lf 3227927) (lf 7305676342096147333132)) (node (lf 6778363941) (lf 14564384981) (lf 3408241) (lf 7969786158045244817434)) (node (lf 1080961229026328720) (lf 15772459235) (lf 8633895976193365557292) (lf 8191327255104513048646))) (node (node (lf 11879456905) (lf 15369674949) (lf 991349) (lf 9150593979034708475980)) (node (lf 86322065875085) (lf 15101206733) (lf 3350935) (lf 8781343815899115896854)) (node (lf 127005875364007) (lf 1558297154291384346) (lf 3473789) (lf 7674701306558673305632)) (node (lf 93091568025196665124454420) (lf 13208400242012121219110) (lf 8855464070661142249516) (lf 93091568025196665124454420)))) (node (node (node (lf 10000343173) (lf 3691421721) (lf 1062978719843958954) (lf 117659824472116)) (node (lf 99516339658901) (lf 1663051) (lf 1693419988264583256) (lf 8855491123045232099428)) (node (lf 12819095703) (lf 9003002018649834406084) (lf 3375445) (lf 7674701301061115166742)) (node (lf 90673421238059478307651620) (lf 6510338135) (lf 7896161310237346398232) (lf 7305793452179133595690))) (node (node (lf 112711552966797) (lf 4094009373) (lf 15906676941) (lf 116561923440716)) (node (lf 100615582834835) (lf 114912724082885) (lf 3318163) (lf 7305586270103599759372)) (node (lf 11208532131) (lf 9076798001593970114710) (lf 3375461) (lf 8191327228716233981974)) (node (lf 7449600047) (lf 12986944728738600517664) (lf 117658213859356) (lf 7674737355146901635140))) (node (node (lf 113261375897744) (lf 15235375299) (lf 811091) (lf 1835104)) (node (lf 7969714099905612644488) (lf 14027448523) (lf 3490077) (lf 8191264172823892541452)) (node (lf 125906229436579) (lf 123709622509721) (lf 3252619) (lf 7453376403172240179226)) (node (lf 1466419) (lf 15504007363) (lf 126455380754476) (lf 8781623067663315697738))) (node (node (lf 1812127763) (lf 1630279) (lf 2040053) (lf 9150639015030982262860)) (node (lf 990878240020267148) (lf 1728595) (lf 3293509) (lf 7674566193072293806102)) (node (lf 126456052433063) (lf 761933) (lf 94568200896536) (lf 7674728328156437577760)) (node (lf 1098977826827436180) (lf 9076870067985174806694) (lf 9150666019036560490540) (lf 1098977826827436180))))) (node (node (node (node (lf 1161964990027153412) (lf 3691307031) (lf 2040039) (lf 112162266251316)) (node (lf 10403111059) (lf 14430036163) (lf 8121147479) (lf 9150548947436481200212)) (node (lf 6375612447) (lf 14295916739) (lf 3162443) (lf 7305658333195195957270)) (node (lf 401417) (lf 6241820749) (lf 100065759117336) (lf 8781559994178788212768))) (node (node (lf 13221798021) (lf 434201) (lf 7584194661) (lf 125356540198966)) (node (lf 99516339626117) (lf 113263389532354) (lf 761917) (lf 136355548954736)) (node (lf 87046200935750735069642768) (lf 48934106587207) (lf 3359063) (lf 7453367393773962166294)) (node (lf 130303739125925) (lf 1008928926440472734) (lf 9150548914451132366872) (lf 7674737344151785357360))) (node (node (lf 253969) (lf 105015575691422) (lf 131407411994799) (lf 1671244)) (node (lf 819742003801809042) (lf 8707854109071898083468) (lf 3326221) (lf 7305604284502109274124)) (node (lf 12013854883) (lf 66526963769431) (lf 3539301) (lf 8191075029336124031002)) (node (lf 11745452199) (lf 9445746397715736690848) (lf 9150503880653881835548) (lf 8781587035567761784900))) (node (node (lf 3288604689) (lf 11953940565910645915652) (lf 2023651) (lf 1884262)) (node (lf 1270031589472165906) (lf 8781650092566125297862) (lf 3424547) (lf 6493929535256949604372)) (node (lf 1026919682631049378) (lf 14564368537) (lf 3506553) (lf 8191291202118238208026)) (node (lf 12148170899) (lf 13134604257418382426180) (lf 8412634126500250615852) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 135802505322663) (lf 136355549855972) (lf 126455917625396)) (node (lf 46732801122323) (lf 1035945575865442498) (lf 7986667575) (lf 131955623329876)) (node (lf 4228112407) (lf 963886882651390098) (lf 3490125) (lf 8781415873493153955862)) (node (lf 11611234467) (lf 15101305037) (lf 125354526933016) (lf 8781623044573571514400))) (node (node (lf 1155085) (lf 12819194011) (lf 7315693613) (lf 8633995060882726027318)) (node (lf 7822122132367603810436) (lf 1679437) (lf 1941725) (lf 6493929528659879837704)) (node (lf 123705863905425) (lf 103367511432038939215151126) (lf 3440987) (lf 7674737329858134196246)) (node (lf 1062944631225090188) (lf 122609909481630) (lf 128653061865496) (lf 7969930285327948841008))) (node (node (lf 1216014783430770704) (lf 5033746499) (lf 62129856716849) (lf 131955623329876)) (node (lf 48930482233367) (lf 6376005711) (lf 3293455) (lf 7453205258689818394636)) (node (lf 8338730055520019054755) (lf 53332287332377) (lf 3441003) (lf 7969759136447480545306)) (node (lf 7583703085) (lf 7181475939) (lf 136349911810076) (lf 8781560015069509140550))) (node (node (lf 10805715085) (lf 14295867589) (lf 1859763) (lf 1966192)) (node (lf 18143888236557) (lf 12396716465226540220432) (lf 3424565) (lf 6493947550754970746902)) (node (lf 6912663591) (lf 16711884953) (lf 3391869) (lf 7969786161343779700768)) (node (lf 1466531) (lf 15906676901) (lf 112161729380396) (lf 1466531)))) (node (node (node (lf 4630618117) (lf 1107986125593821334) (lf 13355929156955920744490) (lf 1474612)) (node (lf 117108257235091) (lf 1712265) (lf 16577781943) (lf 131955757547606)) (node (lf 10671579287) (lf 102762974726248130400632852) (lf 3260753) (lf 7674638250666331865110)) (node (lf 1053937981860438178) (lf 14832738461) (lf 8265060162915189489688) (lf 7305766428382346068006))) (node (node (lf 9887797121271134814221) (lf 11946770586) (lf 15906726061) (lf 128655075131446)) (node (lf 10256632915856673923090) (lf 44535388872717) (lf 17248952545) (lf 7969786148149640167432)) (node (lf 3422871587) (lf 9076798002144061571222) (lf 3408225) (lf 7969930271034297679894)) (node (lf 7449485359) (lf 53332689952801) (lf 98966515908636) (lf 7969930293024530235454))) (node (node (lf 1433759) (lf 13624729795) (lf 17248952529) (lf 136353804124246)) (node (lf 88520954929289) (lf 6375989319) (lf 3277079) (lf 7305703363693911605260)) (node (lf 6778429477) (lf 136903762043093) (lf 3441009) (lf 7305793443383040573466)) (node (lf 1080961229026328720) (lf 15369789635) (lf 100067101294636) (lf 8781623065464292442182))) (node (node (lf 14026940553) (lf 14295801989) (lf 958565) (lf 8634103159368411021388)) (node (lf 88521223348365) (lf 16174948557) (lf 3547567) (lf 6493974572352735019030)) (node (lf 100067236438178) (lf 1558296054108602394) (lf 3506557) (lf 7969849211738563002400)) (node (lf 99517816152213) (lf 15504007335) (lf 8855491092258906521644) (lf 99517816152213)))) (node (node (node (lf 11074084997) (lf 8120623157) (lf 7584194667) (lf 8486511179185817124916)) (node (lf 117108525703317) (lf 7181279307) (lf 16712130777) (lf 128658162139236)) (node (lf 14966579351) (lf 9003002018649834406036) (lf 3391829) (lf 7969849206241004863510)) (node (lf 90673421238057828838834188) (lf 6510338079) (lf 8265096191712208519192) (lf 7674737340853250474026))) (node (node (lf 774704907479523460) (lf 1432179319744348190) (lf 15906480301) (lf 117661435084876)) (node (lf 100615985504407) (lf 8707854109071898132676) (lf 3514795) (lf 7453160222693544607756)) (node (lf 11476967587) (lf 1777753) (lf 3391845) (lf 8781623039076013375510)) (node (lf 11879702699) (lf 12986944727638820388896) (lf 123155772080156) (lf 8781541999571487998020))) (node (node (lf 1187857) (lf 1613893) (lf 811059) (lf 131956697071716)) (node (lf 972865490711134356) (lf 14966989007) (lf 3178785) (lf 7969930265536739541004)) (node (lf 99517413499013) (lf 16711885015) (lf 3375481) (lf 7674737332057157451802)) (node (lf 3691421747) (lf 15504007331) (lf 128654404042796) (lf 8191327260602071187536))) (node (node (lf 10134659219) (lf 1468220762757849154) (lf 2007269) (lf 128656551526476)) (node (lf 990879889489035404) (lf 5839167571) (lf 3211591) (lf 7969714098252183502870)) (node (lf 319525) (lf 761885) (lf 98966247473176) (lf 8781532972581023940640)) (node (lf 134152566636692) (lf 16711999717) (lf 131952938975276) (lf 134152566636692))))) (node (node (node (node (lf 1204357) (lf 7986405399) (lf 1974501) (lf 116560312827956)) (node (lf 14161207443) (lf 15503843527) (lf 8121147447) (lf 9150593983432754987092)) (node (lf 2080595991) (lf 14295916691) (lf 3195211) (lf 7969741119849947774998)) (node (lf 1400875) (lf 6241820701) (lf 116558433779736) (lf 7969930276531855818784))) (node (node (lf 10268778629) (lf 991285) (lf 7584194637) (lf 128655075131446)) (node (lf 117108525670533) (lf 128656686547147) (lf 1711431637323710524) (lf 720652914045222924)) (node (lf 10625756950164884619280) (lf 52232775721031) (lf 3424599) (lf 7674728322658879438870)) (node (lf 97318390243469) (lf 123160269340830) (lf 117657945423896) (lf 7969885249331675054128))) (node (node (lf 385041) (lf 1597507) (lf 1080995317913796814) (lf 117661971955796)) (node (lf 963857191877664914) (lf 1695823) (lf 3162383) (lf 7674539165976971395084)) (node (lf 15235080355) (lf 53332287348761) (lf 3359079) (lf 8781370839695903424538)) (node (lf 12819226795) (lf 9445746396616225063072) (lf 9150539909450900865052) (lf 8191327254005001420868))) (node (node (lf 5436088337) (lf 13758931139) (lf 2023635) (lf 136355146301546)) (node (lf 10537361555) (lf 1712209) (lf 3457325) (lf 7674521155976508391444)) (node (lf 1026915284114751620) (lf 136903762026649) (lf 3187075) (lf 8781587012478017601562)) (node (lf 1499315) (lf 13134604257418382426148) (lf 8633995055385167888428) (lf 1499315)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 61030076604459) (lf 128654940913716)) (node (lf 46732801155093) (lf 14027382921) (lf 16712130775) (lf 9150593984532266614870)) (node (lf 6375596055) (lf 1744981) (lf 3178833) (lf 7010555464011580047382)) (node (lf 15772000427) (lf 15101304989) (lf 136349643374616) (lf 7969786163542802956324))) (node (node (lf 42334217805837) (lf 12752142506) (lf 7315497005) (lf 112162400469046)) (node (lf 7822230218758660702340) (lf 44535388921925) (lf 140753864851676) (lf 8191029983444245594120)) (node (lf 1008894837821505688) (lf 135804653068487) (lf 3490139) (lf 7969885235038023893014)) (node (lf 1433647) (lf 1843297) (lf 131951596797976) (lf 8781587024572645507120))) (node (node (lf 1302673) (lf 13624713411) (lf 1657386792662171728) (lf 136353669906516)) (node (lf 2214797321) (lf 7449747535) (lf 3326223) (lf 7674566187574735667212)) (node (lf 1351717) (lf 66526426865689) (lf 3457387) (lf 7305703371390492999706)) (node (lf 11216124826914795126800) (lf 7181492323) (lf 98967589650476) (lf 8191291226307494019142))) (node (node (lf 11879456909) (lf 15369609413) (lf 1728691) (lf 2031736)) (node (lf 85837127663781805736230924) (lf 12396716473473078771728) (lf 3522869) (lf 7010456384819777716246)) (node (lf 100617059360931) (lf 9150593986187843240088) (lf 3416479) (lf 8191147090228696973344)) (node (lf 1466515) (lf 9003074083391570215076) (lf 117659287601196) (lf 1466515)))) (node (node (node (lf 4630683653) (lf 1107989974220062870) (lf 1071986469458690250) (lf 8486457135990288580660)) (node (lf 99516339626131) (lf 1777801) (lf 16577650871) (lf 136353804124246)) (node (lf 12819095707) (lf 102762974726246480931749908) (lf 3293521) (lf 7969786155846221561878)) (node (lf 1417261) (lf 1008927826794610844) (lf 9150503878454858579992) (lf 7969849215037097885734))) (node (node (lf 112710479126669) (lf 4094074925) (lf 16175177957) (lf 131953610063926)) (node (lf 10256777031044749778962) (lf 100344827939109294114947140) (lf 141303889133792) (lf 5903633720499123699724)) (node (lf 6644097059) (lf 9076770979996205891734) (lf 3490145) (lf 8191291199919214952470)) (node (lf 4228243499) (lf 53332287299617) (lf 112160655638556) (lf 8191291221909447508030))) (node (node (lf 1695903) (lf 15235342531) (lf 974947) (lf 1753174)) (node (lf 88520954912905) (lf 7449731143) (lf 3326231) (lf 7674737324360576057356)) (node (lf 55528894341157) (lf 119311441764505) (lf 3482023) (lf 7674728324857902694426)) (node (lf 131953275027600) (lf 15369789603) (lf 112161729380396) (lf 7969930299621600002122))) (node (node (lf 11879587985) (lf 125908377247941) (lf 958549) (lf 8855464088253328293964)) (node (lf 990879889489084564) (lf 14027432081) (lf 3178821) (lf 7010483406417541988374)) (node (lf 126455515504802) (lf 794717) (lf 3539325) (lf 8191210140623480274976)) (node (lf 134152566751396) (lf 16040911015) (lf 9150638997438796218412) (lf 134152566751396)))) (node (node (node (lf 10000375941) (lf 450585) (lf 7315742821) (lf 126455917625396)) (node (lf 99516071190661) (lf 12175328513094859710530) (lf 17249018073) (lf 136354877866086)) (node (lf 14966841503) (lf 9002984002601856041108) (lf 3424597) (lf 8191210135125922136086)) (node (lf 90673421238059478307602444) (lf 12913153249393488019486) (lf 9150539907251877609496) (lf 7969885246033140170794))) (node (node (lf 918820095555379332) (lf 1432179319744348190) (lf 1957999) (lf 123158993305676)) (node (lf 118209782161559) (lf 8117504253868195217548) (lf 3178765) (lf 7674521151578461880332)) (node (lf 12013838499) (lf 53332287348821) (lf 3424613) (lf 6493974574551758274586)) (node (lf 11879702695) (lf 123709622460577) (lf 128653330300956) (lf 7969903274725300846660))) (node (node (lf 2214731789) (lf 46734412128323) (lf 13651122103079349665842) (lf 136354743648356)) (node (lf 972861642219094152) (lf 13893198023) (lf 3244321) (lf 8191291194421656813580)) (node (lf 125906229502117) (lf 14564384921) (lf 3408249) (lf 8781541976481743814682)) (node (lf 12282405043) (lf 15772442819) (lf 131952938975276) (lf 8781623070961850581072))) (node (node (lf 10403094675) (lf 1468229558850871362) (lf 2007253) (lf 9150666036628746534988)) (node (lf 2214846491) (lf 696403) (lf 3227975) (lf 8191075027137100775446)) (node (lf 401447) (lf 6510321749) (lf 8855247886883911794712) (lf 7674737335355692335136)) (node (lf 1499191) (lf 1892581) (lf 136350985551916) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 105015642841255) (lf 2040037) (lf 117659824472116)) (node (lf 14161240211) (lf 15503909063) (lf 7986798679) (lf 126458065109076)) (node (lf 4228112411) (lf 14430134467) (lf 3244363) (lf 6494019608349008805910)) (node (lf 58826892337187) (lf 6241755165) (lf 117657945423896) (lf 8191291205416773091360))) (node (node (lf 10268844169) (lf 8120606745) (lf 7584194605) (lf 136351656640566)) (node (lf 117110136348821) (lf 128656552321218) (lf 2105581) (lf 999895882152001584)) (node (lf 10625756950164750401552) (lf 48934106488855) (lf 3359067) (lf 8781532967083465801750)) (node (lf 1062946280693907620) (lf 123160269275294) (lf 9150593950447406153752) (lf 8191246178216592326704))) (node (node (lf 385055) (lf 4765294659) (lf 1080995317913796782) (lf 123159530176596)) (node (lf 1253401) (lf 5436465227) (lf 3244303) (lf 8781343810401557757964)) (node (lf 12013887651) (lf 66526426882073) (lf 3408231) (lf 7305676349792728727578)) (node (lf 12819226791) (lf 1859683) (lf 9150593952646429409308) (lf 8781623064364780814404))) (node (node (lf 5436219409) (lf 14295802051) (lf 2023603) (lf 1917034)) (node (lf 86871888846994) (lf 62128917192781) (lf 3522861) (lf 8781325800401094754324)) (node (lf 1026919682161262724) (lf 16711950553) (lf 3219847) (lf 8781623041275036631066)) (node (lf 12282388643) (lf 107598678076771388835266596) (lf 8855355984270085161004) (lf 12282388643)))) (node (node (node (lf 1597603) (lf 1107989974220161190) (lf 13355938164705535475786) (lf 131953475846196)) (node (lf 46732801187861) (lf 1630345) (lf 16712130743) (lf 126458199326806)) (node (lf 6375858207) (lf 48933972254741) (lf 3211601) (lf 7231916392896497319958)) (node (lf 15772016811) (lf 14832804045) (lf 1245208) (lf 7010555472807673069606))) (node (node (lf 9887797112474236461060) (lf 12752142490) (lf 15906726117) (lf 117659958689846)) (node (lf 1237015) (lf 44535388921869) (lf 17249018097) (lf 7010510420318724866056)) (node (lf 1008894837821472912) (lf 9076798002144061571270) (lf 3277151) (lf 8781541974282720559126)) (node (lf 3288719403) (lf 53332690018385) (lf 136349643374616) (lf 8191327243009885143088))) (node (node (lf 1433745) (lf 14161584323) (lf 1657386792662171696) (lf 1736788)) (node (lf 84122774184073) (lf 5302214727) (lf 3211543) (lf 8781370831999322030092)) (node (lf 29140078338083) (lf 66526963769369) (lf 3285391) (lf 7674638252865355120666)) (node (lf 131953275027628) (lf 7181459491) (lf 7527091331768779194412) (lf 8781587036667273412678))) (node (node (lf 10805715081) (lf 13758931077) (lf 1108019663920054450) (lf 8265096220299510841420)) (node (lf 88521223397517) (lf 14027448525) (lf 3309887) (lf 7674539171474529533974)) (node (lf 127005875298467) (lf 1558297154291384394) (lf 3441021) (lf 8781442900588476366880)) (node (lf 1482805) (lf 1892455) (lf 8634103141776224976940) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 450613) (lf 1071986469458690218) (lf 8855401024664405458996)) (node (lf 117110136283283) (lf 972891882010476680) (lf 2039929) (lf 136354475212896)) (node (lf 14966579355) (lf 117112149942421) (lf 3342673) (lf 7305766419586253045782)) (node (lf 24741897609229) (lf 1826911) (lf 112160387203096) (lf 7305703380186586021930))) (node (node (lf 112710479093893) (lf 4094074909) (lf 16175177933) (lf 136351656640566)) (node (lf 10256777044239291973655) (lf 100344827939107644646129676) (lf 3227907) (lf 7231799293808627335180)) (node (lf 87650737709102135901454371) (lf 9076798002144061472918) (lf 3514795) (lf 8781587010278994346006)) (node (lf 7449468971) (lf 12986944728738600517712) (lf 116558702215196) (lf 8191327250706466537534))) (node (node (lf 1695919) (lf 14161633475) (lf 974931) (lf 136354475212896)) (node (lf 720660063086346376) (lf 7449862223) (lf 3244315) (lf 8781541968785162420236)) (node (lf 99517413499043) (lf 136904298930391) (lf 3359091) (lf 8781532969282489057306)) (node (lf 131953275011216) (lf 15772475619) (lf 125355869110316) (lf 8781587038866296668234))) (node (node (lf 14027071633) (lf 117111747289221) (lf 958517) (lf 8855491109851092566092)) (node (lf 990879889489084556) (lf 15101206673) (lf 3227973) (lf 7305631311597431685142)) (node (lf 126456052375714) (lf 761941) (lf 3383707) (lf 7453367399271520305184)) (node (lf 134152566751380) (lf 16577781927) (lf 128654404042796) (lf 134152566751380)))) (node (node (node (lf 11074117765) (lf 991287) (lf 7315742797) (lf 116560447045686)) (node (lf 117108257235077) (lf 129206509478091) (lf 1153058410315284696) (lf 131957099724906)) (node (lf 1318945) (lf 9003002017000365523092) (lf 3473749) (lf 8781505945485701529622)) (node (lf 97318390292645) (lf 123710025162959) (lf 116558433779736) (lf 8781541985277836836906))) (node (node (lf 918828891648401540) (lf 12819292335) (lf 62129856929895) (lf 128656551526476)) (node (lf 118209782145171) (lf 8707800064226900869260) (lf 3195149) (lf 7969669056758351577100)) (node (lf 15235063971) (lf 66526426882133) (lf 3457381) (lf 7010483408616565243930)) (node (lf 12819243183) (lf 8302034753247350751392) (lf 136349911810076) (lf 7969930296323065118788))) (node (node (lf 3288473613) (lf 55531042086981) (lf 2023669) (lf 1867876)) (node (lf 972865490711134344) (lf 14966972619) (lf 3277089) (lf 8781587004781436207116)) (node (lf 125906229436549) (lf 15101272277) (lf 3424633) (lf 7674755346455666966554)) (node (lf 1482931) (lf 15772442787) (lf 136350985551916) (lf 8781650096957661364312))) (node (node (lf 12013707411) (lf 1468229559387742274) (lf 2007221) (lf 136353133035596)) (node (lf 2214846487) (lf 712787) (lf 3260743) (lf 8781370837496880168982)) (node (lf 319497) (lf 6510321741) (lf 98966247473176) (lf 7969885240535582031904)) (node (lf 4228309031) (lf 16712081639) (lf 8855256909476329340980) (lf 4228309031))))))
set_option maxRecDepth 524288 in
private def p12775 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x86c2d748138282204a44cc2df074d111e21883dd05421052222c44500ae111a43ac1bd02e90f8e1a08345068e1a12077c42907c500f6077803c90cb0ddc17e8310877721941dd433989220ce225dc4bb093104d61bb8874826704d4099823a898f13f42634897879610741f2446388d2118c19a402f836600ba425c301071e212a44ac43b00720b0a449c15508560fa2448c2fb0621223e004800f060a0c72446c14302e5222e240849891130c04443c49508dd22161b0814487830e341e048838222218a2a4c495065d0ad61bf85490569103e21f83cd081d02c61cc80b08d6f12241e687ec8d5b0dac24f40cd819a1af415686b6819b0abc1588724816302c437e80cd0d59213e1ad884e91030d9c24f435786ae213a43fc2f1078921f6290831090f70d8c18d487987960f9243bc34b10eb0bf4189487385f60d0418947778eee1172428c851062115ae238856a90e3070c0a08174829306f44144147828e0524237486f801a075c18280aa80df01bc436c01b00510cb6211885c84ab0c1c196825508dd21ae141801090d30f2c1f34867881a0a72432c5350aad218e0e2805890c310c420b4023804600420ebc3d9092611ba0e7c1d7009e073a42fc1e504591c16100870490bb0f241f2485b85f60cf41894859813207da42bc26b064121560e2824290a712bc25648518a42155a427c48d093d11661de853b07c61164188484d83be07da425c275063d212624a8210882712dc2a28412908f0d7c18c483d84ea0fb2419c18d0465136626c85568a6714cc1db47778a3a0c4a052c0a5063d03ee1a483130622022412d80fb0586047c17283ba8aeb0ddc2ba46cb831a105a2b5c56b0931146e28d854a8aef0f2c209457585fa0dca2b9c4bf09f5017e02f82b1002600c225ec05f0562004c25e45718d960acc3bb4017802e00f22b7c43b05810f0e1b483bf878612a41df456980c2004c15980308acb07740fa4561823201622acc431083115561a883010289114e123827a88a3114c22884ac8a9f04f40b2454d848e09f2127c251049e11ba06ac06f01aa20ca2a4c50b0aad08560628495041d08361068467042900be02e802e866f027419b43e788e60f9a15ac2e7056907c623b81f0862b11d418a431388ea0c4a188c47506210fa623983e887c711cc1f143e588e60f9209bc561026d14f62b085488a4b158429245378ac214f2001c5590005140e2b2883c89e7159428144ed89e613b2273c4f309cd14d629b85348a5b14dc29645218a6e1482285c5370a15136629b84d88a8b15542a6453f8aaa14fa11dc5770475145e2bb854489e313c428b452f8a9e14ba26fc54f09bd12962ba84a48aaf15cc25244e38ad2129225bc571094911762b784a48477155c22e413789c604da001c4b7000506d608381b50475136e03c84da903b01a400b802890070e4440e41f988fe07e218dc47d06350fb623d83ec864311f4190431d88fa0c7218cc47d06310c7e23e831e83ef11fc0fb41fb88fe07ea0fac47f03e914c623f880289df14c4277450989e21422405c01b1015211614a80da908704e40b24841850e0cd22b3c071037a075225ec4bd0061141622582ea89d3159c282404b809613a405a483f85ea0162262c04b098a159428682ea899b133402543a587660e9241ec4c5009505a60258169024913de2ac84f68a0313c428044bd897a012a1d2c04b05da0e94262483b827205821b8c37505fe0e641b8456d8a2e13c4261456b894a15742b6856a9073013441944bb897614822afc1bd105914a62b685288a3715842af43bd8ada146a069c06f01a500ee034803a80ef01dc1de812e897f159c25f47ed88ba12943f68556805f03f4075804b005e12f62628565097900ee00b803a898f131c0254837809609f426384fd8ab213f241ac0790991132e03382cd099520ce00c80288993132402544d18ab21342274c4d10ab2131a264c4c909a602ca265c04b0896132c0e684b9897213a226dc1050165034e069802882d320cc26d416382c6001c0b448338aca1312418c01d007520be0e3882d827205ca415c1c7105304e40ba414588fa09ac1c783188287050c0a2846e897712ec2b14827817a084a412c0350585208e04c882188fe07740fb481f803e059240ec47906020d4c40e481b8132206a40ec0a70635206e23c81df03ed1ff623e830106aa0e4404d831a89d712943fe84ea903311f40ef80a103ed127e23c849e8a3b158428e45198a32149e2bb85268a4715dc2914231845e08c40f58192902f1584275481589160d14058832a9027070c0c94811871e10e413a82ba901f08bc119813b101b07140c9480b80e200a2404c2dd04a60aa2403c04d00a20e9a402c4ff09a7153c269480383be07d2400c47307d21ffe252853d0ffb15842b7413d827a04fc23747fb85be0aa23fcc07b015504c61c582c2825b04c4026812c874b159428643378122055c0084331866e119419843a1874a01541d042db85b60e9a3fbc307061211b423081f50feb057c0ac80108fe70e4c25647f186f20a6c20f836f0fdf129429387ed8aee15a23f5c55d0a7715b429d41998332139625284e50aaa15c23f4c38b09591f9e23684650226045410847e586f20a6c1b947e386ea0dc2043c08701cd0c16181830500211f861ba839905fe0dba15ac42506fe0ad224cc4710931) (ReplayFast.packedGroup 6 0xde2207c21b081e10b420f85d0881f18ac21085ce87db103c407880d07da001c255845088d70bf43f1445181ea03e4035803e87ab15d433f829b0d410de61ba83790cdd03961ea83d301c910d606188c90969103e23583d510190fee05682c087d7085c313435386ee1462138c485090218c2052c27101490ce630b857d016217fa18fc0a703ed029620380a483e30e6430c40a5814a07c4053861283e30e4418f846d080a029423d84b503e212b2160c161045e044407a41f187d607e430940e583e20044072880c854f0a9c3da83b50ee90a9e1d883af0ee108663b987b307661eda0f8c1eb03da00420b0c0f501f201ac09740f191820b02052c0a501e207c40b0821883e319dc210841b0bf503c632c8271054e03c431e81f0865f0e4446e41f188ee0e440f8833b06320c84180809b065e0ce411a85ed068a15e219cc33b06320c0417c8339080e1a5219cc399068a1fc42cb432f8d220d142d541f1872207c419782350bee17f42fd85eb03de0b9c14d82d90bd90cbe0f884770722155c29a833908ee0e441a9832f0cd90d4e27185270fc20a6c32143398d421a7c33d81ef05ce1a441cc83b683e311dc1c881f1057219fc35084e30536149c3f08695060222b2078c0a505720dd40b080c308ee155c29a80f107320e4425a832f83de1952153c271054d0b661cc85290fc10ae611a85e0854f0e44153887d06410a9e04d822684eb179420f84210836179a126c24d083e10842f4424d8bea10b433c40f1872210e440882c105ca0edc19d8319064211a423680f1101e20f2110c39101360d8c19042198432107c21085d48433176c216863e83e310d442941ef86020d4c18c4161872211ec2288810814b029416f8899074e014c08e8230814b07bc05240c388f610e43f940a58bc21964404866708ee232414c82350842029419780c307f618f446540c3872211ec21c8275095a127415c831906420b0c07885f2814b232433386590d32108411a847705320dd425b84a509c6151427685270fc220241c888c90532088420780a5054a0a9c02a800d04ae093418f809b0186058410c858282c318bc19c8630814b10e413a82d907da053405281db03e2086c044884b0d29029623d862f0c620c0424880a502c1088631a86a30d2608843fe85ac8d33108411a880908ee0a6434c832f07f60dd4465c4b709c6151429388cb081e1f8434748cb8fc21a4a34cc421046a0e4423d8477053212d42568439054e096446b86991195058609e816085b311a416c437381c20dca46ec36511c51a661c8847b096a12b421c863c8cef1a7c21385f68be711a42368257101e0a9c21c83ec8bcb179433b842d0be5179621284270bc90cbe180832e8bdf1a6421384230bdd1a6634c842b0be50b661c78275063e10e423583d504b22034154807d00aa0b6446e80e691cb08d42ed48e381360c822ecc2350bb10cbe1a9832e91c3076c31b48df846a177a40bc1e5102e01f411948dd871e0294008824d058603c418f480d84662034117453380ae14ca31ec37506f218f22ddc3750b75236e1ba865891af0794423487d86c6089a338c1e5047e08b22e1c6710b860dfc2e34671870e0e0433845b58b6a18f41c385ba8b6b0dfc1c085b48b6721f42a0450b91ae16ca11bc2370a1513ae1c284ea904b0e4c41248d5846a055440048c988121a6a2d8c2fd0b61231612f8458915f08d44624197846a065a34dc613044a19b215bc69b0bee0adc46a4869844a184a40bc1e5046623240734563830a158a22dc4b708ba14fc40b81f108b60f9211dc2fb0475065e1c1819690a3124c10945b188ea2142285c2350b6113ae1be85ba856f10ac275404188260f9200fc01f0081065e12f841f08ea155c22e88af0a1614dc15b819710d123160aa88c48bc710742f148d984be03ba46bc2390b9923562fb863302aa076c0f846738ce610ac21485e48ce717bc21686728bc7108420f85e291a7191c1c085b691a30ddc31c83870b6d22e645c860c919f120c32a48cd843618a21e6c41f0799232e2ab852d0fc21952464c1e5048208b2463c22d022a039a462c3cb083a1ffe3ff83e485730e3c15c82d906320c0c15448c38c1e0ff4305851b8a36103a460c2a905b20b0a299c055048502961c78277014914a62948532844f089c2c74577860e00422b1c41d0aed136605e88aa81f70e4c2ae8563077a14d407d432f891a0cba0bdc17b07e10c5618a84138a421502089c3090021020e089808301cd03b626c80ec879b0f3420948bf8482084245ec30908dd146617e85750a320c4245dc07b0425131603384c490a711e4429488b8012059a22fc45f09591a1e21f86868a37146c44548b9844a199245bc55d093116661a18598915f10741e584129113108c4574869883a21a243bc37710ed211e23e888887130e244234899822e226245ac11701cd22561c98894881f106c207485b86fa216a459c1df04590d5e25883569163045c04348af82a60f92456c351063122ae1ae83309153002c0028166914f04e40bb48a588da084a41dc01b1075228e0ef822e84ff091c13f486984be21a233ac675114610942118672914719d434c84290ced19d620d841f083a19d2450c389063501c624384830d3901a603881d4802f01a400b489f803201ec06780aa913b04ec0b2489b87b600422c1c5830afe)) (q (ReplayFast.packedGroup 6 0xb1c175437183c2004404881f68537077414d823a86df11cc2b584550ffd0d9e05083630639029e0538820851b11fc14642c3871e0b0a1a9c30506310d1e0be844e868b184c10b86288683063c0c480028673019c28242d385a6114a197c1c300b10c7e1e88416862f13fc26980b4807f0e4401f430b84021e4a177c4330d950b664108166833700e40cd40f1871603c2160c4eb11a508de11b850a857f003c43742bd83d608b215cc2bf09560af215bc0bf042507be0e481ee830f079403b4161892a061a038c07102c1029611480a4856b0894301429b827201da146c1dd03ad07060dd81c1082d09d612b82a2845f084c10781190189030e23d822f08f607bc06140e5809a039211dc0bd00ee212411ac1c702e908c611282290af5085641181dd042908be0ee8886842b0854106422789260724237421b844a181a0f8c2250c090216109808508dd07be24a88bc83c7025400841e183c2078c00841c983ce07a40084197839205d20a7c1970c11051e0a7814683db0e642d241db8c4e08742c6407f80fe0204237419b872615ba0cbc2250cad0586240868e808301041f58610829f053c19f814f069a161a0a7c645068e16120a3c64d0ca60d042c6413b809e0134121413784820162088c82301eb08a42c740f189620d9c43f40e580a20eaa071c4b11101007609d881e8007000c00e403f813621ea001c003007e07940ef804081c30f6444d403f807e196206cc08901c100fe01f8666815b13c4270403f807e036407183750bc20f2c20e847302aa08d422e8537015a0f9a071c0d9044e000a06cc0d90c25038612d832081b30c7c01f40b1883a00d2056c25b044100fe0018375007e199c2388613115e1782020c8cd0c2500fe3278375007e0104333882308e2107422e851d01c6163a020c6670c9e0dd417e84a1069214c40a68040807f199c1a4841d007e18a2046c23b0a7101de24a882680ab0c1c0eb4003800619b2020c879026e150201fc48504ba00d624c87eb10f100ae1a6833f0b41001e291855a80071964001865f000e102433540078006001c015814f006a11cc32185e10cce184c14d82b9056a065c12d864f072207ba01ac4730c861954333861305fe0e6415c87f08057001c40d81df0056200c32186670b1e193c1a581f08057206c32186550cce163c17382ff05360e641a2821a800f007423985e10cce0dd4003881b115e184a003c3750cce11cc0018393006a00ac003858f0082184c15c845d0a3a155401f864e8083163c0ef88030c9e09741e581f70112010443b402b8bde106c210841d0be1001e003801d8006197a003c01d103611cc00380e1005500de15c8612803b001c23980e1003a00ae30982b9005500760ef8473003a00ae32a83750fde0dc200ec4a30b1e19541b8852b0a3a09d432781f7011221ca003c0030cbe0e4c01a800305de001c40d8613072611e400e81e5091e08cc0a3818501360cbc07c825b00560b642f0401d857211cc31486550cce076c245837505fe0f2c3f64007800e11b423381df03da0e4c02a801d072605140568009006e09bc1a980f080ab03d402a8160803b0e4c1b08077003a015602981110461001e1c98007101e14c4442808c806b10dc4294007901a002c23282331026001c02a80d9018a084a003c39305822034007800b06160c5c05382f9011208bc1198185000e000c01a804d0482044408c840301ee00ac32f840905de11cc058860d11ca0dd415b40b188120e841e5802901ca104419c82b90336174c2f680b10af1066e0aa819b051a21e219cc339087e1872072c54b0a6e21e40a9854b0a4a03921a9c4a7093d0bbe20e85ee85b308d40aa889303360a36273854284eb0e4c1b080a710ad04be0b583f081e709ac1104077872600740b0812f00ee02b40798051001209bc15482bc811b0234406427185be0e8a130c2ef107d00d61c982a910c600d417a82bc84bb053429841f18536097c43283530a3e03842a285630465053e2f18672828f2034119800b001e0c2c0a3401d81ea03dc00e80ac81cb18642bf860103e22052061c3070fe9029610f8580800719642028003018604cc24b84b48007199c20280a506f204cc24b80030c9e19ac0728642826f148409b40e586920a6c17382d901ca053a126c1df10b1053e1a4851b03be11ec331814f0ca9086e1ba852906dd038e07188768267101c33640e583be04cc0724187860e11ba0a7c4910fee11ba09bc0e3062504ce051815f03f1038e04481f681b308cc42a822e811b001c00583fa811709b415d40038006184421a80030c12029430686050692180c14d8405118500fe0468876800710d400188df014a0de401f866505fa11dc126808b11c20362045c24d0aae14b41ea80e103ca08cc0c2867f05360f3404540d98c6e1adc045c3fd0d3900fe052864c800710d420f82b90cb202941bc834905fa11dc074803f081e155c271845d043616c406c85210a5a096c130825d06260224045827501c20fb40ec85d30c661fc41cd80e309ae0ff40018271029e0f3c0c38133026d09d617e87e50c65036610d862c807f0d24321827503ca0bf423b85570b621484296825b0626022404683ed01c215d423583710fca16ac15882ad072e1a441dd80bd06ba047c45580d9004e0094146803f0db509d62028274883f0294327437986ee) (q (ReplayFast.packedGroup 6 0x492081c39707860afc08784110e5e1bdc388844b00ca040a087c10f0e310afe39986fb0e761c6c38a80650202112c16541d18ca20cfc3234171872e05c41d883ae82e30744399402f857e04e400d83fd02ce00cc16c8823108600bc0d08816806b120c01a402f8272006c01983fd1086059c15f82d9005e068c4118816805f0afc09c801b07fa059c1498033052200bc15c80cd80de0dc2017c13900360fe4148803305260a3c14a83f708020ff41f983f51086059c06682bf02e20b6406a802f057e00cc16bc13900360ff40b3882305b20284201840107f212d402fc395095900be0ee82111046009c1e1811d08de22c40348195075a208c1f780c706e20164122806f058a0f1400b804d00be1be439b87130e4a1bbc35e8013005d017e02f806100ca1ad202fc4c105d2144428984fd09be09f407587210d72017c39442bf80360ff409c816703860a3641788b283a30ecc37d410f821e1be439b87330e561c9416b81d084131c540a3c44b0cd5044e00583070225033609c801b07fa059c01980cf10990156311821f0cb900ce00d83f902720b74014804f1052124c019820907fa0fcc25182ef00aa0062019c01b0052013c4148403006501be12b828c809b033423584350d7500ce16e801b0052013c414849307de01cc02d8051009a2074405806f05220fe409c838d052a0a3c1fe83f307ea210c0b3819503ba12cc108807d07aa0044182845d048a0afc12b80e907a208ac0d484a7028e0eac1e08032871b006c014804f10520fd414782dd003600a4027882907de01cc02d881d00de0a441fc813907fa210c0b3819503ba208425b824500aa0a3415f830304ae03a444a80f7052a0e340a3803380660334235843585661cc2019c033086a1ccc25584c0886b09c421a4147828e1afa260c4c1098613f4278827d05d21cb41da86f6896f0b7400d8029009e20a424983f902720fcc00c44b387fa128a084c0af01fe0424086874286bf0d7c05940eb8f4a1da43a686d3076a03aa258c01b01aa128a255c2c9059a0b1c3e544a5869a1ea2251c13903ee059a176c2cd08960bb2240c2d506490d7e193832485df033c03d883901890b861f682e105dd041e1a6875081fb03f408280ff02161cfa07ec35f01fa041c37a435f86be1ba2229c4530dfe03f43784453820a03fc3a242bd857a0f7e2b9856880ff0f741ef80928033006403f43a5859a0e9220dc42b085217521cdc36307350f36143814086f3125419a83298866071c245409f8ea2112c3b3400789060bfc1cc8499000e0ca2049c093013e0042075c0fd01d50d5621484808373043c0dc400b8922002a1a6c0650835032e065837886730b3419c431d86c60c7217bc2f706990af61648452803b068400e414186aa0f32038c49700e101ae0a082bc807b01ac01e44a181fe032409240eb80ba03aa1e2c38b078a129c15d41b9837208f2245c4651149022e1c5843905e2022a1e8c293052222520bcc1c702f10dfe1bf825f06920f42188c3c90622104c46c431d813e09cc18e42e7884a0b9a0a5c16f0295121623a877689030e0c462412f879204ba1c3c69d0d4610fc350437186e20274410408f8c9e023c2e0419d847200b41c384e5033911de1c783188287084410981c70285030e0ee80c288e320842b2809d108500d61a1803486230cf418843338666152405f886a885f0b44217446b819a1c8a22ec0810aed116603e80e6889b1e0415886cc80170d744204005801600140b242e785ce1132228c43709661fa2222c0bb03ca22fa1f1c1dd03ea21240ad80bf00210a2605e8359069e05bc29883e3060e0a2419a43e387c60376010801b01b90f8e008809105b10d3e0ee8076869b04ac1e1427187c609c41a6834f0d0109c61f182710d1904c6178813084e30f8c1a58682805700ac2d3859d067a168a08bc11704e100ae222802b0b3511161a48598886b16442c983490b2910ce232846d04211066029817481db1a94076439b84d60e6a188c2fb04be0e0c18843ed8866063420c438582b602a40fc438187da0e141c08684885f09244334421888a11241708418883f0d0c1a48644837706ec0ea419f8376067a0a1c14302e9106e16480ff0196012a1cec2c90a9907461d881d08207040c165427b898e09ea025c32700950c9626a850105010b4e40280b683a30c94169839d0a5e13fa0cfc19f03a10e9622584c485970b2c1d24411864a1942011c24f00450aa616f82a8881f07d4410840d804202aa1d7c6f9075e1bf21fdc1c910910cce24a833287f311ec23f813902cd0de607f8327016d0a761568123081a143c274829c82470ab41bc404b8096131c000827a822b08cc08a822c81d703ac09143ed8b8a0df42e343eb86f616ea0c8c531109a00840c841ed83da16a21f3c43307ae105a0c8c18d03220592097c489025d0f561fc83d5040e11ba1ecc82f0a610f560e3888c8553095c154407f80fe0042042c47d041e084c08c8085108e03121e8c459116d07be0f780108213041407e81090df90f3e16482cd0f510f3618083bb892a02f419a439b871e0c820d8c1b102d10d7e08086ec8497092c167827c86170d7c45042db859a0b5436a42a784060c2a08dc11b05b508661538218838705040e1817285bb20b400d804f0051094e16e825305150e462c381210b710c7e217831e86f3) (ReplayFast.packedGroup 6 0x1f5c162827480ab0154031834d0f8e0acc37040638f760acc36b40558ef60acc367404d8272007602a88a680270a3c149804300660a5406a8015015e0a4409c801b0026007403381fd009a01a40ba8235032e0ca41bc80ad0fba1f3c3c487ad064e032c03186530c7613440a284dd083e1282034c13907fa0fd40b387dd0f9e1e243d687c3019a0c9c07f8063048e1f5c167827a80cf006c09c81c3105e229c030c3fd01910136009801d051e010c019829501aa005400d8139009a0156438823510bd01360fe80c7015e0fe409c83ef07ee0ff41f983f502ce02640f9846f019a01cc255845300aa019c02687d90f960d343c1405580aa1ec2026c4cd0992140403c824b0eb900760a481bd080201a2009c28f008600cc14a80d5002a0a4400d8139009a0fdc1fe840107e6059c05980130ace07cc1fc8139051a0b3404c83ef018e07f423780cd00e6034c00e828104960e7419387bc803b00743ac875304920182039c7e708b1018616680730e8e1d643a9844b00ce0a7200ec2cd020a01e41d284c900ca1da2009c2cd008604e400d83fd02ce00cc421819507e610041fb83ef051e0a4c01380c7052a035400a80af05220fe40cf81c30346007400c81fd005e033415c824504560b5c1d680d304fa004c0828079074a132403086d2802701cc3ac87530d86019c00940d389fe13f4269851109b60ce403940b3808604e400d804d07fa059c0f9803301320244421819507e610041fb83ef051e0a4c01380c7052a035400a80af05220fe4059819f0386007400c81fd005e0334122822b04820cbc16280d304fa13fc26984db0ec2032c3a040d381a61ee2059c3ef087a0f9c46380db01d2041405940e98ec21d243ad8755064e0b542378281055213ec074875e816701e407e879b0f721df423782a90f920b4421785070a12134426680b300c607f42af87a281fb0b5405a83270f7e1e842378247055209f43ea84fb01d313a421740b5864a02d206dc7cd0fb61f043b18109064e09fc03c8316809b04e400d8871046a013420280c99166059a026c01b0272005405788a7046a0134056c48f0159013614a8043114e0054057828f027205d41bc805700a608d4438887505260354205804d07560efa039c74d020e1cf2026c43d063e0e1c1d486590432042c02683a500b71e9c3d7834d0ed9013602687da80670b7400d8029009e20a4249807300b601440218839103a202c14a80d5002a02bc14883f902720a3c20183fd07e60fd4018884302ce07cc10883d500320c1412b8245006603941df4033832a0fd41f783a3005603f401987af01d21daa019c0330fa21f7c3e2844b01b500ce08681ed01921dfc019878a81fb1e1407487da806706cc01940e9819207b206dc39d09f613f425f85110ad2048c36c40d38f461b543e4877d03660b4407f84bc8087010c453801b02720b6420388210d3500c624a833508c611b403e401380260b1c15782e90ada00c2046c247006501f60b081ee805709c40154055894a1dba021c13900360ff40b384a30086077416e404380360ff4251846d0272059c42183f5002a02bc148814d08060b640e183e700160d9c0ec80550086188410f8652808711cc0218205043e199432683cb011a225a021c6250c3e189c19f8483016100f619382bc80670b5441b402f892602e200ac13905260a5401788a702ea014c02b8015075a00f40198467092a0ea40218405096205c437e8735076a1ce2021c139005e00544538033092a123c01e819710ea0a541498042806700f400a8139005e05d44538295051e00cc1d6805700a60de41d140338272006c019802f114e08d401e80b902ce10140568015052a0a3c14988ab00f902e60ee821080fb04e40cb8875008701f402140ad880e08440ee816680fb19b4026c3430ca9010e39982090e7500f600a8139005e229c01982950522006c06780b9017a0b640088407111e19b4038841f0932156c291865505fe0e641954015827200bc0ba805700a6229c01982930036005406980bd07560f0c32c4015805e229c00d813900fa0b642028197046a21d414980150e321c340a3871e802b04e4017819710e200cc453801b00fa0b6418f83e102ea06b402b81fd10ea0a5414782930522036c02687130e221c5437187070e1e0f3c00a8247061e098c27c84f709de14440da86eb007a0ba4021823c809b00bc453801b027201f416c8405032e0a3c149804d0e56051c397404d851e00cc14a802f114e04e40ba837900fa036c0cb887100360b6418f83e100ae07f41498291015a1cdc39987250e121b94123830f002a098c27c84f509de13cc0dc81b50e6a1bbc01e842f0e62045c3fd8129001a22d201ec2ab007a0a9402640ad80fa00cc14a80db005e229c00d813905b210140cb887107c207f414882c900ce051c373873b0e4e1c2c00a8247061e098c27c84f709de14440da82e90de20aac159803d0d8101f609c802f02ea06b44538197046a21d40198295051e0a4c063829101aa033c1bc8103015a03a437c86f30dfe1bf4164806708960bb428a850d0972140c0e680fd032a01f445a8099107503a607487370e261c6416a8063020206c2074c0650592043c386871f0e3a0bb428685130a06137c07e812700fa03a445a410f80ca04040b440ad8e561cbc37b87170e22019408082ed015a)))) (q (q (ReplayFast.packedGroup 6 0x1114073883281270f8424b840b00be0d8c1cd80270125017e24b819d002a208c41084b500be068c40b405f904611fc02f4015892e064c0a7801503e106760ce819f814220820cec497029a0f8408a821b029e00d445c83d70281065e1ba8646808f011c17a882482d3102c1428296808f011c2188861082a0d040b44115801e222a047c6590c9e023c42d8654801b077c0c688330282045400680e6832321340c881df019d0656114858a807b120c01e417b879214dc29e817b10b901161ed804481f30f7407c40278606009a01ac41d0069064e15a8640831f072c02d414187da0b84151406988fa0c0424a80bd02820c740a182830391008e011806883170894305408f811e184a0b6c53110d1052e0f8833f043501160f3814a804721c40b68044803b02540ee847f02ae0074011806f033505d60e5878c82e711fc2a74171903a202c0d4416182c219a20b4c29f00b1059e048809d0021029605281da82c3072c2ef4153870a07d40ab809e829305242f484250bf10546196841310b5052621684270cf9051e04b80a908fe0044127811c826f0f241f8412b8256109c215865a8257177421185d68217042c2ef4127901a049c22c4129886e0bcc13582c2824f014c0c98114824b097c18a88d88247165c2cf80150b5104861168115048501561338054823b02a41a9404f809e014422441198d161a1c34441178256037a07cc18f01f1043e1bb837b0b8903b61bb80ec821b0d9418d84a9093d042e11c85be821310ac21185dc81670c14059410788e61ffa082c2fd0909040e14582968203046c14b40f985421562016c5cb01f219fc11c802c80f71a5c1cc869480eb01ec0ab815b00e9027e0f0809e81ff108420b40fd81fa05f40bf86b281fb1ac40c1879081f703ec10181ff0e3503ee38287948013003400480aa81f316bc34b81210b9503be0fa81f700421fe2076c37b0b6d03ae0eb80e1044d03a623681f681cb02841cd403d867e00f206dc1a10571034e21c836907fa09b404582f10262094c01d82968127026c04981eb0316033e119811508b1032e0a981510b9900561a48014800f0d0c00340c986fa03ea063c491051102fe0ee840e816f077411d40b58bb608e42de40b3871209cc1338055060a0c2a057c5d90c1502b630d837d0c29027e02a81f6811b195419f864e8093077c024884c80f707d40fd80a303c101e608e8119066101d60f0801d03ed00160fa81f7000a1032034c87100d101ce067848a80db105c11f842080d305d40de81a680cf02fc0a14065817609041064063883e074202ac0a900a901861c7806106360c64134809280c30e3c1818305012609dc190405d8ac2037a02dc42d0339015604b8010809b039417b404b83ba2084024c33703e900ce1c98032808f11042218058805b00b40764045834e06ac03681d4808711fc22840158706097c00a845508ae16cc077403d86aa22da019c039033603e414c8372805f070403681d2804f09a423b401d8146078a00dc0750375006603d80c4802f0bec242401588520dfa009c2a70e2e07fc381400180360fe409c8291002a02bc02182950066031c0138293051e00040d68047009220a441683ef07ee0ff420083f307ea07f44218167013200bc00c8055002606940d08017066e0aac122806f003a00f419382d304f900f601e87a9036e1e5a01ec1af03661e7a00ec049008a007402587a5035e1e7200ec4ff09fa134c28884db013e0baa009c01b02720fe40218033051e00040d68829105a0fdc1f983f507fa059c04c8015015e00bc02a8295018e009c14984010032210c0ca81fd07de012402380d50522004c00e803d0fa61f1c37083df009500f601e807909b60d7c26787bb0dae12fc2b4403d8eba1d5c01e86c6803b012402381b70366013402d805d064e007202ec74d033e1d1a02dc07909b60d7c26784d1097e1374075819f0da215a43cc404d809a136c26a84d10a02137402580eb033e1e7202ac07307a901363a8819f0e95012e1ce824b0f79007624080b6803307f41f78049008e0fe41ea8073009606dc0d9801d033e1e8c3d580190e9d012e3b287dd00321f3a00ec7a10e921e6c00cc07906bd004e0198001035a20a4416813900360ff406681668003010c09c801b002608d41fa83f3105e081c10581c700020e5c14782930066009c1fc801905c604da009c015015e04e400d801310e2070c1fe802f02cd004e00d813900c2217c453400182720074021803300360fe409c83f707fa0fcc0b3809903e611bc0008073038620bc116400180260aac026801b07f20a4400a804301aa0a5401980c705260a3c1f783f707e604e41fe8167013207cc00b804b059a02bc02a80ff00ba01944218195000207f42af817300a6015c08983ab0996016a000c835099a1324280800104fa1d6415786c280bb010c09c801b07fa059c0f983f307ee0fe400c405580aa15c400cc46f04ae006202ac2af055a1b22025c2ab00961de43c3846f00aa1132025c0ff00961b5416d86dd0db60c9c05a846f00f222c4362404b81fe017403187bf0f720b54025406385560ac404687cd0f9211bc02ac2df04e9013600982ab051e0a4c01982950086035400a829100360fe409c804d07ee0ff41f983f502ce02640f9801700aa1f743e787890f861b7c237832701fe091c02e82b104f6) (ReplayFast.packedGroup 6 0x3e4150844704c2013c012400980320014019800b006e05340038035002e034c2028381039e042c0b085df0cd2109c1d0807b102e1a9c004401784da00d421c8089080a073c08585df02c219a4213864d002e022c09882f104a6207414b833b021e041200bc42706da00ac1c0812d0d2e005c1c8876a8033001421c8033001600dc0af8159000e077405080b3071e006420284b508bd00de298800a801b193423a800d0c8216fc0c785de806b05742b24033909a002a018c1950cb9007600e8296805f21c411a822c802311ec23483d30021008e42280d6802312540e480670021005624a8030801b17e42e4805b0cf9002e003869a801306140cc4007880e001632f80018002001c3364001891e038c0028015000100160008009000a20842b2802102ae0c1405388850b6900260008015001200041f5809b073618f2004c03b06ea0006000800910421594005800d0cb1002e24784af07fe127c068800a801b00040048005001a100c331400d8aca0534025800f104202240cf83ef016e193c33581510ca9002e0ee80770171002632c848f00020dac24f84a70806102400280090cc6184c1e483e10cd6222429c85410a4e1484005830d0caa023c17d833d0622224442d864304b60224019400b806a008c0c34009800a00043098403001201a432740098806198c32a864f07921024243866b0846222429c853b0a2e15440048667087e0d1c09b4009801203cc0064009891e11140f2836b093e129c2018409031a20cc338808701fe01fc0864001891e102401e8005104215940ab815b03ba002c23c840300320d6c427845d00120ccc25384a908de01d41cb825502860f1c128825907ba066c32c8565029a0f8433a83e50a7615442a0853503ba20840ab8019018200bc000834b0b1d000641080950aca0ee41db811f05ca0a5c40e800102e203dc1158214805f192c08c82e70c71002e002848f007a07744108153001e0d84133849f09520472002c8db091e00141b5840308120f8400585e1005e0774411802708e22084109889f039e193c07e8655067a1962017c03701960f840b181cf0c9e10ac40081070792182c330802f03960c3c3c6400b891e00141b5849f09521024201819f021217840658037020e002c1e4860a800b00e401f8403000a00f2021c22f105620a41088053018900160ee848f08120f8400288210aca028c044817305f200542c7865907c204ac331885d0a82193c290834b062500fe24783e106c2127c254803d03ba20842b280a9028e210c09f8084807b163c1118612807718241118588807305342b280ca8033006411a88bb045d0066108820f08320062018c1e9056d009641882b88017055400580d9004900be0aa802588e6116a003c00701e9002e21588d4800f001c00583e1004a009e238834e802b0ddc0cb4007800e00c400583e1002a00bc01380430255009e0038015119e208c046800b07c203b4013402f919e208c0058063005e10ac2f0402f80160f84160802784ba00f200ac00701ca00c2003c0070062002c10d814b002a0894013800b0906089424c855d0a760f840b184970196173405883e910ba0f9445c825b03160f1c218813106d2100401781750c1d00560058225002a009e21585cc802b002c003814b03e2125c0a7837d0436120c24c855d077a0894448825b0a7600c406580b1002a0dbc45c849307ae08dc2188445008d005642e80af015a0dba003c031001600e40038363073604a41358027007620c4200803e800f125c1f0840b00620d8c0a2846500c2079c135800b04360f840b1838f092e05bc0228851041e00540e280bb04c20a5c0b4827910c6013424b8007029d00fe02882f5020500e60798031801600c401c882311a205b40a6841b119e02341f0803d81620dbc0c880b4807300c424b821b032600f40f840319032009600583e102c605b200ac47700e60c82006c221007e099c2348140801703d400a83e1001a002c29880c70535002e006801507c200e41ac80bd00160a1c230843309160ca426c807902de0e7c0188059004a045a01cc359006a05b2006c00d080221a41f08565104200e40a680a1011201bc03884bb016204d4324406f8142023201cc8230321003600a83e1092e102c434804b001a10ec1c582f104ca01bc15d400d90d20f8424b840b0aca208404e809101c205340508089001a023401c851f0a7e225c333400d90460032004c49503ba07d40ab8821001203bc1f180779056084a02ac351060207740fa802108fe027c02a83330506201c01880290201005607a886903ba07d400a807708020a6a03bc015080221a441080a1011201c4031805f893215741de8039826a193a01ac0bd022a03741fd81c9105601da00ec11b0665005600a85650069005600a83e1092e102c2498035104200e402f801d0452048a02fc1dd08fe124c07780bf10a202041f9846e807300d424b83e10816056c0ab882103ba025c23f830501d500d6118801587c2125c2058035079a0a1c1ae80bd07760de418483070866122c03c816f007200540898261004a09bc14b40158aca005201cc0dd002100d60b683e1092e102c02f8493012600d4410815710460cdc1328445102e0624066826101b500d6031843b092e05341f088a90436053c0f88483006a0bec24c88b901ce00e406440e783ca)) (q (ReplayFast.packedGroup 4 0x60c3c74005801a001401380990049009e426800c804b020c45140218d5a102a00fc409003b005c10f866c800f001c050846703ed006610b8017800218a200ac1c511060172008c423025e05ec2a385530a76113c0c0832c801f003c0be817f0d55003e35481830e010036000834480170e0c09240098386002402083d911650026201817900d605da001c1df0005001e05080e90219001600080a4800704840df88b2800300140058001000e00dc001802102b20044061400383ba11fc0fc815902be004403e4001800e002c000829b0a6100060018001081200c2001c0070016000c05b800f0096009a001c001001600c40038495109e20842b2802106ae077423f849d0012003400a8213041e02ac001807502ae0c1c141824f0666201c014801c8007129c44e8165027e01b4001400d8aca0084414813900a6015c22e83a70665002624a847f060204f402a4007800e00161fe8004800f00240058111000d00260058007104615940ee8821012a010c247866c800f00cc003800900e20224046805e8013002c0038033014203d2003c005080a002c0028035000e002401b801f0066057c0ac8017006a05340b0800c802f052404480a10166177c09685c300590026019800b006e00140ac803503ba09b400480f502ce10140178065024e) (q (ReplayFast.packedGroup 3 0x840124003801a000c0008533000e213409d81df004a00540674007803e19ac0068003000204ec298886d002e087c12680050cda101c00881910ccd001600b821f080619b2001c0190c262134002801f00020354007801b000500160128017043e04cc00e865f003e19ac002801706d6037c147801301f6100c0118089001a198c003816b0792193c0148049004e1954191833d0016196407886428053001400f8017039e17840e5870104021e3a013c48d060e0cd2012c017043a163a007c005002e003c1018201004d001600b821d000a163a008c0170cbe198c244843f00210016002800d1036009400640278d5e) (ReplayFast.packedGroup 0 0x1001200140068017043e0094126866d0006127424d8407003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12775 : (runProg 6 (evenMask 217) (s12775,get4 s12775 0) p12775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h63 h64 h84 h93 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u69 := (R (R (R (R Z4468 u32 32) u63 63) u96 96) u127 127)
  have u20 := (R (R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96) u127 127)
  have u45 := (R (R (R (R (R Z5631 u32 32) u63 63) u96 96) u109 109) u127 127)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s12775 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u28 Z1347 28),(R u116 (R u100 Z2698 100) 116),(R (R Z5326 u63 63) u127 127)⟩,⟨(R u65 Z422 65),(R (R Z1790 u3 3) u36 36),(R u57 Z3020 57),Z5754⟩,⟨(R u7 Z713 7),(R u121 Z2112 121),Z3651,Z7216⟩,⟨(R u28 (R u20 Z981 20) 28),(R u62 Z2364 62),(R (R Z4800 u32 32) u96 96),Z7474⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1404 28),(R u62 Z2781 62),(R (R Z5434 u32 32) u96 96)⟩,⟨Z482,Z1903,(R u62 Z3192 62),(R (R Z5871 u63 63) u127 127)⟩,⟨Z771,Z2188,Z3713,Z7265⟩,⟨Z1108,(R (R Z2448 u109 109) u127 127),Z4869,Z7678⟩⟩,⟨⟨(R Z298 u69 69),(R u93 Z1591 93),Z2863,(R (R Z5606 u32 32) u96 96)⟩,⟨Z538,Z1975,Z3375,Z6916⟩,⟨(R u65 Z849 65),Z2246,Z3782,Z7302⟩,⟨(R u71 Z1165 71),Z2504,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),Z7809⟩⟩,⟨⟨(R u7 Z338 7),Z1730,(R u121 Z2952 121),(R (R Z5644 u32 32) u96 96)⟩,⟨Z599,(R u71 Z2019 71),Z3475,Z7033⟩,⟨(R Z911 u84 84),(R u100 Z2282 100),Z3861,Z7388⟩,⟨(R u121 Z1270 121),Z2560,(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1381,(R u116 (R u100 Z2709 100) 116),(R (R Z5345 u32 32) u96 96)⟩,⟨Z440,Z1805,(R u57 Z3033 57),(R (R Z5785 u63 63) u127 127)⟩,⟨(R u7 Z720 7),(R u121 Z2125 121),Z3670,Z7233⟩,⟨(R u93 Z1051 93),(R u126 Z2386 126),(R (R Z4831 u32 32) u96 96),Z7482⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u28 (R u20 Z1414 20) 28),(R u62 Z2789 62),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z486,(R (R Z1923 u69 69) u109 109),(R u126 Z3202 126),Z6751⟩,⟨Z797,Z2210,Z3735,Z7272⟩,⟨(R Z1126 u94 94),(R Z2452 u127 127),(R (R Z4888 u63 63) u127 127),Z7717⟩⟩,⟨⟨(R u7 Z316 7),(R u1 Z1666 1),(R Z2876 u127 127),(R (R Z5613 u32 32) u96 96)⟩,⟨(R u28 Z552 28),(R u7 Z1984 7),Z3386,Z6938⟩,⟨(R u65 Z856 65),Z2254,Z3787,Z7338⟩,⟨(R u71 Z1174 71),(R u57 Z2509 57),Z5054,Z7818⟩⟩,⟨⟨(R u71 Z361 71),Z1743,(R u121 Z2961 121),(R (R Z5650 u32 32) u96 96)⟩,⟨Z652,(R Z2052 u36 36),Z3550,Z7173⟩,⟨(R Z916 u84 84),(R u100 Z2286 100),Z3873,Z7437⟩,⟨(R u121 Z1277 121),(R Z2586 u52 52),Z5266,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1390 u92 92),(R Z2741 u61 61),(R (R Z5350 u32 32) u96 96)⟩,⟨Z469,(R u116 (R u100 Z1860 100) 116),(R u121 Z3058 121),(R (R Z5813 u63 63) u127 127)⟩,⟨(R u71 Z739 71),Z2157,Z3691,Z7241⟩,⟨(R u93 Z1067 93),(R u126 Z2393 126),Z4849,Z7584⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u126 Z2806 126),(R (R Z5502 u63 63) u127 127)⟩,⟨Z503,Z1931,(R u126 Z3302 126),Z6814⟩,⟨(R Z810 u96 96),Z2237,Z3756,Z7278⟩,⟨(R u7 Z1137 7),Z2461,(R (R Z4924 u32 32) u96 96),Z7729⟩⟩,⟨⟨(R u71 Z322 71),(R u65 Z1695 65),(R u116 Z2916 116),(R (R Z5618 u32 32) u96 96)⟩,⟨Z576,(R u7 Z1993 7),Z3425,Z6975⟩,⟨(R u20 Z877 20),(R u100 Z2270 100),Z3827,Z7349⟩,⟨(R Z1231 u84 84),(R u121 Z2538 121),Z5218,Z7827⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1752 100),(R u62 (R u57 Z2966 57) 62),Z5736⟩,⟨Z683,(R u100 Z2067 100),Z3613,Z7187⟩,⟨Z961,(R (R u45 Z2318 45) u61 61),Z3877,Z7456⟩,⟨Z1313,(R Z2635 u52 52),Z5300,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1397 28),(R Z2770 u125 125),(R (R Z5389 u63 63) u127 127)⟩,⟨Z478,Z1871,(R (R Z3092 u52 52) u64 64),Z5857⟩,⟨(R u71 Z748 71),Z2183,Z3707,Z7260⟩,⟨Z1098,(R u45 Z2402 45),Z4859,Z7660⟩⟩,⟨⟨Z293,(R u62 Z1520 62),(R u126 Z2815 126),(R (R Z5598 u32 32) u96 96)⟩,⟨Z522,Z1951,Z3326,Z6910⟩,⟨(R u65 Z840 65),Z2241,Z3775,Z7287⟩,⟨(R u7 Z1149 7),(R Z2477 u64 64),(R (R Z4982 u32 32) u96 96),Z7798⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u65 Z1704 65),(R u57 Z2945 57),(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z594,(R u71 Z2007 71),Z3456,Z7024⟩,⟨Z899,Z2275,Z3854,Z7377⟩,⟨Z1235,(R u121 Z2547 121),(R (R Z5242 u32 32) u96 96),Z7839⟩⟩,⟨⟨(R u1 Z398 1),Z1765,(R u126 (R u121 Z2992 121) 126),Z5748⟩,⟨(R Z703 u94 94),Z2083,Z3639,Z7197⟩,⟨(R (R Z968 u67 67) u84 84),(R u62 (R u45 Z2356 45) 62),(R (R Z4783 u63 63) u127 127),Z7463⟩,⟨(R Z1339 u94 94),Z2665,Z5310,(R Z1339 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u28 Z1349 28),(R u116 (R u100 Z2700 100) 116),(R (R Z5341 u32 32) u96 96)⟩,⟨(R u65 Z424 65),(R u100 Z1793 100),(R u57 Z3021 57),Z5759⟩,⟨(R u7 Z714 7),(R u121 Z2117 121),Z3661,Z7220⟩,⟨(R u28 (R u20 Z987 20) 28),(R u62 Z2365 62),(R (R Z4812 u63 63) u127 127),Z7478⟩⟩,⟨⟨(R u65 Z71 65),(R u28 (R u20 Z1408 20) 28),(R u62 Z2783 62),(R (R Z5437 u32 32) u96 96)⟩,⟨Z483,(R (R Z1919 u69 69) u109 109),(R u62 Z3193 62),(R (R Z5872 u63 63) u127 127)⟩,⟨Z780,Z2191,Z3716,Z7266⟩,⟨Z1109,(R Z2449 u109 109),Z4874,Z7713⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1604 u96 96) u127 127),Z2864,(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z540 u67 67),Z1976,Z3380,Z6925⟩,⟨(R u65 Z851 65),Z2248,Z3783,Z7304⟩,⟨(R u71 Z1167 71),Z2505,Z5010,Z7811⟩⟩,⟨⟨(R u7 Z342 7),(R Z1736 u36 36),(R u121 Z2955 121),(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R (R Z620 u5 5) u29 29),Z2024,Z3481,Z7042⟩,⟨(R Z912 u84 84),(R u100 Z2283 100),Z3863,Z7389⟩,⟨(R u121 Z1271 121),(R Z2581 u52 52),Z5262,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1385,(R u116 (R Z2714 u84 84) 116),(R (R Z5347 u32 32) u96 96)⟩,⟨Z450,(R Z1817 u67 67),(R u57 Z3034 57),(R (R Z5787 u63 63) u127 127)⟩,⟨(R u7 Z722 7),(R Z2131 u109 109),Z3677,Z7237⟩,⟨(R u93 Z1054 93),(R u126 Z2388 126),(R (R Z4832 u32 32) u96 96),Z7485⟩⟩,⟨⟨Z247,(R u93 Z1487 93),(R u62 Z2790 62),Z5460⟩,⟨Z488,Z1924,(R u126 Z3207 126),Z6753⟩,⟨Z802,Z2212,Z3737,Z7273⟩,⟨(R Z1127 u94 94),(R (R Z2453 u109 109) u127 127),(R (R Z4900 u63 63) u127 127),Z7723⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u1 Z1672 1),Z2888,(R (R Z5614 u32 32) u96 96)⟩,⟨Z553,(R u7 Z1986 7),Z3388,Z6940⟩,⟨Z859,Z2255,Z3805,Z7339⟩,⟨(R u20 Z1195 20),(R u57 Z2512 57),(R (R Z5056 u63 63) u127 127),Z7822⟩⟩,⟨⟨(R u71 Z362 71),(R u100 Z1749 100),(R u121 Z2962 121),(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z654,(R Z2053 u36 36),Z3566,Z7177⟩,⟨(R u20 Z926 20),(R u100 Z2288 100),Z3874,Z7440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u116 Z2599 116),(R (R Z5267 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1391 u92 92),(R Z2744 u61 61),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z470,(R u116 (R u100 Z1863 100) 116),(R u121 Z3059 121),(R (R Z5815 u63 63) u127 127)⟩,⟨(R u71 Z742 71),Z2159,Z3692,Z7243⟩,⟨(R Z1072 u69 69),(R u126 Z2394 126),Z4852,Z7598⟩⟩,⟨⟨(R Z271 u5 5),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u126 Z2807 126),(R (R Z5505 u63 63) u127 127)⟩,⟨(R Z514 u3 3),Z1937,(R u126 Z3304 126),Z6835⟩,⟨(R u1 Z825 1),Z2238,Z3759,Z7283⟩,⟨(R u7 Z1139 7),Z2463,(R (R Z4939 u32 32) u96 96),Z7787⟩⟩,⟨⟨(R u71 Z330 71),(R u65 Z1698 65),(R u116 Z2921 116),(R (R Z5623 u32 32) u96 96)⟩,⟨Z577,(R u7 Z1995 7),Z3427,Z6985⟩,⟨(R u20 Z879 20),Z2271,Z3828,Z7370⟩,⟨(R Z1232 u96 96),(R u121 Z2541 121),(R (R Z5221 u63 63) u127 127),Z7829⟩⟩,⟨⟨(R u71 Z367 71),(R u100 Z1753 100),(R u62 (R u57 Z2970 57) 62),Z5739⟩,⟨Z689,(R u100 Z2068 100),Z3620,Z7191⟩,⟨(R (R Z964 u67 67) u84 84),(R (R u45 Z2320 45) u61 61),Z3878,Z7457⟩,⟨Z1322,(R u116 Z2643 116),Z5307,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1398 28),(R u62 Z2774 62),Z5398⟩,⟨Z479,(R u45 Z1879 45),(R u116 Z3105 116),(R (R Z5859 u63 63) u127 127)⟩,⟨(R u71 Z749 71),Z2185,Z3708,Z7261⟩,⟨Z1101,(R u45 Z2405 45),Z4861,Z7668⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1574 u29 29) u32 32),(R u126 Z2818 126),(R (R Z5599 u32 32) u96 96)⟩,⟨Z525,Z1971,Z3337,Z6911⟩,⟨(R u65 Z843 65),Z2242,Z3776,Z7289⟩,⟨(R u71 Z1158 71),(R Z2480 u64 64),(R (R Z4984 u32 32) u96 96),Z7802⟩⟩,⟨⟨Z334,Z1712,(R u57 Z2946 57),(R (R Z5640 u32 32) u96 96)⟩,⟨(R Z595 u92 92),(R u71 Z2012 71),Z3469,Z7027⟩,⟨Z907,(R u100 Z2276 100),Z3858,Z7378⟩,⟨(R u57 Z1239 57),(R u121 Z2548 121),(R (R Z5243 u32 32) u96 96),Z7843⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1787 u3 3) u36 36),(R u126 (R u121 Z2996 121) 126),(R (R Z5749 u63 63) u127 127)⟩,⟨(R Z704 u94 94),(R u57 Z2086 57),Z3644,Z7198⟩,⟨(R u28 (R u20 Z972 20) 28),(R u62 (R u45 Z2358 45) 62),(R (R Z4786 u32 32) u96 96),Z7467⟩,⟨(R (R Z1340 u92 92) u94 94),(R u116 Z2694 116),(R (R Z5311 u63 63) u127 127),(R (R Z1340 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1351 28),(R u116 (R u100 Z2704 100) 116),(R (R Z5342 u32 32) u96 96)⟩,⟨(R u65 Z428 65),(R u100 Z1797 100),(R u57 Z3022 57),Z5772⟩,⟨(R u7 Z716 7),(R u121 Z2119 121),Z3663,Z7223⟩,⟨Z1023,(R u62 Z2367 62),(R (R Z4828 u32 32) u96 96),Z7479⟩⟩,⟨⟨(R u100 Z182 100),(R u28 (R u20 Z1409 20) 28),(R u62 Z2786 62),(R (R Z5439 u32 32) u96 96)⟩,⟨Z484,(R (R Z1921 u69 69) u109 109),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6041⟩,⟨(R Z783 u32 32),Z2194,Z3719,Z7267⟩,⟨Z1114,(R (R Z2450 u109 109) u127 127),(R (R Z4875 u63 63) u127 127),Z7714⟩⟩,⟨⟨(R u7 Z305 7),Z1659,(R Z2872 u127 127),(R (R Z5608 u32 32) u96 96)⟩,⟨(R Z541 u67 67),Z1977,Z3382,Z6927⟩,⟨(R u65 Z853 65),Z2249,Z3784,Z7306⟩,⟨(R u71 Z1169 71),Z2506,Z5019,Z7812⟩⟩,⟨⟨(R u7 Z343 7),(R u100 Z1739 100),(R u121 Z2956 121),(R (R Z5648 u32 32) u96 96)⟩,⟨(R u93 Z631 93),Z2030,Z3531,Z7048⟩,⟨(R Z913 u84 84),Z2284,Z3866,Z7391⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z2582 u52 52),Z5264,(R u121 (R u93 Z1274 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u92 92),Z2735,(R (R Z5348 u32 32) u96 96)⟩,⟨Z456,(R u100 Z1851 100),(R u121 Z3047 121),Z5800⟩,⟨(R u7 Z723 7),Z2136,Z3689,Z7239⟩,⟨(R u93 Z1058 93),(R u126 Z2390 126),(R (R Z4836 u32 32) u96 96),Z7518⟩⟩,⟨⟨Z267,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u62 Z2792 62),(R (R Z5463 u63 63) u127 127)⟩,⟨Z490,Z1925,(R u126 (R (R Z3210 u94 94) u125 125) 126),Z6761⟩,⟨(R Z807 u96 96),Z2232,Z3739,Z7274⟩,⟨Z1129,Z2454,(R (R Z4902 u63 63) u127 127),Z7726⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1692 65),(R (R Z2899 u52 52) u64 64),(R (R Z5615 u32 32) u96 96)⟩,⟨(R u28 Z563 28),(R u7 Z1987 7),Z3390,Z6941⟩,⟨Z864,Z2258,Z3806,Z7346⟩,⟨(R Z1206 u32 32),(R u57 Z2518 57),(R (R Z5195 u32 32) u96 96),Z7824⟩⟩,⟨⟨(R u71 Z363 71),(R u100 Z1750 100),(R u121 Z2963 121),(R (R (R (R Z5652 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z678,(R Z2055 u36 36),Z3570,Z7179⟩,⟨Z954,Z2291,Z3875,Z7441⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2611,(R (R Z5284 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1392 u92 92),(R Z2766 u125 125),Z5377⟩,⟨Z472,(R u116 (R u100 Z1864 100) 116),(R u121 Z3060 121),(R (R Z5816 u63 63) u127 127)⟩,⟨(R u71 Z745 71),Z2161,Z3694,Z7244⟩,⟨Z1076,(R Z2396 u109 109),Z4857,Z7601⟩⟩,⟨⟨Z288,(R u62 Z1518 62),(R u126 Z2809 126),(R (R Z5507 u63 63) u127 127)⟩,⟨(R Z515 u3 3),Z1945,(R (R Z3315 u96 96) u127 127),Z6902⟩,⟨(R u1 Z827 1),Z2239,Z3762,Z7284⟩,⟨(R u7 Z1143 7),Z2472,(R (R Z4980 u32 32) u96 96),Z7788⟩⟩,⟨⟨(R u71 Z331 71),(R u65 Z1701 65),(R u57 Z2939 57),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z583,(R u7 Z1996 7),Z3430,Z7017⟩,⟨Z882,Z2272,Z3830,Z7372⟩,⟨(R (R Z1233 u84 84) u96 96),(R u121 Z2542 121),(R (R Z5236 u32 32) u96 96),Z7833⟩⟩,⟨⟨(R u71 Z368 71),Z1755,(R u62 (R u57 Z2971 57) 62),Z5740⟩,⟨(R Z701 u94 94),(R u100 Z2069 100),Z3632,Z7193⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 (R u45 Z2351 45) 62),Z3879,Z7458⟩,⟨(R (R Z1336 u92 92) u94 94),(R u116 Z2646 116),Z5308,(R (R Z1336 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u28 (R u20 Z1402 20) 28),(R u62 Z2777 62),(R (R Z5411 u63 63) u127 127)⟩,⟨Z480,(R Z1894 u5 5),(R u116 Z3114 116),(R (R Z5868 u63 63) u127 127)⟩,⟨(R u71 Z751 71),Z2186,Z3710,Z7262⟩,⟨Z1102,(R Z2426 u63 63),Z4866,Z7669⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1578 u32 32) u63 63),Z2825,(R (R Z5601 u32 32) u96 96)⟩,⟨Z529,Z1972,Z3372,Z6912⟩,⟨(R u65 Z845 65),Z2243,Z3778,Z7296⟩,⟨(R u71 Z1161 71),Z2498,(R (R Z4987 u32 32) u96 96),Z7804⟩⟩,⟨⟨(R u7 Z336 7),Z1717,(R (R u57 Z2948 57) u61 61),(R (R Z5641 u32 32) u96 96)⟩,⟨(R Z596 u92 92),(R u71 Z2016 71),Z3471,Z7028⟩,⟨Z908,(R u100 Z2277 100),Z3859,Z7382⟩,⟨(R u121 Z1265 121),(R u121 Z2550 121),(R (R Z5244 u32 32) u96 96),Z7845⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1788 u3 3) u36 36),(R u126 (R u121 Z2997 121) 126),Z5750⟩,⟨(R u7 Z707 7),(R u57 (R u45 Z2089 45) 57),Z3645,Z7199⟩,⟨(R u28 (R u20 Z975 20) 28),(R u62 Z2360 62),Z4796,Z7469⟩,⟨Z1341,(R u116 (R u100 Z2695 100) 116),(R (R Z5312 u63 63) u127 127),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1378,(R u116 (R u100 Z2706 100) 116),(R (R Z5343 u32 32) u96 96)⟩,⟨(R u65 Z431 65),(R u100 Z1799 100),(R u57 Z3032 57),(R (R Z5782 u63 63) u127 127)⟩,⟨(R u7 Z719 7),(R u121 Z2123 121),Z3665,Z7227⟩,⟨Z1030,(R u62 Z2368 62),(R (R Z4829 u32 32) u96 96),Z7480⟩⟩,⟨⟨(R u100 Z185 100),(R u28 Z1410 28),(R u62 Z2787 62),(R (R Z5441 u32 32) u96 96)⟩,⟨Z485,(R (R Z1922 u69 69) u109 109),(R u126 Z3201 126),Z6521⟩,⟨(R Z784 u32 32),Z2198,Z3733,Z7271⟩,⟨(R Z1124 u94 94),(R (R Z2451 u109 109) u127 127),Z4887,Z7715⟩⟩,⟨⟨(R u7 Z314 7),(R u1 Z1663 1),(R Z2873 u127 127),(R (R Z5610 u32 32) u96 96)⟩,⟨Z546,(R u7 Z1981 7),Z3385,Z6931⟩,⟨(R u65 Z854 65),Z2252,Z3786,Z7336⟩,⟨(R u71 Z1172 71),Z2507,Z5040,Z7814⟩⟩,⟨⟨(R u7 Z344 7),(R u100 Z1740 100),(R u121 Z2957 121),(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R (R Z647 u69 69) u109 109),Z2044,Z3534,Z7052⟩,⟨(R Z914 u84 84),(R u100 Z2285 100),Z3868,Z7394⟩,⟨(R u121 Z1276 121),Z2585,Z5265,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1389 u92 92),(R Z2740 u61 61),(R (R Z5349 u32 32) u96 96)⟩,⟨Z459,(R u116 (R u100 Z1854 100) 116),(R u121 Z3048 121),(R (R Z5810 u63 63) u127 127)⟩,⟨(R u7 Z725 7),Z2151,Z3690,Z7240⟩,⟨(R u93 Z1064 93),(R u126 Z2391 126),(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),Z7579⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 Z2803 126),(R (R Z5480 u63 63) u127 127)⟩,⟨Z493,Z1928,(R u126 Z3301 126),Z6809⟩,⟨(R Z809 u96 96),Z2236,Z3754,Z7277⟩,⟨(R u7 Z1132 7),Z2459,(R (R Z4903 u63 63) u127 127),Z7727⟩⟩,⟨⟨(R u71 Z321 71),(R u65 Z1694 65),(R (R Z2900 u52 52) u64 64),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z574,(R u7 Z1990 7),Z3424,Z6945⟩,⟨Z869,Z2261,Z3823,Z7348⟩,⟨(R (R Z1230 u84 84) u96 96),(R u57 Z2525 57),Z5211,Z7826⟩⟩,⟨⟨(R u71 Z365 71),(R u100 Z1751 100),(R (R u121 Z2964 121) u125 125),Z5710⟩,⟨Z680,(R u100 Z2057 100),Z3611,Z7183⟩,⟨Z958,(R (R u45 Z2316 45) u61 61),Z3876,Z7443⟩,⟨Z1288,Z2613,Z5299,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 (R u20 Z1396 20) 28),(R Z2767 u125 125),Z5387⟩,⟨Z476,(R u100 Z1866 100),Z3071,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u71 Z746 71),Z2171,Z3696,Z7258⟩,⟨Z1082,Z2401,(R (R Z4858 u63 63) u127 127),Z7636⟩⟩,⟨⟨Z291,(R u62 Z1519 62),(R u126 Z2812 126),(R (R Z5508 u63 63) u127 127)⟩,⟨(R Z518 u3 3),Z1949,Z3321,Z6909⟩,⟨Z833,Z2240,Z3763,Z7286⟩,⟨(R u7 Z1145 7),(R Z2475 u64 64),(R (R Z4981 u32 32) u96 96),Z7791⟩⟩,⟨⟨(R u71 Z332 71),(R u65 Z1703 65),(R u57 Z2940 57),(R (R Z5636 u32 32) u96 96)⟩,⟨(R Z593 u92 92),(R u7 Z1997 7),Z3445,Z7021⟩,⟨Z895,Z2274,Z3833,Z7376⟩,⟨(R (R Z1234 u84 84) u96 96),(R u121 Z2544 121),(R (R Z5241 u32 32) u96 96),Z7836⟩⟩,⟨⟨(R u71 Z369 71),Z1756,(R u62 (R u57 Z2972 57) 62),Z5747⟩,⟨(R Z702 u94 94),(R u100 Z2074 100),Z3635,Z7195⟩,⟨(R (R Z967 u67 67) u84 84),(R u62 (R u45 Z2354 45) 62),Z3881,Z7462⟩,⟨(R (R Z1337 u92 92) u94 94),(R u116 Z2648 116),(R (R Z5309 u63 63) u127 127),(R (R Z1337 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 (R u20 Z1403 20) 28),(R u62 Z2780 62),(R (R Z5433 u32 32) u96 96)⟩,⟨Z481,Z1900,(R Z3120 u92 92),(R (R Z5870 u63 63) u127 127)⟩,⟨Z758,Z2187,Z3712,Z7264⟩,⟨Z1103,Z2432,(R (R Z4867 u63 63) u127 127),Z7672⟩⟩,⟨⟨(R Z296 u69 69),(R u93 Z1590 93),Z2826,(R (R Z5604 u32 32) u96 96)⟩,⟨Z535,Z1973,Z3373,Z6913⟩,⟨(R u65 Z847 65),Z2245,Z3780,Z7298⟩,⟨(R u71 Z1163 71),Z2502,(R (R Z4989 u32 32) u96 96),Z7808⟩⟩,⟨⟨(R u7 Z337 7),Z1729,(R u121 Z2949 121),(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R Z597 u92 92),(R u71 Z2018 71),Z3472,Z7030⟩,⟨Z910,(R u100 Z2279 100),Z3860,Z7383⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2551 121),(R (R Z5245 u32 32) u96 96),Z7850⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z1789 u3 3) u36 36),(R u126 (R u121 Z2998 121) 126),(R (R Z5752 u63 63) u127 127)⟩,⟨(R u7 Z710 7),(R u57 (R u45 Z2095 45) 57),Z3647,Z7201⟩,⟨(R u28 (R u20 Z978 20) 28),(R u62 Z2362 62),(R (R Z4798 u63 63) u127 127),Z7470⟩,⟨(R u28 Z1346 28),(R u116 Z2697 116),Z5324,(R u28 Z1346 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12775 ok12775)
