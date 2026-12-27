import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26788 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454307012636) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 8486529196882861523002) (lf 7046832169) (lf 7046832169)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 10805715081) (lf 9150566937645734903848) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962530456) (lf 8191210129628363997196) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3440925)) (node (node (lf 2214797335) (lf 8634103141776224976940) (lf 2214797335) (lf 2214797335)) (node (lf 1532077) (lf 139654620758136) (lf 1532077) (lf 1532077)) (node (lf 15772442819) (lf 792721502327144480) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 123156108083344) (lf 128655075131446) (lf 123156108083344) (lf 123156108083344)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 936856481612562500) (lf 129207784521898) (lf 129207784521898)) (lf 8855256894083166552088))) (node (node (node (lf 1409392645) (lf 9150548916650155622428) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 1785946) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 7674728314962298044424) (lf 52232775721031) (lf 52232775721031)) (lf 66528440295513)) (node (node (lf 12013723795) (lf 7527091331768779194412) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 128656551526476) (lf 12148170901) (lf 12148170901)) (node (lf 1826911) (lf 747678908983590932) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 119307280507017) (lf 1474612) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 9372062994310682837068) (lf 4765294659) (lf 4765294659)) (node (lf 15369781412) (lf 7231979450987862016036) (lf 15369781412) (lf 15369781412)) (lf 3506545)) (node (node (lf 88253503491431971867082756) (lf 8633995060882726027318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 9150666050922397696102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 69826438324327) (lf 131951596797976))) (node (node (node (lf 1188972293469052932) (lf 9371783751342576058408) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686315) (lf 139651667968076) (lf 11879686315) (lf 11879686315)) (node (lf 135804653068439) (lf 7674512144379207122956) (lf 135804653068439) (lf 135804653068439)) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 131952938975276) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161174) (lf 126458199326806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140202699579599) (lf 8191102048734865047574) (lf 140202699579599) (lf 140202699579599)) (lf 3457357)) (node (node (lf 102265051635858) (lf 126455917625396) (lf 102265051635858) (lf 102265051635858)) (node (lf 125908377182403) (lf 8855491114249139077204) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008761233574) (lf 999890383721447462) (lf 127008761233574) (lf 127008761233574)) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 126456320278586) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 999913480378728646) (lf 855777395541000234) (lf 999913480378728646) (lf 999913480378728646)) (lf 974965) (lf 8265105198911463276568))) (node (node (node (lf 112709673787525) (lf 126455112319016) (lf 112709673787525) (lf 112709673787525)) (node (lf 516135) (lf 136353804124246) (lf 516135) (lf 516135)) (node (lf 53332287332377) (lf 693631315408535564) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 1252047977019793426) (lf 9371864818334892130348) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 123709958062288) (lf 7969786158045244817434) (lf 123709958062288) (lf 123709958062288)) (lf 3490139)) (node (node (lf 10805813403) (lf 8855491096656953032756) (lf 10805813403) (lf 10805813403)) (node (lf 127008023044291) (lf 9150611998930776129622) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196226605860044840) (lf 999895881279586352) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 9150287705672744402968)) (node (node (lf 1384489) (lf 8043699252721969889338) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670224) (lf 5903624711100845686792) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 9371972912422530613306) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308434414017740820) (lf 8191102041038283653128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114800375)) (node (node (lf 14027071633) (lf 8486529186987256873000) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 972854492306014220) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 18143619751945) (lf 9150620983040286703660) (lf 18143619751945) (lf 18143619751945)) (node (lf 1417373) (lf 8043744298613848326220) (lf 1417373) (lf 1417373)) (node (lf 59930430972003) (lf 855771897110446112) (lf 59930430972003) (lf 59930430972003)) (lf 3342697)) (node (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398221003) (lf 9371972933313251541088) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742765) (lf 999917871512141912) (lf 7315742765) (lf 7315742765)) (lf 102264782405656))) (node (node (node (lf 9463472261) (lf 9371981903129110954012) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 1917034) (lf 128654404575394) (lf 128654404575394)) (node (lf 103367511432038939215151126) (lf 999873891047030792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 8043618180232095678508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 7969849205141493235732) (lf 69825364451415) (lf 69825364451415)) (lf 3473723)) (node (node (lf 119307817394313) (lf 119858847760436) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 65428391796839) (lf 855774096536354852) (lf 65428391796839) (lf 65428391796839)) (lf 3473779)) (node (node (lf 99517145063587) (lf 9371909859828724056118) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724033677) (lf 9372063010803357253738) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946281) (lf 116558433779736))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (node (lf 9076798002144061571222) (lf 666609718046916620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544365527102)) (node (node (lf 117110136316053) (lf 116559775957036) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421737) (lf 139652339056726) (lf 3691421737) (lf 3691421737)) (node (lf 1144037465621446862) (lf 7969849206241004863510) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3375445)) (node (node (lf 119859250946194) (lf 8855355988668131672116) (lf 119859250946194) (lf 119859250946194)) (node (lf 125908377182341) (lf 9372026969911710318676) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 7969849217236121141290) (lf 62129454243941) (lf 62129454243941)) (lf 3473789)) (node (node (lf 8412526040113757855876) (lf 139650460008506) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 184725470322764) (lf 104461859881022) (lf 184725470322764) (lf 184725470322764)) (lf 974947) (lf 9150566928849641881624))) (node (node (node (lf 112711552835717) (lf 139649252048936) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 128657491050586) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 7010501415318493364236) (lf 136903762043093) (lf 136903762043093)) (lf 3195149)) (node (node (lf 118207768879251) (lf 8855392013067104190508) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751532957909034) (lf 131956697071716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709555343520) (lf 882790196339834906) (lf 123709555343520) (lf 123709555343520)) (lf 3342687)) (node (node (lf 1318945) (lf 7527109351664846848054) (lf 1318945) (lf 1318945)) (node (lf 126458200121538) (lf 9371981935014948159574) (lf 126458200121538) (lf 126458200121538)) (node (lf 59930565173291) (lf 882809987951788094) (lf 59930565173291) (lf 59930565173291)) (lf 8264898033328603856920)) (node (node (lf 26940786663433) (lf 8265096210403906191418) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (lf 135255098540210) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 96768366002340) (lf 8855491099955487916090) (lf 96768366002340) (lf 96768366002340)) (node (lf 117112149942421) (lf 792708308187611144) (lf 117112149942421) (lf 117112149942421)) (lf 17114783975)) (node (node (lf 1543675923) (lf 9150638995239772962856) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 7010438369321756573716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195173)) (node (node (lf 48930482233353) (lf 9372026947921477763116) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523341883) (lf 8855464088253328293964) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 8191327234213792120864) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8855473108646722584676) (lf 44535388921925) (lf 44535388921925)) (lf 7315693645) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 7822194198753371848744) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 6051198665889813790732) (lf 122610110881943) (lf 122610110881943)) (lf 2040024)) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 126458065109076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123710025195727) (lf 8191327227616722354196) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 128654940913716) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7969786164642314584102) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 95119098552453) (lf 9150620988537844842550) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713499443340) (lf 936830094608564244) (lf 112713499443340) (lf 112713499443340)) (lf 13577312605488510992464) (lf 126454038577176))) (node (node (node (lf 83572548509828) (lf 126455112319016) (lf 83572548509828) (lf 83572548509828)) (node (lf 792728653582860428) (lf 136353669906516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 7231799293808627335180) (lf 1777753) (lf 1777753)) (lf 17114579134)) (node (node (lf 7822122132367603810436) (lf 131952938975276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623145) (lf 128657491050586) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018337) (lf 7453367393773962166294) (lf 53332690018337) (lf 53332690018337)) (lf 3539285)) (node (node (lf 15944730714125) (lf 9150566944242804670516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 8855419057754612645974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243881) (lf 8191327239711350259754) (lf 62129454243881) (lf 62129454243881)) (lf 3383707)) (node (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (node (lf 132506252353743) (lf 5460866824533992112136) (lf 132506252353743) (lf 132506252353743)) (lf 1007699) (lf 9150620972045170425880))) (node (node (node (lf 918828892453732493) (lf 7896161319033439420456) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030800529) (lf 126458870415456) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762043033) (lf 747674510937079820) (lf 136903762043033) (lf 136903762043033)) (lf 3162391)) (node (node (lf 117657945956498) (lf 8412679162496524402732) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819325099) (lf 131956831289446) (lf 12819325099) (lf 12819325099)) (node (lf 7181492323) (lf 972862189290061850) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 158336117121048) (lf 1490998) (lf 158336117121048) (lf 158336117121048)) (node (lf 1486237360156401730) (lf 9372062999808240975958) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 109412288176133265261609002) (lf 8191291221909447508030) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9150359763266782461976)) (node (node (lf 57727112241161) (lf 9371900854828492554298) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 7010438362724686807048) (lf 14295916739) (lf 14295916739)) (lf 958517) (lf 102265050841116)))) (node (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 96768365985928) (lf 9372062984415078187066) (lf 96768365985928) (lf 96768365985928)) (node (lf 972894631594852500) (lf 8191210127429340741640) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577781943)) (node (node (lf 10403094675) (lf 8633886968994110799916) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 119860458373196) (lf 3557187605) (lf 3557187605)) (node (lf 122060489244874) (lf 6125039689778361270292) (lf 122060489244874) (lf 122060489244874)) (lf 3375405)) (node (node (lf 84122774184073) (lf 102266661453876) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650796044470) (lf 8855491109851092566092) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 765702103586127908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 131953610063926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 9150666049822886068324) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574827) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631447) (lf 7010429357724455305228) (lf 122609976631447) (lf 122609976631447)) (lf 1007675)) (node (node (lf 99516071190675) (lf 123156845821996) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 139652204838996) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202833862863) (lf 7969714098252183502870) (lf 140202833862863) (lf 140202833862863)) (lf 3293511)) (node (node (lf 50031738724379) (lf 112162266251316) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8634112170965712289876) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 8191210143922015158310) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 125905424130181) (lf 116560715481146) (lf 125905424130181) (lf 125905424130181)) (node (lf 14966989007) (lf 936836691678330912) (lf 14966989007) (lf 14966989007)) (lf 1974448) (lf 139648178307096))) (node (node (node (lf 42334217805837) (lf 139649252048936) (lf 42334217805837) (lf 42334217805837)) (node (lf 909361) (lf 125358687682646) (lf 909361) (lf 909361)) (node (lf 66526963769431) (lf 6125012663782550487052) (lf 66526963769431) (lf 66526963769431)) (lf 3482023)) (node (node (lf 7822230220957885309060) (lf 8412634126500250615852) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606745) (lf 125359358771296) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457315872) (lf 6125039693076896153626) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 9150611980239078457396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 179226167271490) (lf 9150593984532266614870) (lf 179226167271490) (lf 179226167271490)) (node (lf 66527500738601) (lf 7969903263730184568880) (lf 66527500738601) (lf 66527500738601)) (lf 3539327)) (node (node (lf 126455112851618) (lf 128655343566906) (lf 126455112851618) (lf 126455112851618)) (node (lf 132506252353681) (lf 7453115184498247565320) (lf 132506252353681) (lf 132506252353681)) (lf 679987) (lf 9372062965723380514840))) (node (node (node (lf 9731940489) (lf 9371900844932887904296) (lf 9731940489) (lf 9731940489)) (node (lf 131953274978448) (lf 126459138850916) (lf 131953274978448) (lf 131953274978448)) (node (lf 136904298930329) (lf 7969786150348663422988) (lf 136904298930329) (lf 136904298930329)) (lf 3326231)) (node (node (lf 1253401) (lf 8412697176895033917484) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 136355146301546) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 747685506053357600) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 123705863905425) (lf 119858981978166) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410282221763) (lf 9150612001129799385178) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772434634) (lf 972881980499361854) (lf 15772434634) (lf 15772434634)) (lf 100065759117336)) (node (node (lf 2751766537) (lf 8634058113476532584506) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (lf 8121147479) (lf 112160655638556))))) (node (node (node (node (node (lf 548883) (lf 128653330300956) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 8634103149472806371386) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 6494001586253917896712) (lf 46734814781461) (lf 46734814781461)) (lf 7986798679)) (node (node (lf 11879456905) (lf 8412724196293774934056) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 128658296356966) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570648) (lf 855760901994168332) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3490077)) (node (node (lf 48930482233367) (lf 8855464070661142249516) (lf 48930482233367) (lf 48930482233367)) (node (lf 1532061) (lf 8412670172889455689804) (lf 1532061) (lf 1532061)) (node (lf 15772442787) (lf 7674701306558673305632) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 9371999951612480929882) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194667) (lf 972885278631592004) (lf 7584194667) (lf 7584194667)) (lf 9150404799263056248856))) (node (node (node (lf 2483134469) (lf 9150593952646429409308) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 1835104) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232775720983) (lf 7674755336560062316552) (lf 52232775720983) (lf 52232775720983)) (lf 8121147497)) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 131955086458956) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7969786154746709934100) (lf 53332690034775) (lf 53332690034775)) (lf 3277113)) (node (node (lf 88520954912905) (lf 112162266251316) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 8043744303011894837332) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 7305766427282834440228) (lf 125909249589412) (lf 125909249589412)) (lf 3359091)) (node (node (lf 88255274378863047984037892) (lf 8486457137089800208438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 9372063008604333998182) (lf 114912724082885) (lf 114912724082885)) (lf 8523735143) (lf 136349643374616))) (node (node (node (lf 145137145552900) (lf 1376296) (lf 145137145552900) (lf 145137145552900)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (node (lf 135804116066455) (lf 7969660049559096819724) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529118)) (node (node (lf 117108525703317) (lf 136350985551916) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986125593821334) (lf 128657222615126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708973774) (lf 6494019608349008805910) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490125)) (node (node (lf 119857237680274) (lf 131953475846196) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377247941) (lf 9150639019429028773972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 7969786166841337839658) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391869)) (node (node (lf 8412490009117514285188) (lf 128655343566906) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 936853183950094398) (lf 1712209) (lf 1712209)) (lf 958563) (lf 9150548914451132366872))) (node (node (node (lf 112710479126669) (lf 128654135607336) (lf 112710479126669) (lf 112710479126669)) (node (lf 909351) (lf 139652339056726) (lf 909351) (lf 909351)) (node (lf 66526426865689) (lf 6125039685380314759180) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 10256777044238889312274) (lf 7896161321232462676012) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 34638576115739) (lf 139653010145376) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709958062240) (lf 792718203792261146) (lf 123709958062240) (lf 123709958062240)) (lf 3539291)) (node (node (lf 88521223348365) (lf 9372026952319524274228) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 9371972927815693402198) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 96764406071344) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 92369177608216)) (node (node (lf 2751782949) (lf 9371864826031473524794) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898653840) (lf 6124985639985762959368) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335429) (lf 112160655638556) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 8634112156672061128762) (lf 97318121824393) (lf 97318121824393)) (node (lf 12544308436063486509076) (lf 747672311913824264) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130791)) (node (node (lf 14027202705) (lf 8855464068462118993960) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 136355146301546) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 972854492708667404) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244321)) (node (node (lf 2214797333) (lf 8855491092258906521644) (lf 2214797333) (lf 2214797333)) (node (lf 102266662387868) (lf 8855401037858544992332) (lf 102266662387868) (lf 102266662387868)) (node (lf 57731139264581) (lf 855771897513099296) (lf 57731139264581) (lf 57731139264581)) (lf 3359083)) (node (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173263995074) (lf 9371981940512506298464) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584194661) (lf 118754638626904) (lf 7584194661) (lf 7584194661)) (lf 7822257240352062128152))) (node (node (node (lf 10000343173) (lf 9372026939125384740892) (lf 10000343173) (lf 10000343173)) (node (lf 128655344107691) (lf 1966192) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311441748167) (lf 5534689831825006821388) (lf 119311441748167) (lf 119311441748167)) (lf 2040054)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 119860995244116) (lf 4228309031) (lf 4228309031)) (node (lf 1576312652513886294) (lf 8191210134026410508308) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3506491)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 8265123246295321624660) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 972867686445547556) (lf 61029942616135) (lf 61029942616135)) (lf 3506547)) (node (node (lf 125905424130211) (lf 8486529194683838267446) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260804) (lf 9372063014101892137072) (lf 114362968260804) (lf 114362968260804)) (lf 62129856913489) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 119858042454056) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 6051207673089068548108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114775774)) (node (node (lf 117108525670533) (lf 125355869110316) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421721) (lf 123159932829786) (lf 3691421721) (lf 3691421721)) (node (lf 1144036915530088654) (lf 8191210135125922136086) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3391829)) (node (node (lf 1286173) (lf 9371864822732938641460) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 9372062998708729348180) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 855777394668585002) (lf 66527500755045) (lf 66527500755045)) (lf 3506557)) (node (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 184725470445649) (lf 104461457276990) (lf 184725470445649) (lf 184725470445649)) (lf 974931) (lf 9371927857734559154200))) (node (node (node (lf 774704907479523460) (lf 8412634124301227360296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390276241) (lf 136354072559706) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441764505) (lf 7969732107153134878732) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 118209782161559) (lf 9150539918246993887276) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751532957909018) (lf 136354743648356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 909811794104107034) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 53328528777241) (lf 7822257256844736544822) (lf 53328528777241) (lf 53328528777241)) (node (lf 126458200178887) (lf 8855491115348650704982) (lf 126458200178887) (lf 126458200178887)) (node (lf 59930564976683) (lf 891817187206545470) (lf 59930564976683) (lf 59930564976683)) (lf 94568200896536)) (node (node (lf 57727649128487) (lf 8412670162993851039802) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 666607518621007880) (lf 6107619411) (lf 6107619411)) (lf 991349) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 792726454291169416) (lf 9150639005135377612858) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307415701) (lf 792708308590264328) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959)) (node (node (lf 1812111379) (lf 9371999924124690235432) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 6125012668180596998164) (lf 122610245066955) (lf 122610245066955)) (lf 3227941)) (node (node (lf 5972959257) (lf 100067638165556) (lf 5972959257) (lf 5972959257)) (node (lf 1432213954964701238) (lf 9150611993433217990732) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 107598678076773038304280644) (lf 972865487422292000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162479)) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 9371981942711529554020) (lf 44535388921869) (lf 44535388921869)) (lf 7315693613) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 8264916056523206393896) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 117661435084876) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415303) (lf 6124985642184786214924) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 128657088397396) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 972858890352525332) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 972865490711117960) (lf 131953475846196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235342531) (lf 8634103163766457532500) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 8191147093527231856678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408249)) (node (node (lf 125905692598437) (lf 9372062982216054931510) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362968211596) (lf 720658412006014998) (lf 114362968211596) (lf 114362968211596)) (lf 13577312605488510992432) (lf 128653061865496))) (node (node (node (lf 92368641532036) (lf 128654135607336) (lf 92368641532036) (lf 92368641532036)) (node (lf 401451) (lf 139652204838996) (lf 401451) (lf 401451)) (node (lf 53332287348821) (lf 7453160222693544607756) (lf 53332287348821) (lf 53332287348821)) (lf 140204243140798)) (node (node (lf 7822230220957885309074) (lf 136350985551916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120623129) (lf 131956025983066) (lf 8120623129) (lf 8120623129)) (node (lf 53332689952801) (lf 7674728322658879438870) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 18143888187405) (lf 9371954894725486215220) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 9150566962934502342742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 972870984980430890) (lf 66527500754985) (lf 66527500754985)) (lf 3408255)) (node (node (lf 127005875314855) (lf 123157785346106) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353741) (lf 6124949611188743929864) (lf 132506252353741) (lf 132506252353741)) (lf 1007667) (lf 9371981900930087698456))) (node (node (node (lf 918828892453707908) (lf 8265096200508301541416) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318323159184) (lf 128657893703776) (lf 97318323159184) (lf 97318323159184)) (node (lf 136904298930389) (lf 7969759128750899150860) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 963870386017198226) (lf 8486466138791496826924) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12550824107) (lf 136354877866086) (lf 12550824107) (lf 12550824107)) (node (lf 15504023779) (lf 84669778165786) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 88521223381137) (lf 112162400469046) (lf 88521223381137) (lf 88521223381137)) (node (lf 113813212455107) (lf 8412724223781565628506) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 936853183480332350) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 6862999526919656341528)) (node (node (lf 3288670245) (lf 8265105217603160948794) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (lf 2023543) (lf 7822257242551085383708)))) (node (node (node (node (lf 1409359877) (lf 8634031075386093895708) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1671244) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 855758702970912776) (lf 117112082825364) (lf 117112082825364)) (lf 16577650871)) (node (node (lf 12013707411) (lf 8855247897879028072492) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 123158993305676) (lf 3557072917) (lf 3557072917)) (node (lf 122060489244826) (lf 7010483405318030360596) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 119307280507029) (lf 7822257255745224917044) (lf 119307280507029) (lf 119307280507029)) (node (lf 17047216314) (lf 9150639015030982262860) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304034852) (lf 7010555471708161441828) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3441009)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 9372026978707803340900) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574823) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 128656551526476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (lf 1007725)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245099727) (lf 6272631657866327261206) (lf 122610245099727) (lf 122610245099727)) (lf 3162443)) (node (node (lf 1270064576834265106) (lf 116560312827956) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 55531042086981) (lf 8855473099850629562452) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 855775195645329446) (lf 135805189808295) (lf 135805189808295)) (lf 3506553)) (node (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 972865488697360416) (lf 13893198023) (lf 13893198023)) (lf 16174940336) (lf 9150503878454858579992))) (node (node (node (lf 1206988891270258692) (lf 112161460944936) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 352295) (lf 126458199326806) (lf 352295) (lf 352295)) (node (lf 53332287348761) (lf 7010456379322219577356) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 1237015) (lf 8633995055385167888428) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 126458870415456) (lf 8120508441) (lf 8120508441)) (node (lf 123710025179297) (lf 7010483408616565243930) (lf 123710025179297) (lf 123710025179297)) (lf 3391835)) (node (node (lf 1279039888305586188) (lf 8634112153373526245428) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 179227241013314) (lf 8486529212276024311894) (lf 179227241013314) (lf 179227241013314)) (node (lf 66528037642281) (lf 7969930285327948841008) (lf 66528037642281) (lf 66528037642281)) (lf 6862891440528599253016)) (node (node (lf 1035927981128999074) (lf 131953878499386) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1080987069898670284) (lf 7674476113383164837896) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 111830139851395718072385586) (lf 92369446043676))) (node (node (node (lf 10805715085) (lf 8265105207707556298792) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570708) (lf 792710507210866700) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195163)) (node (node (lf 1677910037) (lf 8634058105779951190060) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 139653681234026) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 7010528447911373914144) (lf 15772475619) (lf 15772475619)) (lf 3506533)) (node (node (lf 88521156264080) (lf 123157516910646) (lf 88521156264080) (lf 88521156264080)) (node (lf 129206375243971) (lf 9371972930014716657754) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772434602) (lf 999903577860980798) (lf 15772434602) (lf 15772434602)) (lf 100065759117336)) (node (node (lf 7046766629) (lf 9150566947541339553850) (lf 7046766629) (lf 7046766629)) (node (lf 14698569923) (lf 7010483398720960593928) (lf 14698569923) (lf 14698569923)) (lf 8121147447) (lf 116558702215196))))) (node (node (node (node (node (lf 548899) (lf 131951865233436) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 8855464078357723643962) (lf 7046766601) (lf 7046766601)) (node (lf 12544308436063486623812) (lf 7010510420318724866056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798647)) (node (node (lf 14026940553) (lf 8486511172588747358248) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 136354877866086) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554264) (lf 855760902396821516) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3522845)) (node (node (lf 1677910025) (lf 9150611975841031946284) (lf 1677910025) (lf 1677910025)) (node (lf 1482925) (lf 8634031101774372962380) (lf 1482925) (lf 1482925)) (node (lf 8634112179769926238370) (lf 7969849211738563002400) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3228009)) (node (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300482) (lf 9372026973210245202010) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315742821) (lf 107759522349124) (lf 7315742821) (lf 7315742821)) (lf 9371765728147973521432))) (node (node (node (lf 2483200005) (lf 9150611967044938924060) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 1867876) (lf 129205167022243) (lf 129205167022243)) (node (lf 48934106488855) (lf 972852293282758664) (lf 48934106488855) (lf 48934106488855)) (lf 8121147481)) (node (node (lf 12013756563) (lf 8633895976193365557292) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 136353133035596) (lf 12148056213) (lf 12148056213)) (node (lf 69825498701915) (lf 792714905257377812) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 119307817394325) (lf 116560312827956) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 15369535652) (lf 7969849213937586257956) (lf 15369535652) (lf 15369535652)) (lf 3391859)) (node (node (lf 88255274414891845003001860) (lf 9150539923744552026166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 9150666053121420951658) (lf 114912724082829) (lf 114912724082829)) (lf 13503584177088541573222) (lf 139648178307096))) (node (node (node (lf 145138219294724) (lf 112161460944936) (lf 145138219294724) (lf 145138219294724)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093884496544902529086)) (node (node (lf 99516071190661) (lf 139649520484396) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 131955757547606) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1144037465621479638) (lf 7453340372176197894166) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244369)) (node (node (lf 119859250954395) (lf 136351522422836) (lf 119859250954395) (lf 119859250954395)) (node (lf 117111747289221) (lf 9371999948313946046548) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255433986214) (lf 792726999885283370) (lf 135255433986214) (lf 135255433986214)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 131953878499386) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192781) (lf 972881980969123902) (lf 62128917192781) (lf 62128917192781)) (lf 958547) (lf 9371909843336049639448))) (node (node (node (lf 112711552868493) (lf 131952670539816) (lf 112711552868493) (lf 112711552868493)) (node (lf 909375) (lf 125358956118106) (lf 909375) (lf 909375)) (node (lf 66526963769369) (lf 7010483400919983849484) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 1252047979033067543) (lf 8412670155297269645356) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 7969849208440028119066) (lf 123709957996704) (lf 123709957996704)) (lf 3244383)) (node (node (lf 10805813389) (lf 9372062981116543303732) (lf 10805813389) (lf 10805813389)) (node (lf 117661570228418) (lf 8855473100950141190230) (lf 117661570228418) (lf 117661570228418)) (node (lf 61030211084363) (lf 7969876249829001691198) (lf 61030211084363) (lf 61030211084363)) (lf 92369177608216)) (node (node (lf 57727112241189) (lf 7896161328929044070458) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 6493920521460625080328) (lf 1728595) (lf 1728595)) (lf 1859763) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 8855473085556978401338) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311307530437) (lf 7010555456314998652936) (lf 119311307530437) (lf 119311307530437)) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 9150611973642008690728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 139653681234026) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002650) (lf 76973196771340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277089)) (node (node (lf 1677893641) (lf 9150638997438796218412) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 8634058123372137234508) (lf 1564735) (lf 1564735)) (node (lf 59930162520133) (lf 7969876233336327274528) (lf 59930162520133) (lf 59930162520133)) (lf 3391851)) (node (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398212802) (lf 9372026976508780085344) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7584194637) (lf 9150422813661565763608))) (node (node (node (lf 11074084997) (lf 94569274638376) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 2031736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 122610110881991) (lf 5682263784414951669772) (lf 122610110881991) (lf 122610110881991)) (lf 16712122584)) (node (node (lf 29139004497941) (lf 9371783753541599313964) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309015) (lf 123159530176596) (lf 4228309015) (lf 4228309015)) (node (lf 1576329145255452758) (lf 855765300040679444) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3522875)) (node (node (lf 972865490711134356) (lf 125356405981236) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 999889284209819684) (lf 61029942616103) (lf 61029942616103)) (lf 3539315)) (node (node (lf 125905692565667) (lf 8855464076158700388406) (lf 125905692565667) (lf 125905692565667)) (node (lf 936861435992506508) (lf 738667312957390860) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856913457) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686285) (lf 128657088397396) (lf 11879686285) (lf 11879686285)) (node (lf 9076798002144061472918) (lf 6272568601973985820684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114775742)) (node (node (lf 117110136283269) (lf 126455380754476) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 125358956118106) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 855766399552307222) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 18143888236565) (lf 9150539922645040398388) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8412697199984778100822) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498665) (lf 855777395071238186) (lf 57731273498665) (lf 57731273498665)) (lf 3539325)) (node (node (lf 10847144912192706764834) (lf 116560715481146) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 123709085573325) (lf 118755511042136) (lf 123709085573325) (lf 123709085573325)) (lf 974899) (lf 9371954879332323426328))) (node (node (node (lf 918820095555379332) (lf 8633995053186144632872) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030833321) (lf 139652607492186) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930391) (lf 738667311682322444) (lf 136904298930391) (lf 136904298930391)) (lf 3326221)) (node (node (lf 118209782145171) (lf 9371900847131911159852) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751532957843482) (lf 139653278580836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 936833391868379162) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 158331889221656) (lf 8264979114614571089974) (lf 158331889221656) (lf 158331889221656)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7969903271426765963326) (lf 61030076604459) (lf 61030076604459)) (lf 94568200896536)) (node (node (lf 2751782921) (lf 8634031091878768312378) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 5682272789415183171592) (lf 14430150867) (lf 14430150867)) (lf 958565) (lf 100066027552796)))) (node (node (node (node (lf 106663500726404) (lf 126454307012636) (lf 106663500726404) (lf 106663500726404)) (node (lf 92919873962120) (lf 9371999934020294885434) (lf 92919873962120) (lf 92919873962120)) (node (lf 118761551708356) (lf 7231979435594699227144) (lf 118761551708356) (lf 118761551708356)) (lf 17114783927)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 116561923440716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245066907) (lf 7010456383720266088468) (lf 122610245066907) (lf 122610245066907)) (lf 3309861)) (node (node (lf 5972893705) (lf 100067638165556) (lf 5972893705) (lf 5972893705)) (node (lf 140200551866551) (lf 8634112166567665778764) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 8191102056431446442020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 8855491123045232099428) (lf 42336231399437) (lf 42336231399437)) (lf 7315497005) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 8633850937998068514856) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441649815) (lf 6272559594774731063308) (lf 119311441649815) (lf 119311441649815)) (lf 1007723)) (node (node (lf 83417800140907063963435012) (lf 117659287601196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 7969687076654419230742) (lf 123710025162959) (lf 123710025162959)) (lf 3162439)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 792724800862027814) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633)) (node (node (lf 99517145063557) (lf 1523770) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027448523) (lf 972859990736568342) (lf 14027448523) (lf 14027448523)) (lf 13577312604388730732592) (lf 131951596797976))) (node (node (node (lf 92369178402948) (lf 131952670539816) (lf 92369178402948) (lf 92369178402948)) (node (lf 401447) (lf 119861129461846) (lf 401447) (lf 401447)) (node (lf 66526426882133) (lf 7674521151578461880332) (lf 66526426882133) (lf 66526426882133)) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 7822338316140471222316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557105689) (lf 136354072559706) (lf 3557105689) (lf 3557105689)) (node (lf 53332287299617) (lf 882787997316579350) (lf 53332287299617) (lf 53332287299617)) (lf 3408215)) (node (node (lf 1279039888305635348) (lf 8634103146174271488052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276964839556) (lf 8412724221582542372950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642341) (lf 972870985383084074) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 6493884492663606050824) (lf 123709085556881) (lf 123709085556881)) (lf 811091) (lf 9150638986443679940632))) (node (node (node (lf 1695889) (lf 8634031081983163662376) (lf 1695889) (lf 1695889)) (node (lf 131953275011240) (lf 136354475212896) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709622493337) (lf 765688909446594572) (lf 123709622493337) (lf 123709622493337)) (lf 3227927)) (node (node (lf 117659959230615) (lf 8855401020266358947884) (lf 117659959230615) (lf 117659959230615)) (node (lf 12550758555) (lf 139653412798566) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 7969732118148251156512) (lf 15772459235) (lf 15772459235)) (lf 3391845)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (node (lf 120410416455883) (lf 8855446081551400173658) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 8191327250706466537534) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 98966247473176)) (node (node (lf 26940786647049) (lf 9150548933142830039098) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 7969687068957837836296) (lf 14698602707) (lf 14698602707)) (lf 8523817079) (lf 9371783744745506291740)))) (node (node (node (node (lf 2483101701) (lf 9150539909450900865052) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1736788) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551593620) (lf 855758703373565960) (lf 118761551593620) (lf 118761551593620)) (lf 9372063017957162926262)) (node (node (lf 14161191059) (lf 9150395803058917769260) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 125358016593996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489179290) (lf 7969714097152671875092) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 88520954929289) (lf 8043618184630142189620) (lf 88520954929289) (lf 88520954929289)) (node (lf 17047216310) (lf 9150666036628746534988) (lf 17047216310) (lf 17047216310)) (node (lf 125909316706469) (lf 7969786163542802956324) (lf 125909316706469) (lf 125909316706469)) (lf 3457393)) (node (node (lf 55528357437477) (lf 139650191573046) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386436) (lf 8855491124144743727206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584211047) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 102265856147496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 131955086458956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135804653068487) (lf 7305577262904345001996) (lf 135804653068487) (lf 135804653068487)) (lf 208915397509228)) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 123159664394326) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140202699612375) (lf 6493992586751244533782) (lf 140202699612375) (lf 140202699612375)) (lf 3375437)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 9150621005030519259220) (lf 117111747289283) (lf 117111747289283)) (node (lf 135255434215622) (lf 882796793409601574) (lf 135255434215622) (lf 135255434215622)) (lf 3187075)) (node (node (lf 125906229436549) (lf 123157785346106) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972619) (lf 972867687720615972) (lf 14966972619) (lf 14966972619)) (lf 16174940336) (lf 9150539907251877609496))) (node (node (node (lf 1207006484530044932) (lf 119858042454056) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 516139) (lf 128657222615126) (lf 516139) (lf 516139)) (node (lf 66526426882073) (lf 7674539165976971395084) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 47832447000599) (lf 8855355984270085161004) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405152774043533336) (lf 128657893703776) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123710025113761) (lf 7969714100451206758426) (lf 123710025113761) (lf 123710025113761)) (lf 3440987)) (node (node (lf 88521223397525) (lf 8855473082258443518004) (lf 88521223397525) (lf 88521223397525)) (node (lf 179227241136199) (lf 8634103164865969160278) (lf 179227241136199) (lf 179227241136199)) (node (lf 13282196226605860044900) (lf 8191327243009885143088) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 85772107743256)) (node (node (lf 126456052383911) (lf 136351925076026) (lf 126456052383911) (lf 126456052383911)) (node (lf 1008921229322190992) (lf 630578721601978376) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023651) (lf 9150341751067296202780))) (node (node (node (lf 11879456909) (lf 8412679160297501147176) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 131956697071716) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905638552) (lf 7231979437793722482700) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3375389)) (node (node (lf 48929945346069) (lf 9150566939844758159404) (lf 48929945346069) (lf 48929945346069)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 7969759139746015428640) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 123156108116120) (lf 125356540198966) (lf 123156108116120) (lf 123156108116120)) (node (lf 129207314784459) (lf 9371981937213971415130) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772237994) (lf 104460987465790) (lf 15772237994) (lf 15772237994)) (lf 8412535036313332006936)) (node (node (lf 57727112224777) (lf 9371927876426256826426) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 7969714090555602108424) (lf 14698569875) (lf 14698569875)) (lf 8523800679) (lf 117658213859356))))) (node (node (node (node (node (lf 1161964990027153412) (lf 136349911810076) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318121824421) (lf 9150611983537613340730) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308436063486623764) (lf 7969741112153366380552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986667575)) (node (node (lf 11879587985) (lf 9150593959243499175976) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 7453367388276404027404) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 5972893719) (lf 9371972904725949218860) (lf 5972893719) (lf 5972893719)) (node (lf 1482909) (lf 8855392030659290234956) (lf 1482909) (lf 1482909)) (node (lf 1876069) (lf 8191210140623480274976) (lf 1876069) (lf 1876069)) (lf 3309929)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576194228418) (lf 9372063002007264231514) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315742797) (lf 972888577569128522) (lf 7315742797) (lf 7315742797)) (lf 102264782405656))) (node (node (node (lf 4630814725) (lf 9150620974244193681436) (lf 4630814725) (lf 4630814725)) (node (lf 102266125508770) (lf 1884262) (lf 102266125508770) (lf 102266125508770)) (node (lf 103367511432038939215151174) (lf 972852293685411848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793)) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 139651667968076) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701911) (lf 7231979442191768993812) (lf 69825498701911) (lf 69825498701911)) (lf 3391803)) (node (node (lf 119307280490633) (lf 117659824472116) (lf 119307280490633) (lf 119307280490633)) (node (lf 13356277955) (lf 8486466160781729382484) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 855774096133701668) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 95119098552483) (lf 8486466144289054965814) (lf 95119098552483) (lf 95119098552483)) (node (lf 112713566560397) (lf 9372026982006338224234) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 112160387203096))) (node (node (node (lf 145138219417609) (lf 116559507521576) (lf 145138219417609) (lf 145138219417609)) (node (lf 11611234445) (lf 123159530176596) (lf 11611234445) (lf 11611234445)) (node (lf 8191327264458147414166) (lf 666609717644263436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902398014)) (node (node (lf 117108257235077) (lf 112161729380396) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621479630) (lf 7674701301061115166742) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342673)) (node (node (lf 981886983818403986) (lf 8633995059783214399540) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311429) (lf 9150666041026793046100) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 7231979454286396899370) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441021)) (node (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 184724396580940) (lf 972881981371777086) (lf 184724396580940) (lf 184724396580940)) (lf 1007735) (lf 8265123213309972791320))) (node (node (node (lf 112710479093893) (lf 136350717116456) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 7969714092754625363980) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 100615582834835) (lf 8634031084182186917932) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439015923739) (lf 128658162139236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976446263456) (lf 8191210137324945391642) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126457663250626) (lf 9150621006130030886998) (lf 126457663250626) (lf 126457663250626)) (node (lf 61030211084331) (lf 882809987549134910) (lf 61030211084331) (lf 61030211084331)) (lf 7895963151853741735960)) (node (node (lf 3288670247) (lf 8043735281518988918842) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 7010429355525432049672) (lf 5839167571) (lf 5839167571)) (lf 1728691) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 9150620990736868098106) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307530389) (lf 7969786148149640167432) (lf 119311307530389) (lf 119311307530389)) (lf 16712130743)) (node (node (lf 1204243) (lf 8855473075661373751336) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844702937114) (lf 5903633724897170210836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178789)) (node (node (lf 2214797321) (lf 9150666019036560490540) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705591) (lf 8634103159368411021388) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971973) (lf 7969903254934091546656) (lf 59930430971973) (lf 59930430971973)) (lf 3441003)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9372063005305799114848) (lf 1679437) (lf 1679437)) (lf 7584194605) (lf 1245208))) (node (node (node (lf 13221568645) (lf 7527046293573482151976) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099490) (lf 2080894) (lf 128655344099490) (lf 128655344099490)) (node (lf 135804653084887) (lf 5903624713299868942348) (lf 135804653084887) (lf 135804653084887)) (lf 16712122584)) (node (node (lf 46731190542357) (lf 1409068) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691307031) (lf 125358553464916) (lf 3691307031) (lf 3691307031)) (node (lf 123710025195735) (lf 855765300443332628) (lf 123710025195735) (lf 123710025195735)) (lf 3162431)) (node (node (lf 972861642219094152) (lf 126455917625396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 90167336304676) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 125906229436579) (lf 8855473083357955145782) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362968260748) (lf 855760903269236748) (lf 114362968260748) (lf 114362968260748)) (lf 62129454063665) (lf 125354526933016))) (node (node (node (lf 756688309946753156) (lf 125355600674856) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11611185293) (lf 131955623329876) (lf 11611185293) (lf 11611185293)) (node (lf 9076798001593970114710) (lf 6493929530858903093260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204243140798)) (node (node (lf 6641530511650192507012) (lf 128654404042796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691323417) (lf 126458467762266) (lf 3691323417) (lf 3691323417)) (node (lf 53332690018385) (lf 855766399954960406) (lf 53332690018385) (lf 53332690018385)) (lf 3490133)) (node (node (lf 18143888236557) (lf 9371900851529957670964) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 8486484176279750525014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 882798992432857130) (lf 66528037642343) (lf 66528037642343)) (lf 3359103)) (node (node (lf 100616656707747) (lf 117660227125306) (lf 100616656707747) (lf 100616656707747)) (node (lf 132505178595533) (lf 118755511091288) (lf 132505178595533) (lf 132505178595533)) (lf 1007715) (lf 9150611964845915668504))) (node (node (node (lf 918828891648401540) (lf 9150503887250951602216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 125359358771296) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 6494001588452941152268) (lf 123709622509721) (lf 123709622509721)) (lf 3195157)) (node (node (lf 100065759912082) (lf 8043744281021662281772) (lf 100065759912082) (lf 100065759912082)) (node (lf 11585104749883086422042) (lf 128658296356966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 8191327230915257237530) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 1297089471455658008) (lf 8412553067204515938358) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 58829979623499) (lf 9372026971011221946454) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 7969930293024530235454) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 7822194189957278826520)) (node (node (lf 7046766631) (lf 9150539925943575281722) (lf 7046766631) (lf 7046766631)) (node (lf 14698586323) (lf 5903633718300100444168) (lf 14698586323) (lf 14698586323)) (lf 958549) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (node (lf 96768366002312) (lf 9372026955618059157562) (lf 96768366002312) (lf 96768366002312)) (node (lf 118761551708308) (lf 7969849198544423469064) (lf 118761551708308) (lf 118761551708308)) (lf 16577781975)) (node (node (lf 10134659219) (lf 7896017206044386557996) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7969687075554907602964) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 88520954929301) (lf 9150404814656219037748) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819316918) (lf 8855473095452583051340) (lf 12819316918) (lf 12819316918)) (node (lf 107598678058756990325784612) (lf 7969759141945038684196) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375473)) (node (node (lf 15235113123) (lf 128655075131446) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710733) (lf 9150639028225121796196) (lf 59928551710733) (lf 59928551710733)) (lf 62129856929895) (lf 119856968712216))) (node (node (node (lf 11074183301) (lf 9150359772062875484200) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 6493920523659648335884) (lf 122609976631495) (lf 122609976631495)) (lf 1007707)) (node (node (lf 86321931657363) (lf 119858310889516) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862871) (lf 7010483406417541988374) (lf 140202833862871) (lf 140202833862871)) (lf 3260743)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 7453340380972290916390) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251)) (node (node (lf 125906229469349) (lf 112162668904506) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027448519) (lf 855771897982861344) (lf 14027448519) (lf 14027448519)) (lf 1974480) (lf 136349643374616))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (node (lf 516145) (lf 123159664394326) (lf 516145) (lf 516145)) (node (lf 48934106603545) (lf 7969669056758351577100) (lf 48934106603545) (lf 48934106603545)) (lf 3260675)) (node (node (lf 7822230220957683957892) (lf 8043699245025388494892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606761) (lf 139652607492186) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457315920) (lf 7674755344256643710998) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490135)) (node (node (lf 1279039888305635340) (lf 8855464075059188760628) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 93465871188010) (lf 62129454227497) (lf 62129454227497)) (lf 3506559)) (node (node (lf 100066833784994) (lf 126456320278586) (lf 100066833784994) (lf 100066833784994)) (node (lf 132505178579089) (lf 7231754255613330292744) (lf 132505178579089) (lf 132505178579089)) (lf 811059) (lf 9150666008041444212760))) (node (node (node (lf 1687696) (lf 9150539916047970631720) (lf 1687696) (lf 1687696)) (node (lf 131953275011216) (lf 139653010145376) (lf 131953275011216) (lf 131953275011216)) (node (lf 136903762026649) (lf 7010555458514021908492) (lf 136903762026649) (lf 136903762026649)) (lf 3277079)) (node (node (lf 117659959222418) (lf 9150548925446248644652) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276715) (lf 131957099724906) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 6494001599448057430048) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 123705863938193) (lf 117659958689846) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206509478091) (lf 9150593986731289870426) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 972881980096708670) (lf 129207851638955) (lf 129207851638955)) (lf 9150395792063801491480)) (node (node (lf 57727649128485) (lf 8412697184591615311930) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134467) (lf 6125039683181291503624) (lf 14430134467) (lf 14430134467)) (lf 8121147495) (lf 1277980)))) (node (node (node (node (lf 4630585349) (lf 8634040082585348653084) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 1753174) (lf 102815948431523) (lf 102815948431523)) (node (lf 1761367) (lf 7453367386077380771848) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 12148170917) (lf 126457528238156) (lf 12148170917) (lf 12148170917)) (node (lf 120410617757850) (lf 6494001592850987663380) (lf 120410617757850) (lf 120410617757850)) (lf 3522869)) (node (node (lf 119307817394327) (lf 9150422829054728552500) (lf 119307817394327) (lf 119307817394327)) (node (lf 139650796044470) (lf 9372026965513663807564) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369781444) (lf 792723701350400036) (lf 15369781444) (lf 15369781444)) (lf 3482023)) (node (node (lf 55528894341157) (lf 8486421108292781178934) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 9150639029324633423974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523751535) (lf 128653061865496))) (node (node (node (lf 1122313) (lf 8633913988392851816488) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 7453151215494289850380) (lf 122609976533143) (lf 122609976533143)) (lf 2089087)) (node (node (lf 117110136283283) (lf 128654404042796) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 125358687682646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140202699612367) (lf 7453232285785140805654) (lf 140202699612367) (lf 140202699612367)) (lf 3391821)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 9371981933915436531796) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255434215590) (lf 972868785957175334) (lf 135255434215590) (lf 135255434215590)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 125356808634426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966972615) (lf 972868787232243750) (lf 14966972615) (lf 14966972615)) (lf 16174940336) (lf 8043744270026546003992))) (node (node (node (lf 1207006484530167821) (lf 125355600674856) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 909355) (lf 131955757547606) (lf 909355) (lf 909355)) (node (lf 66526963769429) (lf 7969687071156861091852) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 1252030384833749010) (lf 9150503889449974857772) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1405189058061467672) (lf 131956428636256) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123709622460577) (lf 7969759136447480545306) (lf 123709622460577) (lf 123709622460577)) (lf 3473755)) (node (node (lf 88521223397517) (lf 9150620987438333214772) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486173379) (lf 8855464093750886432854) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960349040680) (lf 972874283515314224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 85772107743256)) (node (node (lf 126456052375714) (lf 139650460008506) (lf 126456052375714) (lf 126456052375714)) (node (lf 1080978823360118928) (lf 5534689829625983565832) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023635) (lf 94568469331996))) (node (node (node (lf 14026940557) (lf 9150548923247225389096) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (node (lf 9150593986187843240088) (lf 7969849200743446724620) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3391773)) (node (node (lf 18143619768329) (lf 9371954890327439704108) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532085) (lf 139654083887216) (lf 1532085) (lf 1532085)) (node (lf 15504007331) (lf 7969786161343779700768) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 123156108116112) (lf 126456051843126) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410416439491) (lf 8855491117547673960538) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207784521898) (lf 891820485338775620) (lf 129207784521898) (lf 129207784521898)) (lf 8486322012608304431128)) (node (node (lf 3288670217) (lf 9150593969139103825978) (lf 3288670217) (lf 3288670217)) (node (lf 8043744303020015894674) (lf 720650714149552136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800663) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p26788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a9633386c707953a8e27a851e9d430c0c18d4e9f89ba05fa74ec08300a13a6e33486889d3300b40294e979b220d4274ace8f05d13a4e1df83649d2309fc17440078cee001a747c6a50e813a36193834c9d17004c1a74e898316070a743c2e71b513a160c581c69cef0c841ad4e498c26192a721c57d149939060c685189c6337ec2454e278ce23a0a03cc07900a5383e193834e9b230cb419585e88ea301047188e828e9b184c25b864a8e9738fc3214749873a1d1636187468e8700b402841658066059473b42c581e2186c15f42bd857a1784162473f8c4e0b7a39ec6331c850a8e01c82a28e6f00ac0284447888e112200dc09300351cbe3198e408e4f363c516471f8c72392238ac6331c4d1c4e3198e0e8ae718d42b945758c6a15d22b8c6350ae115be31a856e891f18dc247448b8c6e122a28bc5ed0a2d14662f685188e230f146c8429d8be20a72205c5ef081510262f78408880f17bc20346438c66190a174c63905d1124631b8490891b18dc24642ef8c720bba176c63905d90bae31c82ea880b17bc20246458c661912324c6330c91146e2f6851a8a2717b428945158bda1452385c7370e4d1c0639b87008def1cdc37b47058e8a1d0a35fc7450d7d19fe3a2867e8de31cbc38246938e5e1a4a32ac73d0ca91aee39e87128d671cf435d46ad8d661ab234fc6b30d3d1a1635986848ddf1bc437746e18de21b8236bc6f10dad1b3e37886ce8d871bc436146838de21a0a384c71f0e211c0e38f87028d831c7c36046f98e3e1be232bc7510cad1c1e3a8870a8dfb1d4437e46b18d621c22374c6b10dd11b1e35886c68dcf1b9c38346958dce1a52351c7150d451a3638a868c8d231cfc348463d8e9a18f23a3c74b0c791d0e3a1863c8e831d0431e472d8e9218f2395c7470c79176e39685da8e531cac2ed47238e52176a32bc7230bb5001e32b80068cab19540034e83812a037a72ac6371ca9191e31986469c4318347104ddd865e37726eac02f1ba93a06014807900a105b60b680409cff045c71a4e7d8a02005273dc16500d539e603d817a9cef01ec127806a9ceb0fd424f4cbf85560ab465f4deb805a37aa739c01106a539c604c80149b9700b46e54e6f81ce02a2736c187038536de0178db69cd7022c734c3b700ed399e0458e65877201da731c6b50cb93986045807684df09bc03b431f856e0c7a72fc3b9099539762cb8afa9cb7006402e4e45864a0d6a330c66100891c963a287250bb519be1938364816b007c021401b80360534021866f016905b6722816c9cb3016c0218e578cc219aa72ac3eb09461232729c4a3171139463a986a78e8a1a9a71dc0b31499092e03e824b1c75393e31e87330e8a1d0a32dc65b0d9d1b6e3a286da8e6b1cdc39a4e4d8dae1bc43ab46cb8e8a1b2a725c1d3057d191e2ff84a70c8d3926140830f05d5058e03d81628e9f1d443a78e088cdf19bc39f865e9c8f047402a4e3980f238e2722c68b0cc31cbc33046a58ea21a92334c73f0cd136a62ed863d1b521c8a721ce3f0c8d39062f58e091c7f18f46d4874e9c7b366c379470d8bb61c343794e3b806601aa71cc02900d538de1de84ca9bc300ac6f04e2d876a01da33ac72f0ce9058e0b18e2c8ce31cf433846978e7a1a5a33dc73f0cf51ad639e86b49c6b025c0774e3381be0104718c6710e7a1972386c7510e45009614d8025034107263a2870c8383070400581c89c5f027c0a44e2d806201aa715c18703ad38a60c381d88e3b16cc32cc6590e39389e2fa86451b3b36743144e25801a004c0df4dbd805e36f2711c3c307553886234862c9c3f06440c985e88cb7196c39d4e1d82d6136270dc0eb0585386603183b29c2f04e40aa4e098bea382270ac08902fd384e307862c9c23062c00a4e0f8c02191a706c3ed08d6382e06184169c1318cc3234e07878616da393c7270bb538161eb85bc9c071a04366c7370d991b6636c87510cf93806304864c8c17182c3154dff8dc21bc43554dfd8d9237ee3a886d89bf3021c1394df78d921b4e3a886d29beb37cc2f4469d8e6e1a726f9c00f002214126f8c60708b6037421446ed86fa0eaa1f1c7350e6e1bb21edc3db00ea0f8a6f7c00900220d326f6c1890486089a6f5c083041a013a6e3c32f1b8d37a61dd832f0719379e08b8de5812e033a6f1c3bf087e130a357c73d0d5d3786040812300a119de38a86769bbf17b428d818d8c7a1bdc39b87468317062c0c685e8888f185c22383bb06cd37761dd83649bb70ef41c64dd38112374a6ecc09d07fd375e2ee85e308910a8e008832b065a035c15185e89bab02046e9c12900a137464618301138d373e304862c9b9b182c3164dcb810608340294dc9810e09da6e3c3bb0709113622685df088d37160db85249b87112422386171b8136d61948db49b830edc6dfc32706cd36f604280529b7713741dc84c69b730edc1b34db7810a01426dac3a31b670ed41c24db1876e0d926d7c1bd035e00526d6c63706de161c6d5c48b0c7a1b646d4c7510e81369e0c782269b4b1ccc37ac7450de9368e11d869b8c7a1a6c38f87489b43179c2ef81d30585367e31b836f092136763988d9b8ea21d3a6ccc4790c59365e1f883f3002936560c781de9b2718dc25183eb091536462c6839c9b1f287c22c8a229b1b3634168897708b225ea6c6c84908b22132314c5eb0c51) (q (ReplayFast.packedGroup 6 0x405e2cd859915dd405630c84f30a79404e809854f0ab62182809c8670aa22bca808c92105b21e3a807c61b087e0b0a806c5490aaa2bca7adcaeb1eb62b9202dc01900b512560538494a01700ac04b811901a140260c481c2a00f0fbc24d50058bd23644801c4ff002936762fa8d9d0c850dc6191839106e140060c7822880b7016c0204fff821e0102758ceb106353ff6280837b0af10aee2a0853d0576185c07b4ffb830e077a79ac4ed1eba166c79a4ff9806a01aa349c45708b61174598466b8b22144a0d1c66b0d26068a7fbc3e908093fd61ff85e898bf054c0a68c5e9fe7147c7f8c5e30835017611c805c9fdf13cc28f4fed8b3614ca6dfc5dd089d308e30d8dbe97b7308c1ca8bda9fd713bc2c285149fd313cc2904fe78bc617742254fe589e6148a2a2c4ed0a2515062a285dd0a813f8e2fa86429d830df42bc4005833e164c28d4001800a00047604ebf8c1a18aa67bc3e70809323e1908ebe97df041c5f74bdf82022f7a5f0cbef01f62f825fcc10f021a04146474bf797ee07ac5fc4ca583e2080c67b4be5994a2f940f88c9e9fc318243154fdf89e6150a7eec1c5060a070a330c6610d893f6e017805499f334040f48cf89fb301d408f81809faf0ca41c24fd58c2a193224ac49502913f4e70f81d69fa30c0c035413b891204ea7e7c3f71f9b0cdc2f44fcb80720d3a7e4c3751d793f1e39687090add1b7e38486de9f8b3b1c1d74fc387a60d3a36cc7330dea144a0abc48d0db2055a7e0c6110c953efe2fb86289f7b0fb47ddc61b0bd13ee627785129f6f03ac30d8fb587ea1264791844e9f6717d43144fb18baa100c28c4faf86fa0ec27d6c6c30df53c66290851f00763c627d5c61b08893c7e2c5859909de3c7c2b74fa9802a365c20b80bd017605ea3a2c7450e213e9e2cb84f10add39ce0048e729f4b11d47894fa3806a01ca7d0c4770c593e7e36984289f2318443264d398bde0a041878c6499a7161c7c84c5589da17b46d44c5199a631541c88c5099a70e4c1ca8cd2855f332c1578d389ea33d4426c4f9d88da3c527cdc61308911ca63948f998d9e10127cbc6cf0e51346e2338efe9907320c11b8d2698ef08dc1198c7698d331a411a8d1a9f2b13bc28a4f9387d2101a6fbc60701ba115c05784291bee101a7c8c4ef043a0dbc2ba4f8f87da11ac20b4f8d8942193a7c5c3c31f131cb432c85b08d531c24354471d8e3a1cb27c3c72d0df2144a71fce3f0c893e162378f7a9eeb087466f4c658c723a5262dcc6518b5336e654815118fd31967ba8c9b02a2319262dcc5b19b53e0e09c8e8f05d53e0632d840698bb054c0a68c5c9eff19643964f7d9de210127bdc4b709c53de62f586290e663dde37a87050b9e145262dcc9502a6316a7bac14d029e30e27b9c15118cd3dc630684710c593dbe0c781d89edb061c10381d89b7f03ac1f684150892112c1df8dbe9ed718cc2c485a10e0a1d4c7b24e958b12087474a4195832a065c2f44f1d9e3a0c240364f69899e12b27b3c2fb02813d962fe86449ec7021c03b4f61847e34d60c48226982300447a48d9701a1302e6058c1103da34d2605c20103ce07fc6054f5f8aaa2bc27aec58b1e713d6e2a7854b15d11d3e3a787309eb30fdc21e83330bd13d5e27785189eab0e4c1c88c3a9ea7022403d8c409caf304c1ae405b9cae016a7a8c6ef0e8d3d3e048809518593d3605281489e9700ec00a4f4989fa3d1e30c85e89e8b14ac1ad4f4380ea076400580529e83027c07b442d885a0efc1b54f2387763c8a79fc2fb062d3cf617d82269e7711e43184f3989da145279bc3e708a6101a79ac5350dfa1bca3aac3e708a6191c20386cd0ea93cce2ac86289e63183c3154f2f87ea126a06cc0990281034e06c800901a53cb62cc86449e5718f435682ec9e530fbc20a4f2788d23c4a792c4731e253c8e19783669e4310542ef862c9e3f144c1aac6f70e1d0d2e1a5800d06a93c7603f806e9e3700d41d38f1986520d3278bc5dd0a413c56306862c9e270fbc20b4f1186fa3ada787c6cb0dea144c2ea84049e1b0fbc20d45738b121d0438385729e17186c2274f0985063bd2783c61b058110661f684189e0b1cb438485749e07178c290851f00760cac1a64f018356005277fc3ed082d3bf614182a69df70df424f4ef98686148a77bc3d309d13bd630d80eb05813bce2038ef18d9e1d1a777c4f50af13bb61be84989dd71a0c3a34ee98dd6135a773c61b01d611ac2244ee589f20052771c6dd0d9a101a770c3390a25032e065841a9dbf13e427b80149dbb0fbc24c4edb8bbe12620bbc17700ed3b6605981589daf13d42904ed58e8209fc35282ee9da7393c3144d3784fe0bba662c7350e1d32fe6628cbf055e34da768c3b91d9f0f6403b4ecd89de15d2765c07b00ed3b2601a806c9d8f0e241c6832907653a7e0448e9e9d8b0c94760c35b1827398c0224c0d9d8230341328c129ccb02247324ec389f615e2760c25904ae307275fc01f06b6398c0214cc5997e331275ec4bb07ea126275dc09f02813ae615680de9d37016c74d816e8183062c01b80c1052a17a40c5801509ee071a75bc3f5095e12620aec09902ba050275ac6270ac13ace0a08145014e126273ec5031cf93ac618b86150c953abe043817a86630ccc19885e89d5b0c1c0684eab9b220d32754c3ed08293a9e30984b70c9d) (ReplayFast.packedGroup 6 0x45847af91570f7a1a4c5945161955a2b8422a8abca2bf17ac3824ee99caa128c774515d877a415a8adc5fb1da544ce20a9133083545667a0812a928f16544a3515788ca455622c87aaa2a71eb422e8abca2a301d4261514d85220a4c00a5129a25245344c2514f861a193a534c6370c6a29a28a6c2cb0f45424e84983b0a2971d046fd8d9ea2930ca41c35147852213e42f4514588ee18c246dc8db0b0e16242c188dca00b40142c48583121d2c6e58d85870b12237a58dc90d0b2a2c6a8a1c6192283074c89fc4f30a7d44f647d8595161944ee2538a549c971864725510394ea0b344bd4d9d894e11646ce4b838c6618dc5c150738c6e440a1cfc3c500b20e7a802cba50b1e2432652c0150522401258cc4a71c39242e2768f1d0de61be46cd86fd0e722d04652842120e5236e46d8b190b2a242a89cc3290715236e2c6858f11b5240657b855515cd1a06340858f0b162402340cb950b26242a2e9c6810d0a1a7431e85d3053944660cf9118a11f12948475137831a3ee289ac3d700ed175e2eb829ca267030c24151318c3244be27f85e8a25b0e8c2db512b806201f40354b59895212945ac5129859a0b643bc4d93917222dc6c988b4a24f3694314512581863fca891c4511da717ac76950e9806243a40354b5589522d5288cc72b0d3a1bdc14e91190a313f2e1f78fcaa24313e40d58520a23f0b643cd511d8c2e17a27e5c4151e260ca47e5511b85a6244a88cc3390156106a88bc3ef007600dc20d48e387d6238a88ac28b05f9444e37c8efea223164c382510f9f723e667cc86faa21b0fa4885c3e716a5381e70384d68a17142c6d451098b2622fa883c59106763df2882c5a10bfa190a881c3e91ef9440619d8f0ea19b074c86650ff853236a2832c33b20c943f60cf90a0a1f71bdc79c50f98dce1ae287bc3e70cad42f685e86faa1eb177c32750f384fa181432b50f184e216fa772c5250a420d1c77250ef8c320b0a876c301115d43ae2c48a289e0306e478050c18c3243027bec5ef1ef943a603e85baa1cf0fd4872c61b01d61122871c3d309c943861e984e0a1bf0f4c2db50dd84e201da7d6c3a11f5a146286dc03300e543662f0862a9f9b0cd47e650d78e5a1c2486a50cb8b0a432a86ac4f10b4215ba869c5890b0e2252868c0590741433e2db85b9076a3982866c61920492c3e58785930b22236a587c9010b2a2c3a865c5890b0e2362864c0590e8e1b0c1d050c7869a148a862ca51210b4214492504d900e41343f350c38a963efa860c1d30a8542fe16b884ca17b1b3c20550bb8bf2298a85cc3370a0942de1e184e0a16b0b4441c4fab9e163eac0758484a16704d479750b185ae2112857c3b50b7942b61fe813f093542ae0cd8ddea15311545614ef19de2102a853c33b19ed42961458f48a1470cbc1dd8386a14318d42778585213f063428a509d8c6a13bc2c28fc6a137184c2f45099876a0f82662cf5d198a41ca84bc5f90ff942562ff84a90e79424e1c683b5076540be00a80cf205d424605d8e6ea06b40d43ff43e389b20f8c3144e71882a105c1948e70a11f129c5a6508d8aaa2be2065c345019525662f585ed12b1422e0ae84e29bff37fc1774ee98db63ba2844c2d710b1421e16c8792a10b0b344ba508385b21e82840c2cd12f141fe16c879e9d9b1614766507d866e0e3283dc3150c2a194a83cc1e30a6940b620485c58d9e1bea2e1d02d0b8617142ba86df092140b63a08f051bf640b283bc3370652147a83ac45f15c541ce2a78fbea0e3117c56f44458bc6177422247158b36153c38a506f813e050a6fecd931bfa3cda836c5550b6541ae7e7838ca0d313b42a4858b1f0d419e0d98524a0cb3bc420441c983921c642d84b418bfa166c3214b399682166c59c50638b32168457850618b32168459d4b23894a129c5914f3588c23cd24aec5990b42257282fc459155141766ec85e8a0b70054149905987f217a282bc6090c954156227844501d21212829c597167d1c3e385870f0ae94146367873b1f65405e80b8af6a09f036c214504d859a1fb2825c347209306ec29150478bd617bc4a650458b363d92821c34707653c1631a8f04a08318cc38287331f6540fe2e38704a07b117c575503b909e0b5c53f503985ae214a81bc7330c5140d60b5879a9dab17b476a503394fe0b344be503188a6287a7f6c2cd12cd3e9e0c7822e9ebf117c2298ac69e6b114c3d54ed58c6a16142778f04930318e476a4957859a26024aacf3512aa160c4ab4f358b1616144b0416d821e05b267cc5491e6932962fe8fec98ef329467c4c6998ee31a2611c46b18451cde042873680bb008c02e4df78a963d7a084c3e71bed006e084801a9cb3006472c4f578b0a3d5a7aec5831f4d3c762a48f5c80f301fc78e4029805201e21c4c389070e0fbc817c329083540b62ea8490a0570f1426b50298c661cb2813c5551f65409614582be9dff15340ce85931e7139ee04b800900223bfc1a841db80f639ea0e6c18703b5000600081cca047179c1614e2b840e38aa038c07f00e1408630983f5097a111280fc4bd1e5d407601b80d6940315542a78a00a037406c80e858d0b162c3a80ed01b172a164458c501b8b06161c2c28b109ee7239c2c78b4099b7336c6724c5f98be3dcc66e4be997f22fcc07d8be8a033180c2fc85ff1745397680b8e5d15e9))) (q (q (ReplayFast.packedGroup 6 0x20ee8c0883b05a61d8a8c0c2db230148a620383e9144142c68588922a44f06fc912c1871c35479e8f38920a447129c50f522185063d2211dc21d0475487e2a98a26a43b287422a8a1ea38f12bc79745738c662a2c49a8a85138e28fc535821d0be216841b78572a15f484c8574a158c7218d450a49fd8c6e18e44fe507786820fc420d438ba0ee0e2a82ac5950b1228ea74ad20f1ec23a526a1cda7238d23f610d857a913b23ac47e83e9113931ce27c905498d731ac6a18c79046e3472635cc6b046608e46394c6b98d608d468b489f914e1c7c44f521b91563eea90cc9251fee24a21dcc3b909913fb67f68918a42f177c29f51c78a82471c6ee51d5827a47527ddc3f51f7548564b882d30f1d484e03a8272a42306241164e959dde3a548578eeea413027c07750c789ea3c647774e5986520052654cca91a4a31fc60b8d49021a08dc72c4b8193a6117c4e649518016004c86345cd8c66411c4698b230b9a25444fd92091701024604880e0a41f13d42bd4e95a0ee0e122e6cb1b11a612944ee873d0b9a17f474a8b9ea41b0cd41c2520b81e20b0a904c27f1d2947169029183a0b2460a823c5f1208d459680c91c49073076470d42d585aa45943ba82db1071417e82f849ea40f07a442b4d55877e0d9a320cd550c82354282ac5dd0bc6415400a520585063eea901c379075548068ab88c2858b0b1415e497992f212944bd51ff87fa04f48ff91b9928e127a885d1b9221547fe24d813d002947f68dc910b165947ee49091e7145932fe4c5899108be266a590c619115617a24d9c9b317522c845c3836f197d455e8ab8a50a3f31c1c2b851f7864e00528abc985138e34e45455153a2ae454a8fac92705ae21228b0d161124947ce16191f1814617a28f7c5ef1de1416630d90589b170a1c144801491570a348f7489d921a2424455889d11d613c42fe827f0be21ca26c4cd8b1aee19046c451ef851e00528f6c3b907b91eb63d687a908ca2ab23d6c46308be1eb28f5d13b14452c8e4e3830f130929de2538b528f832c8c3e0446188c22ada531ca7714c6128c53650bfa17e24aa8e6d1cf2399422649b9089152547a630d83f9051e17a205ecd97002a02f420b51e785ae210a83acb0120ea2ae28f2c0eb21ca11341fb8366a3c703ac15e51898bce0afa79ac7a515260b6449b49818be22602595ca2d164b287422f8a228f8f05d427347c1964a12a459547bf8f7e1f1c25487c08f973cd48c447c58f96128c3e240d580720d3406a82831b210b5649a885705aa1e8a8f0c98510ae0b3c3d1497593720c3c4ba4c0b93ca12a44f34c039816081410081ef1805477e04d809d0bd1060603a818082e705cc03b51dd86360afa8edc14902cd4766809886515e2154c57e51d7861e0aba8b2c2d922c942fe85f8a74a3ab0ff424d51d3925212a449351d18b1a3b4a8b4c5f716d1459e85a9169126942d68b390b4a39f473c22a91cf08c61e528e7ca4308ba1e4a8e6cab714c2115c3d14373875e3b1c1b98ddaa15342a455951cb9556115455d51c987d239328e3c6170a7d463e7d990bb0c51458e2aa8a2aa237187c88d91629b3f463c6cf51c58bfa2d9a8e1c32706d14706277856ea37f085c3a1821096a30fa41f38b50a2f317e47694a5587d20f9c52a4f7b88de05d47bd4e4da2f21d022ffc5ff1c9a190a265c075099546f63a98644a3770cec54c48e387d2238a8dcc3e907d62ca28dbc5490b2e3e521e6c3d5079a01da36fc6df1b3d44662f69118a29718d48a551b58c2e17a4801c4fd200546ce8988014a3630cf420d51af80760d3c00981c29c9b393421448a38bb212323b7c76f05a6228a8d6c0db05793e7e7cf8730a35744a449a51a98942192a8d3c451067210726d2c5851b4946960d481b50029468e49b82cd130d43de87b86f29c37186c70d51a1a10224a28cacfc1214316e473385b69f2b164c2f687050e82428438c87070b6608cc8ca4ee98db63e342464e2389463ba47118f5c9b4b18a46d28f94a31f463c7ab519f86762a8a718ce310de5146619c84eb0a31467636d848c8d031a042c185890b0a240a8cdc3390a31466625284a716a1465e0618477082d1efe25284a70f7d44ee252913aa32b13bc2b851378c6a44da8c9c2cf0ee9464636f856ea2ef10242e28fb89ebb3d748bb50fd87ce287a865c5ed21f92c3e8658b0ea31f37ec379518d8bda4282887c33b221d462e224844b077e131a8c4caa908b61ea28c3cabd08ae1eb28c2c0750991388e19c8e22a3070fdc6d7518185a21de2390c72109ad45fe1b68e229c0f1bac703517d84d216ca8bdc3f70bd145e66fd848ca1a718ac318860d08f93d7636e86cd1fed381e2538e069be3129c5a047218dde1c82582c3eb094637c24d0c36f1eb9251e1de8386914b12847e048a1859a22842ca8587114922864d085891141239e4a385950b0e239a4a3cb050b12235244cd0d3128e22628bbc3e9091945d61f48d9ea2e7002c009834ca2e3172c7be4f4789e63d1a5c1c635170544f689e85870b12235a8b7c1b90a49118623087b69ee73dcc2c1858911d142d685a8912a087163c76949a38bf617dc4d1406780ce410a230c46115c145b673f8dc2a2d740445165169930a0b2442b516785ae0b3441d516585ae1d8a8b1d1290ee9458616b8846a0bf0ef42644f5fa2c23d7c82f8ab68d27) (ReplayFast.packedGroup 6 0x437c05e42e59e4636e41d5416181da112c6aa844882bf077c9248271042104f64559058817b02f48b540c18c3632a205ec06f017a0d0c89240bda30201bc060912102c2147c2f185e509ee04f48c081610a3e13dc2f285e30606448405e822d00de030400a80b70782057c05480e701d20b941bad1a316010b96262847b0632349489d8d5119de35d417289b482bf02dc8c0851f09ee424c060809f02be0dd423d812c86eb13dc2ee85e31fde13641d583cf1b72131c6394161a30201bc0609121067e05842f185e50ae604f600a80b723aa04f4054849f01d20dd4264457382c2147427985e50bc601bc19f8339060602f477280b7078215cc05480db01ce03a45178d25227617fa2b9c5dd0bca027c0b28135145e187490044d99bd2376c22743c18bba178c2288f5f01d2462a0b9c0e70585059618d82c082c34604290806f067e0c0c89080bd018200542b980b7067244b40b0816508f60f047af816902e50f060b38133075208342df4165816e03a41e083a902ca16fc106812a82c32e0c09a80a5014e05842f4845108f6186c30b889d145d05ce26c88ab01ce05cc09782090585136682384d9170634945468a63118a16247a844d9a402421469285cd09b21bac36592191fee420244ec89f22ae227244fcb2b0c3b421469285cd1eba28822e6c4a512f20b34494457387fa04f4896849e82c302dc04f816102590f061d78181879e44d20b9c5df0bc202a205ec06f09ea02f41a1851e81830d1c8b740bda30201bc27a851f1dde3c6c1d1837700ee05cc13891fe80df0c248c0806f2242030492a831f22d611d405e406fa302030418f9255224206049199181018206048909255063e01bc27983c1071632a2258c8ab1f790f061818e0d07160f0422880bc878328b45178d250bd62e0c89d88a10e5e1c147038fed061e25da1c5c61903a614fa037d181018206048908303045a01bc2dc924d16b10c7e27b83410a3d01be0608ca901863fcc060918119523834061907703020e2c181831924aa448418f85b904e20834103806f247a45640b48fa908a23f641e08b830bd634948d188a122763d4218fc0c1230232a470680c320ee06041c583030632495489085210bc6105c22885b904e201bc0ef923d248e08540b38121026a0c7c1e0c57313650c7e1b48b83060634948d1831f07860f0218fc5eb2276135c37586a70e0a415444f4181a302030492a912109ea147c1a08181063e3bbc72c8381243613248ea431f818246040c084f50a3e0d0492a9121195200547068eef23aa0e04264418189ea14841818e94818346040608fef1d1a05de6458a2c81831734060845102ee16e2060d1810b9a03040c0831f0b720c0c781912109622d640b08def1cb2127a258c27109610c7e2dc91810302345c2e68303218e0304103831f0c3a302c8c085cd0606431c06081811a2e09c41038b59063e18746f7833900de411c76892450156046c928830d16362e0c58087051de245943a9922f0c89187675091e31e6a15ce2b988c2863f06048c085cd060603045ac8d170672081c863831f0c3a302e24081768c3b46042e68303218e03040c08d1704e2081c5ac8339063e37bc0378ed1248a02ac08d9251061a187218fcea123c60c7a30ecb83208e28bc30e872f1c12239c3a986cb245118768e9861d227a415425488b48c3b1d0477886a518162934459821d1d2103062dc91810b9a32a418181811a2e3c0c138820d00de3d0405b8ed108de187406048a1914222622e6c5cd0b713496881892a8b9b28bc8c085cd218e0c0c18d925101b63c0c1388b591bde44840c08e59069a0c9c6928f5f1f56126425085fe9f573d7c18d925101b647ac2ff4d25a4623eaa2e6d181030209c4863830322421734692851f09ee48ca692cdef069a396414a8d912476187268bc5250a4213dc1a64ca9a35644a488d45cd945e322c2e68ae099172484320c2cd12e106068c081b922de00bc10c8271030216dc1e88076863f0c7c16c8899124a41cc494431f8f261e5c3b5905520e506068c09121037245bc0178219042a077c138852109ea40042f28039006a002478181e102960c0c92b818101f248fc0978f5f063e16dc8f686408bff287450f85ff184f289c2d08a288c83345c5178ca90c8209946138c8b046e016a68bcd2504ba345a92bc485247e11ea92ac34922dd45668ac8166a4a70c6c15e4b598a4a147c1038b58a49b0d241a0918111560c6c9268341069222ac00a80bd24a6120c0768f06a4a7039c928c2bd040e1484927c5e50bba0b02926c4f90356492e0e78198a493014410a52479baa08527a0c17502ce04cc095846f1e81490625084e282ef49049218176a48b05d40b384b10291490e1e885b6a48313a473384e29da305d42748ed109c512c603b83d109621392885d10b1ef93a367f484f303a648d40dc8e8ca47f03ac91cc31b1e0d060691e9239030148f61ee85b6a4773af403b5239a46216dc24c83b507b948de19388aaa46b18642a151ff809a02328edc3ef07e605220d6c4f9035a14821e0c3c1002a47fc2624b598bca17748ee45ff87ce17fa0c0c18123b529de5ac8a7716ed48ce8ff8014a46347b42db522f967a16845a1495189f22542916c28b1c3545ee30d917aa2d302dc7375019a03245a2915c0c302ea11d42718167092a105a8c0c30723f5)) (q (ReplayFast.packedGroup 6 0x64c0c880e3031e066c03a8081010a020c61b8251031e30d41198c43188230bc26a801306ca10dc2738c4703ee20ca071cc9f06ca01d4029404f830e08240ec40038006310c6ea8c3b064204a462482590b5630dc6f5804f1861000e0018c3b064215740168c31189216ac027c1fb2501000e017845106ae312412c852b186e189c001835d083e1094615811d01ea391c0788e130416028c20b854116cd000e12c8c370b5614ac2ae800301021adc35c86770dce3ad40f081ef03f6013c7238c33186203e46158e2b084a0aa4071455d989214ac7a285ab0d721b9c75a862703c207bc0fd855d186630c428381871fb916be2d783caa507096462452818a5649c47a290f90abd49261de9248a2930e8c8a4527f8612462a93ec2f10612089a93dc2710b7e021410c49f98c6a27e2230c7ad08c13fee3c8892305b228fa771ca53139229b426c8808997b0a046324ca192fa0c3c4df4c9f886610ac2f44437886e10f470f4c7798ee07725f7cbef17fa041465c4bef822a2fba627cb23152525d6591897508be25ec18789bc8a6f13b429b4c4b989608dc1198c4e9897312c11a8cbc98ef3fec10c4c7194a2201c059893497ab22ac78349f98c6e18e44fc46618cc22f52637c00d06cd2ffe25c864a97f303ac23d4bf78062035a5eec03901ad2f561c883c897a700bc02942af86520d42155c2ab055d07c65ee81f117aa07ac5e941f183e2080c6374bdd98f631c45ee4beb98ee2fdc5ff4be397c61d8a5f2c3e91dc6122a5f1c84d02d61f6a0f4cbe517c62fac0f48ca0814b02940a04be3993e07ac5f14be18b22231a5efcbf917be2f8293cc2cb0f1d49de2398630a297161c8a5511d87da447293ac5e30bbe14f28fcc3e708aa101a62fc3e9015e101a444cc5f111146461b785872322122a64fc1f10406327a84ec5ed21391a662f085e50a7908ee11d821d23f21a62358c1d3042d006600c8563008a1ac4333527383360942631c15118c549c66188511187549be1f68467089505be0a7816ea4db104c1a8526b8d4a33028cdc61109f614f22eac3e50baa466c20d4ff186863fc477c52698c6a161c382512f8c2244ba933c01107f649960a0849ea24f449c6394f1f87660ebc19c836d1e3d41261a49048a4c711446e75261897a39222a3c5471bba15e292fcdf714f9497619d8c72a0db162c836525b89a605c287dc29b21f61caa386c70d0a253b261d48ec8a4b3077c10752578b163e1e2768f86a26f161489b52518982192a3e2c3d90f891fae557855515691f3640e80b10fd51f160bc84e88f7f1efc3e287cca49b1804319830f1c7d3fae0ce8feaa4930cd4249838ca48f0c54866524587de105c91ec0d9093d3c3e78790369d17002c745523b806201ca919c1b30a4148c61a18414827b04f400a522f877a3b0a914c6110a7d42461f7828b027e4242912c3ed2433186c075844a9dcf0fb47734e3187d213bc19d866b06de38c2900cd1b08ce00e420a51ff861e0a0417451eb81d604ba8e9c4fb0af5474604c809d093546261e983aa98b3054c0a68c589933344c0858cb28fb338f43ec4b6796ce1f4422b8b3c9927177c8c449c1950e2704187897e86d70edc1b545c38c6a170a5c8c4e10112138a447c5ef0e09222e2aa91368347068c61948899886325c0a78c9c8347324c0a78c9880bb01740d1888f1116153c444488f8a96155444741a38aa615642ad8b9080bb404c57e4023804608e40d1805c98e307a46384bed803a2fb28e0c203008d2fce080810f02262fca04ac09501c146ae8ef80cea3470bec759519d865a0d3a8c5c195044d040e0818bf501fe32d25f6c1f50081040e088810317d946062c7858b119545be05180f68f5710943d55149876a45228b2c141227b002489e515985020baa5efc10b02d22fe45ef5157807600541a09084a27b00441a742958026004414a8d9084f3020c13c409f813e03c26f2c02b1bc944d619489468a6f152c29b512d8966126a894c09701e544964b982cd1245446e0758130a207150c4558e1aa10b00ec0e341bf83aa06fa7aec1b71eb9420614285e8a08b06dc7f4454389fa0d842a14ff38506489441c4fed8aaa162c7ecc5ed1ef217242e3909e9f7306dc8908dc50a420a9c196803901720052321c5f70b42190a19bc5e30936127c19b89469f570ef41c24f8d8bce17842244f8189f614fa485c54f12150dde1d983e106ee0ec27bbd17f19893d7678b862a9e830e0c24c4e3da08a38f478e4f1b8b3218d42f5871d0bea166427886350bd6079c29a87050dfd3bc635282ea839307242b74ed180763962750c6eb0ea6135c2d58642874b06fc17f82268123108c0484359864a0d620cbc22b044e065c2bc406d80fe0ed41d2806d001a0e1274ac30d1f191d162c687449cab04e472a4cc184fe0baa155c2ad055633020c6c18d0cd5380e059840a9bd33e043144d999fe2148a67cc5fd19f135462c291c098e716147dc49fd8c6627f250ac633142925662f889588c1f183c6cc4c1180263042605c02d1c212d662f69110936717b47bb4979807237bc06849778a8214fc27e836491430c14654489f8bf21174314489d80720d323a7c6091b31187602680768bff1ccc09c919c8b9b11d420b45738a9e474226cc3e9015e101c7018e16879f12cc27243c18e9e3eca05ec4a50e2501be183830900de) (ReplayFast.packedGroup 6 0x10c07880f9003e01d40018bd103d6038c33780a1011a0dc426a40a1808603dc00f8075011630dc6d8836b0a5e095c27e8619014230ca0f5c04301e2007c00181eb04ab3d4c09941eb808603c400f800304aa07ac61b425580062f4462183c3008603dc07880f90552007c133808d02f207fc02386630cce1a8c36382fb099e31146f18f1305be07f622c845f148507ae043813281c7047c078401fa50630dc00f8c46808b133c7528044807f1a54332401f80062f4400f852701c630cc192803f0d8a30f201fc00317a200fc12a40e38d6e007e0018bd1040a312400f82631865007e0f58c4900ee07f461e869900062f4402180e3186238ac0c38619084a30ec73b801f182507f602183bf07760d7c6228c3f03fa005c189801483fb000c5e88e6b188216ac02286610cca199c61d86e70d8e157c1e583c90a0e133c1c7834b1886103406f826504be30e461a82b305ee0c5a0f5c00317a209e461983251eda30c40718c3d1cd600fc62041e59c3e0762071c00317a200747628c3f076a0c84620400380063122050c0a11871000e62380030a4e14b461980e3009e30c2071cc47000614ac61e852d1866149c0fe81e501c607620f2cc4703fa000c293852b187a14b461980531e8631ba001c003188207f46de8085188e3a64618927103f6217c7f288608007000c61e8c4704b230dc04185ab03fa372c5e98c3103f619f2001c1fd188e07ac03a83b70776310461f8259186e000c6e58bd3075a3d547f292711539000e0f58c4704b230dc00181fd03ca3d0c6194003800630bc1df8c45076e310426981fd06b61394442435b877630fc1db8c4100ea07f46238dcb17a649c41d68f551fca21aa0fed283186e082c1ac40e581de0adc35c403f807e31147b68c31003a0c941dd8c49187e311c0fe85ab008a198432e8667187619c436383270796133c6218369083e10d421584331856387c0ef82a901c900fe1df8325085a310c1df8077007e311a192c07702db021c617810f02da3654101c6b3186905b6623816d18560adc2b1416d811631047b68c3103fa011c32e8671010e30bc154801d0d663a0c61a8c2d02da3dbc0c78c3904d63cf201fcc3704060c9433186a3007e045463b82a90e7d0c960fa8c311eda30dc08a91c083eb00746f58045185e07d40438c3685f716bc62342e189ea148a15cd27d1ecd09561db8c4083230954619413b89360e3206fc5390a7617a2021cc49008630f45b38359001e099412c8c39186e037c61f832502760adc6158ec303b2082c5e88c47020a14ac1ad413b987a077c0eb8e2b0a4e07846ee8c3103222f4206fc2651872010c5b38359001e037c0ef919b0639037e5b3825f186a15dc12c8c3704ca30e40218359001e0aa414782b7057217a461580a7185a14f40ec8f6d03c2082c6188bd1003a04143a840439892099461c8043187e0eec03b8b6706b20044004800f04be09640f58c35186e15dc7b180df03be075c29d826b044e0c7482d82ff1fc202840958ca881bf010c61f83bb16ce097c61a857700220a3c2d2404396ce0d64047800f06da3914154856118720adc0218c2b1892097c12c8c35186e3d846188ec303b20e840f08bd1020a0074719404385c239141548359011e0adc615804317a2000c617810101be19cc33d8dd3077e3124622825f027630d417d8c2c808739141ac82b718560aa4047810501be19dc33182ff06da31245b38009001e097c7778c350446010c0e386bc9c8b0db45b38359001e3b0c0ef4b6786b2312412f8c351f4e09945b34e138602400417e4b6785e230e2357c64b0d1b17742bc431384c630cc0c7825f18690b7606d8eb901be04ac61c82a9062e0c7417f8fe1195105b633186a30d1a197435780ff02da2d9c16f831305b937ae08880429bbb082c2a04dd5810a01da6e9cc4903d709642ae8c3683cb07940f58c311b9630da64fc26704211af600e8c308d77311c1028bd0855b0ab461c45a5a0b20d921d0c083041607640298c47005a00bc7f2802f005a49c4618820b03f6217a190c01d008a199c36386650dce197435d86b5189216ac2958f4507960f242af8e571c8a0c842c88c3f07420ef435e8c450e0e129c2d2825f1d992d9e087925a87ff0ad42f48d910146365c1ff467d98760c84940431382b219f46cd86a51a6e0c4c1328fe29067153c51346f1a50630da362c52b18911ae612b8c388007000c1ac4563987215861328c4886b330cc13cc2631891000e040856300a6158c04081e1041630dc623827900ee30f462480030a5616b46208e651ba60ed46228c43187e189c210835921f215822b1c02d005e30ec2b181e1041630dc6238279187a0c8462485ad2501158e623800b03b200bc0168c3124e207ec7f2885e84f3020403b83b7188231242d583bb187e0efc6228279186e16ec1008563188637541d68f551545158e31384cf07961b1437885631d6a141c293804f24e20c9c017835106d2346c56f4279810201dc1db820b0b6e09e235bc52d1891028615b80f7014247c2359c25f1891039608280e4800307dc000455d810601da1b8c08b1882021c617807518763d5405a865d0cce1acc3638371078e121c26684d3098631121adc20506b6398c023452f84aa398461b44d59bba30fa21bc205188d10966c88f4a83ef14bc6234191803a3b12071c00b0026)))) (q (q (q (ReplayFast.packedGroup 6 0x14de2fb85369977178c90b4c9f856e0c5a190c617064131de08c8de498eb13ec914454388d6489207ec6170a85024607e80909873187c61c4c6f8c264942636c3ed2401313603f8ec89897164c88c4c498506460a06acdef01a9311e2298e228e5317bc3944c45851e47ca621c585221d310631a8f94987f16447d64c3d8bd6410261dc635236d30e62fa9018986f0a348984ad795762b5c2538aca986b46845354c33806e3842618c0cf01a600e47944c2f8bbe408a2e2c4ed0a9611542e24c2d862e3e42615c79f02d6200a610c33b08be3c3a60fc0c91f1d304e2a58aee97e745c41b84bef89ae45fc24545738bee15ca5f6c3390cd52f4639a90c29757152c2c98ed2897f12fc32545c58b8a33da5d4ced30c52173c36c43618b1a0d825d0c1d503312e3e2f78ef296eb3e7c3144b6f88ea382a5b3d06f1c252ab609c8e4c856717bc159495d88ea25724d7cf2922923b724b9c58f0e5525861408f8292bb3b9c68d83ed0d7210524adc64b0ca2185418b90e307a60c048679189075e00d403d8fd092af3a347f748f988de11322e2c5c50a25228e19c8fee910b0fbc88b8e8882ab02cc0aa486b86960d4401a83ae9057067c79c4809970a04e441547cb951640e449847c592661de64c182cd151d1d963a887650b32166c4ab895a8ecb1d944ae85a1059a26ba3b2c95712c11d463a88ba10b422e923a8c5990b362e7a39fcba31756165c5d4471d8b0a4422388ca530166202234dc7ff0b1620122c0c077097e127424c8eb30bbe178c83d86531e7e160211ec0590d3608f2378c5ed0bde2aba117c4fb09fe08ba373c5950e091b161be923d07fa034401c80311f5d1af63e5918715591aee01c926c847308e46258c4c8d7313848b684e28d6f072c64f46b584fe0a720f2c1e5058515be1b786df0add1ace14191c48d5312f487346a381d6389418988ab244d1a6631c82810e491a5e25e8fb68d2b12f41fa8eec8d0f05b42f18efa8cfb059c18191da8cf715545804677a33e2ad2339c2ad0a0a37cc00580ce8ce309b42dc45db89da180c2ed4111a096486a019c4f502da0b847d781890066091408846678c222ffa332ce090cc71d4c35386db11460baa330cc210726307a32ecc5119a108e602b8c4b197608e466145af8f1e0b3c4b845ad8016003c06845ab801e004c8b98ee506a1169649f8939067624ea2b8c0391d2d158e01a8e968ac318e4382455f861e28ba29ec72b0b9e144a29dc33b22ed139e25a84e7076e1132297c0c9082e14b62f383f107e6469415345278ae21aa417444d5850648848d944d3915611ac91283ed099f037c70d444381b239d221bceeb1c2d050e04c8142886b0ff41fd8dae8867074c8f1922d063510b62ca859111f110ae4c1897b0e2225ca1e5ca77171d0f260098ffd04590eb61be857c874314ac213437188be3b4a1b5c50302d90da6007800903850156016805486c30f142d8435f867619aa1aec34508350d6e14180c5054d0d662e585c71de50c9614182fb1de90c8627e83610a790c4e01b802d025d0bee17f831a85ef0a0c70d42df85060b7627991c51fd10ae62f5871c856702bc77942ad802200340674233877a01da00bc01718f631b41198c748553128c5b7427996ea46645c2425f8836120212ac5df0bce0b0211fceef233a15e211dcbff0f8a01da114cbf317dd088e1f692308407165486441f788aa429a0fac483082d07ae111857e83230054281822502db0df42bf411180d601fc376822881ff00546cb91b081df0eac072c3b101c701fc03540b58c6e02862f791c8808f17942ee82be8087163c2cb84f1047501060d98fe8803f1de43d2830f0f0d005e00b8d45046e347a00bc239046a3462001cf5b1bee403457e4001800230ac00b82ad002e0aa413c8c33008e0004615800317a2007c61780ff00861bc47158c31003a1acc0208c350cba063c33882b91e9e0b7200bc27918660004615800317a2007c61780ff0086005c61b825304ae30d461c8c47031e470415c865d1c4e30b200bc2030ac230e413c8c33008e0004615800317a2007c61780ff0086063c15c8c2d0ea2005c00e8c31040e08fc1d2404780061aea00fc01f010e1bc2022c1870849000600f800317a201140438c2f021e0d64000804701d6007c022800317a205b40e984370ec9011e0228001003e000c5e88047186605b430b80b4808f010c077801f008a021c00080030142011c35a8001083e07dc1ae40b5808603bc02386b5003e0114000841f00062f440b68e2b0a4e30c400e80b51fa610ec1ae8c3c816b007c0018bd1008a05b429380870002107c0f08e57014304cc21a8c3c808f007c022808b1882021c6178001008e310c2188c4509a61a1c0018bd1021e05c2023c001003e000c5e88045008e30cc0b686170cba021c6178043022207d405a8c31187638ac0c382b50849011e32e800317a207b400f8045010e30bc0018bd1021e011a022cc37032230dc02180e5186e000400f800317a2010c07580a1187a10d421d8443087e310c70f8fd3188a077c0f083611892005462380170b5a011412a40a1800203ac07c8c3700062f44050865d17da30c40c381d703c2011a050c00101d6107c00180a10a4e31da050c6b506b900060508c3d008603dc07880f90552000c5e8856118720adc61981ed008e197434b80008143) (ReplayFast.packedGroup 6 0x12475f83091d76044406c80a50ef21e2c250872f122e17ac31987050bea12ec7898b2b1ea20b6461e8ea102d204b471387a0922f0c344de830f058225ea3c5c30124c227243bc85eb06020c240528ebb026a498402483050c721d04352893719820c3416682c1130d1de675f926115260c0418480a51d7604d475f8049060a08c46e88633126a17c43a086a50e3e33044c2830d058104461fa811106120c0475d861d9f6a113c05288a0899f245c4b2891f035b3a3c38f411187ea126418483011d76113c1dd836d1d7e49840248305014a17a427581ad1dda044450a89311f6a13cc713895906ea1f142cc8fc6835b428c27d8f2282230fd418092611dda285408841559d7e0c148628ca90c3a459a088c5f107ea0c0418480a50bd2126475d844f077611242288ebf24c2012418283751f6a1cac27987352066389c3bc90271459037e0528df5028101260aa861b07ea06b472380eb08960c0418480490f16037c25d894702223bec8638e271c490446180830902aa1e2c723861b07ea06b4075844b01be39d426785e5065e12ec1c381111c4e37dc6df44cf9e460fd426740dfa4c2186c1fa80a50662355418d80de9c8f0c140d68f1522d506ee3f3875d05b2201a0d6c301061210c472881bb0f1612ec180830902aa498430d816504d602940d68e748377394472681bb0f1612ec257804907ea395c23883051c8e1f2c2c28a7e9caf1e2c25781550c36012431584849ca339340aa861b128e18ac51f4e4d86020c24218878b09760554930861b128e39340b2826b014a39d450d81ad86020c241bc837d115606b403481b104a13936024878b095e187c24281bb06020c2421884bb02aa498430d8947060a05940528e7521620c04184830506f20df44558df70f9606b4034858514fa09bc2df82511d3e00dc016812a9c8f0c24180837906fa499400483510dda3ebc126807f0b720f82722c31b249d38ce52585a1149906ee180830900920fd40dd801109ee0de478c926483770c24180843102aa498430d81bb115605920ddc301061210c40aa92610c3606ec29085e502c91e2e3c5815507ea126418483011e5e3aec785832f1c663d1c7f481bb115538ce1fa849906120c047978ebb1e463c2a3c5c1550c360fd418483011e5e3aec24c878b057a18ac4a383051f6a074c7198e450b0a1f2a722d03b125938ce1be91d3048216e471240df81be0b1a715c3d30b7d389651b8e138b1628f26fbc58b0fe7160c53d478b8602498418d4155860a248418281551d7e32a23b2c0b30f251d6e27a923282ab0554238869b8c8228b2317c26f0b7d02c631787f301621d6a317c0b3015a1e2a0aac305060208c44b881551c4a24620aac97102aa0c041848947060a384c34d862f1e2a37dc8b38e7520ce09b41d185be8c5f25c41808305061201240aa8e13061e379418c8e2b0c5e38cc27a8f1516561d946bc4e3382aa0c1478a923322cd18be1828617008218bc8b34e2b86f2111e75b84af088d378e25790e082ab378c7e4830906020c144a3804902aa389e13785b89c4b3c54711c2cd1ba137de1848301026a0de41fa830f0e3e1ab43ac8713094237da709cde51c233c541ba4e0b87ea37de22384989bcb0fd425e901f0c263aec2244de3860a251c34d4a918e3e1284859469b9e2a10ba0aaca910b16160c6f18a3707ea292434d8a7b137e25f4496837d1e223bec2218a6f026a3aec0aa871e9bc749845404a919bc62a4451e86951b7d378e1fa89c5147a260c6df830f1df63bb409a8dd389421c7c7288712809338840244dbf94fa161454448a181be0b0a0d6c31b1f4e0af2024c1ad0092228230ecfc906120c041bc83f508d6382420a81a70c3901267e4830906020de41fa8305009232a48b3846b1f1e38240d38415088618761d3826b04a2063c30e820e80933f24184830106f20c146df8e0905aa0c04182830906f23f246df8e0907ea012420a8f13194230c42218f231cf6074c6e9404986020c1418483791f9236fc30d84311ba6074c7da84bd02ca09ac03b88ab0092445c10c4dd386f2382430d83f505860a3c932902f06ba445c01582149b7f186c1fa8c37051a387c1b382c308623282450c30106120c144a381ad1141328678983f50c36150c2258097186122867108ffb08d6374c7c7442fa24a28fa0d6c42f068222840d68e08914310bc1a183051c42251c7fd442f87ea0c241828f29083611ac45085dd085e3792450c301061238841fa841b1e5211ac2188ca109e63ed425e88a099430c2418290492355228618085e502ca2282135c26b00ed251e1fa830906020e3c6508de3035a0c7c7048df71e52106c751851f0862110c85189471b7d382668c8f8e9bef32846f18349063e0c0418283091c420e3c9308df71e2610c46f58ca89bef0c7c1808305061238842218413088e251c27a923305a930ae6158a729bd70c6c5ea4de5a0924744067444787ea3cbc75d84469bc73afc6f18ca10b1a161c1c790c71511378e6508587071e0c146f19067218e1f2a6f1c38f07ea0c241808def219e49926eec4311f6932862c88a24886310c475d8f2e8d57328454041558d561a0c0aa816902d604b43cd4dd39f96110a6a2d1c7095e422a68fc58b249926a62fd85f513512e1e53b8b869a3302ec063801499a316448804cc38592464a1bcc37924cd)) (q (ReplayFast.packedGroup 6 0x3392013c46f01d6009c7c28131025a0c6c0158f07051e035a013c0eb1d3e11341db8f62804b001c18080490612003c0a2846f19c209646784007801e11bc0038b91004e00940478e2d1ab10096007846f000e024c78a80eb004e0124182808f004a3572047c00f08de001c0498f1501d603a40478ea717220c141248e6b088a01dc1e882bb0a42000c6c483748127003c2378007172211bc02d408f8602023a013c301004e023e3a6831a80ff03ac036c74d0631016e734844c804f003c2378027048e095c1298d48804f003c237800709c62e4409a80f9099a107c11882571aea009c66480951c5a19e46b686e9091212aa013cc7f01f203ac73f811d19b6305c0ff805a804b122461a4021834e06c400a40078136003c23780f9099a107c18084b7096a13740108007004a398463c81710d1619d404a8c5701d60c641e34025896a01fa003c0f90092107c18483050462319c0368247049e09346268d0f19fa33d467f8d0d030a07cc0138323018200945fb8c77011e32e40038094804b327404980250caa1a3a060c131026603a45fb402189ba12d425b84a10136003c23784cd0041017e6f78bdc804300846ea813080430c1478a904700ae012418089fd026a03e4184823101d603a48629167186a0fa4010805f02a222245f28ef317ba0db41cb83b1085d017e0f0823100b637545fe402187d2053c0b78e9b0d120084779866917ca0e5c02f409b801e11bc184830506020fb468d895d1d5202ec626809b01d6110414a8d1918660654058ce6704a1026e237895d09ba04c40428087896a01da007c30904620c14024843f010e346c05881030c7e31b406780970182138425a8ecb06020c6c00782ad1f5202047b1809b1d52133471085b70726034c7638fd7044608bc0018d7704ae357a117c301223a08bc8e94393872631e41e3c25718fd0e4e60684010726396c33686c7078d10066b782571ab5034e6ac82591b0d03066dd846c8163346c63680cf1d52138c27480b1087a37048ef84f3079a383a058cd1b18da033c04b8e21018249ba043c301020618fc18d830100920c242008145096a0c1406981030c7e12ec21f861d09d205a40bd807b010e336c35580b109ae02b43b244d792521dd426c89248163135c05887728d57095c651461d860201241848145060a034c6dd888900ff01fc03b44d7815a02bc48d4103887e0c240aa84d7097610fc0248309060a0c0425b81450c3a13a435587770f4a02b45368139192e034c1f6841518da36dc067809702051dde355843f0c3a0c040248309028a12dc25d8cdd027229b2355c301096e272230ec049060212dc18484d7097610fc182817b0102272425b8169028a29b43d28139015a3b8c5fa8c9718da379c0828cb489af0c1420084b7126d100621f8400897710fc184830503773c540dd446d87da370c20a44438d963e4a21fc46708da01241848305060208c421f81bb08ce11b44908443210e02cc79a82d90c2612dc32787970f0e0c347c9827f02723bc4364444388ce11b45358a51058e2a4c6e88f930c2612dc32781390d920c34935443f860a0c241808231124206ec2218a6b14a237443d18139087e317a221c1bb05b21e5c3c9878702720fa40598407087f1b243528311198110061848155972205ec271404986120c0402491c71d7612bc75f83f5060a05542378ca90c361872163c2c70f9a02bc056894c858f1ef43b080b30eed05561808049061204468e38ebb095e3adc1fa844909c2113430b832f1b710126024840106020c24088861b0bba3afc1fa8305195211ac7c784150886031c1948155060a459c919834e8093044430d86170be6177475f830124c201241828231208e0dd431991670e821a94163873d09423cbc09a843f0976133e48c871f122512ee1668cc112cd10fe3a086a5099e33046e842c7860a411c18083750c661c143998b2312ea270486192330d55044675f8301061249840248305058e0444549904724c224dc4e4863914a641d4388872b23de0d6434e83391da61ad40cd85110a4a2a02088c2c71d7e49841828f3506020c141848ebf022239d41fa849b058e4984235843f06e90b1e1fa8111093639d475f83010612012418282c709ae12ea21fcca1087e3c4c1fa841500720ca4455926102c9135e31984a114ea201c49a85f10e0a1bac26b845108d638743d144d7926a17c431987050ea612841fa8f13082a0ca401c84d70e7a1c4c2fe8985150a3284455843f1141135e186878b164512ee1fa849b09423afc1848049060a08c45958dd1208e31c4528835906221cf2163c63307ea044424d84bb09420c2402483050bd617d451182c70e0a1cac375869d0d9a1de461e84d7122e3a841e185b7149e24cc40280b308161ad419c819b0a22149453e47799d7e2cac163ca2307ea044424d84bb094239d4180830900920c143bc89190e5e0b341868967122e11442328f13082a32843c38329007210fc4558e091c3e0b1a48bc5eb0c660c0438285f5187a3a8471389c48f17328421f8bd48ef30fd4088849b09420124188872e822301243bc830106121e2c08884a10e5e0c340528ebb060a245c48c830f0582244a48bc78b0ef2044425080490bd60c0418486330e0a1cbc18685f50282004400480a509763aec48b891f08a20b3461e8ea117aa389c4c1491f8602) (ReplayFast.packedGroup 6 0x17e44d4443f9b2e106a09ed17b027910f61f58a44883f17a41fdc3fd07f60052200c97d14fe0b4442743e18fb61fb41688806878f314432e8c530732335a1dbc45508be21ea0e2c187202a39b418281c4873b0b444c1439b812e03c20fcc1f91ffd0e5e2088dd8872713c42cb919086eb40745ee8522866718dc92b432388aa15ca046c04d02f20232188c3d90b790be6319863914310bbe0e7820e85b3041407d8be6858f32440868bf0815304fc1fe80a8814b0be405242bb96aa2e2215bc5010a06346214ac54b0bee449a04cc0991bad02de05b816684bb0adc0ef425987ea1122129c08b07c1094620f915315c2116c3db424f8ea21cfa124c3d30b7e0ebc03e822e82b717c42e9815a848f0cec85e835e8483454c56342318bc2179429f422f875e3fe41d54223a45e130a0ddc58d0e81068611085032495065625090b70739062e91885e31df105c61478e6e82df0c2440341518442140c0cc4007800e3afc51641138c6e18e448e40e98bda035e2c58560816b17b489b409587d204e431c80b51de6134421b408fa3a62a2a024c4430e65001e06b861f060a0b3400383ed22d603a44b8400781ae0b5c0b7800700920c240a8808f0c72025430f85eb143a28943fb8a2110862cac1f4811302723bcc36486d10b161a94342869f145634dc0ac86b504da086c02b927282df012451083050c3e035c166816f02a2023c04a827f061228743fb811302721b2435282eb04ba34da0b7c3ed22d625c47c780bb018e186c08e8edf051a17a20a8c007144504761f68f8f08d6150c68c83270829044e22f8f9282070fb4074cf8f018e150c773846b077e105419384d306cd035e1828920812b0c1404a892081a7020474c40c18d220682058d19512810256184809501661fda04ac095143902b614d8fec812b0c240558f8f0fee02b43c7409389ea17a203fc2cd1241016e2528026804b086c8e9400f8bca178c07680a8800f001c2288309060a0c04118800f18da346c7548f9d012601fc02d802480ff024c1808305061201240038451001e02c41828f9d0e9a025403f8374812b024c0038451001e3aa468d8c6d06120c1402d407f80fe0b34003830506120124228800f1f3a346c75483ed0d7230d43f684a102720252058cf9d1d52346c3a68c6d07da201c5358a930272016c35c89851646374a02dd1e91f7a033c02d88aa8137156451240938162140c049800f000e11442ee8ea9065a346c63683ed01360052058c093001e001c22885dd1d520cb418283091a3631b41f680c10a0a19cc0ca818b12ba034c9378de709d2313405840d392ba3aa41968d54818317741f68edf0137025c22480999aaa3f9a049c00f000e1144754832d09d601fc180830900923e7419c874d1a3608c427d84f309fe026400384510bba346c63683ed012502662f889fd01322a3c5448a7d0c4e44da04cc09914fe346488f40998be202ac2c5872d0df2144c2aa8d191ba2201c53587a3022610da03fc301060a0c24024800708a2003c7ce8ea9067224a448c89350bd6030404c84fb09e601fc4988955125a222c4994099860a0c24007800708a23aa418080491f3a24a448c80c1126a189c2f587e702721d3449b833913fa346c636892f013624cc92b859b125a3b7c04c8cf281831f9c09c89351a3631b406080cf23d232a2060c74d126e31b44ae84a10cca0c3c4898543246e3ef204dc00708a23aa468d8c6d06120c14196809b1bce025c2748edf1f85026e2ee800708a23aa41f684491fce12d46e0862e80ff0c1418083090092001c228800f1f3a24d448c89291d52346c63683ed0c2e01fc049d003012e112425a8e2680ff185c3f381390e9a24dc68d8c6d07da477c067895d0942199418789131642016e1938542801f28740038451001e0c240aa8301060a0c240248007001e288422884e31722138402d87f7028a03ac73f807f1d4e26d449089710abe04e40598c9480db261c1688858801f001c0248309060a0c0425084b7001e288403689250f263e7416c8a5080db11440dd806d136a0fa409c848d0dc61a147ce8093012b0c443324093858e1e8c0898e1680db1e942318f9d1525003e25b8a2f00922884047830500da3dc482380eb0c36012418084b713fa128400384510612024c1f285d907d2112c52889250ff604e404a848f06da003c38289810ea6086c7f1856d1c85003e1b68f7114a2023c00784a101360bbc35687591fc6159452685791d860ccc6dc409b86da086c2b58e42812b0c144928f7114a212dc047904700920c044fe84a10dc61b8435687570e8e34dc7f1821b0ace29348e98f230af9024e04783051ee2411c0248301096e27f425083090126294449287fb0bea09fc09c8aad091a1b74371870b0d5a13ac69b821b0ad215ec5264093811e0c147b89047060212dc007804913fa1284184809314560f4c3fb8139155a123436e86e30d9a1a144908a1b01663b641cd84088127012418084b713fa128418487f7155a16341e68a1a811f0c044da406d80920c0425b84a1000e114418483050462384478a8c35218a009482683e90272123437186ad099e34dc12e8cc0804f04e4332400f800e11440134007801e11bc00384e1004f13a425a817900ed00964b38e231231001e18080490612003c0a2846f060a026c00380250482337c013806d04ba))) (q (q (ReplayFast.packedGroup 6 0x7145128a1d05c7098c19d82b7a4c641ca029c0530af901c6001826301262abc5758ae915ca17dc1918371157e1d3456c405380a6380403841bb81261222038c0531d86024c0dd800300e22a945518a95118e2a7454f85f70b1e2eac1b8845515363a9c54b407180a606ec7618093038a098c761800306961bc417e82b702960b8c4e688c9027201646748ceb18c20e440388cec85c70fa419d8d6719d204e417882e285fb098c1a586f10126000c15b82fd156a203455888c90e5a1be478e819f060e24ea17ec3e90676359c67482f305c7024c4ed8afd15e20b8c2fb84ed0e190bce04984891bbe233440a819f060e2502178c33313ad0ade001826301262abc5758ae915ca17dc1918371157e3a9c56c41bb843606ec15b8a9913962a8c54e81390b1626041828938856f06ec7618093038a3b0c10d8007060a0ada0ddc1bb0612202a0e2cacd15562b4c56791bb091106ee761816f812605bc0038309101e203440b83231029014e10d830d03760bc4304918b060a3b0c0298a9913962a8c54e81c51271014e378826300a62b345558ad306760bf2029c2630de20bcc19789cd00a624ea197c33b05fa276c029894285fb024c3a084890d4a275c748894085e7098c4ea8053127d0bc60dd821b032e1bc418682f10126001c1828ec3056e2b345558ad3159e0cec24442b784c61bc411082b700a6273215bc26301260fa4059906500062bac57285f7056d0bc60498a9913962a8c54e81390b163caa15bcabf15d6099622a8de88443251449d89410b4a24fc2e2893c8377065c186821b0de2024c110830524fa1fc440588170fd23a4435281ba84c716342c88ae8832301f413b4093812618cc5174033860613d40c880328127024c2d88e0082db0df40b691a30939024e31a8093145108969308f5e832305b41a3822505e6107a054cf190931024e0c880930ada02a422884611ebe0fd430984bd203e1aa48108499065e0eec1b391d31e7e194a054c191012615b42b580a9097a11ec1318f9105e2474a131c56b179e09942ee85030c9a0c540ef8263177d09965e7856b0af60bc41328bc685270fec7a08014850b17742ec41918ada12cc054c5b10ca1024e2b5856d050a0fbc049841b03220c0c0548f2502fa3c9c00480f1005e2f7c3c742858ad60bfc054916a83231954054856d07de024c2b5819109ea41dc8a685e90c1208fe17f916a832315ac2b683ef0126106c0548f1303220ca476e84b3097a3f8424140a98ada0fbc049841b0ad619540548285047e06461a78efb027e064211fc56d07de024c20d8655050a0cf4194823e850b02a42b680931e2611dc1f7841b0ad60bfc1a29117006a0c041428aa5128a2bac469819f175a01641818818850b15b41f78093083615ac17f80a906723c4c2288921144a0b5c1668285108625c49238a26850b18ec2e790c30a961b620adce7d0bd102a6049856d07de1734511815b0ad615b404982ff07de195427a841b069241dc8a685e90606184430a83430b9a3c4c23b84510b8e0a143149167224a3b5c919912122ae3e8c09f90ad0152047c85083db0f8a153c1e28815176231745dc42858ada024c78984771459056e049856d0c3a287c39886d30ada0fbc049841b069215ac83b914d0caa3c4c22885d10b8e056c1128015215a02a4250904e82b7483c32a4093856e18247d0856d056e174c055856b0c76024c209862f050a0bfc01b80310caa0b847d78301115e1e3c49087f71446289450d805902d6067c0ad42858ada0adc2e9862f012611a42b5860907de0a142f48293027e127c32a85770b620bf2149c17d0ad618d40788e7d0f662b0c6158bb301ba265c18a924e850b0a4c14280ce8c5f0c0c2b540938ad60c0c2b683ef082a00e42b5862f056e174c304865d0126127c09f8c311cfa4202049c3ef082a0ca41be914d01263f2a32ec17d0c6a1ecc5618add1856116c5dd45d38c12176215bc2b70ba645aa317c4bd215a3b7430983ef082a408401c83290c5d0bd61f784b308ea44b42ec8edd09c239c42ee865d135d0ade2b68655056e0fbc2b58661093e0bd42bf46618ad615b432a82b70706346432ec2250af5195631a8a288c5f3294791461d88d63c4a2ecc4b30c9516c62b5831512e216c451682cd05fe24822d8c56b062a25c431a8a290ada373c2d88a1b0c6a28a42b585cf06060c0417f82f10fee22bc490920f0afa01641658a2506da1e3c0cf8c3f08ee0cec50e45d385fe15aa2d8c37d05e215f22b9c3810b0115b631b8a2084a314047d5424184a209022b5c639136915a625984e28acf288c2598a2e8acb18dc6d54561867a105229cc66117ad142e2e385d11bd113761f38b8e89b3162c44744d789462ab2123c463015e091a0f8cbeb02a607c20b3c4af1f6901e603c816689a7164461044d18a163df20c6c59109da0632267c5830b2e16c225dc45519ed123e27685490a2512262f690688253093c6be4081810204a45e9841c86ab13e40c38520841331cc1aa8d5083af162c8ad41c58b16014e09c8980809f24045cb908d174900b601681870412014c0eb8075009e071429c8489064e22ac09e8364891300b4236c51f1fb90ad615a80eb083e0ffa0e2c187005a08240eb81c5009d112e24983bd2419053e6808c7b029e338a222c61b08963f9c2f3813c888717b42f78b368883) (ReplayFast.packedGroup 6 0x1226049872b0d9a286c51681f7143d11a65508af903ee2b0a211c0530de249841c98f5f144a0c1c1dd8309078722bc2c980930e563df48f786f707ce3ec40cf893c87770cec50d43938966176414286510bbe18542bd8f3f22590d9e10e8526865f3acc24e40ad9fc202b451642fd8bf20f9c14082fd09a21424287872885fb17e41f38ed30c521ccc36586990a1a33da056ca2b05fa28942aa858b00a61bc40498b2b065e12f40568333a2f22aa2056c4bd0aaa162c0498fed1da6066c2e585fb0bf23bcc4c680ab015a3bf449e432f85fa28941978e491ebd0cbe19785f30c950cbe2aa858b0647024c76942fd80a60bf42ec861324390bf60298a25012615542c58ed30be61762179c33b09a617242e58f990cd50bc6668903685d3066c173c0ab1df90ade18288ae80a73f84029429589e23e5a029c053143909ee39984a104f501c64528aac80a72884029829500e21bc459582b685c740f456c42b787d2024c5128a2d115e288c2c990730e821cac3a383391bf61cd437790c317de2294513429580e226d4029830506122884003892114461fdc50f80b30272311c1b68dfc84f73f04128d0c3144d0826117820900d501ee1e990e109d20dcc03d81db045e08260068dda80e3014c86f8fe100e1071618387f6812327542aa89da80e328745108a25032a28b44da86f1012228941f48093145628a42c584ef0e5601c44b881c5124209fc865870b115e17e40038a1e838b162c0498283038a09ea048ca21144a02442c58a2a812328940ca8090839326642aa899a832b28ac2aa8a2c81230fa43788053144a26d404981950c2a18f435681c901222bcc27d8ec30af60db410d85650942194c186820905d102461f486f114560944595809101260fa477980ad12410246049828304f6117c56d8307012204e4408427b87d23bcc7f680ab03360a9a128cffd0c2a192c25083cd0aca0db443583aa8393072451642098c2a0fa413f89450126192c18384a1155a20620e4c0930e0a1ccc0e290c28377210c16d878e832b0fa404981950e0a1ccc0dd8a2d0bf618a40e2d21d0e9a2caa0ddc9951d860db44528564832b0fa404984ed032a0a043028da8832b024c4cd85f706e23b4c4c884550e9a2632029c053143505be0cb827b2315014e50e8053144a288419d8591056d05262be82510af5014e0298a1a814316e405085b680e30a042fd870a80a7014c378809300e22b345558ad52376164439587350d9a07dc55d814915a244dc2a59195159d05263a68acb08be430c0e28ace80e301c40298a25029228748ca86f107d2024c0b7819515f22bcc277836f0b223c1484e914b05ce14a46d441958b22024c0e48c1282df0fa419d8591012605bc1b784ef1c6231cc25086f30df2192c6fd87070be645d42ba82e70e4505be0498f8715dd052650e8a250676014c2c886f1012616dc1e1814906da1d220a4c5b70b72399c35740a18c2a399c325407193aa27744e889cd0676164417940539fc2286c50e805320361bc404980710c2202840a4816f15a62bdc57e81bb09de0dbc1f4833b032a3df20e4c4ef06de0fa419d8f7d226e06568a58ed50c423a1a0b7c6f100a601c40a4833b203605bc378805300e206540a441bba35238c20caca29145a15544528e3082932b3457383e9114a36b2050c9d913aa27444ed89dd07d215541788c4280e3406c001807101420cec0a48af715fa2bc42e28295158a1d34838416f95aa222c5684149867606ec577888b15e502860018acd15ce2bac5748ae507d20dbc2cb8cc509e20e4c2b781c908a240f423184a102720f0c56c87af0f8e204a038c9d913aa27444ed89d706de0cec2cb820880a73f84029807109f6184432584951e9a17a2048c8a5014101c60018195143a014c13180031c5e04d41a5863f00e20cec66a814906762b4c57880910a890526717833b026a05bc053814881231bec36786f31bf60fa47fb848d0812108c04886790dd212b47b484cd07b636020b7c09303762b3c57983e91efa0284228845509423e6c560405380a609ec7618a1b143a05bc51282fd144a05bc1718ad285fb0cec04982e309122b3a0b7c1c502dd0bce83982f1939a2e0422a874d139d07168cd8dc71d8505be001816f032b2a945518a95153a2a7c2fb858b032905be00180530de2098c0b781c515562ad45578ab7156217dc1f280930e5a1d1c62a86f90d060a0413f8f1d131624ec0cd8efd060e02ac182880d119204e40acc05902b109ee2ef844b0c950716029800304c605bc1f2834b0de201c419d8ce9012607147c38af0838b024c2448f7d159e2bcc22a846308be04e456087b115b63dec40a416f93aa27344ee89d7067617dc2e284d3139e1d344e9405380a6182c17e8a1a80a7014c6e3816f154a2a8c54a8a9d0aaa162c0ca85f723362a7a0cac09306e23b4c54d84550e9a2a5a0b7c0531b8e466c0298dc70126071450e816f0006098c1a586f101260fa40ca89db15fa2bc457486770bee13b46748d4f05ce1c320cac3e904c60db4378809300e20cec3a281bb15b61d1c83985650d8611440ca416f8aee287400182630de2024c1f4816f15fa2bc457486770b8a13b42fb8ac50e1a09ec84d416f8006098c1a586f100e20cec6748d7f1b0a05bc6d38d3d0a62275c09c82f282df0bc409c816e85e30cec17842fd8126)) (q (ReplayFast.packedGroup 6 0x24c26c899883af07140498aed133a075c57f4437838a27544ed82ed13bd109e18381c504461bc40498a2512e228ac4da8a210fee162c4b04393933a2664176c58b18790bae0e4899284ff0714576867b15fd09ee4ce898f212a2632128c22123022ba2058c0b11019088e4b8855f1369015e10e8056832b06544b841c59fc2014a0cad2791241052e10e870e80e304e41f5843680af0dbc1f581391bfe1242029ca2d00e22894029859321d9014e03880570f1e014c51285eb01260bfc382873302ee0c541458ef51f221c9c1284053832a014c23a82ff124208ec30a864080e3015c0ca8053029628944da878f00e2164c2c28591115e28a450d8309000e437c23487f7143e1c9c51181c5144239545138bd10db901c6490807102ee088c1858615136a088c13d84bf07de22bc16b884304fe030c706841b143e1c9c33785f90126312c5d584eb2182289a13dc8af033e0b5c4218a2304fe17ac0498a210e8218f43968dfb0d4a1b4c37e869f0df214dc35a87f7015638342ea8a1f0e4e17e42518bab1b52109c51384eb06ae4302111c5eb01261c1439980070e4e1342038c921136a09fc2f580930e9a00d423a8a1f0fee14c42fc8a2102720fac0388a2709da176c38586ad02ee1b7417586151d2a12320e2c2231f81052e512814b02df164c15b414b80a6052c04985eb0e0a1ccc39686f9144a07140648305183e22bc50f87270bf22eac7998a27108618447c8816f062d08fe016812a838b015c3c7416f85063bf40cd81b50352365c21f85190bd1052e02b819500a60c140e2814b144a26d43c788af019211d47d285cd083a14bc51083e50bbe0ce4421813902de0674514807b1b3e286a0abc425054d02b62a98ae480af28b407c916b0bd60e4c02b8093144a0c144578a230b262d640b5846504f63d4202bc0f922d603e4182823f145a28941c9814b00a61d3426681950c7e22bc16989710c2a287c4da816f08ba17e402b83ef0ace44b47e080ac80af28a410e861517fe052c07c8a2102720fac21b82ed14361b541e98fc500ae125425084290202055a24ace7921c50bb63538ee9061a0bb221bc6df19a50e4e07c81c522d505be1c990df0293192c0b78148832b10dc6e78a2d032a125428442f59f4a031c17a449585fe065621b8dcf0ada28ac512858b0bda26d424a87f7086e014c0498a2d032a15cc51180e90e8e1d0437f87330dc21a942bb8921059a25c416b88430a6e288435487270a8914de09c8e551982287c186854323c60d5c0e5c1cb03a614dc51345778bda024c2c587470dc203247898a211caa307c50f4573944a06542b68a2b0b1617b44da84950fee10dc02980930e9a14c450f8a2107d604e4556874109421a942b9892102ee330430a914e8adb10dc6e7878f145628942c585ed092a1fdc21b8a2d032a15b40be8a2302d61194689457587da46d22b6c74d0ada287a2b2c5651df915ce0648417083a179c19c90ab054d15960da81a91b2e105a298c3ef1e2644b4259908a886f12540298451086e289451587f70a6211dc239878f144605ac2c585ed01263d4425090568a6328ac2c58451012628b40ca856508d614c22b2c2ff202110de7f0845100a6024c21b846b144a28ac5168a1f032a15922b7c0c91df915962c59178886f15bc2288093090615948b58a25145626d4516878f144617b42c582d302d625c47f6819b1dfa49840558437144115be029874d08ea28942f68a2b145a287c3c781950b1615b644f855d0e6515ae90a8a2c8acb12543fb44bd86ba005224ec4bd0939157604987048a730f0c3f944c180ea05ea131c2631c490f1e260807687230f1c082853917b60e441cc8bd8892b0c0c24a45598f5e117455f44959fc2125407fc1951449032e06580fe892b0c1c512805322d6383424a8727061228b40498545115e2d6439945458c5217e450f4531a2f2287a294cfcb1db9149e10a8e9d0421143e10a8211005e3a72048c09113b912560298035060e45aa1d4c5e3071501e6108855d042900d69158b6f018611d40ba841d09d2138c01a83a9092a01e2286c5590a962182058c81908aa203a029cfe100a628b4058850992420b344b884d38c2a0c54326448986761e9a1fec5911c250f0e2c2858b15ed08862c9858b11a1037e2598eec81630bfc02940ad82820ff406f40539fc2287402984890786014c0568221091211a486f89b50de23d7c5128a2d0162024c38e872b0e6a13468619195144d02c60498305145213bc2c2872b0e821cd486180b088d30df4234819704de38142c0448980a626d411080ad0de20c241838489032e28949308a2d1ebe1c74049872b0e821cd48618a2909de02c650f809307ce17e432b827f0161065e1be819707591226259895a8443088450e43bb8c2a1762110c053044228949308f5f07761224256c5911435122604990fd1ef911a603a85728847164c5f043c3897a3f0424e4221878626d402986f109660e4c7e0849d04420c145878489084508860298393144a08842c88585154108861e1805309663f0424e8a25072626d4378809304421cac13f86cd08d213bc2ec85f321fa36a224ec6131bba3792211cb0f09662b9c57288cb09e20874782836d1db617621e1c05308462894184830724c21bc47af83bb0785108e21180530de22894184849d161e122224ec4b31c91) (ReplayFast.packedGroup 6 0xa8c2c0861f00de448412d831f24aa005407388ab09fa30e4319809b0bd6286c3fb8a23143e16a425385212466066c4578595047a095c397425b813616042e9861f008a0a8c78185c50b623d7c12d8a2e8b6303ac8729219013217546aa425b8136160402282a30c3e01bc2fa809b0ba617ac2d887f7143a288c513892101d6096c50f45d5864e147a2e9c2831f71171630f809b008a0a8c2c0806f145e187c23d80eb08a217d404d85eb0b6318cc50d87f7143a248405985a90a3e48cc19c88af0b2a47ba2d4c4f5249e309c514830d24d246f22d2c40d0bd116060228577a43e210a17ec5e505f915ce42d886110c614dc42e456d9dbe109428f456785b61f6a17ec5dd05f9158e00a8edf0abf0cfc28f455d9b5e13dc35945458a4a0cfc77244d5a27629c221bcc6b115d0ffe138817e869b300c4214321825e034c09642fd85860ad61aa81d8813313dc04c42a3830216da0a6c207030216ea022c09b0c323fbc7f484f300760c84022861f013601bc7f78fe9029a0a8c01d89571e0637bc26a82d4854700ec2798619064200ec279861922e60d3423d83271fbe00b415182b5025d0536022861f01363fbc7f4803b09e618640378343067e11ec7af853f11560754016841f002a13148ef8f4707fe029c17e817d086e34446588cef029a1fda246c07502fd0bf604d8fef1fd200ec19f861909e6011429f81d5002a22ac30f834308f600b48ef841f07fe04ba022c09b1fde3fa401d84f3008a0bf2190c31f0a7e075424642fd85fa0c7c1f68b2085fb0c841a640459fde3fa401d833f115613cc30c8f4723d2011417e82c28a7343741884035860600d229bc58706de435a28cc0b3171d14366f991e884274374109425b894e096a284d185045d026e04d8a2489fb3b9c2a18f591aa9026e2a5809b144d070e009800d038505de31c817685770aec5b944d9a00e0ef425544d18a0615ea056c50d015a217a266c12b17a6106a263cf0d22ca401a255c3ef247912966cb85e8892b01d4263449187de17a2246cd971641121e19c8cf688d3047c161443b90e2116443944379bb22fa43df4427801a304213fc0cd04fd0f061d08417082a0cf468c43a187e2365c68c834508390e4e27f85e309fa346420b42b38756158c1d74231957e1154557409b8462026a158cc6d0725026e04d884284630ac4118901103a60a0c1598fc1201e15021c9c34f1d510bf62f1843b246908c60e982311c350ace0e9861905c50ac615882ed0566490c0e9861912ed0bb60e986191f820bae29f854109fa3a4a159c61903a63e04159830d145e28945118a1f1452129c2c2872e8197030c065426387de098a171c28305fe4772159c1d30c3208c415f42b1a2c6289213fc0bf002909ee1f382b282e70a3c0b94263a22e3a1212dc6230c4e02cc1f38f370d92366c36983a11fc507261fd84d482ef18d4501416f812e2222088cc45241503860da835a81af25c41688842817b009c17f817680b70c3c05e84a50272198a013ca2d004b03fc2f581c50126088c0bb8a25145e00944b889b50fee288c02d8a21004e03841828741009f164c45740278fee26d4511805b144217ac0498a1d16560bf450f816f0bd61d04027872e804b0714517856b144a05dc07f8223004a25c416889b50fee210c12c81c908a2487401381111441009e2f58093004e035c250859121c2286a0e4c5eb0126072438f86ad0c7a437c256425988ea14ba10dc4671d51075e2578258839304d42f580930fee287409c8a2105fa471c50f413795ae12942548abc811f11449204025838a024c012808f16022bac57e899b13ba17b42c580ff1032035c56a874101c30c3c6cd86a50e261284070915881ff0c1c0bb40e1826a401a047c17701fe023a06bc1390359023e047802501ae02442288417083a177c2f383f305a20a9c42181a90849035e0e28223011e17ec18389b5004a18a439986a722b204d45128a2f0782128480380d7102e04e456940d78bd6162c2ae40b181923e92047c307136a00940e289931332162c0e48223072611440478091819215aa047c99d0fde17ac789898f004e129413d8d1b132100960bb86f1038a00945808aeb15fa266c4ee858b01221ab48ff821b249a166c2cc808f15e50246049863c804b109c18380b10006024413f87eb0bea00942aa80d720e2114422a8ac50c2e471c2578ebb04b1035e05887eb084e024413f85f5004a155417586f101260bf456280d7060a094206bc30f01261d0439e804f8d4a2a42012c27f05d60c3c00186f101262ba413187530c8a3cb42d4804f0e821a9401291fe81630c1c21386f1038a024c06b8a2f03ae02c4557898b156a162c74791ff04362ad4926859b0b322ac48e98ab28163109c18380d703ae071451785f508a21bc422a82e305da02c48388111158902c6049858b1d1e0c3c140845508c6117c2fa848701261c7c8ff81350162223c09b873d0d4212ac372867501c2096c15840b18162471c40842ed88a232fc088898c85c711442138ae913260b8c1318abf061e1d4c2578eb71c163cb41c18ae683af11444e68b8108aa04444e740d78de210dc0eb8fb30e66098c17680d715690bb67d987330d4e17d404982f108d21c7c8ff813504360bb4551888f0d0e0f0a131c6a701262abc57489930e3e47fc44781350436098c343853888d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f42f58c8b183e106416680ff0ee6080c168842f105a19bc3a6828118ca0c3c036442f8b0a322c90a8c1f083202f431a82cd01fe1dcc10182eb0e9a17ac5158e5d136a493451742038bf610ba07fc0ff0832190490a85850406322c60f85fb017a08241688b250c521cfc399442f8c3e2cac76942cd85fe322a104c46f1dee0f4c6f190e102f208241b94203a42a1614166841919160c1c237842f0e9a18d430f85eb05a211343e6884b00da0f84416884506de14dc10188a310a1113620c87590bd60b342c2921519161ae418386350e561bdc05e82d108de10bc3a6861f089a0bac2578a1b0c6a49745328a810a6e29e2257ca490eca294c719909c889b1004423925d108910be25782ff089910660038584859b10bc30f8b2b0fd21d2490a8585085e1d6422886350bd60b3439686c11242032430e8419067218843fb47e9860a322a3a4c307242a1614706842f0c3e349422f90c4885f10bc3ac8748885f0c1431a85fb017a187c7698587085d1b1e27986c68f0f0a241438523067e0d1c00a4751a1ba16f22c2c751242a161403f87cd243a18d42fd80bd0c521ccc1688305105a16243c3475180fe1fa490a80c904b20202310c8af1442286c1b790d0863f0c7c313408188ea10743f580810c411c362c18ed28b0b161403f870d1492296422a86350bf602f43148733060a1d422c2c70d0bf602f43f685850c6a457a3f6c733243a18a221eca5508791c3603f87e90bf6485405e861f0bd611d40648417083a0f9419c83050d121fb4140870d04b210023f6c2ff04b219ba3f5c475082e04bc1f980f68e1b18d4277870c8fd317ec90a80bd19160b443f48d8f0c521ccc182873f8f9a1cfa3f4c635017a0c1434486de8f9b3ee40db87c78bca1482345c3430e521c9c345841a8f8b157c6d7854481ff187c07f47a787de46e4803478b89e644723c3c88f108d1de658183c5165d1cfe31a85eb0e7e20b23bbc3411b151dd62c3882e82b31ffc45d8159146d1dce2c4858311811d2605e87488ecb28c41b78a448eb316242c388b08eaf161c51e47518d12223a3a4c63522b51d160e28ab88e7f162438247299df2174c7f84553a06a29ba04cc4f301310bce22f82f2891f160c2a940a58bc202921cbc58b091d0cae195839683f300740fc455f89ee157a221c5eb08851c9e1f891b08e4717c487d471f88be2fca29ec5ed0a79170630d91028a77164429d43598b820d621d2c18907491c3e2f18c488b57002c2d5470b8be243ca37dc2831071154e2a98f1a873f16541cf46f38062424a374ca1d08c61e3a372ca73149a3cdc52e4611903647e440f44878d96121a26cc4ab070e036426c40a58bce029489645419b2200e41a944a58c221292175d04505d50bee2f48d9108222272175c66d050618640e982bf05f618640e98fc10a82403c17546e3869e107236fcd8f1da5009630f802480a7187c02946dda43a3b4a252d00309491b66564845515711b562f391b1050e09fc1ae8d8a887b10f452146d1942a14c44fc46c9941a152c502421f83a2087a363c611083d1b0e1f88dae8d73032468d468f837a1a3a1f5c3eb09522ab21cec39d10a9087e10f81988d6b18d426e46af816647e22d8c6330b611ab62cc8b928d57423c15d41a3834631646318cd8829713c41b7814a8d5318e431a883e8d4f172c2fd85f71346267c88389aa8d3317dc34c46a583ee296a24cca4b08c61e72226c3f51e5e126475d90a308990b4e16987ec8cdf0b4441e45778626071a2b5c58910d90d9e140836682970a040a540bd8cde1a94022861f017a06dc29085e51f7215aa05ec0bd0aed1a9633780450cd91a8631c863514151a662fc85fb134d000602c80008d230b4c3ce40bd817a19ba347c1af1b2d02f6022861f017a411406b468b87e636ba344c71d1196162457346878d0e260a052c4b301491a1e16987a08c9f202450b40a5814a193a342c46b07da1584704468396f6128c5b141f59b2e07d233dc8bb14f608744df40af89d2397c2714001815e000233cc67915ee162446846798b06163c46746758ba2101202bc28100ad19ce169879a8cdb187c336466f808a322a336c2ff0049190630f80bc8b4b400c29f455b85fe0c621b1c3630a8114e628e85a4813718545ff853900ed0116022809b0142190204dc0450ab6026c30a91408cd3477c068455b8cd2156a335c0a3058119a602291950aed199682a88b10b0e22fa331c6390c6a270a330c5e503c9197607588f887f30fe40b046579b2e105232ac3f31e01185e5b79132808b011441986172286026a329ca3d0b2a2302022c045145505be27a8ed71d4605bc8908ed10af1194619384448c8320cc515462f89e6074c07e91e91e023fa2313cd9707a1188e09284e08c4304cc6de84e88c2f01142ad45db823230ba2e9c4f709f209fa2e2c5dd0bca178c1cd81e48b6318d4449443b8c3e404c432855315e10ede1db843a8b5305cc6d7455b9086156c5154581a10e24921e8cd190b9909be1e88ece808b16dc022826f0b720f4486e426f8b6e16e402283d104de16e4022827307b30f642db416f89ea47a204fc09f02dd13f607681e484b7279422c89e883fb07f452b8455148d011604d82a30b0201148908283036e371429082a709ee09fc44e4045808a404211ec8af0eb628a20b0c61b02c10116517809b008a) (ReplayFast.packedGroup 6 0x36543b9806d189e04a23dcc2ff0f63182c42d477fa25609dc04583b2831f1ee40c790d9054d063e3dc860b031e0c147ae82ff063202ac42e877f0696088c2da868b115e28941c887d918811dfe42e87b90c16063c7ae82ff06320c1418380c902fa44a442883910efe0aa20c7c30505fe063c389c2a70bca0a1c3ff46bb8bda1aec3f7418f85fe0c1c18287b91eba182c42e822309460c64055818f0696024c3788a25143a1cac36687bb0f621c4c4329031144521960498d6509ba0cec54b47bb8172434a3d8c17d225203440158114831f0bfc18383050f723d74305885d04460f6c18c80c9019a02fc0be912905a61dec40f87bb00a2461473e857b01b2401c3ff818f0f621ae242ecebf0f71131e89c9135098d1ee617f831910c201b4627885d00da0f6c12787b91ae5218e17f802690c30bfc76b802690bf01d42bd8277031e083a42ec2ff10b73fa4013485185fe088a16ccb4316962cf47b588ea858f0b641634105999e041460e484b9a8e348411b8c7c907f1cdc274483d968e13745b6483b89ba2d6c4788b5d1ed62d8a41cca0f12122e7c5d18d39136120be33d8d4c8feb11f435e8d788c930c642a486810c921f263e4906116711f666b485111a511f0639691ef1efa1be47d84649942a1c143a98a530f8219223ebc5010fab0f243f847d18a0215e22a4c5ed0a911f265a4905316891e36026817902611d2e319874a885b3e4c8fc842d16111b0636085910b2623523bcc423153a1654465471381261144238840b171e0f9c54b833b157d04a600181288d8323942ca8b028a9317bc5e086c116650e561a585ed0e5a1c241c887eb190a35a46a8918d072a19dc2a48a9e8d7717bc3bc8bc28d230f6c2628691026e35c438986ba8f030e444578d291a9a08dc64241df83be08523bec5ed0e561bdc79c8af48d231ae4571813720562a9a1c4c6330c722ebc3fa89e300b222b21bfc727102649941bf83888ce719cc3eb87d10fb21f3a339c77d0d0e19cc3488e3d0f490b4e0be87808577131415d416b85a605ac53a478598b60b4a3c0c5ed0aa62eda24ac4950f911dfe6858101199d1df63c0877f0efa38f43c241158632088c378882e80e301b418c8071189e041e0838cc9020a305a083c107022a2fc23c1c06d00e1043e036846110760c640be8c4f182e043c682477188c21dc43c687830faa2f1465e401f80da1e343c1828100da007c3b8878d0f9e1f542f68c648f77331c0808d0285771eec15d8838907701b43d14839999604046834833863205f4111881f0f1d20be3bd881f903e043c0808bf0903f32dc0828bfa903711f475f8484903317b484f4817a3a613ec6a18ec28ce71f3c339877c902700443f947bf803e1efa0a3c01f063205f40a38c5b0eb90b4e16988068f7f13143df8d748f9309dc92c47c39b4e083a3ddcccd02023422038c7d50ec21f0c3e4878d0f9e1eec0388770902344345c7480f870612aa406c6370c7227ea405c6370c7227da404c279101215545b18e5316f50aee15d8278901309e42aa86aa8fff089c2bd47f3870649923f8c37b0afd1fbe2f685ef16691ab62cb86ac8d07417c24d44d587023af2251c4a30b1e16342c588d88947128c48185951621128e2c8859311b90aee15d84a30a92423c34144a389aa2df42518b6885771fbc2a482ba8fdf13545c547ed8b1e164c5cc43cb94ee0f2c5c384a316e103a6488890701d222b23b7c6990ede37a41f388e311dd1fae5738aef15ee38f457d41ad81260cec55389cb035a26223dbc9030f6e26b22dac5b515ed1ede5cd8b35172a34e450242b188ce086c6c882b0864f119c10d832705611aee4cc86bb1311113e71a844e8e7f1624769400190322a9455b87b70002234a0f8c73f112107a60f881e88fd313cc2e247b995fa2a941e28ae08f6b36c42db47b389f2148a3d8c137098a1ec415586bb878a2642310c83b23c10aa615487b287231aec3104109865e0e443f4898910162a540848a968f63262455389cb0fd2475a3bdc7b50f621ee42cd877a8fd32a9c54c84a9152d1e9e61481ed1a811e2680487728ef71e243d7877b0f6a347c3dc47739cfa15ea3b2c0390cd11d6601c835083ff07fc0f381ed181d07fe60381ff1a611d5634c8ed2801b004400680d08e9333dc47a41a588163dca01fc03f03490cc619880148e433b4419481af06a104de09b8a628d732b7c35c88168d77397435d42a98e421ed213cc2a904f1037659480dd13491cfe437836f11011c863d8876d18761eba360c9eb043a239235dd06315fd09e65ab8b8d095209e235cc9db15fe266402d8ad28553466415482788b6b2bfc55a899913b634e446843bf8e4216d214acf3707ce17bc303828105290d961df836506f2130a353c30520091a2e5618ab315f61d5456e466f80721aec00880d08c43405c57d41d78c3611bc07581d689633b7c258461da3120e346ed84c121c516868708e37231114ce77b8e790c39108627885a1220a1084299423b8c2a08ea30ec3d306e643822c2c7ff0272299229ec3ef0f4e0ca424f45319e92400c59044af8bee17e452d444d8bf2116476942f588ea0bd4298442f82c601ac1ea84e888333fc477c80bb018e3b7a036c06d12e10c3e3538ed2859b25ac4b6896f05e625a2101c0c90d1501b60368a2881ff1ccc39a86f50a7901b62c28635242a)) (q (ReplayFast.packedGroup 6 0xbfc40b860b060e0a841528039017e104c822927b0a1e01440e880151cb215d419e84ab225201c2080c1290c160a8415280bf019a149c0e880830aea120a07dc0fb0216040464840fb993603ec65b40d982f613a200dccab1a0e339c00d8c188107033432b400385fe0c6400181470446020c0b18f5d02620e440828caf0c623e7423c847304720362082cf9d23860e446b58305060e0bfc1528039035a35e4082834b0eb210bc1e48780820b02fc064813b01e604143d58cce835b11e4239866e82633d7418282ff035a04c431685df0bc2105c10e4131835a3d7418282ff08e604c410ec2a7036a03a20d6c2a50439058e04182ff0446051c1828027036e06b40368af90cf20e4457988d313362774278836681070bfc0a38003060a0dfc7ae8083054a06a40da843f0c623e74111831908f203640b18391195e08e607d80f5199d058e31581158bba1ffa084c0f5058d0366378877a81070c141bf8f5d05fe088c0a3800306320c1c06c863107223e7423c84730552041407a808305c9041660e8105021a44a465740d9860a0dfc7ae825105fe088c001830701b218b42ef85e10be6105415386f10212378427184a10e7a28ba084c62d0bba1ffc42f857b05b2369c2748dc9041d0366001837f1f3a3d7417f8223028e0c64182830708f211cc06c80f501061c4a083cc5b0fed020e71c86f1115e16b40158de100a21dec041822718d208e40808cfa81b3000c1bf847308f23e747ae8147060a0c1c17f87130de2088c18c912901b2045408481070ef504562d6811509b620e424d4109a2520034378822306321dec40f816309b613041d9838502110dfe17f8027036e0b841bbc06d145903a674b80e9069508767ae830505fe0ddc10e834a86ef3d7418282ff08e604ec31685dd06ee15ec6e487c286ef13a42bc8db507463f2a172cccf01f632ba16cc57b05b2369c1ef808b041d0b662bd8da70efe083a169c4731e410aee3e382a684f30d243bb41ad9dae06b418282ff069604c4153821d8fae1d620d6c147000604c415380cd019204ec29381df1b2a13420a9cedf0a45051e17f860b208a009a09dc0c90826378441f4135854e1b5426341298a5a106a083c10709be207a087c77f043103de0db8ed680070bfc18c8305060e03dc0cd82a5035206dc0da8003045a043c30581290446152409a83190f6e20bc3568a7a826b088c3408a150e5a1c1437c87530c5616d41c885f31e3a191457a4129845a10fc6cb8339082e088c23b831902fa1a0409485530cf633ea094c31905a6285439686f91eae1faa087c0f7036e218a02dca07043a2412001c10f01ee0a7c0da81b7060a0c1c17f813b0006016c74b80e986a217743ea405b8336024c3788251144a1cb437c805b1f5e038c376405b8d723c7440a89d7132a2b3c57a805b15b5000e17f830501ee06a4087813b036a06dc152819b06320c1c6cb843f082e088c0018e2108ee04d40be84c50c5617742bc81370fee0e9c6558d0702a63202001cd97082e114418c8003179232b4094846b026a13140748d7b0eaa0f2a09ac37d1dda0ee428440e9898a35ec1e5844101d104a60be867302163422074c3cb04f22024314858b0b1e1ccc35580e8821f03dc0db819b05fe0c64182830721b6128c09a8a15021e088c0948395144904a617f8307060a03dc0db8135054a06a40da90db021e088c21f834f227a365c1bf841700da0c640948e2108ee05f407982bb028d04d618280f7036e128c18390db07b606d40d482a503360bfc18c818f087e088c1c486bb0e821c146cd86eb004e289450e862b0c62177c30684510d221f0434181350359063e1a7913d1cb21f4209dc1b7021f0bfc08740f7831e03dc15385e50f0e04ec07b82a70f72178417f806d0632088c315812884a70ecc1d880851c5904ee07b82a702630a1c2f2830505fe1ffa087c60b004d03de17f83190f720b6409d80f700da043c7ae8f5f08f6093c6278d78821f1ee407b82ff142a04ec16c80ab031e0c6418283070d02088c08783390eb20de41e486490a921cac366840907d20f9c5a88b4f20d22d32087c10f031e0c1418381311c7201341d99099076104c617f87b905b204ec07b82230156063c09883ab06da0e44345909d144904c61838305021e03140c780e307620ed41298218821f1ee407b806d02760b640c782ff06320c14183810f1eba093c62787f4821f003435e847d225205f43ac84950452043c172862d01b2177c34140f782760b640c782ff060a0c1c2b880b9018a39f407b8e39009a0ddc3ea801522421d6207bc18f0f720bfc183830505b204ec2b880c501721fbc73e820f01ee1ffc3bf8dc90262004c3ac8f5d08f515c60be912908fa1af400685ad0d8a0b9411484950eb2113e27a87fe85cb0c643df413b85b21ee40c782ff06320c1418380c90e52033405f817d22520b9409d8223103e0aa209dce390e6e014424a83af00ea461419e841101b204ea172c7ef0a4d0b663dc82a1031e0c1418382ff0f760b647ae860d1ee215c400685ad05ca14142f4866907ea1bca172c495001a0b942d686c51072113a24ace390e6e0eca227c495089d20e62f187fe85b31eec3dc82ff06320c14430806d142a40141278c4f17960b643a088391b363d9454947ef9b2a1dca3ddc7b9031e0bfc18c80c90e52388406680bf0a4e) (ReplayFast.packedGroup 6 0xe0c00a81cf00f1090620f818f839e47720b1c1630212114418391cf0f5a12dc0aa4163821219b430f80e102c609040d482a50c2a1144141818f04b7039c0b9802d025d0906070861505063bf405c824105ee073c0c742418c2a089673e818f0bd2004c6ec418f9cfa00547e6857882c70eec112410985d60bfc33682410212066c022825102c5042612081a90cda042418381c5008a0a0c0c78a150d02096c2f98ed2831f04241f78241036a06a40e2866d060e0a0c409827f031e0df477d85791d7617740b2418f831e10fa120c66d038a01141208a150d0205b2087c495021d03be077801482db05b476942418cda042477e80bf019a071402282831cfa3ef412084a30511090677e80c9019a1f54120428998720a1e31487330bd61c1461e86391391096e1f7849104b642e491e425b89223c346f98424848309fc0efc1cf0a4d03be19e8fcd01dd07462578ed282130c1c08441639fb2202c76985f714f104d62e4881882130bac12882ff026a058c3368045021227f42f58c3d0e563b4c36685f716fa1f4c59f8c5f1051042609a866d008a04240b6cc3d026f17dc543413585d60bfc12881630cda05b402285eb026e1ccc7df86290b8e1cac3668134835b3ddc267417789da14d20b6d26103a219b41dd816c82c70bfc17581df035a19b4022816b187218a439986cb02c6042602286290e6617ac61e870502ee18e450489f102120bc44f141638d02128c0b1837d0d1906b617581ac847313ec2a341ad835a077e3368251008a0a0c2f581370e663efc31485c90b8e172c39586f70d9a087405581df054d08762038a4a826f1bd436587050b9e18e4405851505d204da0d6c66d0c2a01142f583bb035a18ec93081630d9e1b3439d8fbf0c5217e4479897316c9058e25186810cda087411c858f166a058c5af42398cda23940b188f0843b162c2c988e911ea058e8fc816305cd06b60d681d18cda01142f581770e663efc31486a10b92172c2fc872b0dee1b340e881df8336145453c41d19dfa02ac9308407164d05de02285eb0dea1c142e786390c6a05dc28a89ed03360b9c28541ad8cda49840b6c0450bd605b47df86290b92171c2fc872b16b62c9c37b851505d20d620b6c0450bd61ccc38286390b8e05b42f587330e0a18e402289bd136e26fc17989b88307038414182f7028a073c09e8e7d0bc602e4737416b86363c220b1c1a901c20fec8c583ac82bb02942b485d9054e177c0ae912c828f09440b1814682bf01b431d86390b8e05040af869502d605b64df81098c520df47bc80ff03360ce43768faf01c600c4084857882d7096c22a845f13e5058e92f85550a9e29e20afca010d91051e76985f70bf625fa0a0c6370c7226ea09bc6370ba2101c4f3413594ce292c3ce8c5f1001037e259828501be05b487a41318f42118c52741299492118c3cd410d88a21184085cfcb2489041e049810196b21db207dce7d092103e619d902d06bd03ce209805081831fb4487858b1209006665d8416800700643e6801900063cec431402b87a60ecc157822e803712d43a84003800600ac31585e101820a9c00d8dcb0b71007e71f8a2e80370c140158f5d01e61a24183801f05fe00647b882230632000c31585e101820a9c9088549142a06d40cd85f30c62114414b85b904e2092c00d80f906720d441bc8a25026e1f0439e874481f30ec471683b2803716dc1ee91ed1c2a0ed41978eb3026e006a079c02b0c56178406082a705fe17746f6857a81830bfc18383050056182c7ae801f00323dc411180030c62114407c8319052e078405582a501720314092812724f6077c10a806b0026060c2d58d950f6a030404986f1115e212c3b9868901e620ec55740f38a221f646918c010a56323a015c0190f9a218a00fc019228a006406482ff0219006600c802b003e000c182830701f604a48698101021603ca07dc0030056006400f82ff06320c1c0949277020205f42dc80f30496088c07d88330ebe482462d40fb82fa03ec904810682530bfc015810d804e06dc15d41098bca0a9a079c2a7050e077a00cc0031b8a00ac182830705fe0784431861f0c6218ac30685df0bc2106c15390d3044603cc00c83d30766092c715401983360c6486d8389003103ce3a18dcb0621006622885a702521bc43bc80f3194e305463e810d00321f043d440f3821203ca094cd67195a306c082c10d01e71ea424487ae8183306c6848d271a9607e400e8c830182197a015c02b00720a9400f8003060e03cc02884130c62000c00f82a5005600e443180f3a242057a028c00d0eb100ae152800301e600ac93d805081e70a9418380f30b5a007c0ef40f3854a149417f80f305a6009a079c003054a49ec18380cd017e149417f8051004e3884079883280e311447548240803f182c00182ff060a0c1c40b801f00e204143d8810b836e06d41a5835106520922038c06d189e0c6440d817d08c21dc40b58d04803f182c17f83050006205c0368c4f0632007c082807102020c1417f860b060e042c0db80268217346c40b8fe9026a0a9c12485e7051203cc93282c70f050416305837e820300bc6db90f100a1007e08080710006182c29684170906007c2dc820706c6437200fc60b020201c418382ff06320c1440b806d189e05f47f482a705121b540a08fa30f0a007a038c3050006))) (q (q (ReplayFast.packedGroup 6 0x1ee18383bb00f504261388310820f0f3c1c6407981421a2433680a1008a071450a8c391da501c6050866d0506187c5878079038a041c30d83ed183e04340848451082e11440878e8b00e104562758ee0821b186c1584109942a01140b64107821219b403c8451021a02840e28559142a2c3c0228107035206d46cb8114820f0424336807908a2043405081c50ab228545878045020e177c08ac415067217ac7c380b515dd041e33680791dfa02fc0848451021a0a0c083920a821b0384064841707e21b8a084c1c51872028450a866d161e0114769410788a219b40e78283021e3bf203cc66d020e02840e28a1500f2066c587816b008a1ba476985c90bee206453c4079838a19b477e8283060e0284022861f020e186c17181cf02d6003428292050212114403c846082132c3c50a816c820f02840e2866d008a042461c8a15161e17ac08382310db2472c85487410e5a366c37e86f9021a108429b8a96820f30e408341098cda02845878307038a285461c8045021208c436c90a90bd61d043968d9b0e0e1be4086864321aa12841b6832e821b2a7c92e8ab0821319b40e280a1008a041e50a8b0f1da5041625b846f23c903a62f587471da61b3c2e585f70439028617f81050212003c33680a1029a0562050c105022a04240da81a9001e187c0508d97029202fc20b90df090502860508c39020a0454084866d054a187c0078045239a06d414180e9090204343148733060e05f468985531932041a086c3d30dda1682082c109035206d4094866d021204340828159836a06a4141861b027a0b0c28080ed2349041608482a5001e04240d481b502b2043408a866d008a187c08282170b7e02148df4105841a47342408cb3184a04146c14129854a10fc1a7913d02510436007810d02110566739835302533b443e841158cda04240da800f021a04543b9857b0bba05ca08ac00f02120bfc7b085b8821b081c2dc410982120a8c00741098cda3bf414181150212033405f8e7d1f790426336811502120a0c18382ff1dfa028400785ad001a089c086857d1b6616da086c5ad044e48ec26a861f06363c1c75d8431238e43740868436822b19b477e8115019a04240ef866d1dfa045405f80cd014239f461c830705fe365c00a8579101e0ca420a8451008a02ac4fe86290e6619fc0b6842302510456084866d0142011461c861f239a1de419141098cda3bf4141830705fe003c07080c90172045408481810b7a44ac07483b2829339f43ea8014822b038414182f7039e39f409e410981420bfc007866d05063bf418380e1019202e408489fd187205240098503022a36cc2bc4115808a15e47d5811482930bfc3368efd01c202e41138772822b02ac09d861f1ebe18a408a8ed28277188c27241158d82196c21641099cfa09042ef923d07060e0400a81cf06360af480582128143003c050866c810704540a44047824e0852007c2eb0cda003c0848451008e020c1f68417054a0fb420b80bf019a0a0c7de84151cfa0cb40ef85048107003c04181a9036a365c0848451054a105a041c0470cda003c77e80cd03be19b40848451001e0c1c0238efd05fe033405f8159038a020c8a9813b043209dc265815482b30fbc794926503be3962094c9bf0b0a0562087c0bf019a00546c88082808f003c08484510a5d003e17582ff060e003c0e2866d008a04240238681021e066c0948a15103213b424c413186f214147dd410f8cda04240e28047239e186c007845105063bf42d6800d0a0a17a43d6807982aa10e491c404785fe19b4070810908a20a0c023861b05ee03ac03c81cf06621112023c66d008a04240078231008e066c0b140478cda0114084800f038a0c1c098823103fa2854070868108a20a0c2f58efd008e02ac11690a90db2043c2178183156a115456241838b323e2c78f410f8db242a4118868100e6043c1a581830b3234bc6c28d57191a08dc1cc88c68307060c27784ed1505043e61c8a150bd61c1439587410dfe1d4c3668dfb021e07dc12d842114bd096e2f5872b0d9a2dfc3088b6b07d628420fbcba7170a2d243279175163d060e50a85eb0db21cac7c486f70f9216642cd835f162904c60078131038a19b40b58109033601141188163a31a42a2098c66d038a05ac00780e1060e04241418efd017204c4023c1cf04560c6c023819882631a041fd801524ca0de41b68231142a01142f5872b0dee42a436c8c73213a166433b410f962e2d940fb8b3a80f30a0c05c825b054d003e17f8307026219b40848079239e0a0c08781a9036a04f42808451028a39f4144800e82630c1c336810900f2473c141810f035206d409e850108a2111c3d6410f8cda04240b18079239e114477e8307001a060c4fe87ad051203440aa84a1021e128c2f5870509321d4c1508b4102610a863d2846314a5043e01c810e851302740b041838cda3bf40848079239e11446a287ac80f301e415282a080f30a840d4819b00f219b4070830702c60424228804503060a2473e91a50faa15e41b684a313fa17ac39587410dee37ec11891cb087a3ce42458a870952296a150c66d01c23bf405c8e7d0ffe073c026c2150422013413b40798cda04242288079054a06a40708307051206a41fd87f323490a2608a825a80f319b40b1830701c20a0c77e80b91cfa09042ef92650702) (ReplayFast.packedGroup 6 0xc3a02bc0ad109e211c42682f3108900a60138013001e00a4055802b00da01e453a8985150a29844e38a51052a2a2a015c1970411004e009800303f1004e00780290156000c013801300ba110c02b8075018200aa02bc4430946039401581fd0ea9004e013800f0052015c06280b90026024403686a703bd02463eb82251b5e3c5a009c027001e024400981de8123009c863806c80af009c0078029015644a423f869300ae230c547880d01ba163c0a44057800600a4013800f0d2602ac0a0843b0eaa1a1c2c7876e804f0244014400f804e00a406f8057054a0434069800f07a604ec8748372801f034c036802901be015c152810d01921a9c007852480af00a406f80b9019203140698057050a0a940a9810905f5037e0b180d380520a9476b40a98152119422c8766815321ec22e8768805300a40134081843a230a03ac00302be36340a34043800606a2014c075054e057400181af037a010c040815908f63d7c1908ebb01520fec24d8029041a0612014c02903b604ca054cf5f08f6484400183e100da29ac46189c7151604e47ba408180860a9c0d7800302ba080c83b844f0416015c1f78edd042608342db85b901161332021c075054e066c0ae80030102080c054885701a6069454788c3150a271c0218a8a81a707d454740a980da1a6421d8eef034a0db46c6839d028218a43aa87330b1e1b6c6c940838b1e16344584081810201d4153815d0006020c23d90c706423aec10983371e31020e0408075054e3c4c7868539067217cc041836d1dde0dda041c4510006020c516843b0c521ccc35f82d10855020e0018857000610ec31487330d7e081c3ed4081854e000c0de818300ad01d60e282a702ba01d486f8003010202a4041805780da015a041c1af010501d600182a7039a057413a822701be03842af8c031c72034c74c807507aa041c0a540e181be000c04080e1015312cc21a828501510386036900501c1037e001808109ea3bbc06f8eef04ea073406b82311d46300c1d380d3151e230c134814507c2068c0f7814e8463020486340df81be3c62113c00301ae219a10ec985150a29844e382810c0a13b487b8efe842f0edc443887f08a621da109cebb22de127a106ce9f0b6d0826104920e841742bc1c342099a6a25441134207908a2154426839f105907e62dc85b7011609ca0fbc6370c7222a20fac8c30b1e077e4068a6b14a2201c53089c714ea10f42f784d6836f365c2e641b586d21e220d4d1af1e1906961be8eee831f239c2ca85891fee2c32009c01311be1634487404384d2010a0acc4f502b1061644483e083070e94907417b835e06f40fa416da0ee070a0b1c00300da47820aec0030c41056669a857a829b44bc252414b879a0eba0a4c6930e8e204436b89a50f7a2ca45988b05165903762f78bb501ba1ef2098c39b058500ae406872b00561d1a094cedf024b01c4291402b8d9a1b840928149025200ac0984149903a208479b882282632d4c79b8b7682532ca45968e55166104964f789f51e6e27fa086c0b9018a057425981251dbe139429183a3065d003e0558339001e203439586cd14a24434204400f8bde2ada001c10d00063cc4007410f8bda3902086cfe1001f003c51640e58b9e0392084c5df0bba148c91e91731cb103de18b864c80b72c3c5898b97140e20945bc805b02720dbc2e1405b80b62e5a079c4d91f9a12aa077c2290f45039631b86390ba2202c4f080f913cd025604a87ce81c320344618985150a28fc52889c7087a29ac54586050bde052a02bc8c3100e261451f8a61138e29ac02b8a8a812b2cdc5b0910d08ae2e3a03cc6390c6a284a018c48508c22fa2015c09514e9004e2ca858f1639003e18282eb001e371400787cd0025008e61c921d142a17ac31487330e6a1b2c0d2872a8027003c07081b700563bf401c80130e520c1c17f80d1012e39142904013801e004c6e2401da12600c4071806b075601d483e4013801e06dc0158efd0c3e011400980e105fe0a0c115801d01720cfc01c8edf2496005200ec33f036e3bf401c86150e520c1c3b280d10a4e01e40db8729071e141c0f08481239a34ac6a98185003a082c7408d5f0046322200ec1b71a56141c0f0829704323094757801d1a2503860078dc5001e06dc0158efd01c2032401c8d1681c3003c0db802b1dfa0c1c4bc800f036e00ac77e8039017e028676f852080f3178c0b0874d090900fe0a08ed2803b07e400e803e80e336447fa40619dae01b2015c06d002703dc007c2eb05fe0284336800f00e200ac03c80e1017e033403083070c360a0c072801301dd039630d8283031e0052070c72701c10186183861b050631bc24e850d20d601dc86e8181075e0eac71c8061067a00548d282ee80f3003c33680a100e200ac03c830707a60a0c10480e5021203cc00685ad0262187203cc307005601c4050866d00f2206c072c61b0506043477e80e1021206d47e78d9101c9043600685ad00a204c4144909300620342084c61b050603847e782b281c33bf428691a480f300ac336816b0cda0a0c050807100560bdc0e7813101c2186c0078c6f20d63a5c0c083aa8057003c038866d00560c1c03c8451021a3bdc12c810902f50436228915301921592077c0cd017e03ba015c00f00e219b430f807908a23d7c77b91cf02ea05e4070806b0055)) (q (ReplayFast.packedGroup 6 0x4007802b001a31bc07582f7183e0a0c30a80030df63dbc03b81e503260fd42bd906b06aa01641eb82b280b3000c00780010056307c17b8c6f0df63fcc14180eb0c2a079477e83051ede064c2bd83f520d61d341aa80ab07ca002c039854116562c3c22189f900ea016402d8b8f0e5a2cf488988ea80eb27e405e80e880d720b42c48852805700348ca8305038a003c141802b035e06f430a8001000638a40b9856c80bb17e45ba402b8002000c15a802a80af18a476987330b12014636586e48057003c77e80b901920d6c30a828300a200ac1158edf0332107a028c00f0c2a0a0c094400d801a0712009c0d31df900360078283001a0b7418281c500a2015c007800d03aa004c14181bd0d8d015e001805100d6070c00780010c2a05cc0068c750026017413a83bb0336015c6018cbb1815015e34086a9042e215c05e8ed3026a015a035c00f0506003465d8f4680bb000c064888500ba3c32009c051054a0144009802d001e000430a8fd50c96327c097812b09b602b2009c013054a0142009c00d001e000402882830c2a05cc03581c509e6004c28f406b801e00041418051001a18540b9853f0bc613fc212841a80a30004006800f1dfa0324141835b01720c140e286151e8e13cc09280e504562e84363400d801a003c00180010df60bdc1aa81c4801b071400680031c52003c00080399dfa0d6c05c80a0801b000c0078001060a09d430a82830586003408c834c801b0714007800105063bf430a8173035e06f400680319dbe107a006c00f0506185400081731dfa00340098efd037a06bc0018edf08d9004e28e8070801b0714001800f00023bf4182816d0c2a16a2000c001001a003c00981c50c2a0a0c279878b0cd21d940de852280270714007800d00020a0c7a3870f01ed0036001800d1c52004c006800301ee16b40ec401380060034000800f05063ef40c981d8801b003415281c50026003400780010c2a0a0c16180ed01a200e429240138026071200bc0171059004e007800d00020a0c2e98fbc801b071407b800f0002185414182c301da1572000c2ff00020a9400680010006004c2d6807d232a076200ec847109e1d8c42282470fb5004e000800f05060074213801303aa09fa00ec001001e1854001801303b2387c20887b30389004e00782830c2a000405f920a801b00041528305001e1854000803100d6022c0518283012a02ac00680030d2611fc3408275003a1a0405e80131da6172c2fc8b8f1485007642b807901be01d441e819d01023472006c00f07760004007808b05061854018806b012a028c0068dd90bd2014400e4095801a13ec362905c80fb003c03e800081170c14045806b00620004055800304ea48ec6d391d311b6025423f869318d620b407080de812b003c141806b0116369c8e98001247600c400680ab00060eec6ec8f4713f2236c13a80e310ae47f404a8a8f1516155c06040e3817a005c41680e185b61daa051c4f30eca148a045c00f00d60004141839b21dd01f630a8283026101ae00080310b5a000c0ec80010006003c30a828300d6027404b81e480d7003c30a8283241500c60e2800f0062000405f828300fa01ac2138daf000202fc0078283006201f40358f4708223f9203ed2310d86062a035c001019a02fc0078615050601ac07d80f280d7000405f800f0c2a0a0c03585e907e236bc000800f0506185403585e90656148a035c00f00d6000203dc0031d1101ae00185c48063003c1418001081e033405f814d0002000c05f800f01e2103c30a828303c9000617f8305020e022c00085e301c2003c018857b00f601f47e0836524e900c60e280010bc6148421a80010bc6041c29081bd02120434349800f0116038430a87c5014e028c018806b22a2192a018c003001e09d428f817d1112000c7ed803101c601143b0410d820e022c20e834303890426000808b020e055425c80e10bc615ec92483cd02963b2c2744107838a0004083800f01ee06f42f1861505063aac28f410780020fc41f98daf01ed038e6af8d531912222411a87de8117071400080f70d1e120203ec1c5000203dc0078615035e178c141800303b20442000c1c5001e0a0c30a85e900063d1c27c81d90272003c14186150bd2041c20b8693060a13d47a3800301ee14740de81090126210c08680e304e601f404583b30cca000405e81d081c705f42df80e303d21fda09cc107001e0a0c30a85e909f23d1c001841703b213d400783bb13f21854182800301ee04248e6810d17fe0f6403b410d84ea19e48ec8c251a7e357c0e892068213000c02a4107801e0a0c30a85e901ee147412f40f79dfa003a070c30505fe003c30a82831b4e03842f1811081cb3f042498ec281c318548c5400f85fe003a06fc90d11ee1ad447540dd81022a3a069c0b9018a0052060ca3f0a76294202cc877106e1f7443781f1111a016419d8c86815b1234261409181222c1c2ca88e88123163c2c688d4801f0c1c007861301ed020613488c280eb2cdc4128b6104f61f3a007cc2d001d01b60ce881880bb13cc13c849080af220c226887c801f0c14007402986760632007c1c5001e0a7c3e340278652082a009c0bd0c7218d428589ec801f003c0018013004e00a402b844314fe215c4e38a510c72020202bc06d032e07f4056805708020b4421182cd0c72) (ReplayFast.packedGroup 6 0x2646c780bd1dae034453480e481a3187c030801f00fa026478b80308133018400f807d002602f423a80991dae1b44078823b0bd60394068872d0e821c0c6cd80e081e319c418540e5895e3b4c068c61f0cca19c406887ca8133007c23a80610476004c030801f00fa149404c830106920d0476b866514d212bc05e85eb1da61cb43a087031b360384890862681c312bc30f87cb23ea422406fc421144d026676b809880630a2c01840a186920d0420684130c2a22ac2f48edf1cde051425f8e2680630fbc8488491228e00c427b8349014502661a48099014103462c38a1a81473ca47868d190905026609f853c80fb11ac06840799846028a011c58d146a37c451c401f80c2004c05e8ed700fa007c03c921d013a12bc7698023077629a203cced7003e027403e80bd243a026200fc01300fa12bc76b801f017a187c33887cb00f218d476980cd8b0e42c204ec09d0eae2a2204ec58d0b0628ea04ccc3d026e0c8a013c5eb004e1ccc31485c722e1009e365802680fb001c00f406b94be163451940578e2224da00fc01f00a3004c80840239da618a431a873312621b2c4018e3b0dc9007e00f8ed70026018405e861f0046236c02b8b2500d61a5c23d84af1da618a431a8bbd0e6624c414d805080d729a476985f7144d015e1dd874d14d212bc90e80568047007c76b80bd0c3e01ac02c8f5f08f612bc0118bcd1da5008e00980bd0c521ccc36585250672008a02cc0610c2a004c05e861f01d631bc02c805f217e45843e580df0c6a148c19c871e80d73b5c00f80610c2a004c05e83bb17fe041402c805f00f212bc5348ed280bf437404e40598026226416b807724f601aa011c8e7113233dc70187fc803f3b5c05e801f164a008c46d8c3d026e0332011c0bd00263b5c00f8b250046254402f8c390c521ccc04c8d170a4a00bc10a825d00b1017e03080eb003e3b5c2928059802602f430f833900be016484480e11f6601f439940599a2e00bc04e83ff0255007e011830d1dae018405e805911b6039430d80eb02ce2e0c07883910c4a236c2f5801e81e32e0c76985f5145d0166292801300be018401180f112a202f402c8d17005e085412e812f0256137c2db405986720162078c0910a41039690e8c39019b236c19140998c3e42fc8b0908900fa18cc1b840238a4a3b5c0098061017a17ac19c805f22e637bc06688db004603ac77a82550516026450a84511da61cac61e85cb0d9a101452940e18c3e42fc8b090890c661c7a066c0e50026017c030861f01c2345c04e802f04e205fc06640e181ca0ce400980bd0c3e03848b9806103b2478a072cdef22e6004c02f833900c202f4072802301d611bc12a809881d303ac237812e81cb14842f285dd1d5600bc072821924864372072c52100c2024419c8013017a016690e805881c7112c2bc40e19ebe016203cd16108aa47d2011d21d187218a439986cb00f2174401140598c3e45848fa80592111037e2f1866081bb49147898f2906521362068c3ed1dce150c6aa83410829033e5718459159103360998bf9025503061468ba080fb17ac44c82d700f902b62918d990bc6179408d81e48147346c63683ed08ce0ab40b080ce813b086468b802f0a490266075812f243200bc8fb409585fa1482048c0eb08de0262045c5eb0bea38fa040c081113616544a440818b1a163c44a407d80fa1dd441a407d8c761b9c2b5405791b63b4a011ced30122015c67b8023161501e62028091187a294a02bc58f081633dc3f080398166225a013c6750e09008e04885950e91004e18283071fd2004a00bc1d50636324a009c2ff004a00e429280790dd2005c0128ed700e6004c2fa80790c3e02f47d987330d96008c19f834700fa034404e816121be1212011c61f0002285419c80031bde009c01183f524c9008e769818f11ce3fdc46b858711f5005e0128ed700e6004c2fa861f000228540018fdb00f202f424091cd00460d1c03e80d1012e02ac001801702fa08a402b876a80fb3bf401240138102004a00bc3d31dee03646fc83108027009400b852300fa13e427b801280fb01e437480bd002e0b8403e401785fe005c76b8339004a187c0008079017a02540518efd06b602b4060816b1ebe0f4c04540c1817a009403c83391dae000c04a80a31dfa02b48b986fb243902b605580030c3e00042d885eb1f661ccc3658705081620c42c48874814702f403c80250c3e3b5c00b802300fa11448e687ad1bc614ca03ec61f0002000c04a85f50b6201f4769402392f23bf200bc2ff00f2000c30f85ab1dae0ce40128001017a08b400b833f01463bf437d80ab0045028e03c80950c3e14842f18025017a028c22891cd02c21512051c0030c3e00042d885eb1f661ccc0358704812b187c000800310d1005e13a8fa3002d022e0008451011605ac7af408b82763bdc217817904660eba040c2db0f3e1e7424787a080f301e46cc80cd017e054a03cc2ff00f2009430c84f30e520a0c17d8efc80f300941a080790c6615bc39485eb1dae3bf426c808105b61e5c3c8879f0a6e1e72040c633000617ac2b9407d800601aa03cc0250ade01ce30f8001000601cc42c407586920d0425840738c3e000416d87a4804b0bfc030802480b7116c58c4059a0a212ea015cdc70af1003e43c819d11d9003606e885680030c1c17f800d232a)))) (q (q (q (ReplayFast.packedGroup 6 0x18cc31b8a6c81cb4754149405f80be0392078cfb30e721c0c2fa84ed0e2a166c130853481c3141c0e2401b87a6006c870406d8b2601b2059c1e719f102b62f687051366044c0cf81f681170df412440878a0e190203dce8b2109014e0e78e1a800b007c0028a2480931bd438c906c805f290451c8a3d0c66162c2cd808b04ae0ae2012c7f91462248c519843d01660992002c0051435003e0248fb2800b001401280450c3e014c0178003000215bc182807b03fa16440788c3d001e3f6203dc2ff0c3e00040b5402f805e00142c88025008a30f403d8d8e80fb24ac226892680f71644012805300f63b9c250872f061a478c8f3854306ae17ac2c886330e0a1bfc0e5407b800a00942c88045164a30f2029c0050b220094022901100060a0c0398633187a16442f5872b0dee114402287ad00f602a416d80530f3101ee1f68fbd082a13ac5f64053889a1e52002c005005f007c0298a2e8057185432584b900ed00a600180450e8a16442f580f108aa249c3fe80e114b500762b3875c800b00940228591000a0a0c00e86330bd61cac37b8029187a114417f801f023500a610d81151f79007601280051dfa18cc2c885eb0e561bdc017801d06b602e403e86330b2217ac39586cd0dee011477e80ab060a0bfc0018029045602b40e4843d00f600ac4598feb149901ee429925d108d00760018025008a007416d879f24ba1e4a00ec025008a007c42984ef003900be002802505fe3bf4141863f005e0d6c05c807b0a62005c00a83351d8501ee0128005005e01f40228305000600a631985910bd61cac37b80291166211c77f8a4a805f1644082802480570cec2044005a3ce16442f58025008a30f42288005003e00ac808802f219a0494186872f094214a450f9095144100be02285910c6617ac39586f706020462015c5910bd600940228c3d08a204a4002c0250b22001402286330bd61cac37b802b00f600bc61e828b021204441458045187a3bd4186872f0942114487283f70cba36e4270407b8c3e458492e87ca805f009402280050c6616442f5872b0dee00ac0228c3d08a218fc90e80eb247e1e340438f8c8057160492e802e800b479c012800500560c04808807b003e18640e98125047101ee31985910bd61cac37b8045023100168f3802500560c041458591004a011461e8005020e042403d402b8b2217ac0128045187a11440158129803e404408d8125864e150a08dc10b0c661fdc4da8a1f07d6288208cca27124220ac457402b804a041c2c88045187a114431f811103ae48fc2f385e500564862014c6330b2217ac39586cd00521a92088c591021b487461e407b8c6617ac03d88b3005222f2084c1d31c36487203dc6330b2217ac395869d0212067c03d85d7103104264928029125d01ee31980b300f6292a083c591020b01143748c3c800b18cc2c885eb0e561bdc02287fb0fce1f7c19d800481f718540e98238804b03ec01290b481f7000c64540f989da1bdc38090791e7103de37c902881e7067c7ec40e189da00a405980e081e30cec0134051987a0144013874480bf3f6461e819f00bd03964a9894f05e6252a071c463187903862e880f881bf02141ef408f8e5e023c61e407d80fa0c92028c50700a101ae27f806a818300441fc40619c1a018205ec0030df502b627f80c0813b14043f8409987e2158203ec74f000101ee2a5872280f301ec742406b8522087a030d1970c2d017e47f88e105e623b2028c33b0e89007e7f4801e8047020c460401f803e0c24011402fa0fe24c2011c051005e007c05e8e0d018612bc01182e11e1a10743328a692245008e017801f1c1a008c01a8d8e804700bc00f8e0d095e02f4011866500b30c0c3318ed28047017c02c802f003e383403080bd060600d401180c320ee0d2445584f50c2a17a403c81cf089d008e257802280bf00bc00f8e0d002602f430f8ed70f9618d401a80ac80b300bc00f8e0d095e018405e861f006a01bc1818d8f00d6017a018c5dd02e63b7a017c525003e0c240098ed70cca0ce400f8061017a01640178303164a198c76985f7004e292a017c031243a40440ba802e80bf198c06640318606198c3328339006205d40e8802fa2e611bc075911b025a00bc328889c80b33b5c00f8013017a187c037830300fa0264637805900be0b5204ccb250cc619940e8407d80263b5c00f80610c3e01bc30a8665067202f45ff805f22c21d3490e802680631604018802680f3185415f80e31d6101ae27a8615241e19342bc864b062a112c93f401f8026007c80840318c3e3fec040858d2105007e00f8061017a187c04c80791dae0274035807d095e00c433186de806318541458315204a0b040188b6680d702f403e84af1b1e0342011c287095e363c31487311b3601ac5178023145501e604c801f08ea3b5c03c80dd81ba1b4404e85eb0e5a1c245158a291436289c4d08a2080f3018426980991dae004c030801f00f202f407080df014318cc05040df813a12bc2f5872d0e821c0c6cd8a2f143e037c51440e1813201840098ed7013a007c03c84af017a03467698c3d014318d45464099803e018400980bd00fa12bc04c8d8f01a23b5c07080a114d202b433880cd8cca3b4a056c61f0f9647d485f80cd0899028630a80dd01e20c2c05080ac81c3363c50a80e481a3004c00f806100fa) (ReplayFast.packedGroup 6 0x141898078801700a402483070c3e000400c8021008a141c005803d008e164c38e8251116622d446287df01160bfc1f38455116e229c31484a90bfd011e014800b00924874023403d80920a0c30f8001004201140fe86290e661cc43658d9b0da6011c2c988b3117222d44628f37094e0f9c01e80ab07c610a4153816901b608fa023c0450042011c457819d1fb1011e30f800100063b4c61e863905fe2102005c0290092187c00080030032008402285070ade0bfc064819b008e11d405883c113fa002c0da90df0d020182023c029019200842b7819b0092187c0008045009e3f64067863300c100a60148507038a0084022921d231e01443994043987a28ba01ec0450c8e129c18691ad00b900a68f3803d00860064010802908ea0f4c77b90e102f208cc11740298042013c01484af008a363c31487330042010c2f680ff0672011c078804d89a60c2a023cd8f005212bc01e80190042011430f85071e1a031c02680470336071c6d2818906d628a2026c1cf0146060490140479e52011c78640298042010c00c80450bda18640e982ed02e63e04014806908a2463c399871d01e100f68f380210032019423a83c1039e00f403e804d0336023403d84750782073c146861505860f34035408d804208840228507083a0ce40e2810680fb073c01082f5009a066c03dca2f143e28ac4858a2680d711d408b84e880cb0114035802100c901ae6c780210086006402285070c32074c0b9806904a201ec079804500d601f203dc8b5117222dc31b844c80d70414923811280d30fbc0978069214a30dc68c406987de04bc1ae828b0a61010e8f38019006a0084022804300cb013c6c784af0c521ccc37a811880a322bc0498b58808718640e983a9071605cc27f80ca8033006402280210846141c90e8051143500660108507003211d402180030ade03248d7841c8087008400c8035000a11d4283807b082a10741f88d19030e06246178117006a11d42838021000a01ec794841d03360c2c21180450086050c88a830d062a0414047877c8087008401a830b0516141c00281c10336108c23a80450c32074c877924704c604146ef8339083a045c05740198042011430f850700320004024856f05fe03240cd804313fa108c030ced3234e377a00cc0450032046c02284af1b1e00840618303084601aa00cc04523ce363c03080210c32074c7c08665024a001418180c303a6465410a80190242494a030d1e700420114034806501860c0c04680610672363c28384a3013a172428986f90e7207148c7409d80420114034806501860c0c04680610a0e0ce46c784a3175101860e986190186018420e85e71b4211a4090867d0322083a046cd8f0a0e128c257806b8c521ccc0568f0d06722ea2032cd8f008a0422024c61f00020502010c305004100a630c802880430084808403d8c3211d4014c3930a7e07541e04021a3ce00a4010826d0c32074c0b9821103621692010c0290c32074c0b9803d01fa0084099403d861200f401481d30c3201140248065011a08e409a40658092038403540498252045201ec02903a603840984029800e479c338830923ce00a42578045007a4874070918f0e661ce437a87030cb201240cd8a2b145e289c2cd81770d6e41b2024ca2b1e3a289a01ec049036200f2024c09d00ca11d404c86271156073c0d381a10422085413380a1067228ac513839100920e5a050c4150bb61072032c6150c9612e40324029800a069c0d880a10a0e071401440a1800a066c1fe809d008a17b423a8d97036e189c20a80bb06723964196851b0df21bdc06e810b03d60284395410b8bda141c08581050e590376002861505f60a2c06e82430afd0276003809c8267386c09b8214824b066c7ec409d813a479a084c19b027502761848671013a12bc0fe80450c3e18a439986cb021217b4382847b17990276184809c81e30414382409d8ce2363c25780450c521ccc37a811b013a0a340e781a702a2084410a8a2918e60ce41268252813b0114070811b0c3e0c046c784af013a00f4099837901460ce48938125151a2a240788a82824b3b042ee812482670114070811b013a00f46c781050266365c1808ffd1a32051400a409d808a046c30f83011b1e12bc31487330dea066c6d2809d06f2028c19c851b0a2e162c27584ed1d822e7204ec0451b1e038408d8301020a04cc0d88d97013a008468c8145828a05c201ec04b007902a605482db22aa1e620a0c5f5217504fe30d846f01d6368422484b7086504ee1fe8fd88273011461e4135a43a463c39985ed078640fc068408d8cce01961e6807704d601940464115808a00140cd921d022901ae23a809903a618640b98393004204d418d828b00d60e842f44137809622aa09ac1d31c96324c14683d0826301146c783010262198c099c5ed231e0f0c72741318c3208e2097c3ef06f230dc68c84bc825301141fe80e100d211d400281b1034e066c0e9861902e6011428380211b2e105485283390216041a034c00503360ff46c78fd8807b01a4063834500790496092828f01ce0592092cffd0029027604e833d06f609141d8411b9b1e00140cd8115895a3f62088c31b04a904262c58933005f201452f86af149d00a6002819b008a141c01781090c6600a2084c3fd005e20646ef84ed0676292a083cddf020b)) (q (ReplayFast.packedGroup 6 0x16002806a8037047c0ec9252802b04ac0169252800f178c27b8006801f00540ec8172800f186c45584fd002900160028007000a19c400d8077000a01940d9800f003e106490e8041095e01140108a5d004a297a010c00500ca06cc0208077001e007c20c801b004248742578a2b0366007c20c8045008218a439986cb0046134c18486631da6160c4988a4d0d5e200a011c6290e661b2c5298a8719ee0ce403e8a8c8043487425780450c7e008452e8a5f0b060342010ca2b008a3ecc39986cb0c66007c2f58021149633dc8fc83e70672148c2758725053224ba010c0451f661ce432c87330d96287467b8339035a28a2007c00f008e01da007c02114be008c02280211e62003c7af800500ca01043ad8a5d095e009631a870c804700847988a60804328ac798800f1ebe008400280650eb601142fc80930e1a28a2010cf31001e3d7c0028065008206cc3ad8021173e2cf44af86350b06010a010cf5f0c06008429184eb208e024c4a28ab715f2160c01e40219ebe0ce455b8af907ce160c029401b800a1d6c032400f9e62001403280770366106400f8a2c801719ac2f440058016013c02e8077001e11bc00280790d463fa403d400580ee003c027846f00ba187c005813f00421d34060800500de2892002c02901d611bc00d8005004a15da010c04f001e01dc075846f00460084011804f00ee003c075846f00ba00140148577027e019a012c0910095008e027800f00ee04fc23780c100ca0244031400f80ba479c027800f00ee0174032809b0076448486f801f03720c7c01190c70cc9008e90e84af008a30f4529802700e60342007c023001e020c329400f809e00941dd8065228601740278077001e00d490e8045060612bc01f402580ca0174011801f009e01dc0078035243a01140129143095e01640d581b907f613d407285790706125c78088ab22d1009690e918f0e6617ac078402380ba013c03b8065001e00d4022914300460eec015867914d212bc36e402380ca008c01281a50cf10096011805d009e01dc032800f006a4874022918f0e661b2c50e867914aa01cc202402380ba013c03b8065001e00d490e9143008a12bc01181a501a1008e02284af020a3b4a007c06500ee0174022804f001e00140dc81ab063e00bc30a8039009a199407d84af00461654012404da43a0114026805701263b4c2fc893c80af295451086371da6146484b404d948a18dc1994039850a029420f402fa43a463c39986cb00720204041802e807317ac61e870514a6015c285400f80ca01dc02e8045009e450c2578069243a01348c787330d96287400788c50072163c01789628073034476981a50209003e90e810d1456463c39986db0b1e19e427a81a50af222dc1b683e9001e122c03884a9007101a623a806880f703ac04a40718fc61f8425487e480cf0244060804a804305d488d812d09ce0082025c11d01d611bc1ba80e9009600542ea844480c700a408e846f00c647ac88d817506e9018e0258562805705d41dd83030c2a00ac27a87d700c60f540338e19115601c42f480a7016d01de798916a809f013c035cf3123f5013e511805d008a3cc4045806b00f631bc02790dd00ee07140b785bf012645ac4578a271452022404285f70b12448c88d407b811601ac032807b00ba465425780450126363c457873f145101ae02e808d00ca01ac51385f7145622bc2c78093008a17ac3828ed30e3211445928069143616741b0408d81161854032914100ba12bc02280931456363c82188ae81170174032808b0c5e05bc0228f3122d622bc51381030bee2c9487580d0811728bc02e8065008a00ec50f8a270b46367203ec6290e7219640d6406b9e6201ac8b5407b8c2a1934907864b1dde0c548c583bd0926130a03cc84f05ae24b201dc619228218647f78fe9227e00ec0df407386723a8a035cfe903a606e42e040698132062c32a923080cb002c51240118b1e3dfc8be4009801200440768dea80c3079c6b0405f849e358a02ecf311459016e0e28a2e80a3162c028405381263df2028c5570bfa166c07c871b0b6607cc059404f83a60d8c7e090dd078e16ec04286b0808f183c516404387ce14641848826807b0f9c87f84dc8043048c06f84e880173cc40058a2c80333ab477e400b804201140058019000601cc02182db105a164c01e80e3108d00f600c800300860b6c01e8283008a011c30d83ed18da346c10d80bf0672056c05a8852808f008400c800300860b6c4168593001601cc2fa8633008a212422e8ed28087002c3c7403d80160064039863300060084022803d00861ccc7d980470f5a1dac3b183ed0b26067440c84eb2409011e16d84651099010e2f6810105b64444416403d8016006403986330006008402285ed01523ecc399873b0dde00f400e9111116a22e402d876a807b0c1c00cd0110017002c30f801900020c9200cd1e7007a008400580450bda00640eb813f0e9a041400d82210e5a1be408c401b88de006a00cc021009e002c28380210032011459281c5008500f68f380210846141c00580eb008a00a401e80050336071c7ec8451062500f600580eb007a11bc3c6817509ce01da01ec0210846141c0058019008a2c9401e80e100bd00f60108423027100a61468052803300646118685051a075470d401987da11ac70680eb0c36) (ReplayFast.packedGroup 5 0x17b402885570c02289c18288af033a09a40058599145213ec003400d94560adc000800301ae28b442185af0026114423b8471143a287c2f78607001a182c513400d8006210c134858f001a288c00080d7145a154400a8a2f0c1200442cb8e0120ae28a42508eef077e45741e284c3062e00cc50d40118006210c0498010802b000c42185510c7e166c00540138002000c06b8a2d1086373c51786011b9a289c2cd8551001728bc00188430002002c38b8d9b10a21912006c0010006035c51688431e7616ba005c58f22f900260f782051809001e2c788fd1b4500168f0800319510006000800b000a0b7c03240018016186c0028007017a0bdc07582ff1ee2387c0008110800f00140058065001200340018037000d0026002800b00ca003417f8f310002186c29280090a8a01d406a4007835e001c359400d8506000c15381af037a001c09e400b800a003c0068005050601947a3800b05fe005a005c005001a1864032800b00260a0c0698d91054a1492005c00d0c3200143158001001a1864032800505060a9c27982ff035e0c6c00580248027003430c862b003d003e7f08000801b0014183800d000a0a94006800500ca003c7988003002600540628d16802b1fa44bc85228027000c2b78020801f0014032800d1e62003c05c87c4801f1ca4009830500061fa42918fdb068e120400d8019012e003c1e98ef701b23abc188400f82fa03ba006c00500ca0c1414182a71e620054011800d001e06bc0de831f145a011490e8a1b012622bc2ca801c801f0a0c15380030642039c3e2400d80ca001414182a7035e06f400a8023063e0c1417f8f310002000c228800d21be003c0228049218e2854066400f863e0be452881d91e06431c0188b1b1e32147c19c8def24ca442a006c01500461144032800505060a9c0d781bd063e0c1417f8f310002000c00790c7142a236c00680450039003e03280050506008c79880030002114415381af037a0c1417f855f0f8a003c2ef8027001a285402286790039003613a800d23b2017a013c1a50289008e798801f800a000c010401ba39a09d400691d91abd005600f800500ca3cc4000801b002a0a0c15381bd00060c840738edf1b5e147c0008f5f037a0c14390833f1dde008c0228a2c804b055c28f4023945e199461e8a2c803f00140328f310002006c00a847a803b0124769401585060a9c0de81af05fe000c6cb9077082e00540738dae803700140328f3100361a4c23f828302fa0a9c0d782ff0002000c02a81d9003e07fc125831b058a0af404f801d100d00860dd8a2c803f05f45f18857008a344a00dc28302f60a9a00ac01b0029))) (q (q (ReplayFast.packedGroup 4 0x3a62004c60b0026003c0f0800103ba007417f822300110076007855a8027009c4904005804e2484002801905a228b2002c00f000a00747b88025145e488c5114005803a006416882cf03c200040028cc30f32182c3158fe103ba0c142ee860d0f4a147c3ca8fdb094e004c90980f5063a1324155402583c2000430581dd004a0ee42db402785920062012c02703de078c0128d2c804f35040fd8205040234546048dcb1a6500963d38d411b960182011c001010d0086276854d00d9001600080048013002460d81ed1a75005e512800b8042002c0038017003a00044c8862b0c623f848a28f710bba11444ce898b143e381c243851e8043001c00e8021001618ac3188fe10bba1834228851f143e0ce467b86cb145e381c511402180160b2c00fc78f228a287200ec26f0b6d003600688668037002c49a4019800225c200bc0010b5e210c0018194802b02142df401383ba300a008c003001b000406b4007800228ac0038921001625c4165878f001a28947b88a1f0b16002c000897105961e3c79d8a231fc228bc30085f1094e167c3a5400d9242002c000897105961e3c79d8a230592210c7f08a2f0c0217c47b88a1f094e0034513859b0e96163c2c1823c801b2484305800b80021a6a003c00112e2000c5158093108600340e28a2500b6) (ReplayFast.packedGroup 2 0x210a005c60b00030004512802300150006000800b001a141c03f800e801b0044005c005001a000c00d40098012000c0058920801f005c48a400990860016003801905a228b4009800f000a0064167860b00121e6c3d2879d0bda0c143b5859301ee3bfa004c01303c218ac2f086310012049c1538dcb002a)) (q (ReplayFast.packedGroup 1 0x210a000c001012622bc0048a250bda13b42c98003124218f43a0819f0d3e043c798897104fa1c2c165829d0806007a001c009144a22bc04980030042) (ReplayFast.packedGroup 0 0xb144e001c00080050ce2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26788 : (runProg 6 (evenMask 217) (s26788,get4 s26788 0) p26788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h32 h36 h46 h64 h79 h94 h96 h100 h116 h119
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s26788 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4986 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z988 28),Z5572,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z365 71),Z5170,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5642 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u100 100),Z7006,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3454⟩,⟨⟨(R u28 Z552 28),Z5299,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5707 u36 36) u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2550 121),(R Z7442 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5439 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7810 u116 116),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5027,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),Z1056,Z1056⟩,⟨Z2194,Z6858,Z2194,Z2194⟩,Z3079⟩,⟨⟨(R u65 Z427 65),Z5211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1320 94),(R (R Z5659 u36 36) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2401,(R Z7105 u116 116),Z2401,Z2401⟩,Z3574⟩,⟨⟨Z581,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z581,Z581⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7531,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3831⟩,⟨⟨Z885,Z5460,Z885,Z885⟩,⟨(R Z1949 u46 46),Z5866,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2836,(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z5114,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u94 Z1104 94),(R (R Z5607 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2234,Z6896,Z2234,Z2234⟩,Z3231⟩,⟨⟨Z478,(R (R Z5244 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1390 u92 92),(R (R Z5675 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2444,Z7224,Z2444,Z2444⟩,Z3675⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5358 u36 36) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1746,Z5783,Z1746,Z1746⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7630 u116 116),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3873⟩,⟨⟨Z912,(R (R Z5516 u32 32) u96 96),Z912,Z912⟩,⟨(R Z2024 u119 119),Z6457,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u57 Z2933 57),Z4869⟩⟩,⟨⟨⟨Z286,(R (R Z5133 u36 36) u100 100),Z286,Z286⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5623 u32 32) u96 96),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2255,(R Z6930 u116 116),Z2255,Z2255⟩,Z3353⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5267,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1447,(R (R Z5691 u36 36) u100 100),Z1447,Z1447⟩,⟨(R (R Z2501 u110 110) u128 128),Z7349,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3739⟩,⟨⟨(R u94 Z681 94),Z5412,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1805,Z5805,Z1805,Z1805⟩,⟨(R Z2691 u36 36),(R Z7730 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4749⟩,⟨⟨Z970,Z5534,Z970,Z970⟩,⟨(R Z2081 u100 100),Z6733,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2957 121),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4990 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5576,Z999,Z999⟩,⟨(R Z2161 u46 46),Z6815,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z369 71),Z5178,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R Z5647 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z7032 u116 116),Z2310,Z2310⟩,Z3470⟩,⟨⟨Z557,Z5305,Z557,Z557⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5717,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2561,(R Z7459 u116 116),Z2561,Z2561⟩,Z3800⟩,⟨⟨(R u65 Z843 65),(R (R Z5443 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u69 69),Z5842,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2781 62),(R Z7849 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4814 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2212,(R Z6881 u116 116),Z2212,Z2212⟩,(R Z3092 u64 64)⟩,⟨⟨Z436,Z5227,Z436,Z436⟩,⟨Z1341,(R (R Z5663 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2413,Z7141,Z2413,Z2413⟩,Z3594⟩,⟨⟨Z590,(R (R Z5344 u32 32) u96 96),Z590,Z590⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2618,(R Z7538 u119 119),Z2618,Z2618⟩,Z3839⟩,⟨⟨Z892,Z5480,Z892,Z892⟩,⟨Z1963,Z5871,Z1963,Z1963⟩,Z2879,(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R Z5118 u32 32) u96 96),Z179,Z179⟩,⟨(R u94 Z1113 94),(R (R Z5611 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2238,(R Z6900 u119 119),Z2238,Z2238⟩,(R Z3235 u64 64)⟩,⟨⟨Z482,(R (R Z5248 u36 36) u100 100),Z482,Z482⟩,⟨(R u28 Z1396 28),(R (R Z5679 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2452 u79 79),Z7261,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3707⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5370,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1758,Z5787,Z1758,Z1758⟩,⟨Z2667,Z7656,Z2667,Z2667⟩,Z3877⟩,⟨⟨Z916,(R (R Z5520 u32 32) u96 96),Z916,Z916⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z6595 u116 116),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,(R u57 Z2939 57),Z4881⟩⟩,⟨⟨⟨Z292,(R (R Z5137 u36 36) u100 100),Z292,Z292⟩,⟨Z1195,(R (R Z5628 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2271,Z6950,Z2271,Z2271⟩,Z3373⟩,⟨⟨Z523,Z5274,Z523,Z523⟩,⟨(R Z1469 u30 30),(R (R Z5695 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7375 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3757⟩,⟨⟨Z758,Z5420,Z758,Z758⟩,⟨(R (R Z1815 u67 67) u100 100),Z5810,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2726,(R Z7775 u119 119),Z2726,Z2726⟩,Z4761⟩,⟨⟨Z976,Z5544,Z976,Z976⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4940 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4995 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5581,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2171,(R Z6837 u116 116),Z2171,Z2171⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z389 1),Z5188,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5651 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u46 46),Z7044,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3489⟩,⟨⟨Z564,Z5311,Z564,Z564⟩,⟨(R u23 Z1568 23),Z5740,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2576,Z7483,Z2576,Z2576⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R (R Z5447 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,(R u62 Z2789 62),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5063,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5598 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2222,Z6887,Z2222,Z2222⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z456,(R (R Z5236 u32 32) u96 96),Z456,Z456⟩,⟨Z1367,(R (R Z5667 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2429,Z7167,Z2429,Z2429⟩,Z3613⟩,⟨⟨(R Z597 u92 92),(R (R Z5348 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7584,Z2632,Z2632⟩,Z3858⟩,⟨⟨Z902,Z5501,Z902,Z902⟩,⟨(R (R Z1975 u110 110) u118 118),Z6151,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2899 u64 64),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5122 u32 32) u96 96),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1125 u118 118),(R (R Z5615 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2242,Z6909,Z2242,Z2242⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨Z488,(R (R Z5255 u36 36) u100 100),Z488,Z488⟩,⟨(R u28 Z1403 28),(R (R Z5683 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2461,Z7266,Z2461,Z2461⟩,Z3715⟩,⟨⟨Z657,Z5395,Z657,Z657⟩,⟨(R Z1762 u100 100),Z5793,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2673,Z7682,Z2673,Z2673⟩,Z3881⟩,⟨⟨Z947,(R (R Z5524 u36 36) u100 100),Z947,Z947⟩,⟨Z2064,Z6713,Z2064,Z2064⟩,(R u57 Z2943 57),Z4896⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5148,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1227,(R (R Z5633 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2278,(R Z6969 u116 116),Z2278,Z2278⟩,Z3422⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5279,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u94 Z1475 94),(R (R Z5699 u36 36) u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 Z2518 57),(R Z7394 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5816,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2741,Z7788,Z2741,Z2741⟩,Z4782⟩,⟨⟨Z980,Z5550,Z980,Z980⟩,⟨(R u121 Z2117 121),Z6755,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4967 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5000 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5586,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2186 u122 122),Z6853,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),Z5204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R (R Z5655 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7069,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3527⟩,⟨⟨Z574,(R (R Z5327 u32 32) u96 96),Z574,Z574⟩,⟨(R (R Z1602 u79 79) u96 96),Z5747,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2585,(R Z7510 u116 116),Z2585,Z2585⟩,Z3827⟩,⟨⟨Z859,(R (R Z5451 u36 36) u100 100),Z859,Z859⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,Z2827,(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5075 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5603 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2228,Z6892,Z2228,Z2228⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z469,(R (R Z5240 u32 32) u96 96),Z469,Z469⟩,⟨Z1385,(R (R Z5671 u36 36) u100 100),Z1385,Z1385⟩,⟨Z2435,Z7198,Z2435,Z2435⟩,Z3649⟩,⟨⟨Z609,(R (R Z5352 u36 36) u100 100),Z609,Z609⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨Z2655,Z7602,Z2655,Z2655⟩,Z3862⟩,⟨⟨Z906,(R (R Z5511 u32 32) u96 96),Z906,Z906⟩,⟨(R u71 Z2012 71),Z6331,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R Z4848 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5126 u32 32) u96 96),Z267,Z267⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5619 u32 32) u96 96),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2248,Z6919,Z2248,Z2248⟩,Z3335⟩,⟨⟨Z492,Z5262,Z492,Z492⟩,⟨(R u28 Z1410 28),(R (R Z5687 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7294,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5406,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z5800,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨Z2681,Z7719,Z2681,Z2681⟩,Z3886⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5528 u36 36) u100 100),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,(R u57 Z2947 57),Z4903⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5156,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2287,Z6988,Z2287,Z2287⟩,Z3430⟩,⟨⟨Z546,Z5286,Z546,Z546⟩,⟨Z1485,(R (R Z5703 u36 36) u100 100),Z1485,Z1485⟩,⟨(R u121 Z2542 121),(R Z7421 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨Z802,(R (R Z5435 u32 32) u96 96),Z802,Z802⟩,⟨Z1902,Z5826,Z1902,Z1902⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7793 u119 119),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u28 Z984 28),Z5562,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3021 57),(R (R Z4980 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4987 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z5573,Z989,Z989⟩,⟨Z2145,Z6807,Z2145,Z2145⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),Z5172,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2293 u100 100),(R Z7007 u116 116),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3456⟩,⟨⟨Z553,Z5300,Z553,Z553⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5711,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2551 121),Z7456,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨Z811,(R (R Z5440 u32 32) u96 96),Z811,Z811⟩,⟨Z1914,Z5834,Z1914,Z1914⟩,⟨(R u62 Z2774 62),(R Z7813 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5040,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z1058,Z1058⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z428 65),Z5212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5660 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2402,Z7124,Z2402,Z2402⟩,Z3585⟩,⟨⟨Z583,(R (R Z5341 u32 32) u96 96),Z583,Z583⟩,⟨(R u1 Z1666 1),Z5753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7532,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3833⟩,⟨⟨Z887,Z5468,Z887,Z887⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,(R u23 Z2843 23),(R (R Z4836 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R u94 Z1107 94),(R (R Z5608 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2235,Z6897,Z2235,Z2235⟩,(R Z3232 u64 64)⟩,⟨⟨Z479,(R (R Z5245 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1391 u92 92),(R (R Z5676 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2449 u79 79),Z7227,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3677⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5360 u36 36) u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1755,Z5784,Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z7639,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3874⟩,⟨⟨Z913,(R (R Z5517 u32 32) u96 96),Z913,Z913⟩,⟨Z2030,Z6581,Z2030,Z2030⟩,(R u57 Z2935 57),Z4874⟩⟩,⟨⟨⟨Z288,(R (R Z5134 u36 36) u100 100),Z288,Z288⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5624 u32 32) u96 96),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2258,Z6933,Z2258,Z2258⟩,Z3355⟩,⟨⟨(R Z517 u3 3),Z5268,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1459,(R (R Z5692 u36 36) u100 100),Z1459,Z1459⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7351 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3741⟩,⟨⟨Z689,Z5416,Z689,Z689⟩,⟨Z1808,Z5806,Z1808,Z1808⟩,⟨(R Z2692 u36 36),(R (R Z7732 u116 116) u119 119),(R Z2692 u36 36),(R Z2692 u36 36)⟩,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),Z5541,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2082 u100 100),Z6735,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4991 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5577,Z1002,Z1002⟩,⟨(R Z2162 u46 46),(R Z6816 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z370 71),Z5180,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5648 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u46 46),(R Z7033 u119 119),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3471⟩,⟨⟨(R u28 Z558 28),Z5307,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5722,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2563,(R Z7460 u119 119),Z2563,Z2563⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R (R Z5444 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u69 69),Z5846,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 Z2783 62),(R (R Z7851 u116 116) u119 119),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5055,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2217,Z6884,Z2217,Z2217⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z440,Z5233,Z440,Z440⟩,⟨(R u28 Z1346 28),(R (R Z5664 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2423 u15 15) u39 39),Z7142,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3595⟩,⟨⟨(R Z593 u92 92),(R (R Z5345 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),Z5761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7562 u116 116),Z2619,Z2619⟩,Z3840⟩,⟨⟨Z894,Z5494,Z894,Z894⟩,⟨(R (R Z1971 u110 110) u118 118),Z5872,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2884,(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,(R (R Z5119 u32 32) u96 96),Z181,Z181⟩,⟨Z1114,(R (R Z5612 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2239,Z6903,Z2239,Z2239⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨Z484,(R (R Z5252 u36 36) u100 100),Z484,Z484⟩,⟨(R u28 Z1397 28),(R (R Z5680 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2453 u79 79),Z7262,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3708⟩,⟨⟨Z652,Z5372,Z652,Z652⟩,⟨(R Z1759 u100 100),Z5788,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2668,(R Z7658 u116 116),Z2668,Z2668⟩,Z3878⟩,⟨⟨Z917,(R (R Z5521 u36 36) u100 100),Z917,Z917⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z6597 u119 119),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,(R u57 Z2940 57),Z4882⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5142,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1220,(R (R Z5630 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2272,Z6955,Z2272,Z2272⟩,Z3375⟩,⟨⟨Z529,Z5275,Z529,Z529⟩,⟨(R Z1470 u30 30),(R (R Z5696 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,(R Z7386 u116 116),Z2507,Z2507⟩,Z3759⟩,⟨⟨Z771,Z5421,Z771,Z771⟩,⟨(R (R Z1816 u67 67) u100 100),Z5811,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2729,(R Z7781 u119 119),Z2729,Z2729⟩,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z977,Z5545,Z977,Z977⟩,⟨(R u57 Z2095 57),(R Z6746 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2966 57) 62),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4996 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1019 u116 116),Z5582,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2177,(R Z6838 u119 119),Z2177,Z2177⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z392 1),Z5189,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5652 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z7055,Z2332,Z2332⟩,Z3491⟩,⟨⟨(R u28 Z565 28),(R (R Z5314 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5741,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2581,(R Z7484 u116 116),Z2581,Z2581⟩,Z3818⟩,⟨⟨(R u65 Z853 65),(R (R Z5448 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5856,Z1928,Z1928⟩,(R u62 Z2790 62),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5066,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5599 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2223,Z6888,Z2223,Z2223⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z459,(R (R Z5237 u32 32) u96 96),Z459,Z459⟩,⟨Z1378,(R (R Z5668 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2430,(R Z7168 u116 116),Z2430,Z2430⟩,Z3620⟩,⟨⟨(R Z598 u92 92),(R (R Z5349 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1701 65),Z5775,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7585,Z2634,Z2634⟩,Z3859⟩,⟨⟨Z903,Z5508,Z903,Z903⟩,⟨(R (R Z1976 u110 110) u118 118),Z6175,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2900 u64 64),(R (R Z4845 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5123 u32 32) u96 96),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5616 u32 32) u96 96),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2243,Z6911,Z2243,Z2243⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z489,(R (R Z5256 u36 36) u100 100),Z489,Z489⟩,⟨(R u28 Z1404 28),(R (R Z5684 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2463,Z7267,Z2463,Z2463⟩,Z3716⟩,⟨⟨Z663,Z5402,Z663,Z663⟩,⟨Z1763,Z5794,Z1763,Z1763⟩,⟨Z2675,(R Z7683 u116 116),Z2675,Z2675⟩,Z3882⟩,⟨⟨Z952,(R (R Z5525 u36 36) u100 100),Z952,Z952⟩,⟨Z2070,Z6718,Z2070,Z2070⟩,(R u57 Z2944 57),Z4897⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5150,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5634 u32 32) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2280,Z6978,Z2280,Z2280⟩,Z3424⟩,⟨⟨(R Z543 u67 67),Z5280,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u94 Z1478 94),(R (R Z5700 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 Z2535 121),(R (R Z7397 u116 116) u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨Z795,(R (R Z5432 u32 32) u96 96),Z795,Z795⟩,⟨Z1898,Z5817,Z1898,Z1898⟩,⟨Z2743,(R Z7790 u119 119),Z2743,Z2743⟩,Z4785⟩,⟨⟨(R u28 Z981 28),Z5552,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5017,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1023,Z1023⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6854 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),Z5205,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1302 28),(R (R Z5656 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7073,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨Z576,Z5330,Z576,Z576⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5748,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2586,Z7513,Z2586,Z2586⟩,Z3828⟩,⟨⟨Z864,(R (R Z5452 u36 36) u100 100),Z864,Z864⟩,⟨Z1943,Z5861,Z1943,Z1943⟩,Z2830,(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5089 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z5604 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2230,Z6893,Z2230,Z2230⟩,(R u62 Z3181 62)⟩,⟨⟨Z470,(R (R Z5241 u32 32) u96 96),Z470,Z470⟩,⟨Z1387,(R (R Z5672 u36 36) u100 100),Z1387,Z1387⟩,⟨Z2438,Z7203,Z2438,Z2438⟩,Z3661⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5353 u36 36) u100 100),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1729,Z5780,Z1729,Z1729⟩,⟨Z2659,(R Z7603 u116 116),Z2659,Z2659⟩,Z3863⟩,⟨⟨Z909,(R (R Z5513 u32 32) u96 96),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6335,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2927 u116 116) u118 118) u119 119),Z4857⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5127 u36 36) u100 100),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5620 u32 32) u96 96),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2249,Z6923,Z2249,Z2249⟩,Z3337⟩,⟨⟨Z493,Z5264,Z493,Z493⟩,⟨(R u28 Z1414 28),(R (R Z5688 u36 36) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2487,Z7298,Z2487,Z2487⟩,Z3735⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5408,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z5802,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨Z2684,Z7723,Z2684,Z2684⟩,Z4737⟩,⟨⟨(R Z967 u67 67),(R (R Z5529 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z2077 u100 100),Z6726,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2948 57),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5158,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5639 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2289 u100 100),(R Z6990 u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3443⟩,⟨⟨(R u28 Z549 28),Z5288,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,(R (R Z5704 u36 36) u100 100),Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z7425,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3782⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1903,Z5827,Z1903,Z1903⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7794 u116 116),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R u28 Z985 28),Z5564,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3022 57),(R (R Z4981 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4988 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),Z5574,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2157 u46 46),Z6809,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z367 71),Z5173,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R (R Z5645 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2294 u100 100),(R Z7008 u119 119),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3458⟩,⟨⟨(R u28 Z554 28),Z5301,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5713,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2556,Z7457,Z2556,Z2556⟩,Z3795⟩,⟨⟨(R u1 Z817 1),(R (R Z5441 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u69 69),Z5836,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 Z2777 62),(R (R Z7817 u116 116) u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4812⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5045,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z1067,Z1067⟩,⟨Z2198,(R Z6879 u116 116),Z2198,Z2198⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z430 65),Z5218,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1331 94),(R (R Z5661 u36 36) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2404,(R Z7126 u116 116),Z2404,Z2404⟩,Z3589⟩,⟨⟨Z585,(R (R Z5342 u32 32) u96 96),Z585,Z585⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7535,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3835⟩,⟨⟨Z888,Z5471,Z888,Z888⟩,⟨Z1954,Z5869,Z1954,Z1954⟩,(R Z2846 u39 39),(R (R Z4837 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5116 u32 32) u96 96),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨Z1108,(R (R Z5609 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,(R Z3233 u64 64)⟩,⟨⟨Z480,(R (R Z5246 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1392 u92 92),(R (R Z5677 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2450 u79 79),Z7259,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3691⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5361 u36 36) u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1756,Z5785,Z1756,Z1756⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7641 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3875⟩,⟨⟨Z914,(R (R Z5518 u32 32) u96 96),Z914,Z914⟩,⟨Z2044,Z6585,Z2044,Z2044⟩,(R u57 Z2936 57),Z4875⟩⟩,⟨⟨⟨Z289,(R (R Z5135 u36 36) u100 100),Z289,Z289⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5626 u32 32) u96 96),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2261,Z6937,Z2261,Z2261⟩,Z3357⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5271,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1461,(R (R Z5693 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2504 u110 110) u128 128),Z7366,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3753⟩,⟨⟨(R u94 Z692 94),Z5417,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5808,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2722,Z7772,Z2722,Z2722⟩,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨Z974,Z5542,Z974,Z974⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,(R u121 Z2962 121),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4992 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,Z5578,Z1008,Z1008⟩,⟨Z2164,Z6830,Z2164,Z2164⟩,(R u121 Z3047 121)⟩,⟨⟨Z386,Z5181,Z386,Z386⟩,⟨(R u121 Z1276 121),(R (R Z5649 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u46 46),(R (R Z7036 u116 116) u119 119),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3472⟩,⟨⟨(R u28 Z560 28),Z5308,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,Z5728,Z1553,Z1553⟩,⟨Z2566,Z7464,Z2566,Z2566⟩,Z3803⟩,⟨⟨(R u65 Z847 65),(R (R Z5445 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u69 69),Z5851,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 Z2786 62),Z4824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5060 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2220,Z6885,Z2220,Z2220⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z452,Z5234,Z452,Z452⟩,⟨(R u28 Z1347 28),(R (R Z5665 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7143 u116 116),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3596⟩,⟨⟨(R Z595 u92 92),(R (R Z5346 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z7564 u116 116),Z2620,Z2620⟩,Z3841⟩,⟨⟨Z897,Z5496,Z897,Z897⟩,⟨(R Z1973 u118 118),Z6047,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2885,(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z5120 u32 32) u96 96),Z184,Z184⟩,⟨(R u94 Z1116 94),(R (R Z5613 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2240,Z6905,Z2240,Z2240⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨Z486,(R (R Z5253 u36 36) u100 100),Z486,Z486⟩,⟨(R u28 Z1398 28),(R (R Z5681 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,(R Z7263 u116 116),Z2454,Z2454⟩,Z3710⟩,⟨⟨Z653,Z5380,Z653,Z653⟩,⟨(R Z1760 u100 100),Z5790,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2670,(R Z7659 u119 119),Z2670,Z2670⟩,Z3879⟩,⟨⟨(R Z941 u3 3),(R (R Z5522 u36 36) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2058,(R Z6695 u116 116),Z2058,Z2058⟩,(R u57 Z2941 57),Z4888⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5144,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1221,(R (R Z5631 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2274,(R Z6957 u116 116),Z2274,Z2274⟩,Z3380⟩,⟨⟨Z535,Z5276,Z535,Z535⟩,⟨(R Z1471 u30 30),(R (R Z5697 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),(R Z7390 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),Z5424,(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨Z2735,Z7783,Z2735,Z2735⟩,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u28 Z978 28),Z5547,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2112 121),Z6748,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4953 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4997 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5583,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6848,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,(R (R Z5653 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2334,Z7059,Z2334,Z2334⟩,Z3495⟩,⟨⟨(R u28 Z566 28),(R (R Z5315 u36 36) u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1592,Z5743,Z1592,Z1592⟩,⟨Z2582,Z7498,Z2582,Z2582⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R (R Z5449 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5857,Z1931,Z1931⟩,(R u62 Z2792 62),(R (R Z4829 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5069,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5601 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z461,(R (R Z5238 u32 32) u96 96),Z461,Z461⟩,⟨Z1381,(R (R Z5669 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2432,Z7184,Z2432,Z2432⟩,Z3642⟩,⟨⟨Z599,(R (R Z5350 u32 32) u96 96),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5776,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7586 u116 116),Z2635,Z2635⟩,Z3860⟩,⟨⟨Z904,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z904,Z904⟩,⟨(R u71 Z2007 71),Z6217,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2904 u64 64),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z5124 u32 32) u96 96),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5617 u32 32) u96 96),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2245,Z6912,Z2245,Z2245⟩,Z3317⟩,⟨⟨Z490,Z5258,Z490,Z490⟩,⟨(R u28 Z1408 28),(R (R Z5685 u36 36) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2472,(R Z7270 u116 116),Z2472,Z2472⟩,Z3718⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5404,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),Z5796,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2677,(R Z7684 u119 119),Z2677,Z2677⟩,Z3883⟩,⟨⟨Z958,(R (R Z5526 u36 36) u100 100),Z958,Z958⟩,⟨Z2071,Z6720,Z2071,Z2071⟩,(R u57 Z2945 57),Z4899⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5153,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5636 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2281,(R Z6980 u116 116),Z2281,Z2281⟩,Z3425⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5282,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u94 Z1481 94),(R (R Z5701 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2538 121),Z7407,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3776⟩,⟨⟨Z797,(R (R Z5433 u32 32) u96 96),Z797,Z797⟩,⟨Z1899,Z5820,Z1899,Z1899⟩,⟨Z2744,Z7791,Z2744,Z2744⟩,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨Z982,Z5557,Z982,Z982⟩,⟨(R u121 Z2121 121),Z6775,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3019 57),Z4978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5019,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z1032,Z1032⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6855 u119 119),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3069⟩,⟨⟨(R u65 Z422 65),Z5206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u30 30),(R (R Z5657 u36 36) u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7078,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨Z577,Z5332,Z577,Z577⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5750,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2596,Z7518,Z2596,Z2596⟩,Z3829⟩,⟨⟨Z877,(R (R Z5453 u36 36) u100 100),Z877,Z877⟩,⟨(R Z1945 u46 46),Z5863,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u23 Z2832 23),(R (R Z4833 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5102 u32 32) u96 96),Z87,Z87⟩,⟨(R Z1102 u30 30),(R (R Z5605 u32 32) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2232,Z6894,Z2232,Z2232⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z473,(R (R Z5242 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1388 u92 92),(R (R Z5673 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2439,Z7204,Z2439,Z2439⟩,Z3671⟩,⟨⟨Z632,(R (R Z5354 u36 36) u100 100),Z632,Z632⟩,⟨Z1743,Z5781,Z1743,Z1743⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7610 u116 116),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3866⟩,⟨⟨Z910,(R (R Z5514 u32 32) u96 96),Z910,Z910⟩,⟨(R u71 Z2018 71),Z6387,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128),Z4866⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5130 u36 36) u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5621 u32 32) u96 96),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2252,Z6927,Z2252,Z2252⟩,Z3351⟩,⟨⟨Z503,Z5265,Z503,Z503⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5689 u36 36) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2489,Z7303,Z2489,Z2489⟩,Z3737⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),Z5803,(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R Z2687 u36 36),Z7727,(R Z2687 u36 36),(R Z2687 u36 36)⟩,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5530 u36 36) u100 100),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R Z2078 u100 100),(R Z6729 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2955 121),Z4919⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5159,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5640 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2290 u100 100),Z7001,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3451⟩,⟨⟨Z550,Z5290,Z550,Z550⟩,⟨(R Z1499 u125 125),(R (R Z5705 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),Z7430,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7796 u116 116) u119 119),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z4807⟩,⟨⟨Z986,Z5565,Z986,Z986⟩,⟨(R u121 Z2128 121),Z6789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3029 57),(R (R Z4982 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4989 u32 32) u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z997,Z5575,Z997,Z997⟩,⟨(R Z2159 u46 46),Z6814,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z368 71),Z5176,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5646 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u28 Z556 28),Z5302,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5714,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2560,Z7458,Z2560,Z2560⟩,Z3799⟩,⟨⟨(R u65 Z840 65),(R (R Z5442 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u69 69),Z5837,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2780 62),(R Z7839 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5049,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2210,(R Z6880 u119 119),Z2210,Z2210⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z431 65),(R (R Z5222 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5662 u36 36) u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2407,Z7137,Z2407,Z2407⟩,Z3591⟩,⟨⟨Z587,(R (R Z5343 u32 32) u96 96),Z587,Z587⟩,⟨(R u65 Z1689 65),Z5756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7537 u116 116),Z2613,Z2613⟩,Z3837⟩,⟨⟨Z891,Z5476,Z891,Z891⟩,⟨Z1957,Z5870,Z1957,Z1957⟩,Z2878,(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),(R (R Z5117 u32 32) u96 96),(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u94 Z1110 94),(R (R Z5610 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2237,(R Z6899 u116 116),Z2237,Z2237⟩,(R Z3234 u64 64)⟩,⟨⟨Z481,(R (R Z5247 u36 36) u100 100),Z481,Z481⟩,⟨Z1393,(R (R Z5678 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2451 u79 79),Z7260,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3696⟩,⟨⟨(R Z650 u69 69),Z5369,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨(R Z2665 u119 119),Z7652,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3876⟩,⟨⟨Z915,(R (R Z5519 u32 32) u96 96),Z915,Z915⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z6587,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,(R u57 Z2938 57),Z4876⟩⟩,⟨⟨⟨Z291,(R (R Z5136 u36 36) u100 100),Z291,Z291⟩,⟨Z1182,(R (R Z5627 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2269,Z6942,Z2269,Z2269⟩,Z3359⟩,⟨⟨Z522,Z5273,Z522,Z522⟩,⟨Z1464,(R (R Z5694 u36 36) u100 100),Z1464,Z1464⟩,⟨(R Z2505 u128 128),Z7367,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3756⟩,⟨⟨(R Z700 u110 110),(R (R Z5418 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5809,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2723,(R Z7774 u116 116),Z2723,Z2723⟩,Z4759⟩,⟨⟨(R u28 Z975 28),Z5543,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2086 57),Z6739,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121),(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4993 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u92 92),Z5579,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2166,Z6835,Z2166,Z2166⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,Z5184,Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5650 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u46 46),Z7038,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3488⟩,⟨⟨(R u28 Z563 28),Z5310,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1566,Z5739,Z1566,Z1566⟩,⟨Z2572,Z7475,Z2572,Z2572⟩,Z3805⟩,⟨⟨(R u65 Z849 65),(R (R Z5446 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,(R u62 Z2787 62),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2221,Z6886,Z2221,Z2221⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z453,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z453,Z453⟩,⟨(R u28 Z1349 28),(R (R Z5666 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2428,(R Z7144 u119 119),Z2428,Z2428⟩,Z3606⟩,⟨⟨(R Z596 u92 92),(R (R Z5347 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R Z7566 u116 116) u119 119),Z2623,Z2623⟩,Z3854⟩,⟨⟨Z899,Z5500,Z899,Z899⟩,⟨(R (R Z1974 u110 110) u118 118),Z6067,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2897,(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z5121 u32 32) u96 96),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u94 Z1119 94),(R (R Z5614 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2241,Z6906,Z2241,Z2241⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z487,(R (R Z5254 u36 36) u100 100),Z487,Z487⟩,⟨(R u28 Z1402 28),(R (R Z5682 u36 36) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2459,(R Z7264 u119 119),Z2459,Z2459⟩,Z3713⟩,⟨⟨Z654,Z5381,Z654,Z654⟩,⟨(R Z1761 u100 100),Z5791,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2671,(R Z7665 u116 116),Z2671,Z2671⟩,Z3880⟩,⟨⟨Z945,(R (R Z5523 u36 36) u100 100),Z945,Z945⟩,⟨Z2059,(R Z6699 u119 119),Z2059,Z2059⟩,(R u57 Z2942 57),Z4892⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5146,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1224,(R (R Z5632 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2275,Z6960,Z2275,Z2275⟩,Z3413⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5277,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1472 u30 30),(R (R Z5698 u36 36) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z7392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5425,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1879,Z5815,Z1879,Z1879⟩,⟨Z2740,Z7787,Z2740,Z2740⟩,Z4774⟩,⟨⟨(R u28 Z979 28),Z5549,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2115 121),Z6749,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4954 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4999 u36 36) u100 100),Z35,Z35⟩,⟨(R (R Z1021 u92 92) u116 116),Z5585,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6852,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),Z5199,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5654 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2336,Z7064,Z2336,Z2336⟩,Z3498⟩,⟨⟨Z573,Z5325,Z573,Z573⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5744,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2584,Z7508,Z2584,Z2584⟩,Z3826⟩,⟨⟨(R u65 Z856 65),(R (R Z5450 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,Z2826,(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5602 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2226,Z6890,Z2226,Z2226⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z467,(R (R Z5239 u32 32) u96 96),Z467,Z467⟩,⟨Z1384,(R (R Z5670 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2433,Z7193,Z2433,Z2433⟩,Z3647⟩,⟨⟨Z605,(R (R Z5351 u32 32) u96 96),Z605,Z605⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z7599,Z2637,Z2637⟩,Z3861⟩,⟨⟨Z905,(R (R Z5510 u32 32) u96 96),Z905,Z905⟩,⟨(R u71 Z2010 71),Z6313,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5125 u32 32) u96 96),Z247,Z247⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5618 u32 32) u96 96),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2246,Z6913,Z2246,Z2246⟩,Z3323⟩,⟨⟨Z491,Z5260,Z491,Z491⟩,⟨(R u28 Z1409 28),(R (R Z5686 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7278,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5405,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨Z2679,(R (R Z7687 u116 116) u119 119),Z2679,Z2679⟩,Z3885⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5527 u36 36) u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2072,Z6723,Z2072,Z2072⟩,(R u57 Z2946 57),Z4901⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z5155,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5637 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2284,Z6983,Z2284,Z2284⟩,Z3427⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5283,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1484,(R (R Z5702 u36 36) u100 100),Z1484,Z1484⟩,⟨(R u121 Z2541 121),Z7412,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨Z799,(R (R Z5434 u32 32) u96 96),Z799,Z799⟩,⟨Z1900,Z5821,Z1900,Z1900⟩,⟨Z2764,(R Z7792 u116 116),Z2764,Z2764⟩,Z4797⟩,⟨⟨Z983,Z5560,Z983,Z983⟩,⟨(R u121 Z2123 121),Z6780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3020 57),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5025,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z1054,Z1054⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,Z3071⟩,⟨⟨(R u65 Z424 65),(R (R Z5209 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1319 94),(R (R Z5658 u36 36) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7096,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z579,Z5338,Z579,Z579⟩,⟨(R (R Z1605 u79 79) u87 87),Z5751,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7520 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3830⟩,⟨⟨Z882,Z5459,Z882,Z882⟩,⟨(R Z1948 u46 46),Z5864,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u23 Z2834 23),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5111,Z141,Z141⟩,⟨Z1103,(R (R Z5606 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2233,Z6895,Z2233,Z2233⟩,Z3211⟩,⟨⟨Z476,(R (R Z5243 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1389 u92 92),(R (R Z5674 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2441,Z7221,Z2441,Z2441⟩,Z3672⟩,⟨⟨Z644,(R (R Z5357 u36 36) u100 100),Z644,Z644⟩,⟨Z1744,Z5782,Z1744,Z1744⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7628 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3868⟩,⟨⟨Z911,(R (R Z5515 u32 32) u96 96),Z911,Z911⟩,⟨(R u71 Z2021 71),Z6435,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4868⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z5132 u36 36) u100 100),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5622 u32 32) u96 96),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2254,Z6928,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5266,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5690 u36 36) u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2498,Z7339,Z2498,Z2498⟩,Z3738⟩,⟨⟨Z680,Z5410,Z680,Z680⟩,⟨Z1803,Z5804,Z1803,Z1803⟩,⟨(R Z2689 u36 36),(R Z7728 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5531 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2079 u100 100),Z6731,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2956 121),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5163,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5641 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2291,Z7005,Z2291,Z2291⟩,Z3452⟩,⟨⟨Z551,Z5297,Z551,Z551⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5706 u36 36) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2548 121),Z7440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5438 u32 32) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1908,Z5832,Z1908,Z1908⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7801 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4808⟩,⟨⟨(R u28 Z987 28),Z5570,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2131,(R Z6791 u116 116),Z2131,Z2131⟩,(R u57 Z3030 57),(R (R Z4985 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26788 ok26788)
