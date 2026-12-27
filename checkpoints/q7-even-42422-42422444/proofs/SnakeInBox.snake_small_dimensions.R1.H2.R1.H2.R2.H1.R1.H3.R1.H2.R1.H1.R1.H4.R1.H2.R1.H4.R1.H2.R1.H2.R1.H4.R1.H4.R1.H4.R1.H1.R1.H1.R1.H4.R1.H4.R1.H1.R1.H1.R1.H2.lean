import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s38408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 891787499318853640) (lf 90117)) (node (lf 53328528777241) (lf 8264916047727113371672) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 7896125296833490157620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 1130534357481406472) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155085) (lf 3506559) (lf 7674728321559367811092) (lf 1155085)) (node (lf 58827831877675) (lf 83570400772120) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860459299010) (lf 963870382929657910) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856716849) (lf 134702523695130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 94567060521004) (lf 891803991993270310) (lf 14161207443)) (node (lf 12148170915) (lf 1008922871206674460) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 963886875604074580) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 138000118186026) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462613) (lf 112157300195339) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576050203) (lf 837764095402262572) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 1144034160576168026) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 1130517868967493702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3473761) (lf 7674512144379207122956) (lf 1204359)) (node (lf 2886000675) (lf 819738702179123224) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 9371900851529957670964) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 1130514566540247052) (lf 6913024067) (lf 6913024067))) (node (node (lf 385041) (lf 1008889888475185176) (lf 7305658333195195957270) (lf 385041)) (node (lf 26941055131661) (lf 94565113888796) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1144014369366818870) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 134700912214048) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 981883683873701940) (lf 1071961177267748926) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 119853479051292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369429) (lf 116556286443604) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 134702925594672) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 117654589980683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 368669) (lf 8265105209906579554348) (lf 368669) (lf 368669)) (node (lf 1794139) (lf 7517061220) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 1103512765085892696) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 1071933684510867468) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 8043735262827291246616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277897) (lf 1008905279289163828) (lf 13356277897) (lf 13356277897)) (node (lf 13208400238163494748198) (lf 1103486372243030036) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695903) (lf 112159246352412) (lf 7674737329858134196246) (lf 1695903)) (node (lf 3288719399) (lf 1144013269854748700) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 981886981401952314) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 137999715532836) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 98965107179572) (lf 1071975470918910040) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 139646433263644) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1008923971792142422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 134703329247300) (lf 3178765) (lf 3178765))) (node (node (lf 102265185853586) (lf 9060532324) (lf 102265185853586) (lf 102265185853586)) (node (lf 12819292335) (lf 94565114363948) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 1130480481410842632) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 7674512142180183867400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7969732111551181389844) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8265123213309972791320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777801) (lf 98964100431924) (lf 1777801) (lf 1777801)) (node (lf 62129856897071) (lf 134702523662358) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 7113768971) (lf 101165807943712) (lf 14026940557)) (node (lf 62125695672337) (lf 102261292744732) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 963882477154910284) (lf 62128917192721) (lf 62128917192721)) (node (lf 25233924184) (lf 137999849750566) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619768341) (lf 1144014369970962486) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 8043591158634331406380) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1008926170010091610) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 1130514569895690302) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 837753097467166744) (lf 6375612447) (lf 6375612447)) (node (lf 17181376672) (lf 819754095341912116) (lf 17181376672) (lf 17181376672)) (node (lf 69825364418639) (lf 134702523547656) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490125) (lf 7969714090555602108424) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 5534689831825006821388) (lf 286727)) (node (lf 87046200935750735069642768) (lf 6862999526919656341528) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 918833287144243252) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81000834017446539126980612) (lf 123154362793995) (lf 7674755343157132083220) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1143997876692451352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723467824) (lf 1130512368456482842) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 94566053412871) (lf 101166479032362) (lf 1220629)) (node (lf 12282388627) (lf 116555749425180) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8265123246295321624660) (lf 14430150867) (lf 14430150867)) (node (lf 140204310388927) (lf 1103489672254357546) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119307817394327) (lf 963886877550231636) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276699) (lf 837764096744439852) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498008) (lf 123153356193888) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162411) (lf 1103512763877933126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7231799293808627335180) (lf 1597587)) (node (lf 11208532131) (lf 837753100688637976) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512300269574) (lf 963869283149594676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848542244) (lf 1103464382010146836) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385055) (lf 83569729011723) (lf 891795194289455126) (lf 385055)) (node (lf 26941055082509) (lf 819754091852234780) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 918836586618650682) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 1130512368859136032) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 98962757812231) (lf 107764488323140) (lf 117110136283269)) (node (lf 1499191) (lf 119854821228572) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 1144030862041235540) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 134703462531120) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161560200) (lf 119855827959898) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823216705583) (lf 981879283881033772) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558297154224275482) (lf 139646433362020) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440955) (lf 5460866824533992112136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 828744804740546580) (lf 11074117765)) (node (lf 99517413499043) (lf 954846691000483864) (lf 99517413499043) (lf 99517413499043)) (node (lf 1777863) (lf 1008905280631341108) (lf 1777863) (lf 1777863)) (node (lf 1630363545429098538) (lf 1130517865612050452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 116553869918219) (lf 936831192174034966) (lf 1140957193)) (node (lf 4228243499) (lf 1008906378532012060) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1144016568390025274) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 1103489671851704356) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834835) (lf 837769595309211702) (lf 972886377472131142) (lf 100615582834835)) (node (lf 105015642841255) (lf 139646433280028) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 117655261184086) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 134704134553680) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952621714) (lf 7114375179) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325151) (lf 94565517049900) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227975) (lf 5903633718300100444168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 747678908312502292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1008889886126374936) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 1144013269855305780) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1130512368188047382) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 936836693155217544) (lf 8053293063) (lf 1071957877390688292) (lf 936836693155217544)) (node (lf 11216124826914795126800) (lf 102262634922012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078771728) (lf 1008918474770874444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105595) (lf 1130507971215212582) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233367) (lf 981886982408585274) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639129) (lf 810742498040643628) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 119853881786458) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522841) (lf 134702925856830) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 981868287690506264) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7527109350565335220276) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 1103489669972656136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260753) (lf 828753600028393480) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 6124985642184786214924) (lf 286739)) (node (lf 15100813471) (lf 8043591147639215128600) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 7896161325630509187124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214430625952) (lf 1130494775330652172) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112711552835717) (lf 810731504870522904) (lf 8781343815899115896854) (lf 112711552835717)) (node (lf 837765199746654370) (lf 837764092583575580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495237412451287052) (lf 1008906379203444790) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 134700509937690) (lf 811091) (lf 811091))) (node (node (lf 29138736029701) (lf 819754097288069172) (lf 118759604551728) (lf 29138736029701)) (node (lf 1482805) (lf 1008923970718318620) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1008922871877861460) (lf 14698602707) (lf 14698602707)) (node (lf 1153061709118554302) (lf 1130514568553513002) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88520954912905) (lf 116555078336523) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 9371864818334892130348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 119311441764505) (lf 1144037459110969440) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309867) (lf 1130522267282505802) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3359079) (lf 828753600296828940) (lf 872488965)) (node (lf 11476983971) (lf 8265060162915189489688) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 9371909858729212428340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 1103472078591655956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187975) (lf 94560953008135) (lf 936849887629803542) (lf 1187975)) (node (lf 130303739125901) (lf 963869282075574300) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 954865383637680186) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 134700912590880) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 98962892029963) (lf 1071965575314260038) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 123152416636956) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 981902373222563926) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 138002668585008) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 1144034161180262490) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 1008900881376870444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1126020867820241098) (lf 139646433312870) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211583) (lf 7231754255613330292744) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 6125039689778361270292) (lf 13221798021)) (node (lf 99517413499013) (lf 8043744270026546003992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712325) (lf 98963563511860) (lf 1712325) (lf 1712325)) (node (lf 15906472108) (lf 1130534358286712852) (lf 15906472108) (lf 15906472108))) (node (node (lf 2214731785) (lf 123151744991243) (lf 828753601236353050) (lf 2214731785)) (node (lf 7449600047) (lf 100063074762780) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 102262098444346) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 1103496268921569316) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 1008906381149601846) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 8053981212) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 117655798071382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 16443179102) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 139646433280011) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 1144008871808729132) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690001951) (lf 1103472077786349576) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162443) (lf 7010438362724686807048) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188963496839159814) (lf 3187075) (lf 882806691967041556) (lf 1188963496839159814)) (node (lf 1515687) (lf 83569998069784) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 837769593363054646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567638062) (lf 134700241502230) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 139647037456412) (lf 882806693175001126) (lf 1812127763)) (node (lf 3691421747) (lf 112156897542172) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 112157300408396) (lf 14027432081) (lf 14027432081)) (node (lf 2105581) (lf 1130514568285077542) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 102261426962443) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 7896026213243641315372) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 119853881802842) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 1130517868833275972) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 83569997479960) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1103492968507588616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 828755799051681800) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7010429357724455305228) (lf 1106053)) (node (lf 1008894837821472912) (lf 810731502924365848) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 954862083894837300) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483))) (node (node (lf 112161729937549) (lf 954846692946640920) (lf 828752501456273430) (lf 112161729937549)) (node (lf 102266259726498) (lf 981879282806915100) (lf 102266259726498) (lf 102266259726498)) (node (lf 130306155323595) (lf 100063612010550) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 1130493677161185312) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 954862086109429812) (lf 891817192172601406) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 117655261069340) (lf 3557072917) (lf 3557072917)) (node (lf 14698569875) (lf 116556286427220) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 138000118562858) (lf 2105569) (lf 2105569))) (node (node (lf 119309428007061) (lf 981902375571374166) (lf 119309428007061) (lf 119309428007061)) (node (lf 483373) (lf 954857685848326188) (lf 483373) (lf 483373)) (node (lf 123709622493337) (lf 1144037459111116896) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309873) (lf 138002668699728) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 936849886958714892) (lf 1409392645)) (node (lf 1351717) (lf 918817894384107544) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 981883681927544884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 65428391780391) (lf 134700106907668) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 98965106622492) (lf 7305793441184017317910) (lf 1302663)) (node (lf 129753983303820) (lf 98962892029980) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465223) (lf 981886980059775034) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 1130494776941264932) (lf 2007253) (lf 2007253))) (node (node (lf 30238247673875) (lf 98963563118599) (lf 972891881070067792) (lf 30238247673875)) (node (lf 11437512784544503480342) (lf 6845923356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 9371927891819419615318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 16845094960) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 123154362876000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325111) (lf 94565114347564) (lf 12819325111) (lf 12819325111)) (node (lf 1126020317460381850) (lf 139646433362026) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 5903624711100845686792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3424627) (lf 6125057704176870785044) (lf 188423)) (node (lf 56628540203047) (lf 963853890255241240) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613961) (lf 98963563528244) (lf 1613961) (lf 1613961)) (node (lf 62129856929871) (lf 1130494776001740822) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 9060532252) (lf 828753601639006240) (lf 5436088337)) (node (lf 12819226791) (lf 954865381221548060) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1144016568390123578) (lf 1712209) (lf 1712209)) (node (lf 139654554370230) (lf 137999715909668) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 7896026202252887867526) (lf 100064618692662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 6862999537914772619308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 1144031961552863318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 1103489673596534846) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 139647037456504) (lf 1302559) (lf 1302559)) (node (lf 12752191648) (lf 7896026217641687826484) (lf 12752191648) (lf 12752191648)) (node (lf 69825364451415) (lf 1103475376321282056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 675614717204676616) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 3383707) (lf 972878684514615316) (lf 106507)) (node (lf 1351817) (lf 83569998086168) (lf 1351817) (lf 1351817)) (node (lf 120410416439491) (lf 918834387595395126) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040706222) (lf 1130493676758532122) (lf 16040706222) (lf 16040706222))) (node (node (lf 12013707411) (lf 963864887317676076) (lf 972878685722574886) (lf 12013707411)) (node (lf 3691405347) (lf 112158239719452) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 8043744303011894837332) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 1130522264866586662) (lf 1941725) (lf 1941725))) (node (node (lf 10330573015638421454856) (lf 112159246549068) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228341803) (lf 7822257251347178405932) (lf 4228341803) (lf 4228341803)) (node (lf 53332287348761) (lf 119854284488794) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 138001863393348) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 6641602569237720039448) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 837768494254080052) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1103500665089097736) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408215) (lf 101164197330952) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7674755336560062316552) (lf 155653)) (node (lf 53328528777233) (lf 774702705905336344) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1103463281961631756) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217805837) (lf 83571943604235) (lf 882786897133862932) (lf 42334217805837)) (node (lf 58827831894059) (lf 83570937643032) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860593516738) (lf 963870383332311094) (lf 119860593516738) (lf 119860593516738)) (node (lf 202317723713616) (lf 138001058578458) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013756563) (lf 94564845453323) (lf 972868785286086694) (lf 12013756563)) (node (lf 12148170899) (lf 116554944118812) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 963886876006727764) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640382) (lf 134702523826218) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507029) (lf 112159246712908) (lf 119307280507029) (lf 119307280507029)) (node (lf 32439015923739) (lf 837764095536480300) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1144034160576233562) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 1103500669249847366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3490145) (lf 7969660049559096819724) (lf 1335431)) (node (lf 3422871587) (lf 7822257240352062128152) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 8043744285419708792884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15235301538) (lf 1130517865075179532) (lf 15235301538) (lf 15235301538))) (node (node (lf 647185) (lf 83571944226840) (lf 7969741119849947774998) (lf 647185)) (node (lf 3020251173) (lf 94565516541980) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 100063612108854) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 137999447097376) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 981883680853491723) (lf 909834889216999492) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 119853613269020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734814781461) (lf 1144030862041202772) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 138001460478000) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 117656804851798) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423169371576303644) (lf 963864885774172204) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 52232909840411) (lf 8053932132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 1130534362850115672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 5903633724897170210836) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 8265096191712208519192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564335815) (lf 1008905279423381556) (lf 14564335815) (lf 14564335815)) (node (lf 61030076604459) (lf 1130512368053829652) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 112155286536203) (lf 7969885235038023893014) (lf 1695919)) (node (lf 4228259887) (lf 837769590141796380) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 9371927876426256826426) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 134702523777060) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 98964099989515) (lf 130854232637534) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 7114375196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1008923972329013334) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 134703463465030) (lf 3195149) (lf 3195149))) (node (node (lf 119857371898002) (lf 6845923339) (lf 119857371898002) (lf 119857371898002)) (node (lf 12819292319) (lf 94565517017132) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1103463281693196296) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 7969660047360073564168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3375481) (lf 828753600833699860) (lf 1368199)) (node (lf 12282290339) (lf 981868288764755992) (lf 12282290339) (lf 12282290339)) (node (lf 972891882010476680) (lf 1144013269855191092) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574799) (lf 138001058545686) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 7516422151) (lf 891800693458386976) (lf 10805715081)) (node (lf 1369121227842879504) (lf 102261426962460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 963882477960216652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089211) (lf 134702523793446) (lf 2089211) (lf 2089211))) (node (node (lf 13745439023113) (lf 918836583665713163) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068102) (lf 1008926170144309338) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293463) (lf 1130517868430622782) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 918817891967795224) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 819754095744565300) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664186958) (lf 138001058430984) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178833) (lf 720650713478463496) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 5682263784414951669772) (lf 155659)) (node (lf 10625756950164884652048) (lf 7527082313574408159256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021381) (lf 918833287546896436) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214430691536) (lf 1130491476795719692) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017453136398098442) (lf 9060679691) (lf 972858889681436692) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 1143997876692516888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 981884781439172662) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947))) (node (node (lf 46730922074131) (lf 94567060668460) (lf 1071957877793341482) (lf 46730922074131)) (node (lf 12550824099) (lf 116556286296092) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 981901275053113428) (lf 14698586323) (lf 14698586323)) (node (lf 1153061709118619886) (lf 1130511270018580522) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 101715094462601) (lf 1008922873824018516) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 9371783753541599313964) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481624) (lf 1144037459110953056) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3195179) (lf 1130534361642156102) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7305586270103599759372) (lf 1597603)) (node (lf 11476967587) (lf 837753101628162072) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 963869283418030132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 1130485979774369812) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 83571944325144) (lf 972859988790083606) (lf 647199)) (node (lf 3288702989) (lf 837768490630152220) (lf 3288702989) (lf 3288702989)) (node (lf 8707854109071898132676) (lf 7896161328929044070458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 1130514567882424352) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 98965107015732) (lf 936857586492899398) (lf 810731505810817156)) (node (lf 34638307680295) (lf 1144034160575987740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531270608053633044) (lf 116556286525524) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 138001997414448) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 119853613269003) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 981879284820557868) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558297154224209946) (lf 139646433427556) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 6051162634893771505672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 7010438369321756573716) (lf 13221601413)) (node (lf 12148121765) (lf 954846691403137048) (lf 12148121765) (lf 12148121765)) (node (lf 14564253833) (lf 9371954894725486215220) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545428901930) (lf 1103500665894404116) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 117656804573212) (lf 972859989193064470) (lf 2214731789)) (node (lf 7449468971) (lf 100062269456412) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 102261695758394) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 1103490771363348516) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879251) (lf 918834384642424843) (lf 1071975465952723032) (lf 118207768879251)) (node (lf 105015642841239) (lf 7517061148) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 117655798054998) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 138002669437008) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 7517028363) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 94566053920812) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260743) (lf 6051207670890045292552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 8781397857995132813332) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 1008889886529028120) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 7896044233139708969014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 1130514567211335702) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 9060679708) (lf 828755801064947750) (lf 1204243)) (node (lf 1369155862660497424) (lf 1144016568389681180) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027448525) (lf 9371954907919625748556) (lf 14027448525) (lf 14027448525)) (node (lf 2056429) (lf 1103489671985922086) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 1008908580172857402) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 810742498443296812) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270018969750) (lf 119854284439642) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195163) (lf 138001460740158) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1008889885857382424) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 7822257255745224917044) (lf 5570617411) (lf 5570617411)) (node (lf 105785658223678075989245982) (lf 1130511267736879112) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342673) (lf 7305658325498614562824) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 6272559594774731063308) (lf 548883)) (node (lf 10805780625) (lf 8264952076524132401176) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565911115702276) (lf 8043735278220454035508) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1153045214162190496) (lf 1130496974353940492) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 94567664820356) (lf 810731499300257803) (lf 828750302432985110) (lf 94567664820356)) (node (lf 95669055742114) (lf 918828887084204060) (lf 95669055742114) (lf 95669055742114)) (node (lf 1495239061920055308) (lf 1008906380142968886) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 137999044821018) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 837768495797583924) (lf 12348801072) (lf 46732801155093)) (node (lf 3557187621) (lf 117654455762972) (lf 3557187621) (lf 3557187621)) (node (lf 14430134467) (lf 1008922872280514644) (lf 14430134467) (lf 14430134467)) (node (lf 1148555360443678910) (lf 1130517867088445482) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 101715631349909) (lf 116557293158484) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 7896161321232462676012) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272279) (lf 123152819372128) (lf 15101272279) (lf 15101272279)) (node (lf 3178801) (lf 138002266046538) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 936825693676109836) (lf 1409359877)) (node (lf 12013887651) (lf 918817893578801176) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 8265123228703135580212) (lf 13893165251) (lf 13893165251)) (node (lf 61029808365607) (lf 1130493676355878932) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 94567060045852) (lf 972878684648833046) (lf 1302673)) (node (lf 130303739076749) (lf 981883680853491740) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 8043744288718243676218) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 137999447474208) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 98963160465415) (lf 936859785516154954) (lf 954862087049461892)) (node (lf 11437260579116744491030) (lf 123152819290140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 981902373356781654) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 134704670638128) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 123154362826848) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 1008900882047959084) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1126020867820241050) (lf 8053981286) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244351) (lf 7453115184498247565320) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 828750302298767380) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 8265105198911463276568) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027366537) (lf 98964100382772) (lf 14027366537) (lf 14027366537)) (node (lf 1957999) (lf 1130488178931875862) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 6711115783) (lf 972878684917268506) (lf 3288473609)) (node (lf 11745452199) (lf 100063611633692) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 102262635315258) (lf 16040714443) (lf 16040714443)) (node (lf 17114783959) (lf 1130517866685792292) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 100064618643510) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 139646433361948) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1144031961552830550) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 16845832286) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 7517061127) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 1144008871808794668) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701903) (lf 1130493675550572552) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195211) (lf 7231799291609604079624) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 3219847) (lf 891813891221798932) (lf 1122437)) (node (lf 1368201) (lf 83570400722968) (lf 1368201) (lf 1368201)) (node (lf 113813212455107) (lf 837769593765707830) (lf 113813212455107) (lf 113813212455107)) (node (lf 110621361578709332299202606) (lf 137998776385558) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570224147) (lf 139646432673803) (lf 891813892429758502) (lf 5570224147)) (node (lf 3959857203) (lf 112157031759900) (lf 3959857203) (lf 3959857203)) (node (lf 15101206673) (lf 112158239965260) (lf 15101206673) (lf 15101206673)) (node (lf 2105565) (lf 1103496269055787046) (lf 2105565) (lf 2105565))) (node (node (lf 48930482233353) (lf 102263641948218) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515673) (lf 8264961094718503436332) (lf 1515673) (lf 1515673)) (node (lf 66526426882133) (lf 119854284456026) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 1103500669115629636) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 83570400133144) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 837768493448773684) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1130514566271811592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 891813890416492552) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 7231790286609372577804) (lf 1204357)) (node (lf 1335331) (lf 810731503327019032) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 954862084163272756) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939))) (node (node (lf 112161729912964) (lf 963853888912556039) (lf 7305649325995941199894) (lf 112161729912964)) (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 100062672502838) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 1103473178908606496) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 954862082686615563) (lf 909831590682116158) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 117655797940252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 1144030862041186388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 1130534359763107882) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 1008923973335646294) (lf 101715631349897) (lf 101715631349897)) (node (lf 483357) (lf 954857686519414828) (lf 483357) (lf 483357)) (node (lf 14564368537) (lf 7114375268) (lf 14564368537) (lf 14564368537)) (node (lf 3375413) (lf 1130534362313244752) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 972878683977744396) (lf 2483134469)) (node (lf 55528894275619) (lf 918817894920978456) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027382981) (lf 981883682330198068) (lf 14027382981) (lf 14027382981)) (node (lf 61029808136231) (lf 137998641790996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 100064618266652) (lf 7453367393773962166294) (lf 1433735)) (node (lf 129753983254668) (lf 98963160465436) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 981886980193992762) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1103475378200330276) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 98965107114036) (lf 114361558089808) (lf 30238650343447)) (node (lf 101717107957927) (lf 7114358812) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1008923970986836054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 134706147213360) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 123154362925152) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 94565517000748) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 139646433427562) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 6051198663690790535176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3473779) (lf 738671705970737172) (lf 319495)) (node (lf 10846928735012479320070) (lf 963853890657894424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1777873) (lf 98964100399156) (lf 1777873) (lf 1777873)) (node (lf 62129856929839) (lf 1130496975025029142) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 6845333515) (lf 7305658338692754096160) (lf 5436219409)) (node (lf 16040452263) (lf 963872580610506780) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434573) (lf 954875278705459276) (lf 62127843434573) (lf 62127843434573)) (node (lf 206716307161176) (lf 1130534359360454692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551489900678) (lf 100062672109579) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 117655798153302) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 774702701744455704) (lf 2214846491) (lf 2214846491)) (node (lf 17181425848) (lf 8264961099116549947444) (lf 17181425848) (lf 17181425848)) (node (lf 52232909938719) (lf 1130496974085505032) (lf 52232909938719) (lf 52232909938719)) (node (lf 3375437) (lf 8781325793804024987656) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 3408255) (lf 101165002637332) (lf 221195)) (node (lf 1515657) (lf 83570400739352) (lf 1515657) (lf 1515657)) (node (lf 981897982156300482) (lf 954863183674900534) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139654017433774) (lf 1130494776270176282) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14161191059) (lf 981879282806915079) (lf 101166210596902) (lf 14161191059)) (node (lf 3691405331) (lf 1144026463994478620) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 8265105231896812109908) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936815324) (lf 134701315244070) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10330573015638421438472) (lf 112156897542155) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4228341787) (lf 7896044227642150830124) (lf 4228341787) (lf 4228341787)) (node (lf 66526426882073) (lf 119854821359706) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309861) (lf 1103512763743715396) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187414) (lf 7822194189957278826520) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15235342531) (lf 837768494790950964) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 134699301978120) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 1071957875511640072) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 972852292611670024) (lf 286725)) (node (lf 53328528744465) (lf 774702706844860440) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150531) (lf 918833286741590068) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709622460577) (lf 1130484879725854732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 9059926027) (lf 7969885233938512265236) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1143997876692402200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 963870383869182006) (lf 1679437) (lf 1679437)) (node (lf 202317723713584) (lf 1130507970409906202) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161240211) (lf 94565113888779) (lf 1071947978162028582) (lf 14161240211)) (node (lf 12550856883) (lf 116555078336540) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 963886876543598676) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563509310) (lf 138001058709546) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929289) (lf 112158239719435) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 837764095804915756) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691792317210438565912) (lf 123152148234336) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3309863) (lf 134703462727750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3514795) (lf 666609716973174796) (lf 1597575)) (node (lf 6644097059) (lf 7896044216647034552344) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 137998105296908) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 83569729011719) (lf 747680007824130070) (lf 385035)) (node (lf 24741897609229) (lf 94566053412892) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1144014369366868022) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 1130507970812559392) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 1008905281637974068) (lf 936856486981271620) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 119853881704476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 116555749605460) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 134703328297008) (lf 3252619) (lf 3252619))) (node (node (lf 7969822186296669536392) (lf 1144031962157006934) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 963864886311043116) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 139646433312868) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 134706147213406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 6051207677487115059220) (lf 10000343173)) (node (lf 11611185315) (lf 954846690597830680) (lf 11611185315) (lf 11611185315)) (node (lf 1712327) (lf 1008905279691817012) (lf 1712327) (lf 1712327)) (node (lf 58830516477995) (lf 1130514567077117972) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 927837191354318982) (lf 116553869918215) (lf 891795195900248086) (lf 927837191354318982)) (node (lf 7449485359) (lf 918834384642424860) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1008908579166224442) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 138001058660388) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279848181766) (lf 1144013270459334708) (lf 972881979425620030) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 7517028380) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721043) (lf 9371954913417183887446) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244301) (lf 138001998348358) (lf 3244301) (lf 3244301))) (node (node (lf 119859250970779) (lf 9060614244) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325175) (lf 94566053888044) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1130484879457419272) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 666607517949919240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3408249) (lf 7305658332095684329492) (lf 1630343)) (node (lf 12282355879) (lf 981868289704280088) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 98964100481076) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 1130507970141470742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940553) (lf 9060614172) (lf 828753601907441700) (lf 14026940553)) (node (lf 1369155862660497452) (lf 102261695397916) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12396716465226540220432) (lf 963882478497087564) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056411) (lf 138001058676774) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 954865384644313146) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 810742497637990444) (lf 101717107974297) (lf 101717107974297)) (node (lf 972895731106496662) (lf 1008926171352268890) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326231) (lf 1103500668712976446) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 954846689523630104) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 819754096281436212) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 1103486371437723656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211601) (lf 6272631650169745866760) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 5903624713299868942348) (lf 286731)) (node (lf 10625756950164884619280) (lf 7822230218754297856024) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953940565911115702338) (lf 918833288083767348) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1013430876934635680) (lf 1103472078054785036) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 95117487743109) (lf 83571943637016) (lf 8781623037976501747732) (lf 95117487743109)) (node (lf 102816082665643) (lf 810742494416699420) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 981884782378696758) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 1130517866014703642) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 94566053412875) (lf 8781541985277836836906) (lf 29139004497941)) (node (lf 12550824083) (lf 1144030862041055260) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 9371927890719907987540) (lf 14295916739) (lf 14295916739)) (node (lf 9445881521099734106302) (lf 1103490771766001706) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280507017) (lf 116557293060180) (lf 119307280507017) (lf 119307280507017)) (node (lf 102816351084699) (lf 918828889500385324) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509781) (lf 123152416686176) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 1130517869235929162) (lf 3244331) (lf 3244331)))) (node (node (node (lf 873787397950718084) (lf 3457381) (lf 7453160222693544607756) (lf 873787397950718084)) (node (lf 12013838499) (lf 9371783742546483036184) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504384708614) (lf 963869283820683316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603336999258325028) (lf 1130488178797658132) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 83571944390680) (lf 891813891356016662) (lf 647215)) (node (lf 95119232770189) (lf 918833285130780700) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8043735281518988918842) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 1103496268653133856) (lf 2056403) (lf 2056403))) (node (node (lf 954846693886673028) (lf 98962757812235) (lf 972886383511928902) (lf 954846693886673028)) (node (lf 30239992635415) (lf 123152013983772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522401300) (lf 1144030862041284692) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3482023) (lf 138002265882672) (lf 3482023) (lf 3482023))) (node (node (lf 32437539397651) (lf 119853881704455) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216672815) (lf 9371927868729675431980) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558295504352788506) (lf 7517061222) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178813) (lf 6272523563778688778248) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 7969669061156398088212) (lf 11074183301)) (node (lf 11611185285) (lf 954846691940007960) (lf 11611185285) (lf 11611185285)) (node (lf 1630345) (lf 98962892423220) (lf 1630345) (lf 1630345)) (node (lf 1630361895557480490) (lf 134700107284500) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 123151744991239) (lf 8781623039076013375510) (lf 3288473613)) (node (lf 4228243495) (lf 100062403674140) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 102262098411578) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 1130512369127571492) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985504407) (lf 963870384875814966) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 8053932060) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 1144031961552814166) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 134704671424600) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 9060679782) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 1144008871808679980) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001999) (lf 1103469878763061256) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293511) (lf 6124994647185017716744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 101165002260500) (lf 1188959098322862084)) (node (lf 1368229) (lf 1008889887468552216) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 8043618185729653817398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 1130517865746268182) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 8053293067) (lf 101166210220070) (lf 1543675923)) (node (lf 1369155862660481040) (lf 954875276826345500) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15101206735) (lf 112158239916108) (lf 15101206735) (lf 15101206735)) (node (lf 2056413) (lf 1103490771497566246) (lf 2056413) (lf 2056413))) (node (node (lf 18143619751945) (lf 102263641899066) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515701) (lf 810742498980167724) (lf 1515701) (lf 1515701)) (node (lf 1108003719927611542) (lf 119854821310554) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244315) (lf 1130534361105285182) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 83569594826776) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 7896044232040197341236) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 747672311242735624) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 666609713886167052) (lf 548899)) (node (lf 15100813465) (lf 810731502521712664) (lf 15100813465) (lf 15100813465)) (node (lf 13758931139) (lf 8265096207105371308084) (lf 13758931139) (lf 13758931139)) (node (lf 9445746396616225063072) (lf 134699570036748) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112159850864772) (lf 837753102634795032) (lf 7969714098252183502870) (lf 112159850864772)) (node (lf 102266259734699) (lf 954857684640038940) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 100062404050998) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1130534358689366042) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 918833285130780679) (lf 130854232637488) (lf 46732801187861)) (node (lf 3557187605) (lf 117654589980700) (lf 3557187605) (lf 3557187605)) (node (lf 14430134419) (lf 1008922872817385556) (lf 14430134419) (lf 14430134419)) (node (lf 17249067233) (lf 1130522265135022122) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307817394325) (lf 116557293224020) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 8265096202707324796972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564384921) (lf 123153356243040) (lf 14564384921) (lf 14564384921)) (node (lf 3211569) (lf 1130534361910591562) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 882806691430170636) (lf 2483101701)) (node (lf 15235113123) (lf 918817893713018904) (lf 15235113123) (lf 15235113123)) (node (lf 14430036163) (lf 981883681524891700) (lf 14430036163) (lf 14430036163)) (node (lf 56631493189671) (lf 1103473178103300116) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 94560953008139) (lf 101165136855062) (lf 1433745)) (node (lf 95119165653132) (lf 1008905279020367900) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1130534359092019232) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813060) (lf 98965107064884) (lf 972888582535184458) (lf 954862087250813060)) (node (lf 11437512784544503578646) (lf 123153356161052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 981902373625217110) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 138003205521456) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 123154362843232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070564040734) (lf 1008900882584829996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1126020867820175514) (lf 139646433427558) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277119) (lf 7674476113383164837896) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3359091) (lf 7969714097152671875092) (lf 1105927)) (node (lf 1368103) (lf 963853889852588056) (lf 1368103) (lf 1368103)) (node (lf 1777861) (lf 1144013269855141940) (lf 1777861) (lf 1777861)) (node (lf 62129856929895) (lf 1130491477466808342) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 9060515868) (lf 101165405290522) (lf 5435957257)) (node (lf 12819226795) (lf 1144014369366392860) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1144016568390074426) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 1103500666968145956) (lf 17114783927) (lf 17114783927))) (node (node (lf 6715326495144419672198) (lf 100064618659894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 139646433427484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 117655261233238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 134706147819630) (lf 3326223) (lf 3326223))) (node (node (lf 2214830101) (lf 139647037456490) (lf 2214830101) (lf 2214830101)) (node (lf 17248542905) (lf 6863008549512073887796) (lf 17248542905) (lf 17248542905)) (node (lf 69825498701855) (lf 1103473177297993736) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244363) (lf 7305586267904576503816) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187977) (lf 3416479) (lf 909828289731313684) (lf 1187977)) (node (lf 12416491657) (lf 83570937593880) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 837769594302578742) (lf 120410416455883) (lf 120410416455883)) (node (lf 17047609550) (lf 1130534358420930582) (lf 17047609550) (lf 17047609550))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 909828290939273254) (lf 10134659219)) (node (lf 3557187619) (lf 112157300195356) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 112158240014412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 1130517866820010022) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454868) (lf 102263642062906) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1531963) (lf 819749697295401004) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 119854821326938) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277089) (lf 1130522266879852612) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 83570937004056) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 837768493582991412) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1103496267042521096) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 936849886690279432) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7305577262904345001996) (lf 1335429)) (node (lf 2617548835) (lf 810731503863889944) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 954862084565925940) (lf 13758931077) (lf 13758931077)) (node (lf 6778806307) (lf 1130507969470382092) (lf 6778806307) (lf 6778806307))) (node (node (lf 139271) (lf 963853892201398296) (lf 7969732112650693017622) (lf 139271)) (node (lf 26941055131685) (lf 94564711235612) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1144014369366786102) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 1130494776672829472) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 963869285364187188) (lf 936853188446388286) (lf 99516071190675)) (node (lf 99517816152213) (lf 1144031961552699420) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 116555346919508) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 16443179056) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394313) (lf 117656804687958) (lf 119307817394313) (lf 119307817394313)) (node (lf 434221) (lf 954857687056285740) (lf 434221) (lf 434221)) (node (lf 15101272217) (lf 7517028452) (lf 15101272217) (lf 15101272217)) (node (lf 3391797) (lf 134704670687320) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 1071957875780075532) (lf 4630618117)) (node (lf 55528894341157) (lf 9371864807339775852568) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 981883682867068980) (lf 14564253893) (lf 14564253893)) (node (lf 13208400242012121219142) (lf 134702523645972) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695879) (lf 102263641554972) (lf 7674728322658879438870) (lf 1695879)) (node (lf 1433647) (lf 98963563118620) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 981886980462428218) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 1130496975964553252) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 98963563118603) (lf 1071971072872398928) (lf 47832447000599)) (node (lf 101717107957911) (lf 7517011996) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 1008923971121053782) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 138004682096688) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 123154362990688) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 94566053871660) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 139646433427568) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 6124985639985762959368) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3506547) (lf 828752501322055700) (lf 581639)) (node (lf 10847144907794593103878) (lf 963853891194765336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335753) (lf 1144013269855158324) (lf 14564335753) (lf 14564335753)) (node (lf 69826572574823) (lf 134700241125398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 7113768967) (lf 747685505382268960) (lf 9731940489)) (node (lf 16040583343) (lf 981886979388424220) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 954875279242330188) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 1130496976098770982) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551422750854) (lf 100064618741814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1144031961552912470) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 1103490773108179006) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 810731499300290584) (lf 2214846487) (lf 2214846487)) (node (lf 140750240546976) (lf 819754094939258932) (lf 140750240546976) (lf 140750240546976)) (node (lf 69825364451407) (lf 134699301601288) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391821) (lf 5903651732698609958920) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 3441023) (lf 1071957876316946452) (lf 352267)) (node (lf 101166211170440) (lf 83570937610264) (lf 101166211170440) (lf 101166211170440)) (node (lf 113263389532354) (lf 954863184614424630) (lf 113263389532354) (lf 113263389532354)) (node (lf 139654017433774) (lf 1130496975293464602) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10403111059) (lf 94567060504620) (lf 1071957877524906022) (lf 10403111059)) (node (lf 12282405043) (lf 963886874261880860) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 963886875201421396) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 137999850127398) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929301) (lf 112159246565452) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959775259) (lf 8043618180232095678508) (lf 3959775259) (lf 3959775259)) (node (lf 66526963769429) (lf 1144034160576118874) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 1130534361507938372) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 7895981166252251250712) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9371783757939645825076) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 137997836861448) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490135) (lf 7453367386077380771848) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 1071931485487611912) (lf 548869)) (node (lf 10625473221738958618640) (lf 9371720692151699734552) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 918833286875807796) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345441441) (lf 1130485979237498892) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81000833945388945089052676) (lf 98965106622475) (lf 891794096388620308) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 83570937692184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 9371909859828724056118) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 1130511268944838682) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7748434236364146507923) (lf 94567060602924) (lf 972878685991010346) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 116555346771996) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 9371909876321398472788) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884026638398) (lf 1130507971483648042) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349911) (lf 1144026463994478603) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 837764096207568940) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601495457816) (lf 123152416669792) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3326247) (lf 138001997611078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3375461) (lf 8781316788803793485836) (lf 1335443)) (node (lf 3422904355) (lf 8043618169236979400728) (lf 3422904355) (lf 3422904355)) (node (lf 56630687883331) (lf 963869283015376948) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848542276) (lf 1130534357749841932) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647175) (lf 83571944243224) (lf 7305676347593705472022) (lf 647175)) (node (lf 3288703013) (lf 1144008871808172060) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 1144014369366933558) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 1103490771094913056) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 1008905279020367883) (lf 972885284000301124) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 119854284357660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531272257522516036) (lf 116556286476372) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260675) (lf 138001863180336) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576584) (lf 1008926172358901850) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216705591) (lf 9371909854331165917228) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 8053981284) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522871) (lf 138004682096734) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 6124994653782087483412) (lf 10000375941)) (node (lf 12148056227) (lf 954846690732048408) (lf 12148056227) (lf 12148056227)) (node (lf 14027382921) (lf 1008905280094470196) (lf 14027382921) (lf 14027382921)) (node (lf 1630363545429098570) (lf 1103496267847827476) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 116557292929052) (lf 7674755344256643710998) (lf 1187857)) (node (lf 3154468903) (lf 954863182198259740) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 102262635266106) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 1130507971080994852) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 1144013269854748683) (lf 936857580453101638) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8053899292) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 117654858530902) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 138002266783818) (lf 3293453) (lf 3293453))) (node (node (lf 119859250946194) (lf 9060679780) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325167) (lf 1144008871808647212) (lf 17114325167) (lf 17114325167)) (node (lf 1008927827197329612) (lf 1103464381204840456) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211591) (lf 5682272789415183171592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7969741118750436147220) (lf 1122313)) (node (lf 819750800901554310) (lf 9371927857734559154200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1144013269855240244) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 1130511268676403222) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027071633) (lf 7516422155) (lf 101166076379172) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 102262098051100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 9371909871923351961676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056379) (lf 1103486373450989606) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 963872583899070522) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515703) (lf 810742497772208172) (lf 1515703) (lf 1515703)) (node (lf 1108004270019068054) (lf 119853613351002) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490073) (lf 1130522266477199422) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 963853888912588824) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 9371765743541136310324) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 1130507969201946632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244369) (lf 738665108900970504) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 6051198665889813790732) (lf 548875)) (node (lf 10805829785) (lf 7896017195049270280216) (lf 10805829785) (lf 10805829785)) (node (lf 11953868503918561476612) (lf 9371864822732938641460) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214430691488) (lf 1130493675819008012) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 112711552868493) (lf 810731499300257799) (lf 828747003898052630) (lf 112711552868493)) (node (lf 102815948431523) (lf 819749693805658140) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 9371927874227233570870) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 1130522264061280282) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 1144008871808172039) (lf 1071950177185284138) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 981902372551442460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1008922871475208276) (lf 14295916691) (lf 14295916691)) (node (lf 1153061709118619838) (lf 1130512369530224682) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 119309428007063) (lf 116557293076564) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004372998078634) (lf 918828890037256236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564384981) (lf 123153356210272) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 1103500669518282826) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3506533) (lf 7674521151578461880332) (lf 1089541)) (node (lf 15235063971) (lf 7896125281440327368728) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511622) (lf 963869284357554228) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 195719848296484) (lf 1103469879568367636) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81605370723245044590002182) (lf 1143997877296545816) (lf 909828289865531414) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 954862082686615580) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 954865382295502906) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 1130517866417356832) (lf 2056371) (lf 2056371))) (node (node (lf 954862087250813074) (lf 98965107032116) (lf 108863999950918) (lf 954862087250813074)) (node (lf 34638307581975) (lf 123152148201500) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 1144030862041350228) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 134704133701680) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 119855828107354) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672799) (lf 1008900881242652716) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510733373595) (lf 8053932134) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162431) (lf 630578717843881992) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 675621314274443284) (lf 13221666949)) (node (lf 12148056197) (lf 9371900836136794882072) (lf 12148056197) (lf 12148056197)) (node (lf 14564335813) (lf 98963160858676) (lf 14564335813) (lf 14564335813)) (node (lf 15906480301) (lf 137998642167828) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 123154362794012) (lf 1071939182069006358) (lf 5435957261)) (node (lf 7449468967) (lf 100062672109596) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1144016568390041658) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 1130514568150859812) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 981884783385329718) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 139646433312796) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 117654858547286) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 138003206307928) (lf 3244303) (lf 3244303))) (node (node (lf 2214830107) (lf 8053899275) (lf 2214830107) (lf 2214830107)) (node (lf 140200551866551) (lf 94566053969964) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 1130491476527284232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342663) (lf 828744803935240200) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188963496369373188) (lf 3539321) (lf 972858889278455828) (lf 1188963496369373188)) (node (lf 12416508041) (lf 9371954879332323426328) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 8264979114614571089974) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 1103500666028621846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 139646432673799) (lf 855785095410728998) (lf 1812111379)) (node (lf 1466419) (lf 981896874993221660) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1144026463994675276) (lf 15101206733) (lf 15101206733)) (node (lf 2105589) (lf 1130512369261789222) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233365) (lf 102263641915450) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1144034160576069722) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 1103490773510832196) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 83569729044504) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8043618184630142189620) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1130512367248523272) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 765686706665242632) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 828743704692031500) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 810731502655930392) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 954862083760619572) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 137998104920076) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401540) (lf 918817895927611416) (lf 720658410059857942) (lf 918828891648401540)) (node (lf 102266125508770) (lf 963864884028997660) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510062301387) (lf 100063075139638) (lf 121510062301387) (lf 121510062301387)) (node (lf 1666396739890462770) (lf 1103472079396962336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801122309) (lf 918833285130780683) (lf 130849266450480) (lf 46732801122309)) (node (lf 29140480991253) (lf 117654858416156) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 9371954912317672259668) (lf 14698569923) (lf 14698569923)) (node (lf 2105599) (lf 134701583679530) (lf 2105599) (lf 2105599))) (node (node (lf 119307280490633) (lf 1144030862645379156) (lf 119307280490633) (lf 119307280490633)) (node (lf 483381) (lf 954857685714108460) (lf 483381) (lf 483381)) (node (lf 15101272277) (lf 123153356292192) (lf 15101272277) (lf 15101272277)) (node (lf 3244337) (lf 1130522267685158992) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 909828289194442764) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 918817893981454360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101703) (lf 981883681659109428) (lf 14430101703) (lf 14430101703)) (node (lf 65428391780423) (lf 1130496974890811412) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 98959536390151) (lf 1071957876451164182) (lf 1695889)) (node (lf 129753983303844) (lf 98962757812252) (lf 129753983303844) (lf 129753983303844)) (node (lf 5436465227) (lf 8265123232001670463546) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 1103473179177041956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 98963160465419) (lf 111063023206474) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1144037459110920220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 981902374564741206) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 16442441776) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 123152148201483) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251522628260181950494) (lf 9371954890327439704108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224362949183415074970) (lf 8053981290) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309887) (lf 5534689829625983565832) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3391859) (lf 720657310548230164) (lf 73735)) (node (lf 56628540137507) (lf 963853889986805784) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564237449) (lf 98963160875060) (lf 14564237449) (lf 14564237449)) (node (lf 69826572574827) (lf 1130493676490096662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 6711115787) (lf 972862188216320026) (lf 3288604689)) (node (lf 16040452267) (lf 918836583665713180) (lf 16040452267) (lf 16040452267)) (node (lf 1071971074416656582) (lf 102262635364410) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577650871) (lf 134701181026340) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 100062403674123) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 117655798104150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 138004682702958) (lf 3195157) (lf 3195157))) (node (node (lf 1946329101) (lf 9060679792) (lf 1946329101) (lf 1946329101)) (node (lf 17248542881) (lf 7822239241346715402292) (lf 17248542881) (lf 17248542881)) (node (lf 52232909938767) (lf 1130494775062216712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260747) (lf 7969669054559328321544) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1253513) (lf 3359103) (lf 936849887495585812) (lf 1253513)) (node (lf 1515685) (lf 1143997876692353048) (lf 1515685) (lf 1515685)) (node (lf 120410282221763) (lf 9371783759039157452854) (lf 120410282221763) (lf 120410282221763)) (node (lf 17047609518) (lf 1130491477735243802) (lf 17047609518) (lf 17047609518))) (node (node (lf 10403094675) (lf 954857688062918700) (lf 936849888703545382) (lf 10403094675)) (node (lf 3959873587) (lf 112157702848540) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1144026463994839116) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 1103500667102363686) (lf 2007261) (lf 2007261))) (node (node (lf 10330573011789929414664) (lf 1144016568994218042) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341811) (lf 819749698234925100) (lf 4228341811) (lf 4228341811)) (node (lf 66526963769431) (lf 1144034160576086106) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326241) (lf 134703328510020) (lf 3326241) (lf 3326241))) (node (node (lf 12819095707) (lf 1143997876691763224) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 837768493851426868) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 1130517864806744072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359063) (lf 972878683709308936) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 7453151215494289850380) (lf 1597573)) (node (lf 2885984291) (lf 9371756720948718764056) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 954862085102796852) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 963853888912556043) (lf 828753600967917590) (lf 253969)) (node (lf 3288703019) (lf 94564845453340) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 100063612059702) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130496975696117792) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235091) (lf 963869282075574283) (lf 972881985465417790) (lf 117108257235091)) (node (lf 101716973625493) (lf 1008926169741606940) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 116555749572692) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 16845832240) (lf 3195139) (lf 3195139))) (node (node (lf 119309428072601) (lf 117656804704342) (lf 119309428072601) (lf 119309428072601)) (node (lf 434205) (lf 9371900847131911159852) (lf 434205) (lf 434205)) (node (lf 1008925627905638552) (lf 139646433280100) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3473717) (lf 138003205570648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 909804096851623948) (lf 4630683653)) (node (lf 55528894275589) (lf 7896161310237346398232) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630405) (lf 9371927873127721943092) (lf 1630405) (lf 1630405)) (node (lf 13208400242012121219110) (lf 138001058529300) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433759) (lf 112155286536199) (lf 882787996645490710) (lf 1433759)) (node (lf 3288719403) (lf 98964099989532) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 981886980865081402) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 134701180649508) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 98964099989511) (lf 118759604600920) (lf 47832447049751)) (node (lf 105015777091751) (lf 8053882908) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1008923971389489238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 138001461477438) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 1144037459715145824) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 1144008871808630828) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1103458883646619656) (lf 14832853197) (lf 14832853197)) (node (lf 3195205) (lf 828743704423596040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3539315) (lf 7305649324896429572116) (lf 1122439)) (node (lf 10847144912193109417990) (lf 9371909843336049639448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712265) (lf 98963563561012) (lf 1712265) (lf 1712265)) (node (lf 62129856897103) (lf 137998776008726) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 9060565020) (lf 936849888300892192) (lf 10805715085)) (node (lf 1071961176664260774) (lf 1008908577555300380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 8265105227498765598796) (lf 62127843418129) (lf 62127843418129)) (node (lf 206716307161176) (lf 134701314867238) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1253401) (lf 100064618807350) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1144031961552978006) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 1130512370872401982) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 819738698689249304) (lf 4228128799) (lf 4228128799)) (node (lf 17181425824) (lf 819754095073476660) (lf 17181425824) (lf 17181425824)) (node (lf 69825364451359) (lf 137997836484616) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457357) (lf 828750301493461000) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 3473791) (lf 7453367392674450538516) (lf 614411)) (node (lf 1400875) (lf 1143997876692369432) (lf 1400875) (lf 1400875)) (node (lf 119860593524939) (lf 963870382661222454) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654017433774) (lf 137999044444186) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 12013723795) (lf 94564711235595) (lf 7969885243834116915238) (lf 12013723795)) (node (lf 12550840499) (lf 981901273039798300) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 963886875335639124) (lf 5704933395) (lf 5704933395)) (node (lf 69826438225983) (lf 1130534359494672422) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 112157031759883) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 8264979109117012951084) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287332377) (lf 119854821408858) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793625) (lf 8043555118842196099096) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 7822338320538517733428) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 1103512759717183496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178841) (lf 7674728314962298044424) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p38408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ee3739204835b1bac37388fb035a47d416c82b7240b08c414c51f5835a3b6c77f821d00b623ec14d86eb0dce1b8c8fa809f0152076479e82b705aa0f448fdc3292499463e8c782e2a3eb3cf40d68eff11f60a6c37586e7056e0b5414c8027245e3a5403d91f523be035c90451df8582016c90041ad835a076492288fb055a3c6c03e8f3d057e3e9c8f781f91cea01640f98eb501ae02bc3a5871d245109ae14d82e2835b491447d8f3d055a3c6c15f807d05361b9c37192191d2a06b416c83d1069a39d4135805903c6380406991f6835b3d5c0d683d31d6906b692288fb1e7a493c70080d3055a3c6c77f822100b6477c90c8e95009248f404a82bf00fa0a6c90282e323f61e4c7cd871d0946126c38d87891efa3e54142803707ce06b400b51f9a3f21df2924c1e3028148a614d92258f260b8a8efd20923be493c70051dfa4920b6477f80bb1e7a48a492288fb1e7a0ab478d8221057e0ca491291dea49f09d47ab524d85c6463c12d524b90e21df2924c1fd0dd21b9c37183d106ce0f82923c8730ed5491647d92438dd61b9c15c82bb05aa48fa91ec8fb0dd61b9c05a923d0572490615d923f84560a6291ec8fb1e7a47a405b829b0dd21b9404780e101be037423f8f9b1d6a0f847008f95240a0cfc02b807f1dfe0b048fd523b890a1b948cb849f09363e2c7be8f9b07ca48dc7d3523990e21f1291bc4b900ba079c057874b0e9e1c7439287e30f92138c2e48428a46b02bc3b5923390e61d3247dc8fb1ead488e06b8207015e47f43b851eb8d5e1a8c030806306b647aa47dc3d31e7a483478d88fb053a3b6c1508e2700920afc37386e51d6a481413a8e01012602cc8f481c506520d0419f8e951cea3bfc0788221244548c607880af0e961d343a7871d0e421c943b8876b0ebe08240da85c9028548be0fb91e0a45b01240495229a452057c0b681671ca239d4915c0f502a948a606b920500b6081c3b992278e4a1ce4038522580b6096c3be871d0e6a034c902922302ce000c034522380b6059c0a0825b24431d844238782a43f0504034920b8eb647e64388734a3e721cc3ab490f82b6111c2b148fba41a3c6c37286e7121e2df45d4828311f6482c03e91f8921f482c9068f1b00fa1b9c37191f3121e2e2c5e6828323f33cf48fc9208a43721e442a521581ae48028f9cfa700fa48548f9920b0dce1b8c8f7921b07a20ca41a68eff00b60884163825b0f021c943a780af018e018479e91fb019a034c7cd8e271c02010c06284eb012d486e8f786e501860af416c920f1dfe3cf474a805b2402168c8fd80cd24363e5290ec49b08fd486e23f8f9b0936389a90acfa723e648542d18e9524331b9437381c4a42f1ca43c252158bb247cc37386e50d5a1a8c7ca9197241a15b478d8b7b06fa071474a51f38dca1ab435180b303f207dc0f98fa71d2a3ad42ec85a323e63e548cb856d152d484e43d883b90ea20ea908c785015e1ca43a9520f8dce1b94901520d8dce0b5414a520ba40a482675a83d31ead48160ec86e70dca076c0ee9204a40f088412d51dfa3be39d2902ce751d2a480e07e81c8a4030b8c05791ff8f2647f6438874aa3f71b9406d82e30f261c743a580af096e12e48f651f981ae47de17187930e3a1d2c05791f5a3de3e9a8f9c1cb039a394471391f1808e024a8f7c6e5098a13048f6cf8b232e3e528f5c6e70dc602e405d83d0a3d31b9c37191e78166214605a83d08e5b1cb442851e58d7e1ccc38151e389b212aa8f0c6e70dca07228acc6bf22b1477e1a08f56a3bb15bc36f47a78d72106c2e285388e631cc43d351db87362a728ecc52923af1fd436f872f8e5e21b2399c73310ed475610085f8a3a705441ad51d18d7e1c128e7c8650f3b21d43ce51cd8d764732399c73310c61b7a8e6c2fd0645472e35f86dea39308bc01651c78d961c123d1c8790f4547163f788751039470e09e833490b3216434b47f190d21fc28e0c0e707c11d9e3978766900f21e440351bf900e21e443151bd8fda1fde43c87f6a3771b9c1c8839306160a4a8dcc0270052188a8dbc6d10af204f42ab51b585aa0a428d9c2d3052546c620780170f7a21c438d51af8e021a0c43b8879109546b636d91ab8bee207e4338869103d46a627c8526a34f08b41158394a34b0e441ca91a38456468616a8292a33f0efc1c8519b8de617048cd519d8de6170c8cdc21903e60f6a8ccc31d01f204aa2b5c3f70ad5465e26883f70905465635d836d0641464e0be919181ea04aa8c7c77d10e21e4a1cac6e707291ebe43887aea31b1b8c38b86faa31702dc0608218a3131f2c8c3c8470ec1461617f8320a30702f4016422f845a08bc35b451b81f6146a845d08b209e152c84351818b9617ea8bfc0e303e2061410c481190e220428bec17d22f703d409651798b8612ca8bbc64f0df545d637186e719a945ce27187c522e321c43f1456b89a211ea2b2c56b0d4e15928b7c6090c061bea8b6cdf30b4637f28b5c43b0ac945a61f8849522cf132c23d516584620a428b1c4690c95458636e862922bf2194414c87510514576356869f0c9e170c37d515b88d216b2279c4ed09e603128acc6dd0e06218c8abc87910ed3506361857b0dbd041608281c29a27455c68985731a81455e2bb857d1a05455636286dea2a71434287802ca2a308c41698266a29f17248a6c5010b4d) (ReplayFast.packedGroup 6 0x490a666c0430125332e37386e3199e195c66542e98dce1b94666409d814e3dc40fc920f035a2ea416286e70dca0274921920d05d2384c76e8e7d1e1e033426387291bb6117c7898681199b35cc66681af16891ca60188a7b00da097439a80150e3a1f1421542e983f2483c04e9243014e06b45d482c50dc60ba493f872905422f045e38f978cae2f0a394cf711c22387c6e08f75098e29ea174c0d3019a3e5c6e0409d814e07e49078ba9035a02749439209251e1ca48c182e88e531ca490ec4cb24391ca616286e524da1ca40698dcb1be645b43218d70a4db130c2638f7e8e533dc437386e50e523bbc7448f7f1eea190c3c08ccb1ae21cae39281b125111ca63958f750f0a29ec3948df30f9a49b2395c6e70dca39ec778864307d2332c6b8842b03621f3c057872b0ea929ee3be87850e3a1ca439a87cd14f54a3e05392871ee207e490781ad17520b1476e8f0f1bb6131c0699281251e030c90e8f1107d210ac3e287cd0e3a1ca439a878500da001412e528f83f2483c73e92090dce1b8c1e8832904be3c64946c78103ce4a2e39292898e9e02ba943c1f90dce1b8c16a829507a20ab41a0827ca503460c16286e70dca482473e8f0f1e26376c26386811ae633340d89229815e1d2c3a7871d0e4a1cd43e48a7ba45201b204ec0a703f2483c0d68ba900ee027493f845f250229ea942c8610f914a0e16a8f0494f701dc53d86ed0d5a1a6c13d845908c214e46d98d1f0b023d3a940c1f900c21b9c35686a30d023c4c16a84610532158c0138156a4ff117c174527d9eea10ac93cc785102e1f32174c07d1ee20b141748f750efa1e0438e87250f261d3c93986811f023a347cc84c703ce02ba939c6e71b5a333414082e685d301f416286e71dea39ec77e84bd0d02079c6d68ccd015e0a041744f7180b60174777409d814e06b45d480db013a0b143738f9724e63dc422f8f131dea0b5412e927784360a62939c45f1f313e5e06b8f9724e33acc1e98f529f2f035c04e82c51ee23dd474e83d31dc93dd6110825c9ee3036c06b80a3013a1e1439487cd1ee23aa41e98f449ee310ac21783e50a8e3dc4229845d1ee93dc67b884571f2d49b61f4842aa4d311147955255890a025a90ec6e524392ea65d492551bbe0344939525584f63c7a705c6e907c12ea60d69269014e3b841678ba903b207e40fb81f31cfe01ec9364ba99c16029c77081ad24ee49e47808ba924aa49c25d4c221059e016c37286e3241e39fc5d4825d0c763cac8cb8f2d0c863ce493dc5a31afa19746bc4ba9a41e39fc93482cf00b61e04392874f175202ba93cd2691dc20b3c02d86e70dc60b5414a82ad07a20a641b38329043609f412d87850e52116422687cd1e4e3cac1f2863b085549de373807b00fa39fc78091e105aa009c14c5271a4d20b3c938926d9e3e09dc13d926ca4eb016c373825b240e086c780926f85aa0a6292ad21924a9382e0d69269014e3b84167805b2486385c90680791e0249d493b926f015e382c72f81eb1e7149de1108079059e016c372874d0e9e1c84392878b0f02097431d8f2b232e3cb43218287054a3b0413b8f1ea4eb385c06592739d4649c61e98f1ea4df01e40ec81f3015e032c75152698dca130c26392539e5a465c7954e0ba41e39fc5d4c1e71e71029e37386e305b2029c0ec83d1069a076490c9252814f06b49348ba92486483416c80630dce1b8c05381f307a60f441a68f1f1c36481425a84bd099203140738f98814f1ba41f082cb00fa490c90682d90dce1b8c134833f04de0f440fc80a724da48147058e071c1e493c6e0526d9d463b046ef924f1cbd481603e82a1019a0022053c6e5014e130c26484c7240a49ae8cb8f86a4d32ea4921920d2489499e07580f1245e39f2932c06900060502931c2e9015d49864398794a4bf132c0625257a4ae02ba92ec8610ebd496e3af925990c21d3a92bc751230e05025d4c26d17510ba63a982e90f331ca43cc5253a4a63a4c0f58e52a4a7078c0f38e72a453001c2154009858a1b9417192010f26002402c805d0e3a396c7348789232e0a1c3218e6aa41301ec03e8e7ca307036c0698df697530b6447d8063035a1bac37386e30d5e1ab415b922917520f4419f834d2412031490c91f1020e494c7828e631e3e3a0c16581e300f612d435686ab00b2480406d80d31e96378c02184cb099a025c8c184a30801495673f81e31cbd494e78f8ec5053a3c12918c7d308d938ce438875a97531bac16c88fb056e06b405981d903f207dc0f9924500fa0b2c5d48ec11cae39e474c8ed901ae1324719923102ce3b141378dd29c67072c04980471c652ea60d682d911f64914165807d03e607e40ec8ba91d46397c79c84c9249e494c6ef523180b248c2929c26f1e3d493e02c803501a2059c8fec0691d5f02bc8fe8734975306b416c88fb2452491410f81f303ee07e40ec80c10dd60adc031829d17520cfc1334ba9a49e1b9404e80d701b62ea4757921d1d5549462a98146a49f0b2c03e924f0f261c743a58e631ea6016426480aea49f0b2c37282e70d02398c7a58059175248747a3524584e23c1291ec8470edd2ea6165807d0dca130c3218ba9050e1e2c390874d015e035c73b85a31d6548a600e86eb05b223ec15b826323d2024a904c6e901be0f82902c2cb00fa3cb47678eab1f260a7406b84c92401)) (q (ReplayFast.packedGroup 6 0xac14c8f0f1e3218ec2a98d4e9b5b1b9c7888ef105aa0a5414c81b10536009c755922f01ae0774745807b23be13247c9446d8c723a647a380a7013a3a6470581b1018606b45d486e5090600a49178ee50dca465c1628eb91cd218ec6d68e0908da0a847034eb984fe0b147a28e83098e18ec0f192051b5a38242368e1a9d330f4c74c4e1f8dca465c23f8e1f09363e0274cc07d0c7202740d68ba9058a029c3728e991de2396474e91970706131c7774e99975209ec334827700fa18e404e81ad058a1b9492c829d1cae3b3c74c919703ba3b3426392428cd3035c0698dce8c732ea431c866901ae034c1e98f788cd306b47b886431d7218e433484c300fe2ea4162924303ba496414e83d31d3309dc74c52598442493e14392258f121c749125243853e477a7b8ceb90c7206b4261807f17520b147b8920d24863a7c927827b1bb5493e0ee924f04ee3af2921c3d30c713dc631c86eb1ee247a613b82b69ee30a6c75c86390cd206b4261807f013a2ea405386e705aa0a640d88027245e3dc48ef80d701a63de613d8dce9ee307740f18e769d7318e433481ad098601fc04e8ba9014e1b9c75c8e5b05aa0a5414c81b10536009c72a922f01ae394c0ed91de9d7301fc16286eb0dc609fc321822104f609dc6e48e57056e034c14e8e09050e2f3432e878b24c20b9a31cc09d1cc618e40f58f528c73029c04e8e0b03620b5435186af06b607cc8f48669035a130c03f8ba90dca1ab47828643240a386c90c8e830c723d4c2d18eb901a6378c22e8f4f0ace3b162a48d349d73477c14d829d245a3b1231cc1ad014e027470581b105aa3c143218669098601fc5d482c51e96036c3408638908b0a747074669814e19a4772474383d63bf2334c0a70cd20f4c74e4669835a029c5d4809d1cb2130c03f82c50707077413d82771bae493c75c41b18dce1b8c35786a303e60f4c1ad83d0813b029c0d686e70dc607e404e81b105aa21141e883411e8a18ec77242e59de218ec7bf41b1813a07e490781ad17520b1405386e524123de41c18d5505ca3bc48cb8f711dde131c5d686690caa199c0d8466f90e61d0a0d8c6e70dca1b8c6c08cd9050206c49314669814e2ea45d681ad0cd219ba5d6c0db019a3bd490e8e108cdf06b405386e5232e3bbc2638f7117520b1433782e70f261c7492c8d788cdf0a7475c82771dc919a637186810cba3bd490e92431c220a845e642e5835a029c0fc920f013a0e0c6aa8f7924122ea437282e5232e19bc14e8ecf04ee3d1a172c1ad0c7608845d482c51efe49ec33482870f121c743c982e505c61a040668f81243a387a334c1ad0c762ea437386e50dc619a432a8667252248749218e1f175a2e2c066927ea5232ea437386e50dc63e046c08cd901b649fe0d891dea4f706b431d8ba9058a1b9c371829d05423b3470f8279243a3e048c184bd0d0218e4333828119b118e6110805b0dca35e431c871d1b731e4c1754d938652481a6aac6e51cf63a2c31d91971d110e0e7bc81f9241e02745d480a7035a1bb437486e50dc6190c1c18e7b0c763a24749927b088a35e46dc85d90b9635546c9855d0c1549ee34084451d190e0e0d68f79013a029c1c186431dfa1b94371927aa4b31d2c3c482870512087c0d88eb9015e09e40698dd6870706b47bc81f9241e482404e8ba9053e0e0a31cc74b0f1202bc0d8828a8b4b455c41343838c6618e41108643058a1bac37286e3050e1e2438e879305ca19745e68d7d22ea0adc2d283830472369492ac62924371a5c90d8826a4630df465e4f7983f2483c904809d035a2ea416280a70dca1b8c76e8e7d00b618ec78791971ef23c4478c84c303ce168c057874b0e3a1e4c390c2eb05c3197432a8d7c813b07e490781ad17520b1405386e5013a465c17088451dba3c6473e8f11099201fc7bc805b1e32079c9008f190b46079c03f805b0e4202bc7bcc0db01a63c4c2238dda8e430a6c03f805b0e9a1d3c39087250ed61f4c3c0825f04ba0ca4008801523d206d42358485010602647094845889a49fa170c1f9013a483c0d68ba9058a029c170866f0c86382473d88451df9382603e805b04423dd4143877f13a721cc3c54845835a029c5d4809d03f20b8433786430dca168c6b8466f80fa07e43729197241e3a2c7788f9303ce13248ef80db01a63e342238df285c301f43729197241e0b1414d829d054219bc34082e1108a3a2c7788f9303ce016c7ba84c9242126b692c8780908b1b942618643108a274c02d92551359274e2618643108a01f470489d30e4a1e047ba8db1888a3bd24e9c74f015e079c73c8e8d00921caa422c07d1c4a3b6477e8f990092016c07080971eea1214251877f1ef21c841f392308cdf483c1628db10986190c33788450e4a1e044e98efd251f016c7ba49d38dca274c6bc8f7524ab168c73d4db185420a7414d807d0dca465c90782c51c423a2c7788ecf1f26016c7ba80490992079c3c087250e9e02bc06d8f8d0e570384049446d853a0a6c03e8f71058a1b94371868119960b841408db11ae21cac33180e1243a11b405785df8362177c749446d80fa3dc43a6874f0e421c943e987811eea3bbc7788eb907d211b402492548e5701f47b88ef51f023a347ba84c70e561e02946c6571aed382603e8e111c1238949468f74a50f1d2c4388740a4ff1b9c16a8295250e) (q (ReplayFast.packedGroup 6 0x1b8c2e485cf06e6299a962c05725894b561c083b0a5a707f409b92ab03f54b46392879692e702fc373821b044225ca967c4a301294b363b988610e724b2e0b392c981a24b1e02b8070a58b00d403452c382ce0344160921e8cd3019c33452c180ae47f295fc2c9057e3c8a95ec057006e01aa236c6e508d94aee1688f1a9d7b49f478282691d794ae606080bf01721b947b084830056099a95bcedb04d23d5a95ac5f309d1499606080bf1d5519a606886691d45487e02b9265102e1e1412d8011000a487a932c0570e7a1d8c93252b3899247ba4d6c9ad04bd4ac605783b5255f1d44956c8470f694aae0f781f725531ba41ef52a78dca13042628e6b232e39a2952cf23065e397a919c017015e48cc38f4791902e1e4291fc6e71d8248fc78052a39d2a0e0478d47c190c21f023e7c7b90f9d4a1e94380aea5431d340575171815e45c4271529f815e13a48b8d1710e954a7678083811e454a6e3948206a533015c064808500d64a5e3928744a52b03c40a0529387020a12948c5010b9216a2941c5c91b1549fe03e8284a4fb1b9c939527ba4ba1dca93bc7eb0f721d223a3c791102e1d1a939c23105a60a6292cd2251432306c0878abaa44b48940868113160d4896524811513e147a673986ff1ce9460e27d858123b11cbe39787f4a2eb1afc36e4e7790f6202643a880890cf21a44334c918ea602ba4eac7fd104a22023f7c8750fdd177e72b88fb0bbd25ce14c8f0691f71b9437486e723060f7a2efce771cae3a1464889731cfe0b0c37486eb07b6177c73e920913aa0adc73d82750442372c14380d32449177e3748e571d0a0f6c1b685df0dc60b5c74a88fb23d20e5c6314c918bbe395c35786a304ca256e1b3835691f73a548f491748bbf395c7428e770dd223ec73d85df07b60f7c1b3895a91f71ba447d89d519170d9c1ed49d59d0a1bac4b982b704d23a0a4b9c6e30dce49645c245df9cae1ba41ed836706e6177a4adc6e50dc607c41088e531d260cbc6508c8b0b9632422efc05b1cfe395c74282c31cee1b94371897313aa2564650895b1916499c3be88710f260b8c06380c50bbe3a548f4c6ff1d2527564b98e571d0a39dc37186eb0dce0e9c1978bcd13aa47a24b9ce571d0a39dc37586e7170a25cc638832f23d3394c0aa8027053247a2933c05b0dce481c12d92771cf949665e683a716e9460e0f781c49cef0e6473b8f710dce0db41ce8bf69ee31ba41ed4e7785361b9c9068f791ee239f4741837307a638448c18a291cee394c0b38dcaa4a31b242e78704a45f1b9c917524383ee0f42917c297052a009c05f91e0a41f00dc03651df9e960f828c1c2751cfe0a7473c516d83ea483a7bcc2dd01393dc60fb92189e97037c8f84f478dc60b747a2c4cf0cf521de43c887723a11d5e3ab88730e6d3b3673e86431d153ae68b68dca8bbf12d426984cf0bbe480406d8f991f1a168c7464eab8dc619fa754c00500d93a7e0738e99899e031272bc09d05ba36e270dc0591e323c3c93381eb24a111b626284c108d9384637186e703f20d041e84e0f81ba3332704c0b323e137ae6d684c11e31211603081f9108936e63718676908b0d040aa478990e21e223a1c743108a384a6d6c6e51e22465c7874c9b85aa1b9c14a829b23bd2eb643087809753034c0668dc08e870aa41508ebc8e531dcc392c8610e711c763218ef08c73059c103446d9de2465c777438380b202bc92d8146866303ac0788c9a813b0cc405386391de206b45d4809d0e3a11b476e807d0dca465c77784c71cb20b141e983831d391c7637291971dde131c72c8059175a0b1470581b105aa1d0c76e920500fa3844057921d0e963bd438e86811b710cc604e81ad17520b1405386e500b60cc470581b101860b543949197090600a41f1922f0e4a39a472d84c70c7649f2392d2090dca465c02d82c51e0a3d147418221098e18ec0f1825d240a1e0470d8725243a1d3c7a580db015d1ca619886391e8d0cc613b833088db1b9c37286e305aa0a640158e08866318e404e81ad17520b14372827b0662465c7358ecf1be6034c01a846d05c6016c3cb87250e7201a40b383d31d5511b614d829d241a3c42198c27b00b618e404e81ad17520b1472b846d1d9e3b346e98e99098e18ec3948ed30d0229ec12e825f1b3a36cc112833122c11ca66e98ecd00b648743948e0e88db06b45d4863900b60b14053821d08da37cc172926d1efe034c6d6446d835a2ea404e8e5706e611b46f5863b0caa199c6f786e31d3e2a226f5cba91d32087402d81ad058a09743be871d0e6a37ac6f7803500d23a7e0b383d31d513a6606980cd230648746e04deb835a131c3be871d0f261d045d486e514f63a7c90e84cb22d2370423f8deb00f20aa401e8e989d3f06b45d482c51bee1a041739273053648346ed4e99890a022272bc05b058a395c6e48e69043a034c263863b1b5b29ec12e4c9ba45e39ea236c639013a029c37386e50dc611b464d8e6b1d32396a64dc46d0c7202745d480a7035a1b9c37286e31b5a326c76e8e9985aa0a640d8802b1c16382624183671a9f03041e84c9b8d5e1a8c64d835b2506353a64dc6e5232e0164162837306ce0f4c6a780c305aa120c7878e9f00520f8c263863b01ae07749178c9b14f204f421887c924124a2a6a7c6e5232e1b9c37186ad0d460f4406084830ada) (ReplayFast.packedGroup 6 0x1b943718f071cb63c6478d85530dfe34e2914d2650d5a19a435181f1084a15b40f9800901aa032406981b124fa384c7038e0907021f1475285a31e711f168ff87c5244f389490e8f988f8b1b8c37387c4a3ff389c90e8f9a9d4b3e547c986ff1d4938267b58f631c3a168c7044e07a3fe381c90e8e6c9c273c647098f130b46487478846698cd20022908ce751eda03c41c081b8a40b015c003806a9e2b110c78a47558eaa02ba144c3810c860a228ffce730b4639aa8fbcfa70b4647a2766ce671d9947be02b8762a3db1bfc1d951e98dca47b27a9c6e51ebe3dac8cb85a31ec13c7e6d685a31e313b663218f609d9b3c1c1658f6c9d8f482437286e30dce3b1c66181b901e247a2763d2a30702396c78c86ff0aa617aa75ec48508fd3ad624284e29d67015c0b3814285130e841444ea58d5a1a8c212856d0dca1b8c3738cc3196a168c2a98e6a9d3b177c7668e949d1f190c2384e6785924aea731c74b10e21cd402b920e9c6f17cc94f4e2d8e4a1f9a004c009036209c478f47c58aa61bfc65a4009818202fc371867f00111d0e02b9228801338b495581b124fa48240ec8057014e32240048ea51d0a3db47838f6b03e21d0c73280af01e21d3473188730b461dac1be81b8801306c493e80a719121ba4747874300120f7a3a1c4c30f8900260d880a724fa322474792ab2412076402b80af0e9621c43c980090dfe3c647a982691cce3b62004d2ab036249f490480a71912076402b80af0ea2211c3da81f10766002472d83811ca5002695581b124fa48240538c8903b2015c0578751108e1ed41d9874b10e21e4c39a81f11d1e1bac0048f051d7a09a401a82b705c601a43a181631e9638da004d2ab036249f490481d90702177c14080089d1f4aac0d8927d2412076402b8f1b1f4e47bc057874b10e21e4c95b8e67853a0b8a3e2c6e509921f12731c1d918de1b947b092b9232e0ca47af8e598aa60e0a72ac1fd07bd38b637481fd0362030437180bf0cf6029c1ef4e2ba4da3e2c25f8f949c171d2c05747398e7221843cb82ea9c1348747b04c89a57e0b0c7834c77815e47fc1754c6f8dca13042628f61232e3d7a635cc6b059e0b447744c6b9dfe0b347b647c5898e1e0e9358f92836306c40f881f925511d8e05787618e9621c439a806c86630dec661425f8c763dd20fdc643197906c60d892ab03b202fc02b86e71ca63964739807b03f64a9c12f8e5b053200ac9328e75059e0cc406080b90d461ab431d8e69087211242b3475ba422097212fc1b1018202fc371825f0cfe39d2198c25d0f0a205c3a980af01a6397a12fc1b11cb20b1c73992a72556394c37286e704be39ac2d186432461097e0fd92ab1ca601ec0ec80c100ae1b948cb847f090639a42428029003e0f8c1f8863b1cce00dc21587c50f8e1f24438887310c21ef438f874f081e005c057851d01de03447158e551cc6064c09641fb817e1b9c10d82210532396a0d8c6af0d4604dc3ad81b1074a0cbc1af876104be0e9409b92ab03f63ce4078832f059a02fc02b833107021d8c12d821d247d1d8e0ec86e50f0a1e0440b88610ec61ecc0a383b50b9e17641088c8884bf1d6c0d8832f026e1abc35183a506be1d8402b80d324ca1e0c7d3807b059a1b8c3738c6b1e320e0463b825f18e131ae0ec80c1017e1b943738299052a00ac14d84832402130c7c9478380ae0b3419780d324ca1d8403d92ab03b202fc19887830dfe13249584973a55e02ba3c1c6e723ee4a8c14d82948ec30b3495581d9018202fc3718e9324ce1e0443087b3076a1bfc33d8e9486631b94373876118d906c695581b11d0a0cc4752875b026e1abc351835f017e1e0c4b992ab1d0a01ec0ec80b3017e015c37392a501a60b049328f6d0992480414d82951e0e481414e8e1d245a3b1a0d8c0bf026e0cc40d880c1017e1b8c635867f1d6931ae329809c945b001c036485790ea215c34b497392e603c403d81d900ae1b943718a2d04b61e1440b87530ec64a540a3816b0aa63d9c7af91971ec213042d180af191e03542e78f630c0a3222516c2c11e451e0e7b581b11d65097e0ec80c1017e1e0c12f8785102e1d4c057866b1d563e9a3c1c0c1017e1b8c333867f1f4d1d8609b86a30dc61b9c3568c770b9617646378c6b0b26159a3adc0bf01821b8c3ad867b1dfd1d6e1988e9d1dfa02fc09b81b11dd21abc351835f255639ec37286e30dce1ab437f875b1dba0e0463b8cc3041e168c5168ef1027a465c2b68cb48eb70cc474e8efd017e04dc0d88ee905a211b49558e7b00f6076402b86e7052a0a6c77080d324010cc696987611dfa0cc40b380d103fa076402b8e0b00e21cd439c887110c21d6c3b9814325ae08323b0d2cd02ce03440ec8057041a38243ad876110e2211c39a87930ea21e0c034802f0002001401880371d1e3ce42f98e2c9d1f076406080b3017e1b8c16082e305d602bc12e829b0cbe024c33d8e269c5b02cc70b8f27259e3cc2704c1d901a2059c103820d25b21ba40fe83e12556015c7168e09244e1e5a716ce791d2617c496b8e8f028603ac0768e2d009a0c7c0cc812aa5b31ba437381fd07c2059c06892ab03b202fc02b92c50e6a1ce443888610eb61dcc3cb820d040e382473f82c105c60a6c14e82951cf938260ec80f1039607340a192d71e72389472782c105c60a6c70452d78dca)))) (q (q (ReplayFast.packedGroup 6 0xa248cb8f87098e01ec78c927d1dfa0b3c31d877d05d23dac0f28c768efb06c43be4c778dca465c3a18f86851306c4144877d81a63ce2144c1b11f260a2472b8f6a86f7029c77e42e98012015c37186e724fa0b549068efd05320f4414d82cf04360ca412d877d10e21e4c1718f3885133d9c0d88fa7098601ec02b81e505a202bc3a688730ed61e2c174927d1e32190c1c08289051600440d942e983623bf47b38fa7098601ec0f280571e720ba43408f9906f611147c3437b8c760dec66542e985a231da0d8cf6703620ba46678e1119aa032406a80a71c1133561748f670362333c70881ad05964acc0f3807b00ae1b94057874b0e9e1d4c4388861102e1d043f187c91092029c7918f530cd23d8c69c8e088ce30a8466a46698cd21a0433880570dca384c32a8e5a9c27015c3728e129cb713a427285c9090a10a41f184809c23079c03d83811e160b249598057015e38443a886ff23ed386e27880c49c273c5421783e30b923ad42404e1184e23d5a69cc2a10996335675e8f90999f06c478582e91ece333c37281b1232e3354959807b03ce06b41658057015e1d3c430878104be02747744cd5813a3d7a667cf6703620ba40f3807b0dc61b9c1c08cd50dfe333a66accd5019203548ff4cd59dfe088416486e52566015c057874b0e9a21c443987350f160a1479e8e6305420fc4713849f09012d2669c84828cd3015c37285d90b9610a427183e3090a1202174cf6719aa0ba493e80a71e0d0ba67b38cd5035a4acc0f3807b0cd20ba415e82d51ea63ba4791863b0ec7034c3a142e98cd23d9c66a81ad0362384c174875f858a0b3c77042e98dca1b9c14c802b0902121424184cb232e4acc0f3807b00ae02bc3a588710fc62d242e5875f05d2139c77a863b1f011d7e32b865d199606bc5a141ad835a3db2334ccd50dca06c48cb8f672566079c03d80571e363b7478382cf0cd2384c945875e8cd33d9c78d8edd059e3c7c0d886e5018611fc241848507c619a43b1475f8ebe002437186e707a20ca470d8e5b1c223c1266ac1b119aa030c15e8e671e17034c06a8ed9243a3cc2733cf670dca06c424183f12566079c03d8057015e1d2c43887351cc61bfc5a4c6e30dce2d22731c057241e3df266ac1b11ece4acc0f3807b00ae1b947098cd524fa399c0578f7922d2398c7854f79a4fa3c4c78d86ff0dc61b9c1bd91ed1e01384e00486e7018e034c06480d51c260a6401180c509963cc266acf67074a31ac0d892b303ce01ec02b86e30dce02bc3a588710e823de437f8b49969206bc667ccd5199e195466c4f91806202225a4c6e316a62d3c32a8b489ef301ec37286e71e360a5414c829b005608ac2408edb090a48ec01a80891c4d06c62d181b11ef2168c7c88f1103620af47b38f952566079c03d805707021bfc79680d3015e1d448fbc8470f6a0eca7d1c54302b53e460d882bd1ece168c7ca92b303ce01ec02b82d51ec23cb437f80d3015e1d4442387b5076606c42d182d506f63d820d8cf670b463e540d88f1105964acc0f3807b00ae3e448fb80ae9f233d9c2d18f9503623c4416580090dc61b9c3a788610f023e447b083d106523e8c0538ef09f231d4442387b51f2106c67b385a31f2a4acc0f3807b036247de0698f2c9ef33de47b051ed8d0233620d8c0570dce49f414c8ef104560b3c0d84fa380ae481a7c8cf950702079c16591ec9eff133c7624f678dc636e406186749e2b015c2154ed981a6032470b47638b46079c03d80571c2636b40648031098a1d8a767c0af0e9621c43f184e49d8b1b8c33a4cb58dce0a640118cb49d4b039c1ef4cb58dd61b9c14a8299018a08ac65a4e75885201ac732c54302be055a703c4cf1d5534e601280c49a6b0b7433d4cb581c20aea659c6e30f8b0b5c33d476185ae0a62334c07b01aa48da0d8cecf015e00d43b04009a55600240698e7f0012035406480c1017e1b94373866903e61f1470f8cb51d5606c46598f6b1f263e9c1c081fa996706c465a80090192035406087c51c3e19a40f986e50dc61b9c69c8cbd198632cc37f8ed899671b8c65a86e70dca34e466180bf0182002406a8eab0cd207c473a8f9b1a6a32cc2a485cf1f46181465b4d358cd207c405f80c1001203543e28eab1f3634d47c54d39836202fc060800901aa1f147558cb50192387c33481f303e21b9435186ad070239947b68f610c8634e42b38ec51ecd34e633481f3001203543e281b107023d8c2218f5e836302fc06081b1001203543e28eab196a19a40f981f124fa1b943718f071e1e396c78c8f1b1e261bfc7038d390a923c52703c1b1001203543e2927d0cd207c47898f0f1a6b1a8c35684430acd32d600480c901aa03043e28e1f0cd207cc0f881b124fa02fc35186e30dce1ab47a98f1f1c0e0e0475591f71a6a3e4c37f8ea50ace3e442a48cb49d4b1f1406080090192035470f8d351f1a110c7bf4d358f8a19a405f80c10362002406480d51d5647dc93e8f1f03e63d4c1c081f11c0e1b9c2d186431f0e34d47cf816b041e28a269ac00901aa110c7cc47c58cd207cc0f8800901aa03240d8927d0dca1a8c37186e70d5a10942b69265245248b469a8381197a32cc66192310c861bfc75287c51ce548c67d385531ce934d635686a3084a15b43728f6b1cca3db47b18e1d0aa6487476c8d34a45b1ab435184250ada) (ReplayFast.packedGroup 6 0x55490842e184be029c1708db11ddd0b8612f80a71ef201ec02b8c7718d602bc3a588710f261d7c0d886e50dc60b8465d84d70e420cc26b8c65d05d50cc63af807b00ae02bc3a588710e6a0cc265dc25f18ee029c0d880090dd20b7c7878f8b00ca3a9406242e18dca1b8c7898f9b09ae0b8490744d7815e1d2c43887930dce1d6c10d826a84bf029c7bc807b00ae31dc63580af0e9e21843c0874d10e61e2c3b5874b10e21cd43af81b11ae6135c65d83811dd2097c0d64cbb836201ec37286e30dce32f466181b9197600440778667050a3944731829b0542013c3958e2689af31dc6358f790ebe06c403d80570dca1b8c37384d71dd23c1c0d6863b1ae21d6c6bb821b0cae35f614b829b24c5135e0d880a718ee35cc7bc807b00ae31ac0578751108e205426b8eff1df23bf226bcc771ef231ac0d886e50dc635f431d84d7241d35f60d880a71ae601ec02b80af0e9621c439a84511cc535ce37286e31dea3e6c31d84d71ae531de6be8f7f257e1d7c05386e91ec6079463b829d1da636e613b83da9afb3dfc3af80a70dce3bd47898f63059a0b5c14a81e51af91d7e3af809d0ebe029c7a38f308ebf029c79892691e4607946dc81b11d8a49f43af4db9814e3cc42678cd1014e3cc42678f2303ca06c403d805705d23b84057874d10e61dac3c58cb31e024a747a9475f9cbe3c02053cf0b014d13961c0832f18d907ee3729252814f3d9c04e8f67014e06c427281fb1ef23d9c635807b00ae02bc3a588710f2613943af8d798d020baa3afcf6718d601ec02b80af0e9621c439a80a709ca0cc68f4806d00f6015c057874d10e61f4c0d8802f000e00c42358c771c4e121414d809a83f749f4766833103ca07ea198c6e5035a3d7c7838681232e35e20fdc07b00ae02bc3a688730ed61d2c438873524fa3d9c05381b1035607ec198875e9afb0a6c63bc07b00ae48023afd2a31ef919ce37286e30d021bfc6c044e59ece029c0d886e50dc63c8c7958f3d232e3cb479c86ff09ca079403d805705a202bc3a9881710921d4442388150e9a21cc3e9874b10e21cd40d886ff0bce19cc26e8c7689cb35f432a8d8085cb030c33b40a783621b943718db905ca029c8fa9237241e3b8431d84d7a51a35c2172cf791b720b9493e8ecd036248a426b807b00ae1b94057874b0e9a21c443987e30fa61d7c0d68f070d023e542728ebd1ec11d7e6dc82e524fa3b3403d8057015e1d34439876b0e9621c439a81b124521d7c1c08f7c8ebf1b94371875e85cb36e426b81b100f6015c63582e5015e07940d692371e450b96635874b0e9e21c443087350f921e041728ec5246e48c403091f6a46f1a0490751f78a86002402b8eff246201b4038800502be096c194815a9d8b1b943718f231dc23cf479c8e658dfe18ec6bb4e5f80f6015c95f80af0e9e21843e4874d10e61dac3a588710e6a09fc0d880090dca1b9c94e8969037203ac009800301e210a40358e651cbd36e626b8ec499ab0b5c6dc44d789ae47dc0538f7919a935e67b086431af133560d884d724fa47dc0538ecd00f6015c057874b0e9a21c443987350ed633541be8f7d836201ec02b8f7ca4531b9437186e7253a3cf465e8cc3197f195c65f4cd58dca1b8c7838f010ebf3c6c3408d810dfe3c6226bc1b123ee1d7c26b81e5035a483c3408cd51e45483e37286e31b0235e43338d7299ab015c770920f0c7629ea26bd1f7013a47dc3af84d704fe48a466a8efca45309fc3af81b119aa3ba48ff8efe99ab01ec02b80af0e9a21cc3b5874b10e21cd40d881ab1d6a01b431d8003035a4a8c0dc477d9e4647fc79e475f98d61d7c8fa44d78dd6030c37381ab09b247dc66a8295053208ac15d802b084a01ec02b80af0e9621c439a87e30efa135c3728481090a127c27286811cc533562128cd51e351df6770923f1e7a08743be520f80121b8c06186e707a20ca493a8ee0a3ef030c6dc4f8ba3da47dc7c5920f244f47fc0fd520f9ec613347af51ff8dca1b8c37383810dfe330a7c5d1ed1f3613347c551f79e26133478751ed899e13547c051eb815e3c543a65169899e3e620fdc6e50dce3e1c78c8fa7232e0e040fd8f928e8706c403d8fa71e321d0c7c98f9587d23a3a198c6e50dc61b9c1984f7d8372000c0364f7983ca079c7b54f0b89723c2a4d6c9ad015d3db616392069eaf3e642608f8c9df3399c2a3845b1df13d4e1108ccb999606da78fc7c71e2b21cc3e942e580ae0b9263bcc7708d53c2e37284bb096e1e0a76ec07b059a3ad602b80af0e9621c439a806d000a1d6a198c6ff06613aae02580949ccf1bfc2f542e5884a10a421783e307d238241728f949cb702bc92d81429c271b8c69a4a2d815e1d2c3a7887110c21cd43e48a2d085138461a683d09c131b942414d39a3d6031266ac05700ce3c0476e863b2501334616d8eaa999f1ca4106428983ca01ec1444ccb87420a1263bc057145909ae13582968efb015c63b437b865e487a174c2c3059a3b82144c0f1065e0e0a0d8c6e51ece06c414491971f0e0ba43be87431ed60dec0ed927086f73e9c1bd82cb098e01ec02b822118ef18ec3ad47438efa01ec0f283810e851df606480d5244d1d0e7d382cb0dca465c7c384c700ae02bc3a588710e823ce43a1877d1f32487426586711c491df637186e70d0233643338cd085d33d9c0d88fa70dca)) (q (ReplayFast.packedGroup 6 0x2720d6c009243200bc0d681c980121b8c37382d907a20cfc0538e82835b06b412f80d3014e39fa0d6c009035a48640538e7b058239fa0d6c25f014e39fc7458e7b035a130474941ad814e3a2c03f802f0012015c37186e7015e326c3a7846d1cfa218416e87811b260f42017c02f014e097c742402f814e00bc335806324fa135c33881ad0dca465c23280a70012015c35186e30dce1ab433491e903f63a246d680d322da072403e80290906120425a84cb090a02bc7c0846f0ada1d2c34086730dfe21c46ae87e30b92139a334c0090e42486405380571cfe394c9048e9501a6131c057874b0e9e1d4c4388861102e1f8c3e488490cd238241f184290aa63a4a390c0a70012015c8b68e7f24123a5406984c7015e1d2c3a7875310e2218440b87350fc61f2442486691c1200a41f183f11d0e00dc73a4669814e3a542638e7f01a6132c7468e930cd219ca338c4d319a119ae05381ad05d21b94017919708ca029c00486e70ce207ec7448eef01a645b40e480f70cd519c6017825f05d209ac23280a700ae3a5473f8e7b1aaa131c0698eb514f6003412e426b8dc6134c33a402f9ece1c847b38c6b0ce2097c0538e9508da39fc7458e891cf601fc26181ad01a6029c2ef80570dce02bc3a5874f10e2218439a87930f0200bc729832f135a096c32a821b1af900be06986e7005e009c135402f80ca029c02b8743258a01a473c802f006e08ac01683ef1d0d1d0e004806500ae057c0aa83291d52096a338cf670ce21c8693e825f08d919c67b38c6b04be109471580a71d2a3a2c73d81ad0c7601fc05387631cfd19ae7348e43065e058c90f44d7a57e3224780446d814e3a7212fc009243106c691c8734835b07a40f68e7322da3a4a053c009014e031c06880d301aa06b47518f31013a0b7426783d31a7106b605380d3036206b412f877d1e710b860c3835e84bf06c405380d301aa06b47988f0124fa3b1493441ad814e035406980c70362002437286e90dce06b4267825f1e460e044b480c505b63b842368f2b05c231b41ed92a506e6056c51381550aba03d479a81711c7511b60d684cf014e034c00480c71db21b9c37281b101aa097c791838112d2031416d8ee1243a3cb4051809f00f6015c37483e905c231b41ed92a506e6056c0aa854301d610a40dc92470f8d0b8600481ad099e029c06a80d304be3c8c1c086e703621b940638969018a0b6c3a141ad814e03540698f30814f029c04e80a7035a12d470940a7835a06c437286e30dce0b8405392b308da0e0465e8cc30cd63e9a236c1ad014e4acc7b540a78ce2029c16d8e06814f06b40538c6f1ed5029e05386e70dca06c4170838112d21c8400486e91dfa3e1c3a18c6d065e0f6c739837302b6289c0aa855d01ea3e7c0b88e4e814f06c405381ad096a0b8426b86710e420e04236827f0dca1bac3738e1f243a0a8415c8b7c88db0b841c086e703621b943718cc3035a174c65b84c108da25a400486e90e8631b419783db07be08541b692a715ba289c5f78155021a03d472247438d5e1a8c4ad47218ce2135c17081ad098a3dac0d684c5097e06c41c0827f0dca1bac3738f93243a0ae471282a116f919c60d680a70dca19c47c091971ead19c60d680a7098a3e6226bc1ad09ae07ec2608f3889af06b42628f3885c306b417092b31f4e131c261846f8dca1e0a198c36b06ad0b860d682e11bd6131478c42e1896a32ca12fcf311e020b5c65a41ad835a02740d6875f014e002437186e705ba0f4412f82bf05c23d14194807b1dea0d346688e6d23da45a407881e31cb10b863af825f057e002437181ad0dce0b741e88329014e01ec02b92070f0a205c3a980af03ce45a433d425f8ebe029c0d682dd1e8e002437186e707a20ca402b8f1324fa483414c8ef50536086c160924c835b1d7c05381b100f6015c3728f7904be49f464480af0e9a21cc3b5878b0fa60b84198867109ae3d8c0d68f5f232e3d843218e8f08de0054242828705360a8470e871d81c2026226bcc891ef201ec1c081b909ae0044077828505360a8414e92270e3919c619882e1014e3de403d80570ebe097c93e8c89015e1d3443987d30e9621c43a081b10dca1c847b181ad1f2a3d8490e84cb0ce23872390c33105c2029c7bc807b00ae1d7c12f927d191202bc3a688730fa61e2c3b581b1070206e400880ef050a0a6c150829d09ae1c748ff87428e3b39447138edb009a1caa26bc6e30dce1b946618cbd197e3e6a198c0a704be49f47898f0506621114787433184be49f478382e11e363de403d80570ebe32240578751108e20543a688730fa61dac03181b103560024374833107be3b1c3a181871f46399a198d27d068648b2170c0a71ef201ec02b875f04be49f464480af0e9a21cc3c5876b0dc60b6c17083311e8a3d8a198c2db014e06c403d838103720044077828505360a8414e8e071c92388c7698cd1009a02dc04942e185b649f43718f451e25097e0538f790ebe06c403d80570dca31dc63580af0e961d343a7887110e6218439a87930ed61e2c3e9878104be0b841988f631ebe06b48cb8f611d1e0f9c21d8f5a866306c4053827f1f1631ac7bc807b0dca1b9c1c08cbd0372004414282a11c3e0cc438e8efe86633de403d81b1070206e400180eb0dce1b944b486e31986002402b92071eea01a41948d7102be) (q (ReplayFast.packedGroup 6 0xd740ab486990b21e5a430c1670edd217e0af92c686bb1b5c1ab435586aa1aa41ae485da4f210aa42dc78f255a0ec242cc72500d901c602b807084bf016c12f4855857e493a135c07904d51d6e02d875a90a7016c4d6484980ba29ea423c07d252520fe06a84e2907312ec95a483780fe3e5241ac4c91ccd0a261668288906301e494c482d8dce46920e4c1dd039120ae0ee8eb2904b0774961482380f23e4240cc6e7233d01b602b806c80df015c037406b80ae01aa0d9c07b0365096e02d825a811301e4044428780fa0a1a0dac07b036906e603d81b8885b0174216442b80ba10aa042c079010910a602e842888630174218442f80ba10ba0dbc07b036d098602d8260828f01640a3414380b2050a0a2c0590289050602c814088d701fc235408780f2021a045c07901150a2e03e828a88e301fc238425d830e097240bc86910b1205643488348ff721a43fd480f90d220aa3eec8750fb91c8e430872290032184400475990c21d623e8c8711c151c6e438871a8f7721c43e847ab8f761eaa3d0c7bb0f411da63dd8768900b20944114803904a203a3fec8250ff91fd641287f48fc320943f047eb90a620fa3efc853106d1f6642987de8fa7214c416472790f21c9a3e4c87910711f0e43c88308f731ee440c47bf8f7220123dbc7b90fd51ed63dc87c28ef7205c3bd47ad908e20523cac84710051dd642387748e3f21cc38f478b90e61efa3bcc8730ef11a5e42f86968f0b217434b478390b61a5a393c8550d2d0e8e3d683a2802f1c9c00b47238e46005a38fc71f002d1c6e38d801680d3034402b80688f030e040f282c907611df602d8f6c8edf03c402c92488cf7076c33d476b809a4662192c6bb0649099e03182668e271b8c38947118dc61c42386c6e30e190e4637383908e171b8c385470f8dc61c3a29dc6b90a7516ce37285b28b6b1b942da45b78dca16da2d8c6e50b610556030815482b701840ad415d80c205720acc06102b1055e03081568a831ae42a0453d8d7214f229cc6b90a7114fe35c853e86471aec19143278d760c9a190c6bb06410e4e3738392871f1b9c1c745b98dca16e23b1c6bb23091d7e0319150801300246fe4753801237ba3a8c0091b911d3e38a86fa8e9b0b7474c474b82e608223a1c06103e2061c0aa4069a53601a2390c1f100c205f4915467b80f603bc0e581b28cef01840f8818502a919ce32782b68cd30b0c06b82e28bbb49843c545d78c9e12aa273c1e500b60cbc94a407181a601c2237c79505c511b62ec85d712e60eda21cc06508710ed640b87b685d31bcc1ed4285a1ea0cbc85742818f721f6212fd2070502463a017c8fb005d07260768161028106b60148422812f00246f1402f801200bc04b8dcb04de3a0a04bc02f0012025c01786e9035a09bc1ed41ad83920e04017927d001207ec0d682691bc506b60048ddf0dca1bac3738dd3056e06b212ec06303e20d0c0aa41fb80123ae20e4c02f24fa4912057c1f10189025e6f3826f1e7d00be017800909ce372a017c02f0012379c13d8f3e805f002437483db005e09ec6f9402f8dd20f6c954802f0012072404b827b1bad025e12e805b012e09ec004846d1d7237f437f836704be061c0f886e30dca299c03280090dda1a6c35786e70d5a05540ad802701ea157414b8dc50a760ab46868325022630fa04bc4c303f60ba40f2807b012e02ec05f827b00123ae46fe8ba90dfe02bc3a888470f6a20541da8e670652150c12f818702b50976004827b1c0107ee004827b1bbd072601781fb09ce07220fdc00909ce376a0d6c29d16f9066e02d825c812f1bac3739241052900be66a86e3005e030405f867a805f0ba40f2807b005e3bc4788805b04420e04954809707023bc402d8f2d05d2079403d8f93035a21cc3a687b103f63e340048df308ba017c0f286a30dd21ab41ed92d503360ca4197890f1cd507ee06d84bb015d06b60048df301c606b204bcf111e5a1b9437186eb0dce0ae471082a1019a2df41428b8b0f1621cc3a680af0bba3e4a017c46f255219cc04b845f005d06b603d876b0f1619a40d6402f85d2079403d80091bae07ec75c8dfd04423dc4017818710e61ec4030838103ca01ec00492d50652055407581b90ede211c3c78285053a09dc6e940978702039c37280090dd61b9c3568ddf1e72168c7b88275056e3b045be82a51c2e010c04b8f4b08a611743d38e3b1e4e3cd42928cac8ce7002422f8dda8ce31d44057446f89ce11ba335c7e309c519a614d8ccc89cf09ec7b8446f85d2079403d80091bae37dc6ed8ddf00b6036c25b8381044202bc3a688730f160a1414d82a1053a37046e9804908de139606f809288df0e04237425f80121b943718dd71b92380475c8dfd065e097a26bc59d0c2911be37486ed0c22002437286e71d7237f46fb8dcf0be632da236c0090dca1b8c6eb8e011bde3ae47328dfc84d74a1c044425f8dfe323a0fdc6af0d460d7c00486e50dce375c6e48de71d7213920e4c0090dca1b9c6f38df31c020e043218eb9197900be3c5876b0b4600246f38381005e332a0d6c285005f004411081b91de2168c77e400984be00bc0e481fb0011029e16e84d30cf5002612f81ad013e02a401780a70012015c37186e71cf639fc135920d05aa0a6414d83d1043647ea135c02f0dc611b416e8676835b06b40fdc02f04d6) (ReplayFast.packedGroup 6 0x1f4c3134f918d8a0cd4398c6df0e6221ba7c6c5cb0b513e2e018806b252e208a7c3d20b02813e0611982350d6d3dfe35b823507293df6404881d0bf13de603e82bf19213dd602d821d0e353dc626183e90c7610c27b6c0f11cb53dae23e84830b7e273a7b3c07f09821f427b1c2cd03da4a22091c36f02460c9a7b0c5ef0bd13d7e0fb838b03813d6e36387029eaf07cc0624f5384560a4243bc87710c53d1e30d91609e7f18bc79ed15f0db93ce621a802c9e2701847894f358c3618b2798c489090e406a796ce670c913cae3428f278e5a21aa791c3e9097e387670e84289e37408c0b590089e3339dc2d44f1380ca159219cc0e701be4082199c3330d1e0ce2788c2c1058a41aa787c29d24fd3c2e31d842e9e0f168c2354f058bda138a656c03f19593c0616a80c49dff034c0354efd8e7601aa77cc5250b091d5e292875700d53bd607680f120151d5e3ab811a9afb35f40354ef18e3e1cda72dc0591cb53bbe028802c9dd31c5438545dd857e0b8c2ee927e9dc30afc10f829d050d3b6e2ae8ed983ea03f40ae4ed38c923b361d28ec784fe0e3a762c803110220343f586570c8e1a2c3804ec187720c141c74ebda2ae1c0275cc2150b82183a759c6190c513aa627c85710a513a9631f87c3104d3a7627c8e9c9d47186492a4e9d8ae2494429487f110f93a661b78e9584960c82749c12706de0c8a747c5c11cb13a362e08538939f14442d9413581ee0702097c135003604ba142c285139d3a2e32b87029d13142c3d34e878a1614e2742c0e109e93a0e3138e6b901e20f24e8c5cb0bf1270e2de850b0a750a164e18865050a45d44e849c3938620ec7354e7f8fde20a431386910a4d39ce27c87ef0a4d39b6285853e9397142429e49c98b9e15dc2fc49b786e606a24d5c7190c152686284853a93231b5c0a8835892ff1c6435d86fa8c97195c3254931903a17da2d5c5cb0b55236e3c587e49153219436f42858e2e0a123d5c4d90bfd0e1628585b0850b0a1440687eb1cd90a1614289b711b601fc03e893113560e142d88df70d4e2684387870b05ba194c4e486790c96133c41e860b10ce16744e78d4111510e164bf899100fe01f44e483850ca6134c3258679107a0b74433870f0d7a1b4c4d089cf0ae61b7a1c2c07b00fe01f438587110d7a1b4c1d289a1139e15cc4e587ab0dbe219441d864d0d260e124e5c86f0db525fe14289b70d72142c2d889cb0d7a273c36e88650fba39fc4bf8285136e1b8c4e48e73107a219c37d849923ba182a73fc07f00f2123c26c8e7d8b2e182a4e5c50b0b621c3c38582dd09a619e2498c285136e236c03d807f1ca616b44c884f70a022684369858d0ac6182c481c43b0a71236e03d807f0b7617044d58e5313210a1648186e3050a1bec35d8931073e236a142c28500f601fc03e8e7d108621043d587e11006272c4d585ad0d2a1c3c1d28384939716fc4bf87a9139539f64e4828500fe01f432589718ca61c2a1c2c38512e139ee17f838e9207240c4e54e7985ae39d611582929207240c7364e739cca270a3d4c07f00f21ea2736ce6b138525c61df89709cd72724732c07f00fa397a481c28500fe01e442087e11cca193c481839912e239a61df870e9ccf219c41e4285850a1b4c4d089cf0aee1af403f807911b61b7c43287dd13960e84481864f1ccb25fc3d4c4dd091d0a1636989a1139e15dc36a86bd0d321aa403d87a9050a26ac94889579cc6202a142c95713421b8c03f8e6512e220641c786fb0b5e06f40df875f0b7a236c0ae899109f20a1436f88650fde14a4087811511520dbc4984e658736236a3d4c6d31342273c2bb86d512ae1af403d807d074a0efc4b882f7070a1ea4731c8670dbd397e30d864c9cb31c6437d4e5389f616b2728c2d50716490a389c6d30e25393e02d87cd250a485c944800d0335392603f84c30fa1391606f80c4876f0e041db4e438cde1f1a71dc0d50192034c8194e2b8856389e0d8806c9c4b074c0424e23806e3886069806c9c3f00dc2158e1d836201aa70bc043012919de07e86769c2714442d84e0b83ea03f40e046138b3a183630986f30c19381e08182ff038138061b5815c9bfb07a419781409bef14442dd85b09be703dc6f7c1ef038137ae067803d091a02226f3c6230d6d378e1fd83f90d6d377e3e784289bb721740cd4285850a446a6ebc8171016169a6e9c5c90411373e8fc825a9b970bf41904dc989761f426e2c06103f203126e0c6d31b631c543874dad806212340358d93a52e021a6bec73f0f6e13a2057c061015d35ce064803100d535c62e286fa9aab0ef40624d39825a04d407c832099ab163c28487a699a30f942144ccd81ea05723a6c1f900c21d32665c35106961ada661d2c71c5a138a65fc48d010d32f639a806c997748841304017a30e005a159c2b30df5129607084a501291ce639c92c6996f17c42a4820924f6050a65ac553028d32ce37883e0995b149408d4c9b87de10e2647c375036532261ea86fa98ef08bc1294c6f806a01b2636d2170e7a4b1a635c3e508552ea60fc8b7d81ea055253dc02701fe0c8c1294a278e6a4b1a4d6c725258d25ce0ed81cb02da00cc034485580fa0a7410f885492b7039c10c490fa41601aa1fac3f507e61ada47dc1e70fa121e6035920b0edd21d638a88738da61c2a1ebc3d70df521c640285f686bb))))) (q (q (q (ReplayFast.packedGroup 6 0xa122d5c5ab12f6193c1ce88fe8b571bc41ce89050c9e2604732883d10ce26141cb86dd22ea1b142d58c8b129524164828e65107a219c48688f58dba1b0414247db860a0d5a3ecc1131f3d16ae4b183bf130d1246982892d092223d448b4491892224b403f8079091e1f6c3e4930a892324b42d5893d00fe01e4491891709ba249c48f87d90922100c20493071235248e98288f58c9e23d449b8e650c3620f4153880f0c51247e43584d90df21bc4305856f0b26250c959891e8b5724f4982807f00f201f44919163122e16ac40687d9091e1a043f589468b57248c2d5892712ae246c2cb86f90de201ec03f85ad09ee140474692ef123e182c307843b22d64c369068720a2c716ac493892312ae246c2cb86f90de213bc305495780f601fc729930d1019251e8b189368b57248c03d807f261a20342d58e53123516ae491807b00fe4c3440685ab128e453c48f86d30b5a13dc37c89570a7210fc2b1530d8fd624b4985ce65126d255e03f856f0b1e250c48f86c312ae453a984c58f0a714c1e2cb9306a60b24f4142893700fe195498291faa60f142c7465249878a4922982c83b109a1a12981c5950ac94c0673386dea5ff1a2479386e0a5fb1ad41ad52fb87ca10b2666c15b199a06a297cc29d0cd138ae26982d70cf121267158848a5ef013409952f588123cd2979c57309f21562978c39f07422db2977c5c10a754bb636686c30d9236d2975ca73147210245254cf19d6618a430d8cf0906300c441852e9843a0b3412d4e1781ba385a973c04501ea05fc09652e595262a742048a94a5c7142c2d947338d7e1cca970c3e7090e11aa8d9c23123654b7e7c08298a5bb03f44224eff80663bfa920c01f24824b6e17e812a8ceb08a413342e585ca19d2752c6191d66197475248db891a00f406784b907ca236c66887c7250a1e2c3f3840f0afe138a46dc48d007a033c2ba8579081e236c2714d158aea15e42bd8d14a5b3396410c52298d82186491486dca5af4b5c4c5857713114b5e2be857313354a9630c92a50db9494e31d9252a5ab171429f474f8dc61d3a969c71b0c3a189a967c4fb0a4d1cce39987009ef30754104477f8efe096a3c8d27f0f223de289bd143226e190c88452cd83d6154c0a151e18cde0212886c2cf058e4432704c1d30196021a3a8c5c50a1214fa0fdc0bd01720194030805f004a008435686a30dca1d4470491e10ada154c0fd8998a5873c9c341426b854a09aa95fc2a901114aee43586e0a573087412d52b78cba18f295ac6b50d5215b2959c6c30dbd4ac648e92af873e232a955c2210eb54a3e163928ea00721dc8ba4fb5a006122c7da52a9872e25d2938c6d524e1233e1cb83bf12cd089609388cf073e2492111c22504461c9a953c6db254b1c9c43152a3859a0dea94fc941253b0e7c475529b8d7e1c02933c21d24cd4a661f4846a9edb078c7b6528d8da64a3294ac90b128208f44e352939de201aa715c015000a38aa09dc6190c4d04e609d813924653f3639a92390851390e72180869c3f0f9470f42e7a5a20b9a7dec06300c2017c7de8fcd02e2411a7dec06300be05ac0b28fbca51b019403085090ad14a2e3c5840ea00b0194030805f200a3f642a59000a5033fdc0b48fcea12705847e75053a0a6059c0b69048a0a7414c0b19092a44309849108146a4fb059c8704fe380c2017c7ec8fe302c23f1293dcff9216a058c83d4ebd9d7a206a93cc065225d21c64388880a4eb0064011864f04a549b693691b6a45b0efc1ef489591220e5c44a522ba45648b2938c06300c20f3c182835ea1bf018c03082fd06b53fd6030805f21623fd40b390dea4db1fdc40d526b80c601841e28354a37b13e493491bd236d49a60898ea8a40b1cec3e592050851499e160875a909321240cd526585320c141c8526183ea15740c68156a4b72c4c2bb8b2ca4ab0874929c2cf0335493e21580ad0335216627188590fcd384616c8e10a49b0fc423d52498daa1c32922c2c5019a4a22921c5a303714906289923f87fe1ada709c17d02ad320e2df84751c2531ce3628c831b8248fc3cf83bf18e548fe6418dc10d8a0e6c1e28ad0a2ef1aec8bb523b89a60ffc23e49038e2a163430585091206158a641c6c30d8a320a91bc7eb1019320e3cf8c82a46348c491b89ed02262c0a91bc10d022a2912918ca15156e043c60b522d911a226408a8890a45748ac45c8113118d48ae087810d123148a643288290c4d489e37386faa43f1b0436d521d8a12486636b86b6a4231a4c18d51cf8c36189a3cfc6d5078a3e52347c68f0fa618a434586930dba473c18d468f8f3e21ac18d868f0db9483e0f98f009d8b172c76286910d1a191c90987009d8b172c7629206a41b1b5c2b14e838c363a0c32352098606048419252078b96169a8ffc61b104e1f2432351fb8caa187c32341ad803606b28fcc80f109d47de1258326a17b1fdc2ab502f821e3e7a814d0bd205e121c81450bd8912122c85e51f5827a42d28f6c21507c147a603b81a6a3bb455c38151c38ca61c428d2c785233f1fd429351998b2a159a8c2c6530e1945b62cb8538a2d30dcc1b6812aa2a31be415c511b8b8216344d050af874e4562835c61b0c5140ce23485a69f4f13ec2944fa38da2470a7cfc4f90aea14a27cdc6d1027a15d40878557237a14a27ccc4690c993e5638b870e9f27) (ReplayFast.packedGroup 6 0x205aa1fc4c3287b1f54235543b85f6215aa1cc5a520d550de2b893729efb15e47be914e9cd7042411c8324853f186c342829f054e39aca194ebd9d7a17e2a1ac5cb0b9e2942988d3112867186c3244f978cce3e5aa18c65518b93dfe3738f7f23411fee09e86d10a02172494887fb0aad386e2758e1aa46f48dc323542f886e19e2a16c52b268e473aa15c5c90bf1378e6f18438a853102496793470c5d509e0238130a84b0b5ca11c7170e2150860808158a4db49b42fb541f874a09fc73d51e388ca478aa0ec4cb08fd506e32b93e4a833119425554178b9e4cd2a0ac5010b9246daa09c46923f5504632b86cb0e01503e9f18f27243d46ee43587df0c7d241648291baa81b087c391878d24fd50161b489908b5b50142d6540b89ba502632b86829f1b13ec7c64f2d9e5a1b728b5c72122d5501e9fe838e993b1afc36286c1193950160d593faa807187c32a864897b31b143618bd89847308c61f85c91861308e2e785cb18455006a008a130af63092a00c5830aee283a9ffc39127fb0c2c186802ca7f7241473453f9877e0f729fbca5908d228ba9b1d363096146ee38b83bf23760e4c16b870ca7eb1b4c73453f38d4e39a638b8e68a7e30fc423e53ef8cae4a6a9f6c4691c1124c62e48931229d4fae96191ca9da7187c3338ed31eb54c262849308a7d31afc32e91ae8fb70ee4182835f0fb60da40ab53e789ee14e29f2cf2b22e94f8e32e8682a7c3173c2bb8732a7bf0c141e7838ea7bb173c8ea53af87e212023fdc7fb10154b869708717275d4f6e16292009a63172c69853a98bb2172c6a1486790ce4e5a5b3d3a916cd4f661d08ac0a3430e548d08390a7af176469d53d5a2be1b6a9e9c39d15254f4641e88150c7d4ce6026853ea3a34ce48e853cf85264f361de838ea35746ac8e54f3d9e7a473a9e5c1ab0729467e8cf882ea79313ec9e3c4f91a6d2a761cf8a9ca78b0e7c54f53c3a7120e741cf8aa0a7134e2455d53c1873a0e7c55353bf822614a29dec6670d8e1c029ddc2f1254d4ee62048e7ea76f0e7455353b5821e287a9d9c55320494ec65ae83a1155d4ebe1df872ea6ff4dfc41753ad87422aa29d5c5cf0e014ea61d08ab8a74f0e8455b47c38f86218a9d2c6190d8245829d1c2f10d9e1c9a9d0c4250c794e7e3608bdea73b15f4621539b8dae05442b353998b0228529cbc6c10db94e561cf8c208093012404d5393873a2a9291fc3fd247d4e462b9857d1a754e3e30f86670c8d4e361ce8a94953b0e7454e538b860a0ee41c8538987422da29c3c6a70b654e160248094a707132c305538181c202529bfc7f50a594df628c81bf0b654dee1cf8b3aa6f30e7c5815377873e2bc29bacd890ae2352a9b9c40923514dc61fb84d108f91cbe397870ea6df15cc588536d8ae634fa9b5c38f03ee070a2d5c5ab126d4c369868564a6d31b8c36986b6a6cf02dc241536580ee04aa9b1c483099612ca9b0c5f9103f207c36d51bfa37e16b2698c5cf1a61398e35f8e62a6bf0d9c1aa535d907a203c8e7535b81ee04aa9acc5c508361e9c29f859b025524c64048930a6af199c6b3535585e20c6a9a9c51300594d46390856ca307044c8c1534f88aa182a9a6c7190c161364341534b8e2e1c2a9a4c39b15654d1e3fa882ea6031b0498091faa68b4cd4987d30f10f94d0e32e91e4a6830d6499fc1f501fa070a99ec6950a514b8638b92e0a677219437052e1877e4b8299cc3a503560e4299bc83b109a1a0a99ac6c70cba1c02999c39f16194cc61cf8b40a65f0e7c58b532b873e2d3a692d32b1a494cb61e68358a657197468e5329873e2c1a68fc6570cce347a993c5cb0b9e33e2992c115022627da991c6570cce3162990c4fb240d34f62ec8d3ca63f39fc4324d7b9b2a172c6bd4ecf81b63b3a98ec10f23054c6e2be852c999b33340d34023804602ec14c5319903e1b828b2c6551a4521de43b86de9f3745947cd53178fea21b48e55315a2ae4c2a989c65723c94c463f5887f0e054c3e4339174a61719747ad530783de0312982c39f16014bce1b483549cd739ac31452e19c561c4295fcbf907362af295bc0b501660a6401381c0a4c315dc51f49e1872e2782924c39f118d2fc65f8839f072e2b7a5f8cbf107362ad2922c397073e2b62921caaf07362faa90ec1fd240b0e941ef5165873e0e5c5724be78d7e1b145f351638afa15c46174f9b97ee0e6c55d485981aa216265bc1e1196d29ee07a8a7a9ec71b1c95b4f6181aa4812785c079248935e606d8d789d8b016c7b1474b81a21d2a712c4bb1ec10ede16483b69c271b0c9794e1180764afa704c6571d8936b60f39242997f1ae490e4987898e3c2a4c2c0cf197d260627c8f9a92f71c543074963807238924abc0cf1b59211e16488469073036441c4837897e20da41ac1ed1069252e2e0916c928f12dc970493d80723822493c1f11c25240e3698902924707e4708482381fa49823a9c2db04cd072602c81c883f70324411400980be01943a981fb0011247e38b9248894b011c252484185a64592248c04904a50a1624882851081246e0c4918a91cf18ec4244841873e239a3f0c4dd0bed1cbe354838e850b124414285ab873e2382247c7d90e5e3502142c39f0b5601fc03c807d050a193441e884110ce1f843d4848f09b2234437c86f10c1615bc37088ec920b1aa440c42858c3e)) (q (ReplayFast.packedGroup 6 0x42a431d8fdb0d0e0cac17b915912d639a44df4687936a42a421387310c7618d41b18257044a150c2cf88a1137a15bc36186db10da1d9c435872d10ca20a442b84f70a0a14044d385bd29b6537444480d30d0e26ea444c88900aa3bc2a6ec88900aa42b4778ccbd1de200dc31589b2997b00d47ba8cbca9b715bc0bb81092877115429f50ad81aa03640bc4fdb936a42a421387310c7618d41b18257065226f4112856f0d861b6c435872d10ca20a443185431112018402f80550db226ec4d98eb324521a14341804101b63f447ed806d0e6a1c6c282943a9fa31e8c030805f00aa1c2485694db066a3f4417d8ef0a9b70cac39350ad80c2017c282854d1eea32f47ec4363936a254411289bd0ade1b0c36d88630e6242b4854863506c60d9c031806106b649c6177872686c742a4030854d216a08942b78731215218ec4de854d0e6626fc938896b06c60e5c49250a9937a08942b786c30db6218c3fb886b0fbe0194030855908b61a4485490c113761a0431e50ad92a226f439886d5137e0d9c032806300c242b41aa863b298153661b990ac844b08941b9822506da26f4450857b00be0184a6c90550032008409554d9817202c410c4225937a018411288a10af642ca112c9bd0a86018411292d721650896030805f044a0692398c06300c21cc484f54d788122162398c37300c2018c4de86c3114215ec84f873106da2492398c9bd0e620d9c4a84ef19de201b2398c2f10e620cdaa6ac82910763acca69d433047209fc15b4e739ce621924dcc05513724fe632e86c123f6187c32493e327ca130431f822101b61e42932c54325ae26542b889bca4af0b5c7c092649ec30d941914ea58d8e3a9270ec4b91ec135e61628d78876f07941db416182c238727b6c71727f138460668e1092c7032c4b14eb98b76273a743c5bd1d0d249e07a892692071704481413980b204e2257c05924ad0a0e38c8eb884bf0a0c12f44ad895e1be4256485d8c7621749294e1d83ba52d2001c1671ec2461c415801300063872638c07b1ed928865108c7107362b3a510ca210e2a48b2a68c7150b761842a67c6831e4e3502a65c5970c1d532638a83e0a3af194c3414c8186060c8a510ca21299636c263dc28d07252dd611c862e9443532c56782110d321aa43538a210e2a1b8c38886fb18f638ac2d8839b07420e7c6388b7517c24fec15781c301ee0c9263dc6a9071e5322510c5c118f62b3c10a8a21021e532c6e08db119021af464f857323ae3e7aa66c4750b61532e56783bf29930e6c63854c787920f1c06254c580ee05442ca81a4a98741e47fb81632165526e35986a506b14ea69238736a5db13ec29550b7865e42da904c04f026135969d492091ac9424e0a58106a0a74bb4a4d4fdfa0a63f7c8498fbea20f441c88882a1207548662889218a9830e948ac54bf83ea055a4c2c03d130952f61158296a9770bfc19154b983ea03f40aa548594560e5c50e4d379a6e52146ab509587e200b282ad09520aa3f0c0b3904ca96f050c00587d0a96b03b40a150959fc23f5c0b690949fc305840b18fe0998b0e5c66243fd87fa11eaa59c35b06ae07e40ab54b18aa63db2a57c2fd243151ce23b84aa86bb0d741aa53c7a8e64f1c68554ad86b652ae08086b69aeb35d489d54a986020c0c01654a3860e528aa53c0b5016e19faa52cbb50b962eaaa51c30900594c9e3468526904b43ec7fc9113216a209487052098b9e34da684d3271a11363e9048325060200b26bad13d0dfe44724d8c9bf136217244d247078e0e3d6c6ba85cb1b1d474e36b91d2a943483436b94358d6a0d5a684ccfb0bb23422530d43514c21764529549f94ce172452f549d81f203ec35b54778d7e51daa4dc6c11aa5526631a8726a61f4c3c94d4d558776355267cccf90ae6160452854978bb2519aa40d4811d1552561d28e8aa91f523c2b9858114b1524e2bd8a4a99f329042bd8cf8a92334ac54385751ab52e4e5c985730b0227f25c9cb930af627eaa47cd010af62922a46ce751cf5522e5ce8ba50aea28126aec6bf0d863572652c6bf0d8a3292a44c2a91061521e30d86469693134c5a4548588d23392a41cc9d0db552067669432a8ff5174190547d8cae3cac8e5547b877e3702a3cc7150c155156a2a8b9c93ab1b244ea8700a8ef1b243658c84a8873c543f2423d8c3608f417894429e331b242ec85011e321c02a3ad21b1d65135e27784d6a8e713ec2808d04a8e3195414f4d3b94d215ec69d546f8aee160c52a546d8aee33f26a2c5731a8951ae2ec85a8a7cf100c9f35469883214fa4eac9d50aad519e98793eea3a3195c14f45a990ca218c404915723a216a243bc6bf10ed4aee95d8628a8cb163c2b354638586036c9004e63a4a2398c43e54618aee15f45c950bda17a218aa2fc58f13415176123824f0059516e11c9194a5eb0bc43658816a38f10249bf92f49cef172c7c68e77238d484e32b94112426192293bd27709c5516606d85dca8af1eec3a052bb8fa64aea14fc29f109a20a441d906b054650ca9aed35d2865513ea2786e08f230afc3c85455873a307a9ddc6c52775514e388827f0ca61922a28c6db289f457c835544d8b0215cc5294e6b90521fbc8358e6b0a51512e36882f10f0951268ee884aa88f19c43d685e4a88b1b2428085d91e321c12a21c727104e41aaa20c2f10da2) (q (ReplayFast.packedGroup 6 0x9ae36a8950804b08942e685c90ba201a42bb813900ca018434886950a9a430c012802329b2167a012c2250aee1b5435e894f25663e4443583a50fbe508c329863c80470194030805f1faa018c85087170d321a9c05e80bb00aa00942de85b113164b8433c847d0046121424e8499094249d4853910d21724304815909b006e0354135432d844a01a409c86a7123a15dc4978e130b92248419684f9123216f42d8846512764c0449a432d827224741128e13137a01a438b85770d7a1b7c432886b10c61f7c39687a3065a18cc36a8911125e1af419b83330d260e9438886530c7d18ce3fb86bd0aee156441485cd0ba21b54488892f110e015412c863b0c6a24ac49d86290d0a1a0c06d82a724010cb635e8577125e1b5448886df10c601942a9813d11223f4419683731fb61c24393863322613f4609e889106e61cc2709c9bd0daa24440348225027224742bb86bd00ca018c0308fd11c2643fc850813d11224acc2cd886312321fdc27c85549c27089409c8069137a3f4436a8911123a15dc35e86df10c61e8c70986950aa20cda709c6bd00d2089409c891d0aee26f436a89110dbe21b440288630fee21943f7806100be46dc4488fd312323aa42fc810903fa384a7e9c139123a1af403482250aee26f436a89110dbe218c3fb91b711223f44031859b22053f4636a8911125e24742bb88870d7a018402f82571fa6109c31d86350db6219443188291fd63f6486590cf08b61154495893b219242fc31484e1006e3f427f5c551065a1c9a7e9c6d51fa624427edc065027a0cbc448837322313f4e0328061218a49e409e8373112126f60348225027224742bb806500c225142e789bd218a3f4c448813d24f20d9c4884fd380c601948808061218a21dc897832f06d224424dec225027224744a285cf00d215dc4de91cb10da20147e9806300c2429448e873106d21b627e9c225123a25142e7806300c2429402f8fed11223f2e0b385f8937b26cc49749b58ca61cca4d9c63b0e6526c643b832f217a4aca382c061065e42d2034c941137a04e44d987050daa257c4da815f134649944ca86bd044a01940318061136243fc850813f00d243ca4dac9a324ca26540308021003222b4098859f027a044c82649b189f201941b989b11d521fb43fb8559065e26d488c406980ca017c0318feb0332067c83290db022a045c03449bd936604e44d189bd24ca154c7e5859f06e626540308021003223ac099811520913f2e4e680bd0176018c03090a30c763f1633c90cc937b26cc38286d512be273409c89a3132a13e493286bd044a018c4de87f90aae15547e29103065e18ec8a2870922953f1609c89b31346499411287050daa257c4ca84f90d7a27344de87f90aaa20748de88ad05e217e40fe8fcb0fda3f14a4c87170d7a018c83481990e4e0f74318870922093f160fe88ad00c2017c7e24fcb83fa46f4456806100be3aa47e2c1091c270dcc0d049bf880613642314705844a26cc4ec8139133626544d1926500ca018c3829103229226fc35e87010c762732382c2251366276409c899b13462654932888b0d7a017c02a80210032167c0af8455137e1c143808e131e4f26f440e4e1385a217dc2fc84bd01b2077c33887d10eea1cd4103811502663f1495e9082937f21ec4dec7ef1d5226c608a88ea933308944d885cf0b9626624ddc8af0b9e22724d9c139134626cc1b3837312be22b409e89b9915a089405c80b100c2008400c88eb02560864100810d208526d61df92a8936704e411280bd0176275c4d989d91336273433e865d228526ce09c89a30d321a9c00480610daa1c5c4af89b30f4e17142cd88ad0df604f493a864f252a42624d9c6d512be27344eb8225017a02c4032806300c2260c27a84dd225643dc858832f0c764474384913c934f13744eb499b93b2173c4d1498b80121bea450c94d0b9e258209cc1390b1e3c4a09cc1391e2513f62be936082f70dcc0d34139a53e15bc36986d70d7a22844888945125e1b7c432886d0b2a1fbc3b38805004200640988891044a246444380b90162018c10c922b117214a498d91d5040213f42e985ff02ea05ec828803701aa096412b813892a30e7c45d48a1924a22841cf88e4924b0e7c46c48a18da60e5c1ce839f11e21af42b786df10c6455c435872d0fbe219441d805526864cd40f693f911bd08964de8225133626d44dd89b3124a228436b86d312a226fc32e9175261e4564857886510d607b441d87df0e5a0e744dc48a1937a08944cd8e130a12262c4da86c11366249428889a723062284030805f004200641b985951de304cc0d249b393661aa44d986b51c2708944cd806500c215b24d9c9bd136a1b0436e8865105246544d982391d6525ae288856c844b08944da48899e4e1b72398c06500c643cc1b1c55321f508961128951137a1b0c36e8865105226cc75982390d0e0d8c492468785fa46521b1c363072e25aa1b1c06300c20ee49af4225844a04f4450837306c6018c02f827c86c726f436182390dba21944148eb313650cae2de85b0844b08942b78731137a1b0c36d886510d6218c414872d0fee0cac2cd898b09f2384c2ab84c506c626ec4da89b30c6a18ec75986270d0600d4a6b43638ade26f4030805f1f9e0dac1b8827708aa25444928fcb1fa626cc31293ba865726f43988363136a) (ReplayFast.packedGroup 6 0x6842b782252566218c8ab81b30b9e4cd4079895c83670d9c4b041a186ce2552079c56f256621b440288630fee455c361806500c601842e792510e660e9432982d10cda0d7c17781a10c7603cc862855508b607a4282914701aa3f2c44184ae828326d4031806100be173c39981b3214a43747f6814120d106ce03280610c7603cc87190c5210e050606881c90066243a09cc023002e0154958806905e204e41b981408343019403180612202429431885510e4d050600b856f00aa089495885cf2566218c8ab806500c2017c0a088a7266a22aa0a0d2b310c6455c92883ad0b9e1ccc43688050ece1e8c361813d066e3f6486289b3098e212485682050bf904e6011801700aa4ac4034813906e622ba09cc141044901a62b782252566218c8ab88650fde04e403483330b3622bc0a0c13d094104e62b782250172018c010813912c21f6c2a64139a566218c8ab806500c601842e79251225e43ec1d289b306aa2552034c0630b9e06cc92840559346250402a8069027a057c4dc40698282015401182251336257c0d0806300c204e41e9806906bd06860308fe30342415c0b3904e8343058c0b690968283008400c805502be04aa09cc061027247d44af41399282018c030814080ab005c011822500c601844568139033206844a0805512be05061ad8069860a4aa202ac199021215bc03489d900aa3a740a0832f0e6106864cd8224827322b41b98138828313e4364806500c6018402f855713aa3f6485290c50ff2131c31d80d10fde387c8d44139915a005c2b7822500c2017c0d081fd1336250402a80698b36265202acf270bf1005e09c822500ca018c0308069002e1afc02a91cb10c6455c95885cf24a240148a491032196422c2d782cd0aa226cc07681e902c605041118cba80ab005c11285772561005e112806902720194030805f002e268c2e785790ae2401484588ad132a25040d189c303fa26bc02a83a504d617ec40e8809252206ac196853d11d61ad40d7839112e90cb62fd881d0fba100c20d898309260e741cf883084d715c44ca806500be1364231841b134e260a02ac0331116019402f805524a2511443d888101de20a44048805229e460426c80d508c601ac201841b0e6a260c4e3846725a5005e034813913460894032806300c2017c02a85cf0d9240148a491032196422c44580330aa2058c07688ad034607f41358995138626bc2fc881d103620248ab8223229e4a4492883e9002e139a135c5510d92173c2fc881d10361fbc8ab8223235249441f280171bf901a609c806100be251413581a303fa27644d2822500ca017c2bb92b310ca21b43f788050bf226644e18069132d09ae4d2822500c2017c457857920aa07f44ec92b310ca21b43f7880524d2265c4e189990bf104e609c826b128904e60108019026604e495841b38e0a43ea09cc13913320cb494e832d073e1b24112857700c6440c03090cb00ca45242a889b1065a02e401080190256070c0af90d703c603c43b7875d248e0e5c0d9432d8d9208940318941124215dc28091031362244445c8921017200840e190d7035e4e2c4894139844a019403180610042006428585bd0b6604e495886c9065a25042bb91492206432c2a889b112221274095432d8046089494e86c900ca018c03085772292440c865855113620e7c031850b0b7a16cc05c80610042070445d83050a9e0d7a09cc2250b9e4ac2034d1a9137e17fa012d0b524fa3fe2011c32d044a01a409c80230aee4aba011c025065a008c13545af80c60184881832f2195008e011802502721b62011c02300d2018c030935f0a9f0e9443b449d8172008424e83b903811276031806125e500961968025072e0e7c45e40f380ca017c800863b200d009605c802127f6070c9fd8023065a089403481390d7a18d42de85bf0b5e4b5c36f886510da1fbc40285f724924abc00c80b1012a3aa48d4811511821234243903e80470cb411280690272008c01292af124a1af436a85770dbe21942a785530c6603cc349849d0d2a0e5c4b246958d4e02e401085bd038216ca24ec39709391a4e05c802127f6070c31a85bd249118d63538257a5c216c2079c7ef0aee3aa407981151176221412b4621872e252212bc1170d7a0bc40af806500be01541b987311fe6095c03788570e6a188438d40f381e603b429446338daa4abc4a8813d0ab30e7c446449d92ce17244b440258272009411285cf065a09ae1cf88f080470cb411280690272008c13585cf093a12841b989ba894315dc959886d0ece128408688f08a9b0e5c4bb44a182ea0804478449d84d601a41128577256621943f781390046173c19680610042006485983330b3626ec478812b021a4122199c225132e3aa408a88f084d704e4012d2af0659008e196822500d204e43538023004a15bc2c192d70bde1e9c44e80bd016201841b984f52161009636a894d05e2267c38b86fd0d7a1b7c7c8886b10c60e943ef87a30e220cdc329825904d60ccc0128619133909ae0f68691004a13141f584290f964ab41cb83b2804b1af431e40238daa0cb411280690d7a15dc2e885c90b9a00944aa89a905e24acc7c888630f460cdc13584f90a9a008c4c7426b859a1fdc2ac82230e4e0fb46ed4025844a01a42bb832d0d7a009436f88630f461fdc2ac826b05e20cdc199c6352775)))) (q (q (ReplayFast.packedGroup 6 0x3eb67d68fe505523fba84bc50108d2510441e8646a12b047c0a585910349422e9ea91cea10f420c1479406a10700b40df93fea0d310248e74dc19b82307a796c6b90d7631947968d2aa0033acc31f823904aa09f27f1d15f1d653f2e07681eb028537062048c0c97d703540698f2e94df48e43ff4a3f8362088a4efc0db05c5148618c93a4862f29bc2b78a3f13be0c5c0b8836720010c5e53786b90d7648c418b8a0d0a4a3f8a18bca6f073e1ae435d923113ca27d44ee85250a4227bc30c86c10dba4a944328317105218aa4efca6f0d761ae49188beb0a423f2c6e0811513ea277c36282f1254a27ba74fd21b0c4d37067e585250d721aec7f1923092f7370443a947912f60f1c1e48e9e9fc71aec50e9229142d3f2e35d85810226043c55f4beb94de28fc35c86bb0ade3f8c7e5839f141a05942c1816f02e23054800827b0d761ae45eb86a11b8e3734a5c83d31b820e446f28c21074e2faa800c6990d3e40027e5cfe30d7215bc34c869f13ca05942c1816f02e22c047e590019bc211342b14fcb8d722b1c350827b1b8e3734a5c83d31b820e446f28b0d074e2b6251fc6b90d7628fc7e5858115fa04346084a6f80ee15bc800810906e606a410a86990d3e158c53750658b5e2cda537c6b90d7629bc7e5857d15fa0e7c6085001888a0dcc03b815f200237847a48525007e01bc39d87950b0a17bc7a85057843a4146160819aa09f09dc6f0504d836201ba81fd2390f7940ae25c91730445401e24f8422a00b128c7555001887e3d027f9c0d525793f2e35d8fca9fdb122442c4fcb985e1ae47e54feb8dde0f7a7f1c6b90d76307c526810d16153f6e5858113157d3f660aa8fd7804e099a7eac36b29893f4e2be8b089fa31a6434f85629f9734147e2c11516353e462c08a549e5b044c5434a3f8d721aec50789e7022a28fa09cc03f027129be35c86bb1622309408a8cfa94c32984a4f8a6e9e4f50e47454e9d8c3e19547964e8f83de4fea398c6550e6247ea742d49d005939fe1df83da9ce739fc4544a1394260e7c4f54e63808e026a70fc0e30431384e28883fc9bb7015c02c805d1fa935460f181db1f91082e2f9820a9977015c06982bf0ce132d64bb92c496b7142436b81510ad12cbe2e5929a95bf1b0c2e491ac9537446c2e0858d1403013c29c49d58cae19224dfc0f701f616ca4dec2d71d3d26ee2fd8a8a9373354453e85751a4126d6353943491cf131c47349b3819201b24d8c1df01b21d521c9c27f03560e041c98cb0935f1c5ca63870e935317142a049a78c16039c307485d898e21724d2c4c7043a21761f2885c863f0c7c1f049a3a50205cc0b390b2933f1ae4747499b804e04aa4ccc0f10285265607881b493173e0414849838b82532a120c397048125de96882e292d3152c2c2496787d212fc215496589964fc24b0cb6b072e2e1a4a8c21f053a17724a7caa5073a2afa4a6c07d057e0a7490049498f6a1d224a2c0fd297d25060229190924b13441fb84389243003c3adc0150eb5244e26484bd0bed23c602c805b066d23ae37882b691a316ec2d948cf8cc6174c38048cd81ea056245ec1f902b522ee3f787d891434e0c2d848959aaa0f6a445c2152991221e0a881a6910b0e7c5ad4883806a0b9e06982e700d92206284858f0ac5216e0288252903b15dc731481ba95200b408e83228ff313e42b993170a511f6e093859b0a791dbe36086670e011d7635a86a90acd1c163828a010afa27ea3abcb9d176a15fc50247058b0616045ca46939726522a310c68323f2189a2d7c5af166917f631091588b5f2cbc2d78b330cba2344466870506ce45642fe939715920ebc1d686928e0b1c145994731890e1a0a382c6bf0de245d4431915707b6525459845fd86da17f22f0c5e10ce11a5625d81ed28c518d63ef887e8b5f2cb459a86bf0b5e218c8ab8865107620a434a8a9b073a2ad43828703074a18d456f90af15921a1c11c8eb3165d18d631a8e7a8e0b2ccc32b8b308d2b2ccc2d7886b0cda2cc2349c86322ae21ac396868325361544342466d8cae153a31ac27f28662cc2319c5fd153518c62fd8621874a0f6a2fec39d156917ee98585a51d6516be8ba8b3486ff0d848e6422786fe089c42d927e8aa3036c25d92008a9f186c3e987eb29a618a22a6c65729820f7a273d3370c8d12be02890948943126c742449d8ae639cc8e544938b464342233c8290fde18bc18c852a86bf00cc07781cb01a206d49d4806a866707ac2a494b4865b1314668426b85a60312111c4bf07d210a20e4c5f103c21d2a0d9c0330ead06860f18142828307ac65a413987ca03ce292840e80d316f49714055802e1c5c01180550e1e233c48e4055844a04e402a8017004601a409e80f2827315dc2bc88ac80d301a405e80bb00ca018c030805f21863f5c85190b304ee42748558035043a034c03687352496494c7e2406980d2005c01180f39cd22252034c0550da2005c011813d00d225046a088630f461c5c3878e69074a244c17b833480d3005c0118069072e39a44ba406980aa0bc400b8717027a15bc0118f91074a1c3a02ac017004639a43cf86211221005e11280170ade015495892b310c6455c03489450b9e24bc9de893480d34ac402a80170ade008c112806902720684079815f0332067c1b588a102822582079c01700aa4ac401180690272) (q (ReplayFast.packedGroup 6 0xb343e887e3204a17cc4c38fa909c6121433887ad018202fc33e86fd0bce16842d1901f23de493401b901a930f1d4c81084b9051240240fa900b00f60764038901100b607c480680d903f2406416686710f5a4a249429025018202fc23090230a8e38944c386fd0cfa409a144d3b3051131b6636901085131d4c8108289201a12e406c800325b90a263a99021097201c480890c303de07cc7d4900b204a406406a855305111d4e96e8753203207cc0fc81f710f240348048ef5204a034422884452036407401b890f25991d4e905913d201207c480680d1204a07643a9820d0be2116c8114753a27a40240f8900d01a207d4805807b204a01c480882cd00b607643b887d1098a1d4c80e513da27a482e22d92d2a27b01c480881d9254a4a8a7b5c73b00dd31c690592c690f307cc0fc900d02ce40220d0c0712022409496387350e4a38cc762901903f207dc804900b0a923bd40d04869a5a601c4808805b03b247f403d900b03ea07dc1bd90188ea7028c05680712022076406084c1203e0fdc492844306f607d47b5407183b201c43a9900d218607c40f781f31f523c6c8059025203201ec80b8269202a403c06982c3006a4bcc43447538ea64aaa434d0210886407426291ee8ea701c40b39009202e0d0c134900f006a40540fc901901a221a497c887880e34054038823181a64b72038d01704de1d4c80c82c31f5201c439e8799046209a480782e3053a21e63af90128ea721e4719823103b207e40fb90091dea31c40a1902725021d4a43cc735255601c603890148463435c807901524d23ea401a832901a601ac39a8e3310c2405c1a1900910f208c489e900a90c307cc0fc81f7201a218480452f3897647ba971d2d325bb430c7d452d78f5a1f2a969d0231e3605cc0f8900ca56309c480852af88924072954c443204131c695481f3201a31c40b392aba4d23ea2954d2691f524aa403d900b03de40340b38230a5533ea480c82d103b2405c1349015201e40940698035099247ba952c0d3202931c69349025099207dc805807b03b23ea4068929d18e12186430900a846302fc80a8fa920320b0c06890d7201e32d414d829d202608c41494c71a96231c480e529d858a4052638c07b18e24b042a48037204610f480d529581aa47ba940c543005649f49d9901ca4fb135421c527983f20572934c26f202d4886225901c84c3112c811401183d20164197922125120e0c5d6801104c14886005800d24413b3e3408ecea4cb4924106525581fe52aa924c15f02ce05548045237857e0a7465a51bd8a86154c8de5131a2621d7a71bc4bb1c6d486e063902106720394221900d1f52408c0b992c6a3f3405c134900e84eb09d480751f58fce1f8c92e94b6a2e740948b985471c02408a8b9d025247205240af80c70852003c003901700d60d0c1a0872520223b1480c418b83be0b0c3e84149831638040a490cf830e405a700c18f202d31b61609014831742c4810844702a3460480e414982a212d47028e0303520d1c19e8149204212e48a2414982a205240a6818b01ca38020c5c151029a01840af8329096a3814701818b1f5206a41a18347067a40448a280a3015a12d42639027018a0b5c809822118da096a858c4bb20493bbe1fa8eee8cef087416084b900ba036c2699025203e01fc33b900d03c217cc3e887e30972138c22c8f308cef01fc25c805d22e61f3494292172512096c0f581e70652402433b900a9fb3017480a80db006a01b439a923924963f6480882c1043a446412d90270652134c812901f1ece088c0f581e70a86402476c900a9fb3405406d803500da1cd491c84b5219e409c2699025203e01fc11185430aa6151c804902303123f644a2834d201640640f290b0a39b00d48a751bd82ba40228c0c4c520494306860863b0f9a485c92a5173844640942a384612045453e06a806ca2930b0c80c51478686405a8a2cde3203944f60f7900ca2630cfc80b512f80fa4aaa895d1192205447600a9252a233036c886c2cf11cd259624a8964a20b132481251039f5209d613a9016a203402c87fc1e72049438e96e9016a1bb4b1c7d4437ba0123c6c1bd50dba18a405a867d0cf2029435e1349016a19f0b1406d88e7219b4044865c271202d4316862900d0e8603f480581e521930f4c80c50c583b6402c1b994b8a18709ec80b418b8316405a860c63b07ca131c21850bf93ca27ac2be89f4a17b0c848e6804d02591c1e38186bf0e0d33265a0839b1991410e2849464976f16042c18d0e8c834e5c3e186190c812e7e5e98bb70afa2e7a3abc16b02e205cc821463981a218e2382c7050ead42e68528a4e96bb1b5c2b349fb93f62d7454a811315192d76086810f16b927ee4fd89db022a27e22d3c5010b4d42067989080a11342e4844848b204142e62468487203d42c616191ee9f1703247c550af808e04ca803c04b0d72401a856c04f0265401e1f890069ba7078c8c3923d0eea050c6e981b49afb03546be50ab8a96151c73850a9862e370a853c01308512ae64f78b0502262ae2852d325276a2b02851c103038138060d48e010345428626e85fea13b13e42b98528a13713ec0878528a133165c9774fe781b625427d7c4032611169e23492370b4d3eb601881b113653eae7d68fe71f560a747d74fe785420a947f34fef8b7616da7f2c1cd0411) (ReplayFast.packedGroup 6 0x10f4225901b257a3ea20a3c1b5201209840758147096a13442669025203e40840f5807f10c20e0c2a484492045051e0da8147230e1cec8618fa9202a0f3c78d843d1c46406a1e7c231258d0d4e1a9806c86fb38841a9c00504b5051e0da9009028e0d060f59024828f06d480480eb00521d4c0a34281a30e000477e41b9865e096a0dac1b50372409c16b9013202a0b7480c901701fa402c1c0823104ee254480741b9a02a06e480880fd201606d416c901905a6404c1c0823112a247e20dcc231037203f4805807b204a13241408fa904ea113480e4275846218ec9338274850306e402d80fd201601ec1309289250a324490b80110502407431d925310a600540028329086247f42a1815f02b50a060dc80fd201601ec13091ef006e10fc80d41b981fa44020dac0fd201643fc0dc901d036a407c07e900b00f60984492855d087e11142269023204a406c81088691f5106e61409027004200440dc80c5079e40441308340836b0a048138021002206e406283cf202209840da901d0683031c86188e71f5106d60dc8029087206d437e8281204e130c01080110372031406383cf2022016c07e900b00f609842a1902503ce168c33887ad0bd506d614090270986008400881b9018a031c0da9019079e404402d80fd201601ec13080eb0682054c1e8902506ea079c91a8dac86830d0480e81b9005210e21a0c281204e0f3c808863b004200440dc80c5018e0f3c8088261097e430c4248fa8850319e40dcc3cf2022080c0dc9013096a06d480c805b01fa402c03d82610682407426884d5204a407c81381e70b46392432187550e6a0a041a94341879e404410181b9202612d402d80fd201601ec13080eb0682409c2699025203e079c338923d06fa36b21a0c4b501fa402c130863b21fe44ba101d0c3254a3ea20dcc1b5203206e480b8341218906e625a83cf2022016c07e900b00f609843388c91251248f490b92850406409c0dc84d1203a18ec88e84b5085506e607e900b00f6098425a83cf2022016c338923d01d6009c0dc4353896a11c41f483e7203a406c220843d1f52261c963420381d6009c26981b9a04a0d4c80f41b581fa402c07f80eb004e0e940da81b9247a19fc269820320491d6e241901e8cff03f4805802901fe04040dc923d074a03ac01390250516080e80f8dad0702080a145c48308fa16fc2d941b9836a06e407e900b03ca0f3c808805b00f6098401080110e7619c425a80c5204a12ec262921b203906e60108011018e218406284cf204106d607e900b03ca0e941e7901101fe03ac01080270022409c0dc80c710c2031481084cd09964074812901f0dfe168c1458547204606d43eb8837040719fc80941b590c2408481284cb203e168c051923d0f5a06d42f385ed0406246c806428b9ee24b5c41a41b9a04e03f480581e5079e404402d807b04c2441433892890f5a4a140dc85430516407431d875b08610a2e2a180fd2016079401080110aba409481186ff106a38942d085a32042407c70d856a837303f4805807b04c207941e7901100b644143aa8281204a06e431d901d124a111480f843f2042168c4a3901a837303f480581e5074a0f3c808805b01fe0984013867f202608841c081b90516190c80f912f0052008400884b5097a11f470d9020837301ec13080eb0f1e274c91e92a10372131c26185a1203a465c80f467f87220a621e7d1471fad0d4e6d6837505310986130929d204d098663682bd01d6009c1e784d509a64074812901f04ce0ca413090090aa605048c4822284c3009c63682bd04ce381470180fd02020d4c1a6901924ae09821e7c2bd004e0f3c14c9013057e40521e7c2bd18da009c133867f079e452480a4987a04605cc80b890f87a6403243cc1ed218a0d0480c41a18bde12ec43087b70f72138c242856b087e168480d85e50bde21840f581e703c207b4804900b201a406407e8987257a1cfc3db81a1202a21e42a1890e930f057c871490f89a200dc2f784bb10c24af46be87350e7e1a0440887b7204e20fc69a84850dfa15ac2d085e290f30044867815690d3015c2f784bb10c21f443f1883f034212141fb84d10ad61684a2387538a8610e2144c1e11c6d098616490128343218426c901f211212dc27140a581a201c60b9806a80231d4c81090b10ea640844308869201a21e47d48011203207e40fb900920163bd48128071014a408c0e78cb6814b21e47d48289244101c6144901d02d20982008c753204221840d088791f520044434900d05124074038901100b6076416686710eea40942f9820d08964b8a008c75320422184144901d00e2404403d80a5201607d40fb900920324094008854904c121e6434900d0ea640844308071202221e403d80010016402c0fa81f7201240640b3890f1bf921e6434900d0ea6408443081a100e240440ec8eb5204a0b3480c81f903ee21e4804900b1dea4b1c39d81cf1ba521a63a9902110c20684038901103b2430c0f781f31f52402c76e901890c3035496e41a1851240740d08259889a3ea20d0c1a100e240441668259203221e463888608343261c81192d3034200044344987a55e0a260389011051240240fc9019059a1d4c81081f1201a03644c38fa90972212431d90270ea64084144900903e2403406c84b903ea402c03d81d900e2404402d81f92032))) (q (ReplayFast.packedGroup 6 0x492c0a0902101d212e4214801504b60ca43a190168407430c7d480ab018e0504008820310be0552101d015046240440d485430652409416090c31f5202ac262820303c2403419c914f06fa001c6ef8786840702ac06390c31f52015c10180af04ba4082118c141002208c48a3815484bb28b4000914e8463057c80a80ab018e430c7d49017031e09a4811900f04ba4b120d4c1a9203a0504008815d02ae057c05580c721863ea496391730e6906a60a0801102ae38040a0801102ba055c05580b7218638147018231067206a41a3833d1bc508c686184d9028200440ab80ab219e03a2055c0ab06864092055c341204202ac130901d00ca405486590110582430c7d4823100220e0c80983b5203600dc1a291ef0e7a01fc3cc901f09a2031416b8d79204d0ed6130843f20390e0e05590152196404416090c31f5208c402b807d2512430c7d49015219640441a090210e4a0d1480d8261203a10f416d4345806e453a1a0c2610293111480e40aba04a40548659011058208c48618fa9015605240d8901904c240740328011097613242609021204e407c16e925e8293098480e902509764aa2055c261203a01948618fa9202a432c8088141002202ac0aa8329204a12ec26484c12042409c80f925f05ae404c3be924b0e6a388c21d901a815702ac130901d21863ea480a90cb202208c40a0801102be05240ae855d2046409416d8773202e061c0a8900c84eb06240ab40af8c7602ba130c2612042405486590110582430c7d4823111ce02be057902684c3109480a90cb20220b048618fa90462004488c82610972409c1a2901305ae0314030900906820d4c03f827486a7015c3e8928923de28b439a8bad000a4b1c09e825a868b432c80890c31f52405488c9027084a09841a2901905ba0d4c1a08dc520110d4e8659011044201f425c90c31f524054160823100ae050400887d1251228b439a8bad0a864b1c12d815f027a0d4a1a2d0cb2022088403e84b921863ea480a82c10462015c0a08011068a1f449448a2d0e6a2eb42a192c704b6057c197835382ae40221a2c4b921863ea480a90cb20220b041188141002207a4804834504b61e1c92587351c424b1c003815f02ae150c6ef434583d2402419490da8687405c43c81eb20110cfe3278e5886774924806428184861dec39e426f897231aa130d01d202209bc8078261204e446496e426f8582017443084b502820044895902709a6407c812807f07d209bc64887d12512485c39a9285085246f41948353220509be0a0801103c207ac8069009218609bc7d482230f9a1f3c90b873f258e0d4c0af828084c30b04269901f204a01fc43084b50186004433b8fa9006a3f648f781e120190976134900f0e7a1e640a0833f20320cec804834304ba09840ef900c86771cd419f901904d2403c39e87991c6602dc7028e0303d209841948345067605142a1854b2289098606380b504c21d7c858901306724be4806433f84d2403c063833f0ebe48dc809437b818e01b216dc2c1046205040088725175a4b1c1be815f1e360a06194815483431cfc4928543034240920d8d00903d20dea057d0172562405480b80af201a08c402d82c104f609dc7d4900f08b6408c0b992c50e6a48dc8129013036a09d2057c231099e02bc14090130e6a06c480882db0cf10a068618fa900da00dc228901a83630504925877d06521d0c2389008815f430c7d480e7099e004416b89bd015e0194804901d08b6408c78d854b258e06c411182759c56407a137c1410022150c2a381570312408a130c0570ebe19d4809900f00fa0b2401a91fc836b07847b341518be208320a3c7730e4a02920a0c147203a46048128151028e407407581b5201205043b287cf03d6154c1309015085208c4007838282a3054480881b5201207ac1949015202e08c413782691f52403c01a842a82a3405496e8231036a40240f58147203a154c0a8900b04c200a401382030c76409c13a807d00fe404c80f82d709a60a640df848284eb06d4804826103d6405c0a3901d0aa603ac72d838302ce0cbc864900c8407393c490843082a3080c81381b52012078c03d8147203a01641309015046205443aa87cf04ea134c80f902507d2154c2144275828e40740da90090022080c813901504ea40942a98021018a08c40f1826100f601640a887550f7200a4a5386fd0bd616842d1875a84eb08c41019027219640440da9009028e407416e82d72032404c19791810501080e1018147203a131c86590110c7606d480481e300f601641308c910eaa485c3e783b5202a09d49298fa9002a0014218813d23f90ed60a3901d098e06d480481e304c201ec86590110c76214a0a8c14702a10a060da900900f6078c130805919220ed43c0414780520f3c0a39021088e3ea421d901b006e110c0da8f1b0872150c80480eb204a07ac0a191871ed5051e0a3902484b331c40a1414790c206d480481eb0976096401483cf0872150c0da900904c203ac0a381430502396a0a3c147065206d48048f1b02ce10f480b900d203600dc215901108e30cbc864442b84c21d7c809807d23dd0f3e0da900904c203ac25a84d1099a409480f902103d601fc43083cf1cb6430c7d484491e350f3e266902110c206d48048059096a40940f5826109a2407c03f87d10e6a051c09e85492046) (q (ReplayFast.packedGroup 6 0x25ec43a865318be15bc961915490eb25ec2b7871110ea315c90f88630f4636b42ce8a189b5b30ac1d28fa305ee0efc5fb497b926a36b4307860b09b208544bd8211143230ac6de83c709e536f662f871118c2194ca674db5899e00526d6cdad07be36ce1df8f9a9b5b36b410a8a189b5b170460d85bb187213ec55d810f18c2160462b86c123b1366655c8e8c9b0310249b993470c4d358e32f875f071d34ce6c081af16a53456885903d0542445267dccfb1b66199c6db4cfb8cae19746d74cb79b6a36f432a8dba99230aa4066918e86bb0d740aa4c718c3e199c31f41df83c2077c43b4c6d9a0e160452f4c6ba8921a0a609c65d04052e662e285389573182c8b5860e8c6b197498586350c7d059e86c909f02ce3fa2484c27d0cbf0b6413343c5a62a209a1dac3c50769190632085ed0cbe15f44848b9f173229b632e93e494870ee418289909213197c2be94610da639a45bc839b1529197e5218b9d0ae22e942f687050c820dbc1b28b77178a1b3c48489bd173e197432f49bd8da64d2a109c21307c124262f68705173a15c45d2836516ee2f14367836f0c82194c32fc077177a197c34246418bda19042be85710e0a2e944848b77137a0d96343826d06c926f6320857d1485242632085ed0afa15c45d2870506e62ef45e286cf137a24245cf898710d22a924c3c7171cfd243617b88568cbf1864426865f109d24262be8bc5177a0dcc03b8571174a2424486856f0bda19744c39335119e1c0c2ea94a50bde0e94161851104060f6490091990ac61494069817d088a3f024c3c619130d26f62f687050ade1b4c5cf86a90d4e242c4de8a43a5e22a924dec37306420c8c11c824f048e17ec40d83a5086a4c341ec46418bda2e743828b97173215dc2c180770c81261e43d887d0cbf20a440a90008c831c141b986190d824e94914939704720104435827d0fbe095431f86410ca6195432f865d19a22e7c3e387cf123e274c39f875f1dc201bc7f848898d8222243414867a7c6219c4274949807a103c4a48086924313e436191d8800712e4001491b83ba08221afc16d06bd243e1be862323720074095487996ba48340a98f3890d30e841cd8b88838f16c40e348619ffe12247fe485fa05242ea429cab910a6043c08a8a1690a7291c0868c188133037c04c4483896616fc24184ac90931c6491348378cae50ca41ac4c50be2151c2148a6f0b09028e3e387370852028c03541c98ad6459c2314147828e07220d9c0ef03651f5e2608f068f9b453c25c8fcc8f1f389c111478184c6474a3bec40928591dee07d93528eb71f1469a838e8eab011c9c0475381ee07bc0e1467f81be19de02380948ceb0e7c62546438b963af231ccd651b310cfe34c86a3067d188626e86828bd720a43ce92110c5117a66b793571ad105360a68305265912d6204862688e3108496a44318de612ca216c687009a0dfa215c6e102ea1d9c436436585fa0d948e943cf84961a1a1dac36107b50e0e2c9856486fb00a400f812a86a70d4c087811315790d4e584810d18390d1e1a38aff021a304a1a3c10f02262aca19ccd15067216042c18cfa868717247be43418de20f6a19ccd150672350a19dc4ef22f10ce668a857f1a090b6e69985cf1ac509a638c83da84c307bc70f425b84b629b4526857114b90976a61825d209205c47e7425d82d605947df425b84b65134521425b8afa4982128c6a70d6a0d62118d38f0c3e4f42101c6190c4106c628586bf138614fc2b78403211506a62c889a08343106c4d4419b8a0251aa0a8c57326e5052612881290649050637986f109561cac25840e98d661a941ab40ab897607b43e8401585ba3d5a008c0f70385003606c8dc88017002c80a82c320320afc80982c122624042005c0ab001600348588338801b002c86180ab01d246040a4400b8016430c7d480152012003480b8167121d00360058015201202ac06390c31f524054006873b0e7a00443ba8799201a0b8c0ee83a10c7100461e99016801b02ac06390c321b9002e80a80ab018e430c7d48057002a402480c81e900164a245d687d10e6a0034808832f06f900360cd90c31f52003401a900f045202ac05a8266801b0054804901903d2430c7d480570156031c00587d10e6a0682005c19b2032005480480ab0162050403e807f00020034809901f0016403c11584af2036004439a924b0372435c80840118156031c8618fa9028200441a2806b06720cea005c19b002a402480c81e90156031c8618fa90016403419c90cb20220cbc0d8815108aa406a005d0c31f5201ec805800b002a40240f480ab018e05040088167258a1cd439d81c10f5e38cc3ba8375204a20ac93285cf0765066e0cd90cc8343430c7d4837b0155066e00a9009203207a405580c721863ea49518329002a402480c81e90156031c8618fa91e36059c8068339202a054480d843d203a0d4c000800d1b9e38820a8c037068a47bc39a800d2496096a057c5f30bd100560d48015203a40942ae902321863ea480a8231202202ac06382db0ee61f9c0579021097617bc271843f1e62406c80f81a1068902be0d48015203a40942ae902321863ea405580c701ce40340b981e102a1005680a823120220b040d4854304061cd491c924b04ba02bc0cd8015085909760d4854304061cd491c90150462404416090c30156) (ReplayFast.packedGroup 6 0x3b3e25e8ece9dc3152c1114edd882a21da75ed1890b993ad601980d102da01aa67dc07d057e4a2265bccfb196d39fe668803720992f865f08f1f044539f6204937f096939ce287812a9cb7166c0d04e4f8b363a22724c4dd0d1138de03b8595110d0fbe28481a90b222a6c0ed83ef0a7138962be8fa68f9b0f943e64e05966e15f45864e0382d23eda700d0a521722c340868c209b7b00a400f81329b6b0064010805f1de136ce03d85a30982511a520c245049a00b21a3c347148204545084dad8a123a326c1cd831fb6043c0868c1e9b0729344fa8115143932ee8ab8f5a990f49cc15a4c7184fa1d7c15a4c63859a0b2487549cf9c16273a630c6a90d421abc35a92de98bf4afc1cb839f15cd315e07f9278838f071c2db4c45988a313e5f6839b156131161cf839715b530e636286bf190d1b46a3b86d1194d30ae6b28d8283b7047c092802c8197076c0654c1b81ce36d2604c6c718e10d7e0ed835e828f00dc0a341b9859a06e2364c6c927552fde03e8cba914316ec4504be1897e4a625adc59b1c010cfe2e1833e965f12e4668427583e209d255dc5c528d125062dd94cc82ff05fc4a049b3806226ca54dc59116b5128626584a086670594199432d8a8e0cb2135c06304d50e162de838494f7142454d4a1983ea480a4d8c0e12009266636b92408b330c24a5642838b320a0a4b8c3c7284924de00d8a7a926705947f048778b7e51ca43ac6bb295d1fe637292188e271afc82944d78b86135a1fcc3ef07f214fa338c0df1d550cae284832b0385199606f80948bf301348e440cb81963f922e8c12b025e013c74345cd83c6266227ec4c1090e17cc4a39443107d127635392fc890710242be8e72883b160c98c91d487634c7c37043a38e5a18820eac619286e4d1c25a41cf90ea311420e8c2b039e15dc63041cf90ea311420e8c2b0906318c2e78c6110ee0ec45f083af074e317c39986c90db621b440286630cca073c4998937235617e427087d127120a6c24e83a3136207542cd87f918350ec662f848318c6318443a8c45083a30ac2e787330d921b6c43688050cc6199443b8933126e0ca48d585f909c2077c3e8867113621dc4956815f165e0ec226ac71712e21882241cc610e2e1b8c0e784830d3e13547018c0889ab21d46228c5f09ba13520e7c41d18561b0c43a8c450aee30e436d886510da202440292912856073c55d44838906107461586c310ea31142bb8c5f0db621ac39684d51812475c27e44d590ea311462f841d185615dc36186db10da20142fb879f17c217342e885ff10c61e8c435872d0e2e24cc49b86210d12194c16280d71b59120e26a841d18561b0c43a8c450aee317c26e8c090db616fc43284831432166c60d84f90f3e16c45f092e117ee243462b8619189d120e62f8875188a107426e8c0909aa1c5c371815f0906167a215c13d0855135626a891f17c2107461586c310ea31142bb871718be24cc49b87131812137436d886b10c621b439687a3100a188434485f70bfe244c16280d70ba236b63e887110ee20efc6d68bf7165f0e6c1034713883a30ac3618875188a15dc36d886510da202440287a7183613e48ec8713187250ac94881cb15751c4e26a84fd8e2e1b8c2df8dbd0d324d2a26ac653083a30ac3618875188a15dc62f84fd0cf213542678c570f3e487c5f0886510d61fbc396862118121e9c60d84f92352100c2318c4f0c32243413d898717ed13f6329841d185621d4622857718be0f1c62b921f10d61cb43108c090f4e306c43a8c450e2e1b8c20e8c2b09fa17243878c390d32380a27ec875188a107461586c31caa13f220ec41d0ade2cbc60d85090e2624d41724b698e2e48b249ac6d30e2e1c3c2b183c7285d1c4e20e8875188a31842c18a19165e306c284856f0e264e6c5f04713965e306c20e856f0a1221d46228c610b0628647008c5f19aa302426e89350d8a1c4c6318c570cba4fa463585cb074a4e247cd8c390b7a0e1484383f11d0d1c4e6d98712965f107443a8c450afa318220ecabb083a318c3698e691f35120e35c85c51b79107662f841d0cba315a20ec875188a317c630841d18121374a078c56883b1afc43a8c450db621ac431872d22ae0e84597870316d230e41d285110b7e320c2d884770c9e317c49a86831f361364843841d0122120a701c5bf1b79350694881cf285526c650c8c6110ea31142bc8d4110da20148ea8aba893b21d46228577256621b440285f710ea31142bb92b310c61fdc39986650cba198c40e8933126e13746048e89183613e424e84fd0aaa26c43e7826e9c03049420f853c9bbf105c29c497b9e561b7243ac71918c221d44bd8abb1bbe286462f8c630d7e380462b940f0b0215ec60d8c4f18563ebc6094e018b8216ec60d931d187137f608791d89bbf08546e9c37307c125ee4bd821512f61364309497b89b225ec60d8dcf8b8239f26e4c64f244d36f655d83a10df6193c5b4497b943221d428e897b157604bc0878dbd18c6317c62b82e50cba42326dec58118c125ee50c88750b2631846158abb18c6043c3fc487592f615bc43a85c10b76306c55d8c390b3a28640878fa70fde21942c98c611a8230aa43acc6112f636f443a84d90c22085450c897b0b2e306c2b78d4110da1d9c0fe879f17c22aec09e810f02e921d643a879f17c136f62c98c2a90eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e97a887c80430b3c78d401987ca103a00bc57b08550026011845b01724a7c05c802309b20194031805f004200640048239002e04cc02a922b04fa0d9c45986dd10ca20a43f780b1117224ac48c8891127624bc5d085811f7a04ec030888881631b74432882900ca0e7c47288d5111a236446385811f7a04ec444848f00c34304842405580c20dcc6da4017801208e405c8023002e3df4031805f204609f200bc0210032005a004c0b90046008400c80bb0012005e0958f1300aa17042288540801302ec05c8023001202f4058806300be3df4811827d202a005c38b84f524ea35c205dc0b900320084099802309b20194031806100be02ec1b9827724563eec82d905920be418482280d3058205ac47388ab1112229a05dc019004204cc030805f1b6a09742ac889081730db402f806304fa08e480480bb11961b74432882911820e8447e8eb31201008e05c802312160194031806100be0db4804827d202e232c11c8225203e0c8ca5d86b50d5215b44c486db10ca20a43f788c10c560e6c759896e8c57228c4c68ba113390896032805f0b2e118c2018f3f11fa0e8446a40b98046242c032806300be089405c846308060db413e8239119618ac20d8e931132160c2bb88ab11462274453889709ba4a3460988ae9133018402f86db10ca21b441488050c5e2714451897913464282315c36d044a22b43158899131a160c9ea862e8c57018402f857d0db6219441487ef0a4e14b434881090c56097445148cb8d7a437c45948ad86da4024112806100be069408488ad0afa4c6c3f987f50fa621b436d921f0d1618ac4e048ad91ee0e8446340b988aa008c485806300be02e41b78595201209f445688cb074223e2456c2390ade1b0c36d886510522304456856f0d861b6c43287ef0b360dbc7b694bb0212065484e8531074a263a460c8d51d662362456c6db10ca20a411c839b12de3acc4b640b98ade23042c7805f044a008c48580b90162018c00c836d201209f411c821901260f841ec86f10de61c5c1d284b30e2622b436d89071fea219426e882912f23acc4be48c18b3e008c1b6901100420064096832291671b1436089548047242c45988c106ce244436286dd10ca1fbc48e837312be224446f80230b3e24ec495892f0c32254c4868f39039d254e032806109ee15b248ec06500be118c201892b245224ba46fc95f0b26246448e8ba111712306031805f04fa08e449593a5125d22ce48588b300c6018402f88c106ce4d7c13e83b904720e5c80748c1872e254c4ae89551e72256200bcf13002d22ce485839f12ea257c463856f0d8a1b7443288d5073a239445993b91182193c46c93a504720adc13f8bd311bd25d6032805f08c6100c46a922911b1257e2cd900492174a7c05dc06300c2017c1b6827d0472275c4e389cd0176257c9af926b074a17ec4ec40bb939a275c02f806306da09f411c80bd0176018448583a507b61c5c4ec867d0cba42dc752490b86da4024485806300be09f411c85fb13b2261c1cc8974a047008400c9168a0431bcc1f0501f8042006438c91ed0259241e47290090742241a80ec65326953db61b794bb032a3db2456c8ad115622bc9a188a695bf15dc56f501180ca018495a4325a0220c9280dc581021e39f280cc6b90b821d3a80bc06100be08542ce817aa013018c02f9008a02b018402f8215034d26264c4889d0ae622627dec0631f7a419a809c2ff1ccd171e2e386faa0231ad49774e6d8b7a39b2807c96d274a25ba806d24b0e6a3882805c4b9085125ee360897a9f2719540e7497b8caa25ea4cbc4031d0d264e7c987f2931f08e44cb898f131a17ec4c95009849609f27c9c6191f2540162c7859700a926262c0857b131140061d38f269fff18648dd4ffd89f24a9a7f8c5c10c153f9632a868296cb2a749d38b64820b142c0824fe195460e7c5b5498b8d6e0e344c54f7d86e6166c7be4fdb8b363a4a109c37304253a4e093836f1d263df602f806103493a4e74986b506de3f6c7be4fdd85aa31825c0cb8107422b827becb5b1036105c7be4fdb86023a4a742ce850d052e86087909c972b51845d0857317293f6624481fa963f2c7c58885d9166d3c1e70b8e0f0b86175a619cc231e0e30ca7ebc6ef0dee182a7e7c6ef07c13f369a583d0836b17cc0da4fc7898e10ba61cc6c318713f062cb85c10a813ede8a9853e84b70ce412d4faf9b1236ac6d38da31c1235b27d4c52510691ec60ed853c876f07941db83810f62491c0db4f718dca3dc27bed1530fb53dc635b8f6b8a32145c0164f67a2821a04888485fa052217c816848d218d0cee327833a8a630dbc1ec44e9a3c21f1a25ec4bd0d0213a228dc5310a353d6e38a8db10c1e306c3054f578dba219441d897b053a192279cc6c10caa4e5c74e93a512f621ac4a8872d01b61a0a74ec6c11d39365e1cd8397157d344e6898d971ab615c469542c7873e3142143c221058e0a1a6a8cd511fba07747e3425982d60962798c57329253cae269847c91f701ec47d466b8a9217320dac4b701b206d43354f1f83ee0e248514f1b8192239a783cc4b0bb2309277ed3d71b153a1624386469ae31ae46b84e67877e0e3a5e9d21f1cce500a5e2c05f008a3a125decbbd179e2f4c2fd8bc49deb0d4c4f9811514352de61cd83a116f121a64348ae907322a92778c3a113cd) (ReplayFast.packedGroup 6 0x19b443550b1a10a252a852cdfd115e0c9a851c3011bfa11c4463508d8ade185412d46298c2e1acca2d862890370dc4463881aa10f0db435a850f0a1a0b3a842c41f082e37f444e90989f6714e42a0850d1bf93cc65848b191f3e27ca5c6caf707422e325cdcb0907422e6a5c0cb810732476a5cbcb9707422c0a33dcfa713a219ec7c64b87970e2b9c1cc8aa2970f0e6c1d08b869a7751bc69d4d338cae1b22681c57d1765206e40d8027059d33360ac88cd0a1e4bba450c5971d0e3a2428588a11a66105c23e411d86e20474a5d41f9999a07e40bd4123849e048a26bc719042a135a52dcf311a06160452d44758b7e193c25984ab0122023c23a88cb11cd2f6e2de825697af2f6c2be8bd6951f3ecc5474c258afa15cc61249b7842a26da5ddcbbb16792c4e5898c270af62852589d085073e2c4a842c57b073e27b2841cb03213a2c4a5eec4cf1f992b2e5ee839f1595417e32b8d9ea0b7163c4e542e785820b9a82cc41b0965414e20f804d0a81377e44e8d61025600b420b80089ac3166c29d859b1bbe076a698cd311ac13dc6620857d182d325636286c1192934062be85771a0135167b8857d1a8941360de85b6837700a400d88d911560a340dd80c4a093159c21e856c879b4e441e64d3d8d8a4e7a63fc6c118fd0b6e16d85cb1a7940ce27d90329a47348c2c08a7ea08b285c1cf89ee9707411454f839b170541161d0839915c540f670283a1173d40de68d857d1b1540d6691857d1b212ede9ce8c18948b2edc5224b8b87422e2a816c135064540a620f8417118d409e35a8562a04b07e42b2502385fe1d8c73a838ea03f01340164b018b022c0280ec0bf05260ef61de8e7aa02f166c7435015873e4e325abc3a116ad276e1ce89daa0230e745474fb3873a4eb263fc6c30d8a31fa7b5cf6b056d3ce67d98b669ae3037c15c464b9d32192a699c1c7138506fe0df8f39138532963278d7098e731cc6524cd99a663362807cf1f1b6106a62c885090b8a02ec0ed81a8837f06fc0344ef19de227f2804cb2d07422eba802c12f00153fd605f83bd29192d665ac839907360e5c5464b599fea2d641cf8a909feb0e847dec39d15553eee1cf8a8e9f6f52740964fb3873a4f125b5cfb316d60e8455e4fb59816073c2348c3a9f670e747f04f6185fa049c7b0431b8dbe21943f7879d267a0c6a7d8c0b5018613d27c8d1c109e93df6530913e9ee3345c2bb8d069edb4dbc5804f6ba70a0ae26d6c6d70a123c6a67fd1b92939295e6d68f9119f9291e52b8cff0af6291a52bc5810ae6295a6c7c59b1386363c7434f6796260e7c6134ae1873e2b82522ca690afa291277eccaf07362c0a6b0cefd1ac13d6e49383549e7f08641ef4f39940204aa0e3c50b0b7a071c07b85b69e371ae435b86ed0a753c4e35c86e50a161ada029c41f00a5343e2d886f70d6d0f36a368d0e87970f2c1e680c49b8b0d5c1ad83cb1b8937f60948dfc9e031714210c4210a7614e420c81da88431714286889d03b610842a04899860a22641c84a01940214ea507c6bf0b9646b2506ca0f141a15ec6084a0f8ae616045074c6d98da15cc2bd8a4e9ddf37140d34e9988ca0e12749c417005939161cf89f29abb31cc6ae4e1b860a0ee49a0938a910f0dac2c98077042a221a6fec121005936661cf8c549837306c6cc4db587362fca6d6c57b0ae629126cccab7072e2b826c7c41703b52eee1d08bba9aab0b0c0554c1b87360e7c5f94ba181ea0d6a2ccc599296529064578686858f0b1c59e49d9965a0e7c62049d7842e0f824e6c86322ae219441d8837283e3a2a4e3c2ff232a0db4127882d2976271607b812c93833d9c89c49af840242824d1cfe70d0526761b98978931f16046fe485183e6214410c497d8a1217044be498d880626262c68dac92fb446c2c68d9892f31c648f649758b8645da4b7c0df07bd1fee0d787fa92db0dcc1ed495f91460ad24aec8270f9250ca4acc5c51119255637c82ba92a7270c4df85d09277041c238802c925f24bc49d8489090e40d249dd123091a40da02ac0551f6a121c2468fb2925f40e4899848b224924ae33c8710923b08149004257a7e6095a1b7c36f130d24661b68986801300247db491180124c1a485c0091ee1241e0048f6a8f6300243d843ef80120fba2fcc0090bf124060048a4083b700240ed48fd8012306a3bdc0090ef521e6004887891f3002492f48f780123bba257c009095d0056004801491cf002484348e58012420a46fc009135d2366004940691ab0024a6348958012225240dc0091035232e0048d54918f0024a5448c18012363a45cc009294522ce0048e1a915f0024a2e48ad80124ff2455c00927fd22a6004920e914f002478048a380123912062c009018913ce00484f2805b0024016489d8012454a44cc94506b1225e17f8e98912318643669474911b193c8c648618d2212d2346c8650626215a241c40909061a2c346919f0c4d211e9dc88a88e8f16042ac470d85321d8416a870c8c5711a4741456188d2102480e8e828ab34ee499d448f861a0bfc095442b80123d6c774411d823a0b3e004947e854b39a435385bb04ad089601b80d1252502f600490af005a454c05dc419173102e633f812b025e03ec3d340b187160712032c03b054a087c0428747108d018e2b0843880c303d40ab405fa4aa055a02ac8611f61)) (q (ReplayFast.packedGroup 6 0x99c125824706da0a4a04dc36d16ba0b3c5ae812100921f4c133824f0496091c04d83590d4e1a8c4308a41078646d4789853705ca16f437986f904ce092c11c836d0d7644cc1f0895b171e0f72789ce930a712906090836d1482105c1748538977718e465b914a86b30db41ac826696bb15bc430c12104ce092c43088798d7a21d611c914510d12186133836d00921f4c1acc31d06b20f0c0ab826d06b50d661ec892706b11f4e0248267063a0db44308ecf21ae14543e9856f16b91f4e1b6804910c23b3c28a82670dae0c7486b83591cae21d4133824b170218a43e9886b10d2487c5c148618092099c12782470b1e142443c47fb90c233ca1ffc65520bd0c7e414945119e24ee4861404984ce0c74123824f0d760c7c024812d0db20ffc8dc890a87ff099c123824b203a0ffa374c1411166477c25643ff863e0124133824f0db20db435d91050dd23edc133825b1ac90ef631c913e80930c7c133831d048e092c1b690870242429420b80490a723a1c36c86f3077a4412024c12104ce091c1b690a5082e421c18f831d0496093c2b785330db22eec78986d9063a1aec1de86390db244143fd86e90d6e0ffc0a082e5196e52f40249117221e0a848204bbb863e1b64299856f0242099c123836d214a421c18e824b04722eec789cf1307fe16c25ddc3bd228d0a4e1ec8e7b22620a4a18fc2670496452418f89c6971b2e6c5c68847177536461d08b54863f099c12782470ef60db409090a50b1e364421a86f3261a0c7a8a4c267048e0c74125836d220a1bcc6c890d72292159422282e5229d345665b8d14a29f45544e08b86a293099c89ec24b225f08e42b791489b230db409090a5082e4c226bbc3a1167d2f3e5e78b509acb092c5c0824b0c521f4c6a9c86b290621a216dc2db1aee17246a94cf585b636421eeca61226e0f72615d12f10d10fee49283fb0db2453c35b426786da0c84354868704ce01d43b18cf52112237a31ccd650c7230ac2e48d5e9a731bc489e4cf586da0c84193868704ce01cc35a8763220a34e4379902908c214e2430cd271b5e21846d1426786da0c84343830104ce09f25c7c4ad125e337c65b8cf3171e33b414f8cf499bf15ec2c18cdea2d32e1c5729301170515b62b384490ad945563829153970e2e0457294711705453e72b802ea293451c434512fa25e520a89cd1390ad9451e64e9144a273060c2b15089a3160f841ec87171a9d420605983d084cf197c89c8266a0ff4224840907e9eff0f8447e83da877b407437386bb1f023dfc1de8010a28b2b94a288b80a03b0bfc8d0901d00212eae46a83de97134e2c1dc894506a92dde1498297112b02d406188948ff728145d58b7717122ed45d287fb154944f61a083e10cfe0e1c15a5139a2620f62899ce870a722e6423f86f323160f8287fc8c721fd433e2e284b082d743e40b5909ea0734a548f780c92071256e8b7895a950311e42dc4a4986420c0488c43dd9502433c53c41f983f20f724e2ca4914e2298ca148a36885b0dfc21689c5271544c605a80bf043144be43287ef0a5a2a52895c6bb05fe242a515ca2b07322812892d1ff20d5448e019803100154476068820ca23324241ed510b8d7604b418180fb23721adc72b83daa20b0f8442883da93af1c644eb44198cae31aa167c5c5210e2e6429d841902423f741675103843a324482851018cae19546a950ff9bfa0c8a6d8cd05027a31f245ec8bd1b61438e300897ea1bf193c96c4a5d94ba350c1008b1aa1bb04f46494cc7967e0e6c6634bcf87422f3a66bcb510736335a6a7c0c31a9d436e32a8d14a1af0c84191804d22f5433e53886311509430e68e85fb1a5139f665b90c297972d341d08bca90c3186473e47c38f861b72233c86108cd40b626e862121421f843448913058a07849114e079c0e40b2866c5910a122e62283c507184b3994a438e5f05965032608cc25182215dc60a50cba18e076a43bc3a510ed432649284628c4f186c31393e70e4d3a7e30d8e9e90ef239c26c8876a18f0c2c14790c5872a4f3400843259f82421412483249fe31c542778ff09e9f102431549e793ca15cc4f349eb93d615dc4f34097812e3d3a77ac8c70641025e23080968d2b195ca3e931327de1a543414e9585861542525ce9516750d4e77a83531495430e1729140a04f1aa48138435118d43069bb8c04a17b1d7c13e50a393da0e7c50a500f873e073a7eec6b52145047617f811c9edb1b4c21544838afa120a25ec0db09791b4636186d0815f12ec057420b81b2082a001c0d10005146e354900e816307dc05843f387e6146a1c3c3871fb9315e1a58c569577143455d4a2d80ba28b2648c2c11921266601489988463199c1184ecf85fa42f2735c05923e932d61628ece87270e941c94a47806e1e3a0d9c1710365062e06b818a801b078400640af83c202ba4dcca47137132060698cb48417078410542278592089a5bccb9507422b667b6857d0aee2bf254acb7915b20e6454a4b85919a32040ac4ae5970a0e841cc8ae4970b2e141cd8aa0944b186c5124cab960e427458b4a2589f249c47354a23944615cc2c08a249447288c2bd8caa9d2b2bd44238b0686e30dc474a91f7112e092c33992731fba09f40c883d8a177193c04782baa173007c048804f26c5071e0e3847d018204d4034500f8d6a403c46850b7a2ea) (q (ReplayFast.packedGroup 6 0x2f2a149d1450c61099e38b860107c109665858cb11a1636c40d7909082831b8c0a04123824200541b687170dc61aec19391950d521acc1808bc52231048600a891906da04744eb802b0052007c351812d23ee0c9c19182390d6a1aa435983030a363e5446f83c7079210cc7e686531692100420a8279117a115412e81210d2609645328a4d14ea048c5414259a91e296c14f8a56824327140908a65149a29d4091c5611475047608e801506de048c40d8717042601dc1b682670496024c12c8415059e1aa4191805501860a4a02ac71700a90b3e7ca88df078e0f245ee84730959096603b8fdb002a0dbc38b81231036099c125802b0dc60db435d8259120e0b3c0608e0715010b3e38b821300a9099e00a871707b9096632885c6823b005438b836d04ce091c125824f16ee404c08e825921fe1b4c12d887884b300a41b68015023a1b4c35483230d7a1a9c38b82670496091c5bb9013049e477c096841704b20b3c11c908922663e444349145063e27ac7789153073615dc5bf431f925e337a149c0c108e610b212cc56f10e905068dc8fb6824331fc8a2411d86da005413387170496091c5bb90131f2a0f1c84486790e15015646a83da809310e42314015802a0db44bc801506da012417f8763297601541dc89910241015612c80550092005444b812306da04743b194bb1fea00a417f882d0386050401589071fb601dc3b18239005200aca5d82ff0dce1aec1fd86d9196e2f3c47b82930ade217c231947709b23ec463583a520450a4e08482931cfa1feca3b819507b20e945de8f271aed096602a80150092225c7ed8b79002a3f6c024889706da1d8c091811d29763fd401482ff105a070c0a08055193a01dc12c802b0db244ac76c86bb120e0fec6ed81090db62194435886310521fbc39691570c52420c1d08bb9177e23fc34a42599a262e3202ac01506da012444b8123023a1d8ca5d8ff500520bfc41681c3028208e402a8cb7179e09641d28bbd07422d3414f8b3e828311dc20a842d0282225202ac015009232747ed811d086a16541b687630472225c03b8055207a09641d2831f06e240242be8b9686e317ec793895a863f1f4c5cd83a11a05096600a8049112e0db42ca811d086a00ac17f812300521d8c4168ff50386241c1b894ba80ab52ec08487630472096436d840310ca21ac2318b8d0e5a13647d8868320460e9418f83ff14960e845dc404980920f3c02a886886cb32dc8a1405580aa0054024868704720f3c7ed87130a25015600a836500930154125804880ab00547ed805500930054091881b00560124483807700520db413e865f10c1015611c8869193a45145c38c9d17022a548a98ae50afa2e7c5bf900116e5012600a8fdb00aa08e41258869193a45142988049074a2e1c5c09153170617ec5cf45319872144e5bc914480930054091881b00920db421a85130a620c8c35485628a630054091881b0a2610d40248371a61a14c202ac0150246206c015807706da24248ca836d064e005402a83711a720aec33f853080ab0054091881b0092465435986a90d6a0db419381091fb60154312886922a62e52312c2e51aa630ac3ef8bbb080630e48b491450db611945c08a9517062e1c572886510c610043128a2522024e824adcd8d0afa3472430c53105d237bc2d94049a27a0054091881b005601dc1b68909002a0db4024832690bf36445cf47d39fa64192216c4150dd1096636d886510521fbc317852d172d01ce9418d6e80ab10d489c4049832a14c200ac36d009200548fb837f064e0c8ca5d8247049e0c0c35182390e3221a461c80552289005600a836d00921c641ed83c3078213cc3e985c3135600540248073048e10b412582390ade164c12c88688fa70db400a87d31d9e012438c807307b60f041e184f313ae0314123842d049608e40d6885f013610dc434805504b1217e0248073049619441b6871907b60b941f0809d21c510b6351842c8fa7012403982470d4518c64978ca907362be212cc71322890056039827900e6012412386a30496271c039824f0092091c351812d01ee0db438c80151d721b64885401586da012438c83db00e6092c1f081f31cae1aec00a84ef0ca2256a02ac9b914b631b43188a56802b1f4c1b680490e320f6c039824f048e1a8c09680f7063a092c8da83e113ae353c00a83a501d600a48ef90d70472182c2e181ad08f6026c21c910b0a861af402a8d1517790156430914500aa28d451e8a330bf628e202ac05510be38ec12c81e3148307ac86a4861a28a160454a47d3809201cc12782470d460db438c83db025a0c742c986d90d7603ec72b86b70ade3592351c5c1210a421c8b6407380921c6435d91950d6a1abc35486b3060242c47db807307bb1a1c1b68a4886b3523c52d947114ad0c0e2c9902680930db4024832306063c7ca5d837f04ce093c1238359170a1ad488286f30b660f7429d86a287bb167c22a800886070db4024837f06b22e14191830304ce1ad4a5d83dd07b20ba46f7853b0b661a8e12d8f7d04f209721eec36d00920d6419186b50b3e40a4174853e86b30db4133824b049e01241bf8323297644bc81342939b7633dc69791c71b5504861368f5b07b1026e13c84628093099c1258049013610b41b6831d21ae1f4c12d812110f20d6a090c26d04cd026e04d80490772) (ReplayFast.packedGroup 6 0x399414287970bbe0aec3928bad1cb2385c03681b91b8d1f4e1a989db1e620e7c3e942818506267400a812f0536220c918907920c241bc138827b20ce3f0c10e803505023882441c0150506267464e86db10ca1fbc097829b0e32220c4d393a5245201044bc8e0120f241bc138827b20ce3f0c1608e2101a625da4d3c983073e2c144bf8af29307306438e83b092f31b6c43587df0c32503c32e92290c7a13642fe8403084a09ec2314883802a04bc14d835320f24184837827104f60b947e18f1111050a0e1418979002a15bc2e087191306373c4d388ff042213b44a586b5020a2d6406283bb07210a0e4bc828314fa25e42cb861120761c642cb85c1002a373c4be913f11fe254c276844508be3334893894b225a3fdc85983fd0aa60324523913492f329f44bc8a6a950f1c644c14a838ca2406253eca7d0b821ae400a8b590ca22122540cb93073a283253ec37314d70054416c88b110a2d942ac83b1105a4b941ce8aac837f06fc45046d186d638da286c5430da102ee28680ba92772aec49d422580ae0892532c01518ed02f602380bc931748bc4c54a5b83ce36ca0d8c5bd03610a2606c8288949b1b9468740b9808e02e2525c26d190d08c6363823092a716f44a948d591aa0e741cf8a988ff71fec524c39d27b11fee3fd8aa6947307bc0344a3590c241920dfc50b0b7a06fa515d38726950e8e43583a3131d27164e28c0a944b15cc7fe491d89ba1b8497f886b10da1cb4402902d0c421f84850865b0cb2078448e49ed873e0e5c5754887a2ea21b4402886b0e5a0e7c59688d311ae2bc459e8b030afa40b2233c82908cd14b69bb8311246245d4435872d10ca20ec3f7839f13da2c0c59e85810a5a14a43488887167527861cf89e093d70e5c570442d885a15dc2c18a58939f02d44e749e993e215ec58b49dd969641a458449db99b6427467149cfa1020f7a283c61927c612d426e8c14880b20a40e791cf20d60104201861b107610144dd8375110e311c55e89cf1272073c41d88091f6a30ec2839206939f16f480b930914361cac61649c7a0d22714a058c14938b311c2418c1c937720ec62f88878cae3a120a8c98f22ea21943f786bf2486211c0a88581189e221c4dcc9dd073628223e9cc1d0fa6286a4c7caad07362fa22a6c687156e45d4432883b1b6a1c643438ab7182e1afc760827f039e31444ea854d0d2208544c78a1493572cb459e940b167526461ce8b9092ff102499388468e3b301c2048c188c231c7404c861092bb36645a044678812119a4adc4090c5d020e5608083181d1ec63988c5c8b2314242c887b0926f4cbc0e7492b95b60e7c5f64347868e27a248cc7191915242e00a8b588c231c642e08610838f071c73649098a1216449cd49078586320247fc451269d23565b083a11565231e1cf8397158522f61cf9010915f035c0f09200838f0df40e348978e2e0efc1ef918b1d1e228a44ac8611569222e4348581110b40549d84879905a2ab243ac1cf0caa2d9a434c869073e276a434c9f907422772319c63310c30e841cf8b628b5b202462c8c3b185a2f8c7da861f0a0216b44868bf890bf1a540e74845a01e2bd2417c82d27a62ab2416c3a11109053e0a7817a90370e7c57d47fb873e2dba14cc2b70cee02d414c456d939e15b23e9c581108d1dee80d85810d16211a3aac75517162baa3aac39907362a9a395c57927b91ba636d88650fde211c57d8ce7205e28f21fac3f50ba51a96654846919811a8e26787108c63385c33281a28c5333b46b684691b4518964ae906a8ba708bc6f345c78e5a20148164595a17e160c580451b8a362bf42808afe8ae308044368805214115862cb8ff08a2727ac2c185128a634dd468c451b89f613e4587414982920c8412490fe8a2715ec58844ada6da3442239cd571b2a15c46934439966a2c2c2b88b1a87930f240e044339676211c57a44158e2e1052216cd3f0af629aa20ac0bf01820f24495440189de459a1fdc04b05750f762889368879f19045da43c78c5a3cd430c8dae876b19fc3aa861486e339b422a89c286df2114387436d805a1dec07a856686b3116429c43279fca478c980431f8e5612aa181d0c909550b6e20192d4859f244c2e98732853f02fc9e742939fce1a12133ca5b292109666af8a8b027a329a127c129013506b60d68d1f1a49092e35386a50801091e00f802b121611fa0d6cd2d22ca34a20a0c2db19e9048e68b8d0712623432090cd31199104765438a7d137629d204dc89d2161015609e8d5a802b005438b83b5002a0db408e888b06da005408e89d70d76246409081230472091c125824f115e1a8c463832302821af402a84ed0136170c4d5856f035a451451541ad823a0db400a809b0d762464091824f024222bc12386a3118e0c8c0a086d301f603dc468824b126e06b46638cd713ae015427685c3135615bc06180c1021208e4133825908aa1ba212cc82f0fea2d2412c93c90a51099e8358eb31b5d09666908d270caa09620d6c11d06da00544eb805509da026c2e189ab0ade24640908123115e093c463832304961aec12386a302821af411c91448137047400a836d13ae0154276812304962464a5e86bb049e048445782470d46231c19181410da61af407d80f711a2024c11c86e3035a1944240897f04ce026c93e82930d2626e41ac949121b6)))) (q (q (ReplayFast.packedGroup 6 0x20c0e3829b0809071e00a8b6b146a1374a078b66837f00541b986e10ae2287a0a8c151037e057c00a8083038e3dc44439036850309f415d82b5190e0d041c5938a838f0544041828302a2020c00a8c4118aa314460284dd281e31320a8c1510106071c1cf90650afa2bb458484dd160a06b444441c782a2020c0df815f002a0a041cf9065038e0db457d41c785361afc8e5886b10c61cb48ab82c7038e2bda163c86d100a21ac396886508ce2c2446488c520590a061cf839d110a15645494151802a020c0df8373138a0a0435f8151058e2edc41987df102a1974414887f109e1a0c38085070bde300a163c01500ee1afc13e8bb7050b095430c865d0c7d054600a8083138a472c432886b10c60544414883b0e5a455c14d81cf138e399448a86948503312c6108483181d06fe04181bf05022914141c39f073a419459e8af111ae234c48e937a8503020c14081be838f2bb446188bf0d2a10ca0dfc1bf06ce00540978083038e0a0c6208f71180a48c483c84dd08b641da141c015037e071c1b383b105061afc8ba82c710d60ee41a0866d039d06fe0df8083002a0e7c2ca86e110d61cb4142895d13562bc2142c083037e0a061cf85950dc2218c8ab886b0e5a41941ce8281050a206c1b6c55916190a160418595002a0a1446188bf0d2a2112142c5952816156458341bf802a2f9c04181c70dba21b440281bf18823dc450a8c05135e2ada0dfc015105a0a6c0e38285039d06e699a85471ec505460df8884810726740dc879f03720d9c38c815107b6275c1f083c107860ed42768dcf03720d9c38c83db0772020c343895d13d615320a8c08303721a1c5b2408383721e7c0a881b906ce1c6404183db13ae0f841e083c3076a13b46e7408382a206e41b386870e32020c9e0839d16d60e7c2fe865d153d020e1b3836d0b2e184438c85ad16de287c61880830af640ea2d6cb6b0bfa19745b3436d8b2e170436b898914f6268420b812b004e0db20a8c1b90f3e06e41b386870e320f6c1d283b902a227b462f8397073e16b49a18ae287631ba4442839f073a222c97283b08dd30a0c44586e882a3054414146e9a2ea219444293b910f107e610a83730e3201dc2ce81f88bbf2d7c1d08ab0876b22a44af42c7858e490c423898e850b186c00a8be705061b748b0865728362194435915910761cb44ea868306f2087ca2c4283943e30843a38c0e85030e7c58489f30e8e2bda0e3cc51183a2af4605877b143506fe2ac8878837306e42b7899d002a1c640e38283037e14b436e886510760a041cf828516762ce4578941316410a161cf852d0dba219441488630b8215bc14287d320d50a165a189e9131a48a2140c1c7050614b436e886510761c6400a899d037215bc0df81cf05023134602941318690a061418015039e26740dc856f038e1c640df852d0dba21ac3968865107620a443185c1076a186c79e86270502100c17782850a8114b664e890318fd0a0e0e381b9133a0054141839f0b5a14b42ef86c10d8a2b32296ca570a5a51ec5a045df8dba21942ef858108ce278a2efc6dd10d61cb4432883b160e2bb458287311e790a0e69e81cf05061b74435872d10ca20ec79e871d0e62177c2c08a0a8b5b49142c089e0858f26e42c0924285074e6460b41c78372267400a8c730dba21944318829058e071c141839f13ba2bda141cc1d0b02286a0dcc283053600540dc8c950db621ac3ef872d058e1ba41cb839f16722bc459d8fe50caa16b2374c6db10d61cb43ef8c4d180a2adc0e78fe50caa0e6c2d6c61f17a625ec26f863f044217720dcc1b90b82267400a86e110ca218c41481c70dd2240c63f83b50e1a513c18985ac8e1b0e7c7cd8a2116862c5c15286192746140459243b5920631fc14184150b82267400a8719039e3cf4201859712963f0435386b50a1e04141da812b10320ad400e870c8dd31b8443188651052170400a8719193a1ba41cf85970f6251443e9c3130c4d1ec65a7897916851ba664e86e110d61cb4432883b039e3cf430d84030502165c4a58fc11d0e1ad4142d0c504fe20dca018c5c850320ec4c789bb0f61071e8ab883b105231cc62f86e9038e0a1414046e998e617041cf8ad116960bc42d6c5970c4d0a1662c81cf02763b4c20186b51295071e481882918b2073c09d85ad08060a940e3428198ce0e7c5a941b9933a00540dc86e110ca1fbc1409231050a27ac1cf947b21050a169188a15182e2adc7cf839b184e51ec5f94281802a26740dc86e110ca1fbc435872d1052218c1408285073e1f4c4d386c10dd11f4e4f2897f13c51ba61cf8397134e186475983130e4e1ba492282a528f6146a374c97f23062bbc1528ad6850b1fbc4c192290bbe25fc1428a0a8bbf20ec5ff8731039d0a163f7897f155a263c817947b18010a066398c5f28f61f4a0dcc283133a005464e8281208a428c4ce86db10ca1fbc38c922925d606e44bc8a4f12fe28f20dcc99d24524bac36d886510523acc020859303721ba45274281802a267464e86db10ca1fbc1408593050a48c4841839f182e3e7c6134285850626741408593002a327436d88650fde269c9d2922900821f4c0dc86e9272a2c320dcc6190db621ac3ef88651076267414d80150e324d149a1940f0cba3d8c0f683a527ca18fc02e83df0586036c10e82110c021544171815b00f6) (q (ReplayFast.packedGroup 6 0x193c42486a11da621ac3368117073e316208bc6bf002e3cf4201917510ca20a48358239073221ac140864f0cda186c41d886302ee1b9c55e8ad105e21c9c15b84f704fe045c5cc8e5f0d7217142b784651cb2175c59984d9141e16c459341178d7e45d443180170c360e6443582810c9e19b4432882920d605dc5688abd05e21c9c11d88e306ea3cf4020883b1cca0a6c436880510121fbc242820516662c242be8407022e0b3c27f8723287a3092102c177002e0e648ba886b0502193c336886322ae219441d85c310921a847698b4482ef0e648ba886b0502193c00b866d18bd005e00a81cf073e073c8ba886d100a218c3fb886510121fbc1408acf11ba23841788f9b06ea0ed45988017164a045c58385c519aa2c5c0cd94150d6a0c2c6b089f0822f1afc2be84fb1f1a3894990867b259e1c9c077811707ce1db430e8722802f0a045678b3105e223848ba886d0ece218c3fb87a30d7e0f8466a841b1c9e2c5c4f48e6d13e2173c09e8109002e46dc0bb83370d1e0814282850319790f868ba8b31073221943f78b070afa0a0432783e1080a08e49d28b42880b0dcc03b90bd056d0f8658385bf0c9e27c491293bf0d1e32ac27b823919060adc15d90bb11960a3c146809111ca031423b904c876b45d443283991f361b9c0e782810c9e170c38c8849194a2c1c26b89f1244a04bc45d85811c96164c49b4399802a2d641ba8399278645d4432882920d6186c435872d10760ed47f0439987420e621d1c6bf07450e661cc8375002a45d4435872d10ca20ec41483a715422a8c30d906b076b195ca0d89a313a90e9e8ba886510521afc1ce81cf157a186c83583a38cae3d5a1ccc01522ea218c8ab86bf151e0e8c1d3839915423a2c55141bf918e06fa1d8cabd18763074623857d1c4a3e340e589d087473ef4548436d8b9e2c3a163c5cf0fc10a0600a828085073acc65d882685030a0c1cf8083047234f414042998d8a2f645f3947b17a90a0e041823905061b149d291610c362d0a141c08304724e9456642819e8e073a12ac465184908c614c82ba83bf17642d34151881214aa041c1510f3e020a0dfcbd507362aa2041c1510106077c38b81be83bf0dcc00a898716b1020e0a880150106077c1188bf10b0607fe4f089b883bf095414d81510e2e020c0ef8717002a2fc462f82810d7a1b4c36d886310da1e8c40281ff072e0e7c46389e115ae2b6c1788fa3243a42820ffc86d100a21ac39688650fba00544dc83a3131e244c3d48e4921420b1410081ff040a22dc900428198be0a0c1cb839f0dc22b5c140886a850734f436d886b131e0a0639684d484ab054400a8b59077e1c5c04186e110da20145b58633105e395485042318e2e077e1df83df2262462c0e3c679284506fe1b98077223200741414151837e00544ae81bf002a05440e390c082a3020c00a81bf13b22d940a885830aee428c0ef839f0502496a0efc0150502309a0e3c1bf002a2d9414d8083239621ac431872d22ae071c4968c511252217a0e3c39f135506fe0ef8083037e054400a81c7181e33ac2c18577147a339c1408990838f077c0df8151038e08c42bb8255073e0e7458e8aa7050301dc1b9850916b60a04141c37304fa31c43af8095056e1bc410942818da23f5433f828084ab08c40ef801518ce317426e80151f262222118c1df0106005411841c783be020c0df80150462160c0e38a1e846319d459b41df8506077c0df8231073e2bdc57988670bde4d12118c2c706e601dc13e82550506077c0df856f02a20e7c11884dd10ce2d0c30d865727da139c74c8b2284632d145a58c09046220cc2348829164e265c09d42c7837e0a0c2c181df058e0e7c4f142c7837e0a0c2c181df073e27cc4f782c713e10a0e0ef8083073e16ba0efc1bf06da160c35f80150506302c5058c0706e6077c32e88670fbe17bc43f929a850706fc0a8828306da160c00a86bf0ade0ec41b9807704fa09541da84dd10ce073c30d865727da139c74c8c36876b005462f8c59039e4c8c604823110661f7c7da883b29aa21fc0d88d391da50ec650d8a1709ba19748d785cb12a628421b6c0150106300c6238015039e310c163c6570c3645d4914828590ca21ac41d872d1d090a0e0df856f02a200540418283146a0e7c1ce8b6b1526137454f8c1327d2100c2e58e8715310a0e0418015146a2dac43c84dd002a219c5b341df80ee005413e8285180d071e1cf89f6837f020c0e381bf073e0e748328b5315f623bc479891d169d06fe0e380150106319c6258c0f15820e6c0df8bfd03be1bc41a083e1077207f45f3881f2141077e00a81c715820e845b781cf18ce0adc13f8bd318b9071e0a88083239621ac431872d22ae071c1cf839d20ca077c57b88c3117e1a5457a41df873e0e7414191cb10c6455c43288290d7e077c5a582c70c36422c835827f08060c4c15a82b70e4e1bc437c84f7261214fc58c867f240a49420efd1cb10da2014431915710d61cb443287dd0d7e502c3d488cf2142392431088dd03bd0b1e8e5886510762d2c30d864d08ca11a41c28b2683bf077c16292148507472c436880510c6455c435872d0d7e00545b588b1116a2a4c467902d21423924310820503be4f6a0e3d1cb10c6455c435872d002a071c43c8915122e302c14d885e838f472c436880510d61cb44328151002a) (ReplayFast.packedGroup 6 0x146c2738d7482030d9c17483d9128a249c0f88157020216cc2ec825b0b3e44fc88f91111fee434c83c81ed14c230cc06982c300f600cc08991ef1a12130425d81228bb30d9c17483d903e2055c08089270baf50ec29d45af804e006c12945ada1e6131487d4491a1f244441608ff704fa034c171829b1ea6124488343b5876a48c22d3c3531c02197442945999ff2444c06985988b4b3f7c5308ff921c243544b9907a8b3344dc889910910aa439a2cac6291f5d0db62e5836c8b2735c47b5456d8ada27422b8ca9b086a076a2b6d1c51f4d156636386348a9b17041f743278db621ac39683268a5b094c42d93388a5719746d2451ba5e24e4a283c6b506122804095853a8a0b156c66542838cce0a0c76686248a073acc32e85fb1d4a209c41482cd22ae213499a86830d0a17542a844ffa5e2253a273c4dd18190eae1be8aba87530ea41d5855089ab1ac435a8598878b0f1409d44c39b2e2fec1cf8ae8895b169409d44839892458c60f447599ee102469744679f020ada18fc5c5063e433a0d2c1cb252105ee99f817b0ea60692219c3070f01012605b84f10091108699181ce87c340fc00c43b59c020d4c2fd8852837320cc43d81b8876325040624399804e0c1c13194b2866f0adc939827c85b71e9c73981a0859f22746b042a39c5a4b1a14cd29713650a0668084ac83c7078c520908e83c7078c0f390b484af21b4402886b0e5a21943ee87a9205909567f1921e837f17142cd84208363106c08b4017802a005a056c4ef1b9d005e00b8281015a1ae42e281bf0c9e463412b81b10d8a09520d8c1b1050206fc32780ad0b8a1ae48c68017059e095c14d861b0dba3cf48b0886510d6218c4368403047220a441d872d100a39941cf8313166e23bc5a986270a9e15bc15b86590cb609fc72f84650bae13642ff8689115e17da12bc281037e193c05685c50d7246341678017053106fe00b825716b21fec9fa839d037e1b0c3628b70837f095c1678281015a2d641ce80170ff64fd430d86dd22c221941cf831310ae06fc54b85011531095e0d880ad002e0a043fd8b59120a06ac9fa8bd90dba219440481bf112a177c94888d4837f171412b41b1850202b42e286b9002e1c640d8864f231a37244f68204836306c405682cf05022d6415289050a5a1054008810505b63cf20d8c0170ff502b616781bf03620cdc1518399015a0a04327861b076a1b148b08239077e1c5c1d843b5873e2b1a056c29b06ea186c1408485076a1b1417886dd22c23cf44328863047e08ec203883b10ae1e8c73284fb09fe23c43918c250f1a1f5423580ad098649fc32443b58502193c1df87170c360e7c564857d257608e41d8c96d05760f7c898889687330a0415181bf066e06c416783990d8a0efc38b91c30dba219441d83bf0e2e186c324827f0e5d0e663278bd70dc221ac5f1854f0caa2f7a151c337037e0b3c15188850c3622f436282f1073e0e7451293f5152d0a8e16781b105462d5c36281bf06ea186c8b086dd10ca21ac430883b0e5a2dac43a86830d0a1924270895085470b3c30d8aa9151a1b148b086dd10ca0a8c41d864910ea2af219bc1b1037e0dd416780170ff60cdc99982810c9e0a6c30d8017090a0954362839f11de23cc70291610dba3cf49dd823f04762194435840709f613fc41d8723184a50fc2a743378502005c16787fb0c9e0a665f38398836306fc140829907c206c4442429983620a6400b9332836306fc140833707c206fc19b828128f60a9414c82cf0c360e740d8839f0dc2513c7dd851b10ca0c4c3628856866f0a6414085c3037e1b9c1678017073e2b549db864f1cb2186c36282f1144a2c748b086dd1e7a0c64432899d10ae164c097851f1c950a6638c81bf06ea0b3c00b828105320cdc61083bf0dba21ac442864f067e46142a743378502005c16781bf06ea0a6419b83b1054a0ed41f0c33f1cd10ed61d088d5263a135c4fc43b18502005c16781bf06ea0a643fd864f0733319c36e886b2862153a19bc7190c362b0455783bf28f62ac42b98a250db60bbc4328e671076514a0dfc2cf002e0a045ac8337037e0bc4362864f0c360e5c92289ed0dba289438b886b1256153c3298872866f2d64140864f059e06fc362833707361b744358c5f0a9e19545fa4337859e06fc362861b002e0a045558ac1155e0cdc17b86d30dba219442b84f709f62acc2df856c866f2f645558aa9155e2ac417b8a24859f005c14093c30c9e0b3c35c85c5231a4cac0e742cfa786073c7cd8017059e4cac1cf8b31160e15f437088650fde2d0c29093f519550b3e1408017067e0e7c7348b4e84ab0e7c56a420595820e6c5fe41b18b8615bc7b684d7150105de5108ca0822f1c648ae894a802f005400b83990502045c0bb82050b8a193c35c884922ea21ac43286bf1e7a100c336886d100a20241cf8c47036230ec2e5841d1436433461685771a8106c62e2864f0d7221248ba886b0cda0e7c62386bf1e7a100c436880503623a1c2b78255219a049461685cf103a21dc2fb425594360df410087ab08e90816140917510d60e6400b8865105241ac11c817706ea045c35f8f3d0082193c336829b10da201441d88090fde08141cf8c47183a0ec420385bf080a30742be893906a614a427b84ff04aa16c2102d17510ca20ec4319157002e05dc1cc82810b86))) (q (ReplayFast.packedGroup 6 0x62c11a8d7284a7094c8754235846a43e439a9239088a43cc22890f1092b0cb487d43bd9f16384414d82a121ca39e4875437b888a43ca155c2230517151c87d423581ce4364070903121da0a2c831844304690a2e39b866f0556258a11ad0f303160ef487e80b30b5a1cd491c82350a8643ec12a909f0306018211ac42919a2088c1f190f121ea1254795418b81ca3fa402b80e1206200c403c80e721b243b40598ee31dca057c0b9816702da15fc87c906300c203d42a1855d21e616b487d81e106f61cd4392923903160a2c668842921de43ac87883e30a0a08d4027802c877b43ec1de90f121da03947f4805701c240c407390d90992078478587251c45166604482a11ebe43aa1ded0ed058a03947f4805701c240c4018807901ce4364063843b21e6131c1de90f9014a1cd42af87d0877b10ec87984c721da0b140728fe900ae0384818803100f2039c86c80c701660ef42cc8f0b0e4a4b0475a815f02ce0184831459981ce157c86c43bd81ce43641de855f83c243ea1dec43b21e6131c87682c501ca3fa402b80e1206200c403c80e721b2031c0598ee31dca3c2c3e887250f264b0475a815f02ce15fc1de90630ab6157c0a990e50a6a08bc47b831d241115fe86c8fe902ce05b45be9062883300542bf8c5a837706ec06281c318f50a4e745887f0e5a4c447938293083110e610084388aff0e7c5a3456da462005c6c1454f8d9e1b1c65343b195a6045463e42dd873e2ca215cc39f167d023e32785c30e2a1a7c34c85b31dd21c3c0fb82dd0762023c95b82b88a5b173c43886c88a370f9c24587d728ae021a273c19709ab14d490444b18d823ffc9cb401d803a266a256cca3002e325a248c01509fd10e62bf856c87534d1432e868322b20ea49f24431a24601aa1fdcad908710fce06f93848787017403f84bf25110f0616092b8877b035c15482e2876b1bc421843999b9648221c4c55d02b10dc602883fa86b7014412943598c72005c039c0731a623532129c22b002a094a1a7c4ad26690d2632a854e861f165c0d0429f873e2cd2145c0cd19f509ce25b8487107d09a61c4830e84ab38cc91c8553098a429c96640739a6201ca091d0550eae048c499816f1f91048e3ab8e031f71048614f81c3234103a61be812b11722e82029c0e9025e09a4029879f01d2048413983c1078613cc1d2836717120a2c12a846102450a2e1b383291b06418c83690770582036c145829b05c61e5c5d692b904f24172145c36720da418c707800b05820ca413c905d19224ae2134c36704d2014a139c05301d2048448c83c1078613cc1d2836717121e7c2f6827d04720ed47df907704e6048c1b381211712130a139d06d01a6418c22a844920e241cc01b910d097241f442c80a7090e41d2090c0e900a604bc13983670f3e24641d283b91246048412e948504aa048e83c8a23072e2832090c26512320f0c27983670f3e048c2f683a50242095670081798b4e4562090cfbf20da048483b412389e617b46c190771b0641b47df812184da1154224905d20e241cc01a83450972216439e84870f3241d46bc80a720f903a61b380530e321ae42cb85c101d2048c1288a01025603d41aa83c10241048e02982650e322464090c3c309e6373a074c5c121323f04353850f083e0e646ef4053824204bc3cf83670242167c12d907900a6019c09180e904b60e946c18e010b4e4792074cf4d04a20ba41ec835501d207f409b894503e216cc02f83bd0d7a44fc36d8a6110da1d9c0bc412182460d9c029807502421ae412881c588c20d62091c27300a504861b38101a3364082029c79f0202014c090825b0b3e04bc1b38ff722220ee41e0812320f20d4401983991c424b44248412186ce014c13e823902020ee41e186b904a209540308239074a0ca409a876b00d20d6c0e286bd07e6209436e915f024109561b885d7038a4082128c6a709a907161d2918b0432071469a80e709861c4c36e886510520484889913b22864354801868119b104860a081211d6634ea090c2550241014e08083b906ce248c029825b0b3e04bc091d111216609440f5913e80a70d9c02990210246040465983b9069e0d241e183c105150fce31c802502390a2e09a806904da0a2a1b2c08309850a2e35c890f05161adc041852f07e622cc18141238202014c1dc892307860d9c1b881c50b49014e080834f06920ee41e1812300a50a2e172863906c9048e6f980690d72462c10c8de301ce048c48786b6824714bc1f9846280a704041a4826307720f0c1e083672316228c5258841124609b41b88d3500a6071444e893b08fe020c31c859882030d9c1ec82e9020226d41aa827d128a249c11c938b0b66175c12d859f227e41e431c8a61028230cc089839704aa32ba080c3670202048c12d859f223e444485981e9025e09468598ff70652097483c8eff01da3e1a091c3670202526c12882e902460a2c2eb836707b207bc9c58a390d7207f41a0826d057602e433f80470ade4d64a4e86bd09862fc49b08c2313da0e7c1b6428b82460d9c132834107b209b415d918b1145048e1b3810104a2099413182e906820f6429685d71e96048c06081ef147219f41be938b10820a2c2cc86390106106c258412386ce0f64174834104ca462c451821901ce4164136918b04ca19f410c80e706ce020c5b587fb146a) (q (ReplayFast.packedGroup 6 0x39487b90fb097640e416182bf21de0e1c875407d8b4202c403e90d102c240c40e681d121b2418c071820d009a09f2106c0010b4202c403e90d102c240c40e8906301f201a4099416180021ad42d0807d0b6616fc37c806921a202c406f90d90396418c07c8e63215e0c7417f8301046101f607290f721f612ec00080b302063c7c0e090ef071a0c140f690eb00fa40c406e80df1fd243b486c8bf70be61dd488e815f0afd01f600080b1020602cc0e0838d21d601f478f90ef18c643ec0f680e521ee031c0b08fe901c643642f983f103a60834831815f008a123a0b0c0e521ee43ec25d8031252902c607290f721f6000406382ad206201e40b090d901c63fa48768057006202c42f7800721f243cc12383dd213e11ac4ca90d106a20fdc04290ef1aaa1d02235c5a50ed90fde78f800087bb03fc2ae8274848f001c87990fb01ca43dc2f790f90002079c0f581ed21a2427c877834b1db502c60b090d901c60ab481880b121f5022e04590f482c30ab481880e521ee43ec25d8001018e02cc0fe85f303c20fdc87783dd213e0ff4878846b0bca204c3dc925d0eee0584104906302ce05a412390f888d743ec2a985490b4e43ca1fec48d24ee26121fbd0fb01ca43dc10583f1a1f6078407290f70be612ec3b888110bce1bf437f94a721f90ab607290f721f612ec00080c70166037c86c85f3055a0f641eec0ff03c2315c1a5854302aa17940af87b90eee0822156c0e521ee43ec06f90d90be60374063909f02ce246c3b9872505590e6622590f286bf0d7c8684299a1f20a640b5435180021acc35486b5016a3b8c14d82a1131643aa156d2c91fd104ce00a81328533057c0b894b920c60c146f94247802a03e42734235896e43d20aec01121a101c62a18b2e8003039487b90fb000217bc87c800700c311248794007816602d405b80e521ee43ec2f990d9114640c403890f500c202cc05a80b701ca43dc2f990d9114640c48768007016602d405b80e521ee17cc86c88a32062038c7f4829903f501c607290f70be6436487680b3016a02dc451903101c63fa425d83e9091201c47ec87450e824a143dd82230b9211aa038c0b5000f0a6c15482a121ca39d48754001a1f601c487980012062001c86c80e30163022c11a90f48117038c7f4803101ca43dc25d885900c3039487b80b7090a12349f890f0800f01e402e80e521ee12ec06381e1000e003494487e300c2138c7f4848d08b243c2003c00701ca43dc25d90ed05860afc87790eb02ba1f9c3f292851e2a19bc04590f507d2122411187d708d6154c86885a1213e0e2c50c408b81ca43dc06380b501623844872822b1cea1d8414d838b055a022a058c485091a02c20aec0e521ee031c27184891c5643d2058d0f107e23caa030c03100ce07f407290f701663b8c77292850e4a35cc052815f02ce05b42bf90f920c603d403085430dae156c597900b21e20f8c29a85f90731001e87e90ed00f2017407290f70976031c05b80b31dc63b941628681097a0a243f387e50fc64364392866f0fa202ac47d80e3001e07ac87790d11fd208d484f80311ae643d407e859902be12142468155128a43c41a88e13045e12ba000c07121e6017487d80e521ee037c87690d9000243d403f800721fa0b143408288801f3fa48e690e4800f02dc05a8678800343b407290f70976031c00087350e7e48e43db800f09c612f41f184851e5643f2000c0df21b20784876805d01ca43dc25d80c7000212f487e8e2b21d633ec0039285001d001e06f90d901ba3fa400383e5014a43c422a90f8801f039487b90ed097a43f425d80c709c6121491d80df21b2078406e8fe9016e02cc7718ee50852150c2a9909f1c56529c87586fd17ee1eb42f385a107fa11ec35b80290daa0572000c0df21b203747f4805d01ca43dc25d80c70fce1f8c94280b1001a000447d800f02be059c86884290a862512058d0ed016e3b8c16182c5057e43bc87e90eb016211f491d802b048e1d84384875a816303747f480e50bae43da038c0e521ee43ec25d8071016243d41fb85d9206203747f490ed058a0f7487e87e71e561c942ebc49f0bad176687d8071016243d407290f7097617643a487b707ba43b22ecd0fb00e202c487a83f70bb23fa407190ed21b20b1415f90fd21d63cac24291971c2224f42df90e520c626fc115901e8bb302c487a80e521ee12ec87683dd0fce169639289b2855b073486840b181ca43dc25d85a50fce1f943928f1521da039487b82c3057e43bc87582ad206202c487889b308823fa2058c9470b42168c05890d0855b43ac07290f701ba3fa48e690e5055a468a2ebc34521e1169607290f7018e138c24385a480e3039487b90fb097601c481880dd01be3fa487685d707ba43d421f827321e1175e7f4805721b2039487b84bb018e1f8c00088fb02be05cc0b390d121f215744a243dd81ca43dc06384e3090a0f72000c0570fce1f8c392800d000201aa1eec56b01ca43dc77184bd21fa48ec49283dd294d169e21e90f880e3039487b90fb097601c486c80e31fd200c442c848d0b4b10fc878450582e2418a11acfe90062039487b84bb1fd901c603c80e521ee43ec25d8071046a0032038c0e521ee031c39a87e309c61234878843d21f211047f4803100e108d602b80751fd1062e0c6909e81cb038407290311fd2) (ReplayFast.packedGroup 6 0x3b8c77290d11d72296c87a89990801038e00790f7000e436406e90fb09de17b487680b71fd2021c0b590f902e2418c49385430e4203d40f880992062032402b815f21de0d744da94a10586038a072c1f10431038e14c88d10ad6434452d90f481bb001c86c80b71fd2021c0b581f101b9021e04c9031016e3fa400790f7000e43640af80010c0a08640f890fb213e110c22790f30b5a43c42a98086816f003c22f90f6815304bc09580fb0a71027e00a86f3231604bc16d8f908133003c87b800721b2057c00080991fd2027c10c860521f205c483184ef0cfd027e04c8fe900ae003c87b89b121e2001c86c81d903de07cc0f890d121f643bc84f807b02c6418c33f90ed090a126c06982c321ea0f9c26091eb0fad026600790f7000e43640af80431c2e117400a84ef21f20b6c097917f20c6059484f400f800e43640af8001016e003c04c8fe9233a385a04cc00f016e001c86c815f0002026410c86010b8643e433b85048133003c00390d903e60ba2007c0e321e612e405b800721b2057c0008ee31dca045c2f68157026203947f4809f0132057c000800721b2045c0ab80e5013e02a438c8ee51dc602dc098829b056643b44bb800e82af02dc00390d902be07cc0f8835502ae385c70781b1002a15b4097906282af001c86c81f1213e02dc0af8ee51fd205ac0b1860720c619fc7a589750b2e04ba072c1170bda038c87984b9016e001c86c815f00023b8c772821102623fa406a80e501333d2c04c84e520c6121400d804b02c6138c878909f0fce0f940ab92850a8610a2072cee51dc600040af800721b202dc08b821102623fa406a871901c643cc25c805d05664b6487282b101c904c670b90df1c1d045e07190f300ba02dc00390d902be000410c81d903de07cc86890fb21de01ec08b8e0f05363a54876411781c643cc00390d90002057c10c81f1213e07bc868807b03b2462c898805d016e3b8c7f4816320c619fc7a58485111a43b465a867d21f903a60f390fa81cb43b44a690ea81c7113405b800721b203948318f4b008e19fc7f480e302be000407481f122fa045c10c40e99fd211240b540e59fd205c422490f881c702dc00390d900023b8c77280e320c605c42d340e382be19fc25384a925b207c421e816a81bb00040af8218818f056c00a8052816f02dc8788459016e43c400a800721b23fa413e8051018e43e40b581712326418a063c0b708aa43c205bd031016e3fa424683450e6e19bc4c283a103f502fe13a909e816f40c4230844d21f2236c879407d897643ea003c0071fd201f484f8169011102c6246894880fb001c7f4807d20c605bc044c46121f101f60af80071fd2011400a9190800f07f40af806702da05cc0b3906321f203d487d80070aba055c4a280c121a2326c49290f121ea110c2d184fd21ed001e03381fd02e643e487d816d20c6059c07a80d102be43cc00390d100ca147429a806921e200dc1f2801502560df40239031039a146c4a4848d21ea12148b390f680cb0054097400780ce07f40b990f90b5a001c87d81e102da418c0b380f501a2015c0af800103ea52e44a2835d0a8601f4818807900ca080499f81c11ebe16841e590eb288e179416587ad21fa1fa43a684d321ee43d424484e280fb04d400883cb190619da032c9450ab6150ca5c90f301ea00c403290f500fa135487882230916390a03ec5430dae43cc7718ee5064208bc02688f714ca43c414d84e919a101964a2855b29721b5c07a8ee31dca48fc2fc832100f225142a181f501ea015c00084d521e233443e392850cde4a244c282bd11f243da003c06703fa05cc87c90fb03c205b4831816701ea034402b815f1dc63b9435486b300fa40c403c803101120ca41a58305060e0bf426a90f1016243cc2d68065000e382c8684007a1f6078406881cd000d019605f82bd00be4a242a1928519a1001e0d590ef006243ec02b8065016e43ac6318006816f01e41488761053643f404282d1250d02c62ae894521a2073428d808b924a43d2044c07d2062019c0fe817321f205b4831816701ea03440af857f175252e44668389017e43442a190f30b5a0734032d0d121de021c878804f0a6a04c418e82ff21ca019463090ea810f0f947d6842880fb1acc354806703fa05cc87c816d20c6059c0af8ee31dca011c03e88cd0b1e3eda03ec04701ea4b6a003c38100f611b41c0807b036e0edc91e85e0800302cc00086a9000e436403e903101ba3fa4043815f02da15fc83182fd008e03a2043c07d206203747f490fb000e43640f080e521ee17cc0638ccf259101f687d800721b2039487b85f30976031c04484e30fd21dd4105808720c6001c86c807d016607340ae408981ca43dc246808921e1021e07290f721f6001c86c85f30976031c01c81d307fa43c40449277010d022603e80e521ee02dc2428489249a43d2003d0fb000202dc05980b5114640c487680b120c6001c3b6808905360a841a890eb21a2079c119829103a203bc6474089800e1d1405980b5016e228c81880e31fd200c403e80e521ee031c6f58fd9011243c487a84852499001e0589063016602d405b88a32062038c7f490fb00024a143928d7302c605c484f90f901fe09d41ee854321e6001c111808a816301f487d875321a2079c00080b3016a02dc451903100f2038c7f4803121da))))) (q (q (q (ReplayFast.packedGroup 6 0x292027c17321f2000c2f68007009e147405b909f12d2021c3ff40b78006013c01e81731312147487883e521f2001c49380b6809f013c0018173007a10942778463032a0192027c0010cee40c421280dd213e16b402740dd82e643e401e90f1000e4b9c7f48d730e6a48e424a404f82e643e401e90f1000617b4003854b19a21f2c8c387950b9a1624868808301ee051201ec17321f2001c21f90f3007a43dc4d89031009e43d406e81431fd1037601e8158809f00f44b290f6807b10fc879817321f2001c00084b901ba013c3f387e30e4a05f487a8183206235cc7f492e700ca064484f90d90a96077401e4183893e19da027c43f21e603740c184b9009e000c2f681971fd2035427184850845065e21f80dd02cd060e00a8dbc82fb05cc87c92850555037628e90f308b23fa406a817d02e643e40c180dd206106560c88612830726c487b80010cee000c2f680d502d5006600384411fd2035400c417f8e6a38cc33590fa82fb05843f341738006165c2ce806481cb000c2f6800701c905be2298fe882d7121424f823509c505a622790f882b3114c87b41339ae603246c9400f9822120a001c13300060004007849b0ced003e00781591fd2059e03b806482bb01dc12d415982ba43c4001844521e640c40038d730e6a48e422d849521f1051600a92f68267000c099845b21f104ce007815925ce3fa487a8003000e11148798145008e003c0ac80f50265056687a815d21e2000c0038001213e116c222845f21f243cc7f4854b006e026411190310f961f3c33b91870e7e12142e680a517c243440ac90d882cb3fa4003806e82c726c4818415d8006259487a8003087643cc2298fe9089e43e400389b1028b40c40a1c28b0131000e00190fa807b48e471984290026050a00cc485093e43d425b8cc2800743dc25d800321f217bc01e90f1009e003c003801921b245f484f854902ba05147f48441032215945294145800e05120aec54903d6001c71988110cd6179486881598b421d4a0a2c0d5144d0066001800f003201940fe91e8803300f4878800f01ea0062057c0d9000e0a8a01ec00321f243dc007800721f617bc25d803d21b202bc84f92e71fd203967f9873f0f6e058a057c1e101b212ec2f780070a92057405785e50b420514868866b0eca1edc0724145800e03dc0ac81c309c607dc3f38e6b21de49741d6814482bb03643d687e901cb0564271403da1ee43ec25d800321f217bc0038001007a427c2a480e503d643443a981ef0b4208642f2819110263fa43928ff281cb43ec00190f921ee00f484f8549097617bc00381e70cd605743b290f30f7217942d085a3232e43d201ec00102fa0392001d0f7007a06540cb90d91fd2000c879843d21e243ec0038ff30e7e1edc2f984bb02c7056441f4003807a065486c8183213e065c7f490f706c6000a0b0cfe9000e26b20aecebd165d0566000848502b900f6007806480330054856400f803243e400790f7007a0564878816321e60a2c0b04163800e11347f48ff30e7e1edc08b808b84e6022a0b0c01902b243c487c800f21ee1474003816121e611347f481631fe505860ac90f1003243e400790f70a3a001c59781610f95056600c90f9001e43dc28e80010836116421f8fe921e6056406ec28b000e059201ec00f003203748798cd50a8643e487b851d000e000433b9031007a43c422c8fe902c2387201ecb2f007a12341f040dd99aa43dc28e80070002113421f8fe921e23a1c01b8ff30ad619dc39b90f5125e1e2c06e41659ae6058e39d81618f2a161408bc5ef21f5006628e800f21ee14bc29a90f1022e121400c8fe90a66071200cc007006e3fcc39b878b0032018208bc53521e2003c87b851d000e112487983e502c2058c7f48037022e3fca0b1c5330a5e07120b0c53521e200040aec48d02b319dc81841579fe6121c1f38117a5161cda007c11721e2055c87a83e7001e1474003800108b643e40ac81270cee40c401e848b081e1ef43da92390e7e35cc7f4844702fe43cc770909e82b3045c0ab90f502b2116c74390f921e2003c003815d02c240c42458a310aee28ea0b0c00f000219da0aed3f714a1056687883e70a3a001c2a19309094a40c401e848b081e1ef43da92390e7e088c6b990f3088e3fa20abc00f0002132c27a411792ca114c7f4800f087643cc29a90f90a3a43d487d83e9000e151c41a809921b219fc81840e394de161a06ec3e7081d026651f8d72801f121400780dd032a026486c40dd888a43e420d90f1001e2e64242851d000e43cc1f280dd213e12742a590fb04aa1ef43ff840d002e161a06ec00702fa02de86c883521f5003e242800f21b2026420d8ee31dca43c45cc850901f609440ac909f016e117c7f440b7a1f2121428e8037014a1cd439b8e330f16103c009882b0a9243ea04cc51d08ba14d47f490f101a200dc003844300d643cc39b878b0031003e242851d000e106c66a90f1124e427c007845d08863fa4879803700321ef4043c25521f5003e66a84eb000e00043d38e890d4e43ec46f8a60800f001c86c80b71fd2021c0b590f902e2418c39080f503e2003c87b800101ba13b407180990796070204cd0ed000e436405b8fe9010e05ac0f8800f21ee0374276800101c6229c87582bf21f617b487c817120c6249c2a18721013240c4064805702be) (ReplayFast.packedGroup 6 0x294394874a80c3000c83181d302c5010e0b58eaa807b015c0688eaf010d004e001906303a6004a01cc061206200f486c800320c6074c009804321e200fc01c800700fa121422e81331fd10186030849b21ee00f486c90fb0be612ec03190f301b2121401c84e3089602bc7f4406380c2126c87b804321e212e401e90d901b212140019063000e43ec03181e10be6082427181cb0fce02bc86892851fd2019c5974061807a436403090f701b2000c831800721f607842f98f7900c7001c02190f10ee61c9403c4061807a436403e8038807b000402c9031016200e487b8061000e010c87880631fd23fcc39280d500ae01c401c8081213e00f40f890d100f603a425c800125120af406284d321fa0b148764081807201c40408007008643c40318fe91fe61cd471980fa8103000c83180eb01da02fa038c04321e2001c038873500f33fcc0318fe880e3150c02190f1007248e47198b2f21e6050c87d406388c200e202cc04321e200e4001906300b2150c031819d00e243cc22e90f70026033c2468b2f0972074494290d10fce3c14130407180c6112c01c406380b2020402190f10072001c7f480c900c643ec0a191870e764af2031cfe90a86010c8788003000e43cc218808b0e69016600180390086418c02c90d103a2004c22e8fe921e200fc0038133090a039202cc04321e200e40019063000e00f484f80ed21f6016403890f30b5a018a038c4430071016601c803d213e43ec0f5800320c603b402c8079008643c401f8007000243dc0678071097643cc268891108960af4757816480e312e4031d2cd0aa61d943e78cd08087115401c403d81fa09d201cc0e300e240c401c804321f6018c86890f90006418c0038001012a126c24f89a921ee43c42f7852501de16142a18549007a427c1fd917f03964362077c5ef0976010c0008095090a20043f3811709c5038e03890310072010c87d90f90006418c00090f30a8e0254242849b093e43dc8788b2f207e04e201cd0fb08ca3fa401c80d321d9035e2a3800320c6001c4d8808321e21494071832c80c743ec038903108ca035c87b80ef008643e42f784bb0006418c00380011c2e121424f90f1007e149408c84e30fce4a1492e87c110020cb4199840f0826162c879909f07c6005c2688e0b00c622e46e2411981ae43dc08bc0db21d903be7f480d50071035e0008071206202c624d84cb01ad01c623280b100e243ea058c45f0006418c0eb801280e33fa40648039a1f243d400190631fd200cc02b800700e243dc2f784bb00d635f439a873b0e7e48e43ca87b709c6121407780b1007103be4089239097617bc87a800709a2134c87990fd0a8e3f1c31b865d2016162433086dd0bc60fac47d91be816343e403890f70bde3fa425d80070006418c019806b0e7e1edc2718485249a16847f490f921ee000c8318007006601ac39a8811247217bc25d8d7d087e43cc2a3900b085e17942f183ed03da1562042c00320c607c40fa835f21b101c687c800320c63fa4019800700e201ac39a923912ca00e487c40718996000c8318033000e00047718ee5090a126c24b8499206201ac09987350e6e074c0e887af1c6619bc86c90d10666244484f82bd07ae382c87690ef06ea0ef40f683b30dfe43f201cd0f1065a4dc48794013a1da045c7f4807100260144003883105360a841294013a1ca004c15490ec802704dc0019063016203bc86880ed213e004c03890f7019e00e40428745250a110403b90f3128a150c80540b18006418c01c8007022e3fa40588d72822f116403840dd822e138a058c0dd106101c687b90f1130a1d143ac9285000e255c7f4800320c600e40a290f90162148c0388119073226143a287c1250a1d04246807900ba0f94597826f08221c6c366823b05ea3a8a038c00320c603b4077909f21a20634411894500e243ca058c9850e8a1d6406780390162004c08d4145930a1d143ac80cf0a4a32b400980b08287000c83180070a8615747e5909e826f3fa48728007291243b2096d18701f74b3487d40e58006418c86881d11fd20324003800121e2255c0d990f721f2132c30284f481bb1cdc8f9839d023101f603e845d1fd101f6265800320c60004065873b0eea01f40e9903101af025400f847c80fb001c2af807c8197000c75a9062811748e42d68cd080fb43b406b820680cf150c2a98067128a427a033c5470aa6062c87c403d887e00f2032d3850105013e7f98e2d04e5011603f84b7090e45c201ed0f121ee17b4003844d1fd23fcc39f87b70115000e0018173007a43c4022909f009e43dc03292e71fd201f407240659312249c306404f809e0dea022c03d21e205cc87c8007008a03dc86880651fd200dc0bf816480cb01140018173007a03ec7468166808b04dc06e90d100ca019c7f48045002a4d92033d0d9007a43c40b990f9000617b4003800100ce021c0d3873b0eea032c818804723e219dc096812b01763f740a44065a1f60374868817321f2000c2f680070a9219ac3b291870f7e1cec2c2851d02863fa40c88064828700f48788003000e00047728ff31ae643dc818860923e219dc4ba90ae81bb03746f9803d02e61d4c74380b7042a000a06ed0fb03d605cc87c804f21e600f487880030bda001c86c860d088e3fa4043873b0eea447205bc12f025a01343b14087806e)) (q (ReplayFast.packedGroup 6 0x197c45082b504f2016400b92310042002a02ccd8300ce008602c8fbf20fa008483940d981b2023e15285bb011e223206cc5bb0e2a0a9406880d70b6211f401481c11bde02cc5d540d78d4e14641e4870e81a31c542dd88d10b6a28ac28b915d1e550226044801501a1022600a85970112035614f8c48811312443718717194a022400a80bf0b1e15bc3cf80d50dc61c5c65280bf0b1e0e7c58d8af9068611a45a640d598ca30bc5f28c0d0a02172426e926c8113005405f8597011231241008abe811302fc2cb858f0b3615bc06a849104021b8c5a88a5d0e2e329457c84dd011224c206ac1fd16d2165c66240d185ba30f2067d0dd1a8502fe2cd80bf0197032c4fa40bf8b3602fc00a8e450145032e00a839f014502fe05f858f0b3615bc06780d1145e171406540d1802a028c44d889f0dc221ac436839f0b8d032e2cd80cf0b1e032c52f801501461ae41ce888d13f9033e2cd80cb0ade1b0c067801501460354542839d01a103562cd801501460e7c43489e30b3615bc2e2841b0c9e0c9c4f740d18d7228dc4ac8a02819f1b0c36d886b0e5a13743108adf019e0054051839701a2298c5ed8a2881a321ac39686210caa0e7c4528256819f2a1432a8a7e819715bc2c7859b0196033c44d8a590d7e1b6c4319157119e219441d882920d6012c41b93ef28fa3a2c8e884e1043e0de42ea8790819f15bc35f86db10c6455c2cd8d33282e29e2065c56f0d7e1b6c43191570b1e166c52a8d3314e102fe2cb859b002a284a058ca6914aa28cc53982c714ed02be11c80828147024c50a40a18812186409d8d81105206e2049c093142d02662e18dc88127287400b80930f3e287a049ca1d272e21ac39688651076073c30d80171126223c04986670536192413f8ec114360ea45044093943a27e48ba88651052073c30d906b0746286a045c39f181902265a68b2908d22be2043c6a519a50216465838e81031bec350838e80ff06a41d5407d9dba239a03dc90100f30aec4758091051e00b2038c657052501ae466942125a9019e6c190048057165c1928129049e00ac1248ef480cb31646288017272e218c8ab88651076073c62f83050f3e3b4c63340639e7a073a030c79f002d013e9b1809326ce0c7a025c65727d5010e023935a80731b043e1863e80330a042394013802a4c1460a400783e6387a001c6c10a9d000602790f1000210ec87b803921ea000c244903100961214009866521b1000e00380191fd2000c83180330002013c878843b21ee0354035873f0f6e00e487a84b70086037487c404f8006418c02190f90a4a001c00c8fe9007243d4000803302ae111487b40438892000200cc44d0003010c00c90f30026436401c90f50006418c003806121ee00048bf8fe900660354791400180c243dc021801321b200640f890f3007243d40008ee31dca17b4027818500c640c406784892055018e70b8131094e3c1a027c06121ee00e487a90f3097e013c7f4406180860064879801321b200e487a800320c6001c03085ed0c0a180c87c90fb00c601940c28fe9013240c411189b10f9643c43ca8ef880cb004c86c81f1007243d40019063000e056c0aa94b9134237dc07f90d10646168c1a3406380264364030860500323b8c772806500c6004c86c806100ca1e7c001837f0c0a180c83189a1294238046c183a502f1019600990d900c243ec30290f900860064879803921ea001c00081851fd2026481884ef270a035a030c0430026436400c81f1007243d487983e90006418c003800122fe08647f48189006643e404c90310446028c4d887cb0f1643c43ca81390a4a12140328586808743cc030804280c70944031404f8026436401c90f50006418c003803301aa013c03590f10e7e1edc2718485091219c4818406380064bbc87c801321b207c401c9063000e056c4a2938b06fe43447f78d8313ce33e40d78a2280c3150c00990d9003207c47728189018d010e14590f8803343cc84f8363213e00e487a90f30032088a01ec38b24dd0066001906301da001c09687ca802743ec01e90f70be6036401c90f50982000c8318007008643cc00990f1007e0f9c243804f09c63fa43f3844b0f8203cc87c4013808643cc01e8013206243ec87b85f3000200647554043807a004c81890fb21ee17cc06c803921ea00041f4806321e2018487c854720164a140214063807243d41f490fb007a43dc2f980d90982001c243804f09c63fa43f38079250a402a030c03d002640c487d90f70be60364000845702c2010e3f38042807b43ec0f0803921ea000c831800700c243c401f8063007a11742218fe921e603440358725078500f687c803921ea01fc03090f121f613040f08063007a3fa400190630a4a0f9c0038447106a43ca031d0fb00e2018c0338fe880f343ec2a3808880cf111c22e90f30a8e43e2031c0a1057a000c831806121e200fc87d800700c601ac39a807921e6095484f806721d901e600190630002110c26690f90666427c062803921ea07d4249808480e302840388fe90006418c03090f1007e00e487a90fb0982001c03587350e7648e43ca8cd121e6110c87c85f11df101c601c90f500c243c41f390fb0006418c003844708ba43cc7d490f880cf000416182c521de1d3487e4063a30e1cec065406182d2018487d81e10006418c2f8816f0066) (q (ReplayFast.packedGroup 6 0x33da083c08b01ba0e7c9aa8ac481bb028c03e80d90b062702048d3090df2335482d86f300a214244c4858f1d0e00bc35c82bb1c2e129404884628117022c57c4091857619fc1ef83a501061064212809116d2000c65b85950c3218f441987df29aa21fc3838dba81230aec0a486770cfe1b4c4e7403d807a4c2437c8cd50b1e416c80b8091023e1bcc28487db16b601442028dd31202464c21a824b0ad10246a0e856b00ee118a01eccd50122020c7ed84c30b1e3354048803d082e14245ad88ab11b2239c99f828f21960b3c3188954812301dc20b890106e6425201ec43f007901fe1df84c2807b00f43698880807b163c66a8051007a409403f80dd1a9e024206ec4170b1e00f4812807f01ba049c2c784170a122d6c0ed828f056e1bc42b291931ba503762848b5b00a2517c37c82b71ca20e1c16a83d1051e424c016409d826600b203fc03d082e4c0c0a58900807b01fc2208417048a14245ad858f19aa0b3c0ed802d02961d740d1810707e600f48a8407f80a2335421b807f0122105c2848b5b115a027416781db005a1be40a58107007a0ada04eccd50a122d6c20b88ad26e2009c147832b072902468f38eab114e0ad203fc4410b1e043a017c0510dc61b9c66a86e50dda4c249d7802f1a9e34d404e40518a121b5c03f80dd0122163c0a18051029e1aac78d80150271053e03f80dd0122050c36b85090d720fd20a1d30920b61bb40a18cbe81bb053c048c09101ba15c20a1c015121d02462c7807f0dae142435c945f028636b437c86ed0121053e03f86d70a121ae40a78cbf02a6517c0a186f90121054e0a7807f197e1a1c487414f8d0e163c03f86d70a121aac3768f1b0a72280409c414988ce08c20a2c5c5217104e609c812a8123188c2e9846680ff02440a4807f06120c1c18282fd0b1e416c0a2814e81230524184830705fa02440d4812b0ea1053e368812a8293052418383091d25052618282fd012201441b2407f860a0c1c03f80910b1e0512048c5090c9e0244238804d0575051600f850914021be41b8859113961dac118407f860e0bf403f858d0b821534283407f8d5e01fc6528305028a24240a44145860e0c24016807f05fa1be41f7812b028a0fe495a407f8e3222e437986f1060e0c1417e83ef00fe05268988c610b2505161a5833d07b5050e20b905a8273054c36b85152091001e1748007204104de71e8e3f0df504d6a3b850d1abd04ce116822b26d6469a08cc543163e173c08c413191960e42092c4b50d22054208dc27f1ccd03ce00a8c2881df0e7c58a40af802e2d92015c093133a00aa049c0150126003c1cf8ad88127024c00b80af0aee00544ec40af8126005c00a8c27073e496a049c015005615bc04980af0772270c1b48e1b0d4e0ba429d4093802a02bc76083b9012609fc9e18f391d3a2daa057cbf10aee3112049c02b024a0da4760828f05d20b3a015c02b1a7604c401580930362020c2b78b13049203ca049c01516c900ae0158015039e0e7c4f4402b826200ac37180ef026a1c5465286b90b821d3c00a801701261b0c04182af27be3112049c6e30e2a329430d80af22c100ae077829b026204d42e081330c36005c194811b0ade00ac35f91750cae519c432886322b220a441d862703da089c4ea402b8056024c618839f1639024e2bd86c30126299c36e91610a021a32015c361005503be09b813301de474409881350b821ae438c80ad0ca221243aa40ef823604c400b8133026a04dc07785c10ade04e42bd89ff292e281a09ccba716be1afc8ba8657139a2194431915916f620a41bb862681df1704188839d073e2a5c2b7857b0d8627fc50380ef0dba141c0cd4137826a04c42b08a82826704cc09ac513073e0054a0041338c3604c42b785c11aba1b748b0886510c620a43138313002a0362098c01514ae005c5068397144604b63738052823704b412d800b18da046c2dd826722ea21ac396825b0ade195c9a6412d8ade270c03480f7002a174208dc11b0ade10b4a47800b026204b4542857b1ab104c66a3857b14e104b68ba886510523a1c2018b750105046e2b7811b0ade3a2412d800b18da295c35f80170c3645d48b0886b047204b4327866d04cd04b6343888a82373a24a4741198b922caa05bc0f7016e37ca08bd06b039d043e107814e82070afc10f8f0e81fb0c6405140fb834a50aa079c5c1210a3eca077c01503fd02a6054854081d3165c19240e5821e10e2071c10304d103761b5843281b3019463240d7926a26f2068c5731241023e01a900d078101f662381cf18923104068889500fa193c85b808e81a3310400b8c4880fb3124601879f18961afc03e81ce811f1e7c625407d988e01f43298657123e312a03ec61b0dba0a14031406785364e2c76083b90f3e0d9c13f828d051e0b941a083db05d20f6415d871901be07bc033821902be290c04780830e26024436e8865116601dc404883b01ae01f403b81ab002a05ec06884552831035e87491152242241c7fd40d1835a394c2f48e5f039e0e7c592408f82be0b9414d8cb721d2445489082c3190201dc7fd406781be07bc10c81051ac1016620d84ef0b2e02b41da8f4b0c1900865028b6d02262e72005c2a512161e7c15287150b76034406b808f0b62036406084cb09a613440e0813529a21c4400a8027003608541e9866524de) (ReplayFast.packedGroup 6 0x18600a80d9013e00540e7802718a61b4c61784190036002c61e80fb278e1af432a806109ae032c2ba807f0e4e1fb484d8abe80ff005436a809f18a6009c00d800b187a1b4c6178419039e195403084d7019615d403f840b080e2f9409e841502b624fc35486fd05f60bdc17c811d17f61ecc1df8e67157e15b4097875f1302412c82385db059a0eca030cdc10c563032013c01b0016005436a86d30d7a027c20c93c7183e341463e8d190c320bc442b87850f061e9440187eb004e349c60f82f11a16267419f80cb19ba05ac7d1839322b5009e04f81648037027c00d80610d32009c2484061802a130c008c01116d1006e045841900361b5436986bd278e03540308d05190a0bc404391a50c3e355a043cce50812352a030c0d50da64f1c00d86d500c231f46498c8d18f2172404385270fda201c8198c9e810f102464c40618dfa018435486bd0832022c36993c701aa03c408a86192882202c94881ab05e217246eb8819072e021a08ac6fd00c203c404582f101aa1b4c9e384190d7a172431480fb1bad03c604580d50da64f1c20c801b0d7a004c67480f10c3e3652078c2f1234a10246c440d58da6022c20c801b0daa03ec08a80f101a904569e38d05190a4e8c3f68fc50a5103c620c80fb01161b5435480f118fa323408a82f318ea0c5475487ed100e4a440d58818822b106407d80f10daa31f436993c701161af43c287f507623aa207dc6190c3e368a078c08b0da64f1ca2587fd2882202c20c801b0d7a1bf403085c9252215542ab80f100ba109ca2587f5288220f4178848502323aa408a80fb167d04666958d191a4e500c4488e9f043e08fc0b140fb8c320bc4a2588910fea0c64754408b8832006c00a807d183e0364629808b16da51c40e7408b88321b4c00a8c2f18a6075460686990c9e022c3f98ea9002a2afc406882101f6009c61e408b8692073a03fc9932351006e369809f04b6005438b807f12d900461df80110e2e25b2008ce690232027c00583bf042e3a3c38b80150d4e1aa440c80110386006c0148095090205cc6c1812303761a8c211907f011505ce0058011213104661df87170e221cbc16b81188247005404f84fe811302242cf409f813e048c00a879f015d048e38b83bf024636e404141238e2e0efc734896d067e0f7c8c5812282df2cf41cf8064813f00543cf809e8233462c33c40f382322c7c1b68b1c81df03bc079416b9a4e106430f8cdd1a4e3e6468541698cba1864194816700724d1453693a522b221ac1e087df0e5a2eb47b193e30972036c0a1416782ce00ac37041678f3e059c02886dd0d8245d45e3802d1b3d059e0b386e10dba1b048ba879f2069059e4ce91750dba1b043cf8d230dc1059600a9454827304e43bf402f805e140a0b1c02f23610586017869482b300bc112400d805e00320abc02f145902ae01780aa82ab00bca234153805e0a220a7c02f2465052e01791ee829300bc2a84145805e3dd20a1c02f1d8904e6017871e826700bc38d412b805e1f42093c02f251104760178722822300bc931410f805e480207fc0ff1e99035600a80d480c304040308d7f0f3e005c6b54061820204740878111072e018465c41238d52399c4b883bf038d04467348111002e1aa43698e67005609fc6b48bd31acd047608082dd021d044636a8e68821f005461e80150f3e005c61a410182020e7c5954101802a30fa07fc3171c7903e600a8c5080ab0154256403d802a00f206ec2d511523bba00ccd130caa006206bcb51169a195c5aa409d9d32521a048c0bf034100be01788f510ca005441d80911cca16aa048c92d073e235a01ec05100a500be00a88ed073e250a016c02d002a0e841d3402d802a018452440278b7e2232003c64f0289000e013945f002a00f4048841f025603dc07c8051000e005c20c809d0006105c201806909864314455827f196e0e9401680170832209c09d402da2ae1f2438194331b75009e0288007002e024400a841f082e16f40178027005a04cc261402f8de61be40288007002e106404e80030122100c66a82b704fe0aec33883df196e0e9409d935d104e47746dd40278d7214240288cd50b1e00bc01e8091082e00540038017013a1be42e085bd0a6e107c06b86a90472100c261802704ee0402013c3c7104e1f2420c8075196e037413f94331b76009c6db40dd8b2623641ca83a52972048c08e40d787ea03fc3ae409d800e014400b80150da639a426140279af60d3a003c0070b1e142406b40078122005420f8417007a163c66a805105360b94087812728be270c2ca90a30106306c4ec8583115a02740138d6304ee001c000911108a241e47fb80dd138204441734127812214dc084810f05ca335400a841f082e00f4017858f00a21ae4095890f01f203dca4e80690d7a165485180830dba08e44328c1b13b21e741ca88ab0b060abc5658c8926aa11444e080d8821f02442c780510a12446c2e087191571041e6c38a71083a2cea048c01500a202443698e690986027e00b8c1a8123043c82d803d0b1e0244026837d0472042402889891d0e4c2466a827720420ba400380b92316027c69a81c9125e041a087c0910f4209dc43789890b1e416c01e8091009a04ac07a837d0ed608e498480511d0e335481082e9000e02e404f904310a2072449786bd0dba10646798ced0506)))) (q (q (ReplayFast.packedGroup 6 0x214a049c0930e6a015c78e80a51c7205b475083d31e420b340558f36814b057c0bd40938d721aec03692c70066057c0978e3880df371c0ee8dcc80bb003c02e806e810304bc723406f84e23d2202ec27104da003c08d8beb00ba1d7c0378f1d1d863c0c63782bf0e7a1e644ef406f84da046c0078beb00ba1d7c7618f1d053a3c0a02ecf1d1d8601741538c6f0e7a1e6478e82ed013e3c74340811480bb1e7c07d40279d06090a00cd00712ce37c2007c45b0d3a1a6435086ef0d3e003c26684cb099e13b452685630e1600640158639196e3e9200cc093001e1a64350869f0d3a132c52684ed099a158c26786ef0e16038406986b902e61aec76a8f831f1e3e847ce803502821e3c0d68cb7186601cc29080d0801f024c02e8173001e3b5422884451ee600640138ef6803300d47998e210e6a48e47c183e50e4a034c02b86990d3e0b040478145065203ac7ce8563098a49e40938cd1027e39ba007c09300ba05cc007844508a2010400c806f01ce032491c924b01023adc9478eba80df029439a9239249601bc040c0cd1e523b7c79283e50101033682b80cd1dd60cb477d401982e60174049800f088a1144020801904e2039c052873524723d0c7a0832d1ea102960528e211d41039e07388a880330064064c7351c42032200cc451247201bc00c8f091e1a0cb478b406f9d9606147644019a472015c10f81031e523c941f292fb0266150c2a580eb1cba0d3493c400f888a024c02e81730d721144020800f02323f4419c806f0e6a48e400c818c823305cc02e809308a20104007809300ba1bdc34c86ef0d3e158c385860f03e613cc16c81910056034c65b8f3a801f1bdc34c869f1a6a027c2b1842b0ca6136435c86bb0672003c689806f11fa1cd491c81191d4e3e140a38f6e82331aec35c800f023a0ce412d81430a8e109c8558f771dae3ac408c9279047603ac0ac41438d72047430c86bb001e096c68286830406212c196851f02324e8c642409380ba1bdc34c869f1bf211146f68093028634d404f8dfb0ac6151c47e842b1b9a17c46a14143888a024c0a1811b0115024e6f68df90d3a1a64350869f099613ac2768df11bf6158c52680930a8e34da0a1c44508a205cc02e8419013e34d46ff8195023709c46f040cd9e52415c77640b9832602e2064c6bb00da029403780c91d42057c0b880b91c71020610e924e80bb020437786990e1e05cc37b869f088a116c27788ff0ac6183c020805d0286033479b8f850586052c0ec81e903ca13cc7388e911db22514132811a82973cdc069814b098e0b947d240cd83da03347928f6f1ee6034c16184c50a8e055a0a1cf210306034c71340cd83da03347998f8301a60b0c262814a819b0334036873524720cb479482c3032e0b947c440cd81a60324794867f0a8e0c5c71c405d9bba37a46f28df91bda37ec161854700ba131419681ed062e4a140938dc3019a19fc6df40818dde1a6438786b90d3e02047d88f4508a2116c2228563028637a46f28df91bf637fc08e86ff1a8a11d20a1c17308a20104222845b0dde1a643878fb11e8a053425080c900da1cd491c8183031a0b440a1819704e23d420a6c4450d3e1a6422d85630dde1c3c34e86a1149a0384069817f032103867998f37005618e2040c1730dea020415d82b701c2128c37786990e1e0b940b9869f09d6111422d8563031205340c880d303163cea0a6c26b24e61d7c138814d1131020637786990e1e05cc37b869b0dea1a7c275817701021f14228844508b601042b181890d3e1a642b186b902b63c947948f331e6e3cec2638547067239fa0adc0d300da1cd491c8183031a0b0c0cb80d32366056a0cbc1ed0992052a0cacde91bda37444d28dd48287032403687350e4a48e40c181951f0a3bb42648142832b015c263910d025607b477d418b9e4a3ca475f89a51dbd032606980c91c2905de37786990e1e1a7c172817703160b4c14b821b08a2111422d8563031206440698f251e523cec42e8ede83230b940b986990d3e1144222845b0082158c03687352472063465b802b1f06443477b418d9f123e847bd832d1f49062e37786990e1e0b9416f817f84e20f6a0bbc4eb052a13c437786990e1e0b940b9869f018a0764228844508b601042b1818902fe3ccc0bb8f3a83130b946fc81771bfd05fe069806d0e6a48e40c1817f1d923b2c76a8185865a3b5a0c1cf591eba3d941968f6882ff034c161814b02063c342628f168207034c03687370ef21cd43c4829d043e0904081404182ca37a40208dd082fb034c0a54147873e051a0bdc6b90d7604ba0bcc3290ad905ce13b8de102e609b400084451e3a034c7aa910d1e8505de0158cb682e71bbc7bf416b83ba053a0b2c037006a3b220adcfa51df644347c2411d879a14c208dc6990d420b841ab411986d63d4208ac2e51ea903ee1728cb71ea903c622d845508923d0c7a487cd1e81035606a86670caa36a206ac52b1b41022e6ea8ded0c7637fa043c2ff1cf60e541d281ab1ced01c6363807080ff195c41e887d2901018600d8e691df9009e1388f4c8037009c00d800b00c21b5404f841901f61b4c9e386bd0d52022c06580870226355c6a5807f0efa0cfc672408b80361b5436981f8810f027c37e80cb0fb20e5c3f987ed0fd64e8c0bb8ca318ea046ca01407f990a355c6a5823d1749) (q (ReplayFast.packedGroup 6 0x164187400d802a00841cf8c3500420e7c61e8019001a003c00b40219652008400b8b2080430064006800f165100661cb9348801f059c431915710ca20ec182800f013e04045928ed31645003e0b3886510760e7c61a809f1d8204040e7827f106e0362006cadd073e2fba005c01518a900166c2802d17610006000845f001615bc34c86b900020034973869f0ace002c2b786b9000a0002006c00100ee1ae4005800d0a8615bc7eb825a801b0004005856f04f603fa005c00108c2000413d8f4c800b3f5c0ae4001800a0dcc000400580020014007800b0126017435d8021001a09dc00c8ead1da205b407e401997d600cc036873d0f32009c74d8e9705820062013c68102da1ae4065809f0d76028c1ce866922b23802006c00104ee0084007800b0126017435c86bb0052009c5f580570d721aec160812f1c5e38c46378735001a3932013c6b90d760202010c00f0d721aec01080810126003c02e80211de6000400586b90d7609dc7688179011d008604980050d020004007800b00ba09dc010802700621ae435d92311b0612c4429402797d601b439e87990d721aec0bd80271c6248c46c193a510a5009e1608beb00330a9c1714001800a003c0058beb0126017413e80191e92000416086f70dde1bd47e78f510976009c39a8793136601b41718e1900660a6c7a58136804f015c37b86ef0d721bd447d812b1d0207ac05b8e61026e2514019854301e203fa00ccbeb00ae1bdc37786bb0d3e057c96387350e7a1e647e78213041e3d24000868105823d54171802705363d442d885af0976070c47d8e80800b00647e780190d760364007800b17d6024c02e86ef0d7200d4160836706e60f7c17584ad074a1e5c1788725175a31bc0368005006641449aa86cf0f361e8c19a92cb025e38ba01acbeb1de63a6c1b9803f00da1cfc3db88391df50066007800b17d6024c02e801906ce0dcc1e984ad006a0a6c01d8ee705860bac3cb872500da00fe019803080771aec16082eb0f2e1c94637806d006605ec7188e410b5e0cbc3a18e28806b2fac02b82ed0f2e1e4c392806d006600c4160817b1c8e39040558e4c80631ae435d8029825e38d2010c6bb02ca00cc018803508aa38c405c8e0c8033003c0058beb0126017400082c10032057c39c40198d76036437b86ef0dea05ec09b8033073a0b9a005cde106e600ec35d800b01b2024c02e8dd50582016c0078df501b61ae401f856f00423cb404f8029008a12ec00c91e503da0e7408840199bc200fc00c805d0081011635c800b0d7603640108f2d013e00a46f0803f0ade006402e87330083112413b819480532a240898d2c804300fc0148020807f00646f4800f1bf214946fc8df50d7237ec7eb85ef002500a60cf8de08043002c049805d1baa0b0402d800f1bea37340a98dfa801700646f4809300ba3754160805b001e37d40058df1090e00a400c8de90082370c01f8021001e37d40058df1090e0f9c02e8dd500b6378413b819f030e37446fc8dc7043a14940768162808300840078019001637c40498df51bd201746ea82c100b6036c6f08199032606046fc8dcd1b8e17d40ee80448043003c6fa80191bd2002c6f8848707ce12dc37a86f70956024c02e8dd50582036c6f0827700823744010803b82f6370a014cdcd036a37ea010c21d00b61ae435d831917fe30140518dc1180e1494085809f0272053c60783af2685002e049800f1bea1a046ff801900ba1bdc37786b90dea1aec7158dd9209e09f46e882b7053a002c2598029004237b422489251bf2150c38283170c2a02e46e1402180521bd400c86f7001e002c25980931bea1a046ff8e2b1bb2413c6e8829d056e1ae435d80211e9627ec6e14021803237a41f2800f1bea12e401486f50dee002c25980930d0237fc7158dd9209e374414e805d056e01046ea82210582016c06d86b90d7600846e19427008603ac07a8d51029d008626986b90d76008404f8d351fd500a600c904f0082017413e8dd50126003c6fa86811bfe38ac6ec82211bd20b0402d80db005211240cc819f031e37b46e18dcd1b8e12e41f280ed02d500a602e904f04fa0dac0058093001e37d43408dff1c5637646e8829d0dea0adc00c86f70dde1ae46fc83030c82150c18b8dc3032618541e78017175d002e827805d04fa024c0078df50d0237fc26980190d321bbc35c837308fe4dc423e82e50016118c014836f12d6167a013c4d30d321bbc1ed88df014d0066827800f012601746ea82c100b637d406d86f70d361bbc35c827d08aa10fc6fc8ded09720064013803b0a86152c8468dc703e2031a01dd0071be237e435c86bb062e088c6e192852412010c05c812701ea3542013cdf900ba37446ea8093001e1bdc34c86ef0d721bd434f82bb1b7e0aa464887050d260f0430a854306524d44854401980ba10fc00c808b1baa37b431d800f1bea115413e8dd10806024c16080db00de11948038e2b1f5636fc6ec803b08de08744e98779004e0a1a037c00f1bea12e46fc809300ba3754160805b01b637c41f480a5062e402c6e19285032606040378126814b37e42a38dfa8033017421f8ded1baa374410e809320a2440c3c38dbf0f9e0062049c0930d721aec052812e8127003c7978ddd00ba3b7c5f58093014b0dcc78e40939c72024c35c86bb0196027c1a98e0114da) (ReplayFast.packedGroup 6 0x2fea023c00b17c901160058c1e8087002c634404180162ba201ec00b16a900de0058abe8067002c58d403180162b4a016c00b161500ae0058b4d002a403a00bc00b084231a2009c50b0019002e020809f00861b9c01e8015001626742e0800f133e020c157824d1d82000c2cb8033187200ac05486db082e218c46c9157074a011c745802c8017010404f8017007a004c001803700624cc40054037807a001404182450006027c1b98d8f0b360d64015913e806300f40028015002e30e469d86df10da20144ec80b1006e3d9a009c0410086027c01e801702ce01441b383b9006221b41ec8013100a07f46d28d871392351a021c015002e306a01ec017008a010c522809f002a25748e5886322ae21ac3968041053600f41cf88d3167a058459d40438e32010c00b8015008a01242c090a28093011c35f8017002a01149188041007a0c6c60d82390042020a023c017007a027c99840458086010414d803d013e005400b839f1682234c35f899d20ca15f436f886b10c61cb48ab8b3b02c205ba021c03d002e4de2020c03d002e2a7201fc0770b3a26da01ec015002e2d9401e829b22ea218c8ab886b0e5a00540e7801712521afc032941b28ce3a2c01f9408807b027c00b800a806f005c2e7872b235a2bc426e8b3c804b170c01240358c42502ca1840338b82005c59d8597000a020c829839f039e092404d402d802e2cf41cf80f8802f005404f801702ce21944148035010608e4317840320d600dc016850b001a142435a84f7022e17ac0848f9b073e3f0401985a9169d00b601a80830472005401b802d002e059c43288290c5e045c20185eb021214fc29e86ed0b3600f201bc017006e059c43287ef105201040928409096a256c084868b06320dfc0314041806a020c01a816710ca20a411c8cf0807f0b0c0f68148806f00d40b388651052020c11c906b002a4ca408b4035805a00dc00b816710ca20a4327836900ee00fc11c906b006900fe0338336806b027c01a8017073e2d2c5a78169168500de002809f006a0c44016864f006e0d4c70090b724b100de01b8035002e059c43285eb04720e5c188802d0c9e0e7c0338f9b216e2b9a01bc01702ce219401a85eb04720e5c04f802d073e019c5754035802a00b400b816700ca027c43288290c9e073c08b90b70472019c102402d802a00d400b816710ca00dc016809f17a220ec7cb943304fe3b044b04037805a2f2401ac037013e00b400b816710ca20a47598035008100ee2d8800c806f005479c401d802a00ea009c51d00260144182801d1b12362c0b3802b0cae4c3c432931300e620ec1d28ec70c95007600e8dab19de059c26e886b0e5a0ffc341401d8cae00746768d4b09ba14b42bc8b3f14ea0e7c7b08c52803b195c9f0802b19c21374025401380620c1400280610026346c32b8037001a34640b393e11d82219467e827f1076007430b89d4806f018468d80130b964c3c68c40319b4236741828da702ce2194431883b22ae3b4c04f8da8801f193c2e1800e8003000402f402780023722012c0011091007600087f8801f000472c400780021bea002c005001e005c00a80071835003e00a84c3000f009c20d80070b2e0c3c007894b0176193c19d90c70a1e009405e4007800e009c006800519aa00743278031002e30e401580730db6010c5b24031807e007600a801c804b04a42e28dfd218e013a00ec5c5003a106c0228025034202a40268047057613fa012c001003a009c00385c5008a0eac913841b004a0f5401b92d500624d8a01bc50f00f613fa012c56f0196001420d8cd500d6009c31c8135225242d412c8055019e118400680251ff249ec0fe8753006e190c0f19113058a198c0be4045804e396c0df90c709fd00760028cd5000e30e400b85c50836009c006802b0db6219440480730086007472d81bf218e2d92021c86d100a218c8ab802b1fb60bfc08380430336362c5a091d514ed010e6a493ef1a99007669d89d9235a13642558465229a3d9a003c09f004e001c05f80cb002a02ec04890cb09fd001e2b0801502be009c20d85c519aa022429c81a101521ad4287801d000e048201dc2b918a5009e0008cd5000a009c36c8015083639b472786e5075600ec021864f19fe240415d4043800a005405784fe80770054736804300d1009e00085c5111a048a002c41b0b8a3354002802700ee0dac2cd90171cb6047c29c80bb00763c049b186a70d621ad413191f106060cc448084eb01ba08da013ccd5004e00ac00a8367012e014a01ccc2f021a2c6a013c0150986005466a86e70072014c20d859b202e009a01cc0050836171401c859b202e396c05d803b23e24d8a01cc01519aa04b2002c64f0de202b43758cd5007e0d9c04f8039005a00146cd8da501aa17f2002c02d013e0b941b3816710c6455c0158015000a03548a0859b00a5001604f80ef000a36746998d9e8073027c0b3886322ae010401c80ef000a2f0c6998bc68073027c1b3816710c6455c00a80390caa17f43fd403997a22e8c5d985cf0edd00d630f816710d61cb41948e9d0caa3f944bd821f0072036c01a404197822f245dc8169179900fe32784908077106c66a8075009100d612f85dc806703cc1cf8c328063011c02188aa805316fc00640278176432c0d040218002026200dc3b91915006600d8e68801f))) (q (ReplayFast.packedGroup 5 0x8432b837500fe203c40a8071181241ac7f286851ec6016c16089df01b612e43cb810f175a0ebc974403980b2003a010c84d109620ec8ab806e80270dcc0094001933a0002001c0150006018a00dc6b50019005e4ce8013802a018c000c0150e32014c020800100a2008401c400180160104242801500c20044034802b0e32006c01880530002186c009909708d200cc323897d107a00b43f8840925d9004e015861b0082121400a806700c20044034803d0e32006c01886cb009a014c000801700961da402e883d0fd61fc443f8013007600349b894b925ea504474583a507be07f402f83830065017e09e854502e9004e27b801302a200b202ec61b106e521c13f84651d8200ec01884f70d6a0bc4365881700fd012e30d8843106e521c13f84651d8200c401d82f10d9613dc34b4041802a0e7c029403f873a0e7c0254039872e0102000c0150002042401f805c80032a1c084800b00020074015861b0b2e005402990990d4e446c2e0821500d6019c3298039021a017c215803c8003042484c86b10d5a1a9c7e085972236170438c8a8704220854000806704ba114c305406b84220f4c2e081090e3201ac7e0841f082e165c04d80e9118208a41ad82df09e6182a035c10904220f4c7e0841f082e426408288ab00c1017e002909900a2077c0094059873e00f202ac39f0099014e0078060801b16cc00640498b6e0032022c5b90019010e0de800c806f11e4006403588ee0032012c5bd0019005e2dd800c801f003c00c8006801f0014008800781b2003c0298007001a002c01a80450056005c7a7400f800e0034021864f00c200ac01b802500f9001e0248053002e1b942df864f000e010c005806500560d24030887f001e4cd403e85cf26fa015428885b108ca11dc892823900f101262d084850086019432e800b00a6016401a804500be00ac0508c13069e0f149ae84dd09b6137c0f682c902a900d60298043001600ac00b861b000601540ef800d00da0194035884b006a01f2023c02b006f01cc02284fb0b96002c30d8037008e1b2ca08921310f609fc4048857121a3e3417793cb009100de03a8049073600da03ac073008a195c182803701ca0ee49c58067280a06ac78c805480e74fb40028052805f00bc032406f93aa3b34745406d8f920272035c50b1296100c09d88270f920e1423291fb0055007600a80628017002c00e4039801600e2034c00b01ad019e00580ca80cb002c20c4063801613fa030c00b0985017e0058dc080bb002c6c14059801624fa02bc00b11d101560058c2e80a7002c606405180162be2027c00b166901360058b508097002c55240498016) (q (ReplayFast.packedGroup 4 0x41888060800300fc1cf8019001e000c000803e801f0054006c05501b1002e0088009802a0182001c02b053600f4001800b060a0082001c04f00d200f40158031000600cc364887b10fa20a441d800b106e521c232800927da004c02880050059002630d803d001a08e43168403002a0914126800f25ea13dc27c802d004a00246ef80f70091000e001804e802709fc70485cb09f6021c322801e800700ac034801304fe000c0168031007a002c30d801b0b9613ec043801fa822008c023401b801600f402b829b001a08e40174013807a00c436580130fd621fc38085cb001a08e4312800a802720dc005400d801a02cc060804302621ad40098029006a007c23e80448027003402180b30182006c098400d804e02d41468673056a025400f83bb056e0d0473d80c3010a004c00640278002005401c8027001b0c14456830b0d6a00ec37886f900820034071803680771ad415b82bb070e0e34046800d0de600de4b68f3e804f007c01c86b5006a009c02080c5012a00dc01d82b480831ad402088eb056a037c1ef8f1f0019010635a838d001900d637c86f30052255415b8095070e25ba013c0390d6a193c0148027006a01241c682b6804f00a4013864f061a01e201dc38d009100e600a800f00aa00e4015829b00160086032861f0d8e) (ReplayFast.packedGroup 1 0xb8009000200540318007073e000c0064001800200140054001803a000400a80528003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38408 : (runProg 6 (evenMask 217) (s38408,get4 s38408 0) p38408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R Z6866 u111 111),(R u1 Z4 1)⟩,⟨Z771,Z4777,Z771,Z771⟩,⟨Z1706,Z5364,Z1706,Z1706⟩,⟨Z2493,Z6028,Z2493,Z2493⟩⟩,⟨⟨Z247,Z3885,Z7147,Z247⟩,⟨Z1032,(R (R Z4898 u117 117) u120 120),Z1032,Z1032⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5477 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2888,(R Z6254 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R Z4234 u115 115),(R Z7615 u111 111),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5014 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z5757 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6452 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z575,(R Z4539 u117 117),Z575,Z575⟩,⟨Z1461,(R Z5229 u114 114),Z1461,Z1461⟩,⟨Z2258,(R Z5836 u120 120),Z2258,Z2258⟩,⟨Z3501,Z6636,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3761,Z6896,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4809 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5381,Z1756,Z1756⟩,⟨(R u57 Z2521 57),Z6080,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4022,Z7220,(R u7 Z305 7)⟩,⟨Z1079,(R (R Z4933 u78 78) u117 117),Z1079,Z1079⟩,⟨Z1960,(R Z5505 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z6306 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,Z4282,(R Z7740 u28 28),Z476⟩,⟨(R Z1336 u94 94),(R (R Z5030 u78 78) u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2140,(R (R Z5781 u115 115) u124 124),Z2140,Z2140⟩,⟨Z3320,(R Z6498 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z593,(R Z4603 u115 115),Z593,Z593⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5278,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2295,(R (R (R Z5857 u114 114) u117 117) u120 120),Z2295,Z2295⟩,⟨Z3570,Z6698,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,(R Z7035 u111 111),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),Z4860,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1848 100),(R Z5397 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2637 u52 52),Z6134,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4078 u78 78),Z7273,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z4951 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5564 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6360 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R Z4306 u124 124),(R Z7765 u28 28),Z514⟩,⟨Z1373,(R (R Z5046 u78 78) u114 114),Z1373,Z1373⟩,⟨Z2188,(R Z5799 u120 120),Z2188,Z2188⟩,⟨Z3372,(R Z6538 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4674 u114 114) u115 115),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u96 Z1584 96),(R (R Z5303 u115 115) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2386 126),Z5956,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,Z6743,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7091,(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z4876,Z943,Z943⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5413 u117 117) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2832,(R Z6194 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4107 u78 78) u117 117),(R (R Z7450 u28 28) u111 111),(R u71 Z364 71)⟩,⟨Z1198,(R (R Z4973 u78 78) u114 114),Z1198,Z1198⟩,⟨Z2050,(R Z5719 u114 114),Z2050,Z2050⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6408 u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4366,Z547,Z547⟩,⟨(R u96 Z1421 96),Z5200,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2235,(R Z5817 u114 114),Z2235,Z2235⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4737 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5323 u117 117),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2418,(R Z5990 u28 28),Z2418,Z2418⟩,⟨Z3677,Z6789,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,Z6884,(R u1 Z10 1)⟩,⟨Z780,Z4785,Z780,Z780⟩,⟨Z1729,(R Z5369 u117 117),Z1729,Z1729⟩,⟨Z2500,Z6040,Z2500,Z2500⟩⟩,⟨⟨Z270,Z3947,Z7158,Z270⟩,⟨Z1047,(R Z4902 u120 120),Z1047,Z1047⟩,⟨Z1928,Z5481,Z1928,Z1928⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6268,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4245 u124 124),(R (R Z7649 u28 28) u111 111),Z440⟩,⟨(R u121 Z1277 121),(R (R Z5018 u78 78) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5761,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3255,Z6462,Z3255,Z3255⟩⟩,⟨⟨Z579,Z4554,Z579,Z579⟩,⟨Z1485,(R Z5233 u124 124),Z1485,Z1485⟩,⟨(R Z2267 u36 36),(R (R Z5841 u114 114) u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3517,Z6650,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z6909,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4822 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u36 36),(R Z5385 u115 115),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6102,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4031 u115 115),(R Z7241 u88 88),(R u7 Z314 7)⟩,⟨Z1088,(R Z4937 u78 78),Z1088,Z1088⟩,⟨Z1969,(R Z5540 u124 124),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6324,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z4289 u114 114),(R (R Z7745 u28 28) u111 111),Z486⟩,⟨Z1341,(R (R Z5034 u78 78) u124 124),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5785 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,(R Z6506 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z598,(R Z4630 u115 115),Z598,Z598⟩,⟨Z1568,(R Z5288 u117 117),Z1568,Z1568⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5861 u114 114) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3593,Z6713,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z7043 u28 28),(R u65 Z67 65)⟩,⟨Z895,(R Z4864 u117 117),Z895,Z895⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5401 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6152,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4083 u78 78),(R Z7284 u111 111),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z4959 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5576 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z6370,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z522,Z4314,(R Z7827 u111 111),Z522⟩,⟨Z1378,(R (R Z5050 u78 78) u115 115),Z1378,Z1378⟩,⟨Z2196,(R (R Z5804 u114 114) u120 120),Z2196,Z2196⟩,⟨Z3380,(R Z6550 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4695 u115 115) u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1589 96),(R (R Z5307 u117 117) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3645,Z6749,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z7104 u111 111),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z4883 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z5417 u124 124),Z1879,Z1879⟩,⟨Z2837,Z6208,Z2837,Z2837⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4113 u78 78) u124 124),(R Z7530 u28 28),(R Z386 u88 88)⟩,⟨(R Z1206 u32 32),(R (R Z4977 u78 78) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2055 u36 36),(R Z5736 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z3195 126),Z6416,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z553,Z4390,Z553,Z553⟩,⟨(R u96 Z1426 96),(R Z5204 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2239,(R (R Z5824 u114 114) u117 117),Z2239,Z2239⟩,⟨Z3439,(R Z6590 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R Z4743 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5329,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z5998,Z2426,Z2426⟩,⟨Z3692,(R Z6808 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,Z6888,(R u1 Z15 1)⟩,⟨(R u96 Z794 96),Z4791,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1735 u36 36),Z5373,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2504 u111 111),Z6052,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨Z292,Z3986,Z7187,Z292⟩,⟨(R Z1070 u69 69),(R Z4923 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5490 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6282 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z454,Z4254,(R (R Z7693 u28 28) u88 88),Z454⟩,⟨Z1288,(R Z5022 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5770 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3261 u111 111),Z6472,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z583,(R Z4571 u115 115),Z583,Z583⟩,⟨(R Z1496 u94 94),Z5267,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2272,(R Z5846 u115 115),Z2272,Z2272⟩,⟨Z3524,Z6660,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z6961 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4852,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5389,Z1791,Z1791⟩,⟨Z2625,Z6114,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z319 71),(R Z4053 u78 78),(R Z7252 u28 28),(R u71 Z319 71)⟩,⟨Z1112,(R Z4943 u78 78),Z1112,Z1112⟩,⟨Z1975,(R Z5549 u124 124),Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z6338 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z490,(R Z4295 u115 115),(R Z7753 u28 28),Z490⟩,⟨Z1361,(R (R Z5038 u78 78) u117 117),Z1361,Z1361⟩,⟨Z2171,(R Z5790 u114 114),Z2171,Z2171⟩,⟨Z3339,(R Z6516 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z615,Z4646,Z615,Z615⟩,⟨(R Z1574 u32 32),(R Z5293 u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2342 u111 111),(R (R Z5865 u115 115) u117 117),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3608,Z6723,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7069,(R u65 Z71 65)⟩,⟨Z907,Z4868,Z907,Z907⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5405 u114 114) u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6168,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4095 u78 78),(R Z7322 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z4963 u78 78) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z5581 u117 117) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z6382,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z529,Z4342,Z529,Z529⟩,⟨Z1386,(R (R (R Z5054 u78 78) u120 120) u124 124),Z1386,Z1386⟩,⟨Z2204,(R (R Z5809 u115 115) u124 124),Z2204,Z2204⟩,⟨Z3386,(R (R Z6558 u28 28) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4707 u115 115),Z657,Z657⟩,⟨Z1605,(R Z5311 u120 120),Z1605,Z1605⟩,⟨Z2408,Z5974,Z2408,Z2408⟩,⟨Z3661,Z6755,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3866,(R Z7129 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4890 u114 114) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1897,(R Z5427 u117 117),Z1897,Z1897⟩,⟨Z2849,(R Z6222 u111 111),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),(R Z4118 u78 78),(R Z7589 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5006 u78 78) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2069 100),(R (R Z5743 u115 115) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3201 126),Z6428,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,(R Z4403 u115 115),Z561,Z561⟩,⟨(R u84 Z1434 84),Z5213,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2243,(R (R Z5828 u115 115) u117 117),Z2243,Z2243⟩,⟨Z3469,Z6612,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4747 u78 78) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6006,Z2461,Z2461⟩,⟨Z3710,(R Z6819 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z6892,(R u65 Z19 65)⟩,⟨(R Z806 u78 78),(R Z4795 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1743,(R Z5377 u115 115),Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4010,(R Z7205 u28 28),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z4929 u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1953,(R (R Z5497 u114 114) u124 124),Z1953,Z1953⟩,⟨(R u121 Z2949 121),Z6296,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z461,Z4274,(R Z7734 u28 28),Z461⟩,⟨(R u30 Z1305 30),(R (R Z5026 u78 78) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2128 121),(R (R Z5777 u114 114) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6484 u111 111),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z588,Z4590,Z588,Z588⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5272 u115 115),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2281,(R Z5852 u124 124),Z2281,Z2281⟩,⟨Z3550,(R Z6680 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R Z6996 u28 28),(R u1 Z40 1)⟩,⟨Z864,(R Z4856 u120 120),Z864,Z864⟩,⟨(R Z1817 u115 115),(R Z5393 u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2631,(R Z6126 u88 88),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),(R Z4058 u78 78),Z7265,(R u71 Z327 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4947 u78 78) u115 115),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u7 Z1984 7),(R Z5560 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6352,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z496,(R Z4301 u120 120),(R Z7759 u28 28),Z496⟩,⟨(R Z1366 u28 28),(R (R (R Z5042 u78 78) u114 114) u115 115),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2183,Z5795,Z2183,Z2183⟩,⟨Z3353,(R (R Z6524 u88 88) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z625,(R Z4658 u117 117),Z625,Z625⟩,⟨(R u96 Z1580 96),(R (R Z5299 u114 114) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2347 u111 111),(R (R Z5870 u117 117) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3613,Z6733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7082,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4872 u117 117),Z935,Z935⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5409 u115 115) u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2828,Z6184,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4102 u78 78) u115 115),(R Z7413 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z4969 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z5585 u120 120),Z2030,Z2030⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z6392 u111 111),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z543,(R Z4354 u117 117),Z543,Z543⟩,⟨Z1390,Z5194,Z1390,Z1390⟩,⟨Z2213,(R Z5813 u117 117),Z2213,Z2213⟩,⟨Z3415,Z6570,Z3415,Z3415⟩⟩,⟨⟨Z705,(R Z4730 u124 124),Z705,Z705⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5318,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2413,Z5982,Z2413,Z2413⟩,⟨Z3670,(R Z6761 u111 111),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R Z7133 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4894 u115 115) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1908,(R Z5462 u124 124),Z1908,Z1908⟩,⟨(R (R (R Z2874 u115 115) u117 117) u120 120),Z6240,(R (R (R Z2874 u115 115) u117 117) u120 120),(R (R (R Z2874 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4218,(R Z7593 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R Z5010 u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z5753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6436,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4530 u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u30 Z1449 30),Z5225,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2249,(R (R Z5832 u117 117) u120 120),Z2249,Z2249⟩,⟨Z3489,(R Z6620 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4768,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5337 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6014,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3718,(R (R Z6845 u28 28) u111 111),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z6869,(R u1 Z5 1)⟩,⟨Z773,(R Z4780 u117 117),Z773,Z773⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨Z2495,Z6030,Z2495,Z2495⟩⟩,⟨⟨Z267,Z3895,(R Z7149 u111 111),Z267⟩,⟨Z1038,(R (R Z4899 u117 117) u124 124),Z1038,Z1038⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5478 u120 120),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6256 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4235 u115 115),(R Z7627 u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5015 u78 78) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),(R Z5758 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6454 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z576,(R Z4546 u124 124),Z576,Z576⟩,⟨Z1464,(R Z5230 u115 115),Z1464,Z1464⟩,⟨Z2261,(R Z5837 u124 124),Z2261,Z2261⟩,⟨Z3503,Z6638,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z6897,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4816,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u114 114),Z5382,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6084,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4026 u114 114),Z7223,(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),(R (R Z4934 u78 78) u120 120),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1963,(R (R Z5506 u120 120) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2954 121),(R Z6308 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z480,Z4283,(R Z7742 u28 28),Z480⟩,⟨(R Z1337 u94 94),(R (R Z5031 u78 78) u115 115),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2145,(R Z5782 u115 115),Z2145,Z2145⟩,⟨Z3321,(R Z6500 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4614 u124 124),Z594,Z594⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5282 u120 120),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2310,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2310,Z2310⟩,⟨Z3572,Z6700,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7038,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),Z4861,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1849 100),(R Z5398 u115 115),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2735,Z6144,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4079 u78 78),Z7274,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4952 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5565,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6362 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,(R Z4307 u124 124),(R (R Z7767 u28 28) u111 111),Z515⟩,⟨Z1375,(R (R (R Z5047 u78 78) u115 115) u117 117),Z1375,Z1375⟩,⟨Z2189,(R Z5800 u124 124),Z2189,Z2189⟩,⟨Z3373,(R Z6542 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4675 u114 114) u115 115),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u96 Z1585 96),(R (R Z5304 u115 115) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2388 126),Z5958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3641,Z6744,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7097 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z4879 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1866 100),(R Z5414 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2833,(R Z6196 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4109 u78 78) u120 120),(R Z7471 u111 111),(R u71 Z365 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4974 u78 78) u115 115),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2052 u36 36),(R Z5722 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z548,Z4379,Z548,Z548⟩,⟨(R u84 Z1422 84),Z5201,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2236 u111 111),(R Z5818 u115 115),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3428,Z6584,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4740 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5324 u120 120),Z1659,Z1659⟩,⟨Z2422,(R Z5992 u28 28),Z2422,Z2422⟩,⟨Z3689,(R Z6790 u111 111),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z6885,(R u1 Z12 1)⟩,⟨(R Z782 u32 32),Z4788,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1732,(R Z5370 u120 120),Z1732,Z1732⟩,⟨(R Z2501 u111 111),Z6044,(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨Z271,(R Z3967 u124 124),(R Z7167 u111 111),Z271⟩,⟨Z1049,(R Z4903 u124 124),Z1049,Z1049⟩,⟨Z1931,(R Z5484 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z444,(R Z4246 u124 124),(R Z7651 u28 28),Z444⟩,⟨(R u121 Z1279 121),(R (R Z5019 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5766 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3258 u111 111),Z6464,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z580,Z4562,Z580,Z580⟩,⟨Z1487,Z5234,Z1487,Z1487⟩,⟨(R Z2268 u36 36),(R Z5842 u114 114),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3519,Z6652,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z6910,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4824 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u36 36),(R Z5386 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6104,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4038 u120 120),(R Z7244 u88 88),(R u7 Z315 7)⟩,⟨(R u30 Z1090 30),(R Z4938 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1971,Z5542,Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z6328,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4290 u114 114),(R Z7749 u28 28),(R Z487 u78 78)⟩,⟨Z1352,(R Z5035 u78 78),Z1352,Z1352⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5786 u120 120) u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z6508 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4631 u115 115),Z599,Z599⟩,⟨Z1569,(R Z5290 u124 124),Z1569,Z1569⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5862 u114 114) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,Z6717,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7044,(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z4865 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1853 100),Z5402,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6154,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u78 78),(R Z7287 u111 111),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z4960 u78 78) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R (R Z5577 u115 115) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z6374,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z523,Z4327,(R Z7850 u111 111),Z523⟩,⟨Z1379,(R (R (R Z5051 u78 78) u117 117) u120 120),Z1379,Z1379⟩,⟨Z2198,(R (R Z5805 u114 114) u124 124),Z2198,Z2198⟩,⟨Z3382,(R Z6552 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z4699 u115 115) u120 120),Z653,Z653⟩,⟨Z1590,(R (R Z5308 u117 117) u124 124),Z1590,Z1590⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3647,Z6750,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,Z7106,(R Z163 u36 36)⟩,⟨(R u84 Z999 84),(R Z4885 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z5422,Z1893,Z1893⟩,⟨Z2839,Z6212,Z2839,Z2839⟩⟩,⟨⟨Z387,(R (R Z4114 u78 78) u124 124),(R Z7568 u28 28),Z387⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4978 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2057 100),Z5737,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3197 126),Z6418,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,Z4394,Z555,Z555⟩,⟨(R u84 Z1428 84),(R Z5205 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u111 111),(R (R Z5825 u114 114) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3443,(R Z6592 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4744 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z5330,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2427,Z6000,Z2427,Z2427⟩,⟨Z3696,Z6811,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,Z6889,(R u1 Z16 1)⟩,⟨(R u96 Z801 96),Z4792,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1738 u36 36),Z5374,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2505 u111 111),Z6056,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3987,(R Z7192 u28 28),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z4926 u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5492 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6284 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,Z4258,(R (R (R Z7694 u28 28) u88 88) u111 111),Z456⟩,⟨(R u30 Z1293 30),(R (R Z5023 u78 78) u114 114),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2123 121),(R Z5771 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3263 u111 111),Z6476,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z584,(R Z4578 u120 120),Z584,Z584⟩,⟨(R Z1497 u94 94),Z5268,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2273 100),(R (R Z5847 u117 117) u120 120),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3545,(R Z6664 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R Z6987 u88 88),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4853 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1792 100),Z5390,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2626,Z6116,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),(R Z4054 u78 78),(R Z7253 u28 28),(R u71 Z320 71)⟩,⟨Z1121,(R Z4944 u78 78),Z1121,Z1121⟩,⟨Z1976,Z5551,Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R Z6340 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4297 u117 117),(R Z7754 u28 28),(R Z491 u78 78)⟩,⟨(R Z1362 u28 28),(R (R Z5039 u78 78) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,(R Z5791 u115 115),Z2175,Z2175⟩,⟨Z3341,(R Z6518 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z4650 u114 114),Z620,Z620⟩,⟨(R Z1577 u32 32),(R Z5295 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2344 u111 111),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3609,Z6725,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R Z7072 u28 28),Z87⟩,⟨(R Z915 u114 114),Z4869,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1857 100),(R (R Z5406 u114 114) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2825,Z6172,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4097 u78 78) u114 114),(R Z7358 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z4964 u78 78) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5582 u117 117) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3056 121),Z6384,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z535,(R Z4346 u114 114),Z535,Z535⟩,⟨Z1387,(R (R Z5055 u78 78) u120 120),Z1387,Z1387⟩,⟨Z2207,(R Z5810 u115 115),Z2207,Z2207⟩,⟨Z3388,(R (R Z6560 u28 28) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4709 u117 117) u120 120),Z663,Z663⟩,⟨(R u96 Z1638 96),(R Z5312 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2409,Z5976,Z2409,Z2409⟩,⟨Z3663,Z6756,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3868,(R Z7130 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4891 u114 114) u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1898,(R Z5428 u120 120),Z1898,Z1898⟩,⟨Z2850,(R Z6224 u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z402 1),(R Z4119 u78 78),(R Z7590 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5007 u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2074 100),(R (R Z5748 u117 117) u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3202 126),Z6430,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z564,(R Z4406 u117 117),Z564,Z564⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5215,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2245,(R (R Z5829 u115 115) u120 120),Z2245,Z2245⟩,⟨Z3471,Z6614,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4748 u78 78) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5334 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6008,Z2463,Z2463⟩,⟨Z3712,(R Z6841 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z6893,(R u65 Z21 65)⟩,⟨Z811,(R Z4796 u120 120),Z811,Z811⟩,⟨(R u100 Z1749 100),(R Z5378 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4013,Z7208,(R (R Z298 u69 69) u78 78)⟩,⟨Z1076,(R Z4930 u78 78),Z1076,Z1076⟩,⟨Z1954,(R (R Z5499 u115 115) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z6298,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z462,Z4275,(R Z7735 u28 28),Z462⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5027 u78 78) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2131,(R Z5778 u114 114),Z2131,Z2131⟩,⟨Z3317,Z6492,Z3317,Z3317⟩⟩,⟨⟨Z589,Z4594,Z589,Z589⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5274 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2283 100),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3563,Z6688,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z6997 u28 28),(R u1 Z41 1)⟩,⟨Z873,(R Z4857 u124 124),Z873,Z873⟩,⟨(R u100 Z1845 100),(R Z5394 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2632,(R Z6128 u88 88),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z4062 u78 78),Z7266,(R u71 Z328 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z4948 u78 78) u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u7 Z1986 7),(R Z5561 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6354,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,(R Z4302 u120 120),(R (R Z7760 u28 28) u111 111),Z499⟩,⟨Z1369,(R (R (R Z5043 u78 78) u114 114) u117 117),Z1369,Z1369⟩,⟨Z2185,(R Z5796 u114 114),Z2185,Z2185⟩,⟨Z3355,(R Z6530 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z637,(R Z4662 u120 120),Z637,Z637⟩,⟨(R u96 Z1581 96),(R (R Z5300 u114 114) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2377 126),(R (R Z5871 u117 117) u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3620,Z6734,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7084 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z4873 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5410 u115 115) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2829,Z6188,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4103 u78 78) u115 115),Z7416,(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z4970 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2033,(R Z5714 u120 120),Z2033,Z2033⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6400,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z544,(R Z4355 u117 117),Z544,Z544⟩,⟨Z1391,Z5197,Z1391,Z1391⟩,⟨Z2219,(R (R Z5814 u120 120) u124 124),Z2219,Z2219⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4734 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5320,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2414,Z5984,Z2414,Z2414⟩,⟨Z3671,Z6763,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R (R Z7134 u28 28) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4895 u115 115) u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1919 u69 69),(R Z5469 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6244,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4221,(R (R Z7594 u28 28) u111 111),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R Z5011 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z5754,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6438 u111 111),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4531 u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u30 Z1450 30),Z5226,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2252,(R (R Z5833 u117 117) u124 124),Z2252,Z2252⟩,⟨Z3495,Z6626,Z3495,Z3495⟩⟩,⟨⟨(R Z754 u111 111),Z4774,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1701 65),(R Z5338 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6018 u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3719,(R Z6847 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R Z6878 u111 111),(R u1 Z6 1)⟩,⟨Z776,(R Z4782 u124 124),Z776,Z776⟩,⟨Z1718,(R Z5367 u114 114),Z1718,Z1718⟩,⟨Z2498,Z6032,Z2498,Z2498⟩⟩,⟨⟨Z268,(R Z3899 u78 78),Z7154,Z268⟩,⟨Z1044,(R Z4900 u117 117),Z1044,Z1044⟩,⟨Z1924,(R Z5479 u124 124),Z1924,Z1924⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6260,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),(R Z7631 u111 111),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z5016 u78 78) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),(R Z5759 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z577,(R Z4547 u124 124),Z577,Z577⟩,⟨(R Z1473 u61 61),(R Z5231 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u36 36),(R (R Z5838 u114 114) u115 115),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3505,(R Z6642 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z6898 u111 111),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z4817,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨Z2570,(R Z6092 u111 111),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),(R Z4029 u115 115),(R Z7224 u111 111),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z4935 u78 78) u124 124),Z1082,Z1082⟩,⟨Z1965,(R Z5507 u120 120),Z1965,Z1965⟩,⟨(R u121 Z2955 121),Z6316,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,Z4286,(R Z7743 u28 28),Z481⟩,⟨(R Z1339 u94 94),(R (R Z5032 u78 78) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2151,(R (R Z5783 u117 117) u120 120),Z2151,Z2151⟩,⟨Z3322,(R Z6502 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z596,Z4618,Z596,Z596⟩,⟨Z1553,(R Z5283 u124 124),Z1553,Z1553⟩,⟨Z2313,(R (R Z5859 u114 114) u117 117),Z2313,Z2313⟩,⟨Z3574,(R Z6706 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7039,(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z4862 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5399 u117 117),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2738,Z6148,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4081 u78 78),(R Z7275 u111 111),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z4955 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z5570 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6364 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z518,Z4310,(R Z7791 u111 111),Z518⟩,⟨Z1376,(R (R (R Z5048 u78 78) u115 115) u120 120),Z1376,Z1376⟩,⟨Z2190,Z5801,Z2190,Z2190⟩,⟨Z3375,(R Z6544 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4682 u114 114) u120 120),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u96 Z1586 96),(R (R Z5305 u115 115) u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2391 126),Z5960,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,(R Z6745 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7100,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z4881 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R (R Z5415 u120 120) u124 124),Z1871,Z1871⟩,⟨Z2834,Z6200,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4110 u78 78) u120 120),(R Z7491 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4975 u78 78) u117 117),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2053 u36 36),(R Z5723 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,Z4382,Z550,Z550⟩,⟨Z1423,(R Z5202 u114 114),Z1423,Z1423⟩,⟨(R Z2237 u111 111),(R Z5821 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3430,Z6586,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4741 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5325 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z5994,Z2423,Z2423⟩,⟨Z3690,Z6794,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z6886,(R u1 Z13 1)⟩,⟨(R Z783 u32 32),Z4789,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1733 u36 36),(R Z5371 u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2502 u111 111),Z6046,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨Z285,(R Z3974 u78 78),Z7169,Z285⟩,⟨Z1051,(R Z4921 u78 78),Z1051,Z1051⟩,⟨Z1937,(R Z5486 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6276,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,(R Z4247 u124 124),Z7672,Z452⟩,⟨(R u121 Z1280 121),(R Z5020 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3259,Z6466,Z3259,Z3259⟩⟩,⟨⟨Z581,(R Z4566 u114 114),Z581,Z581⟩,⟨Z1490,(R Z5265 u120 120),Z1490,Z1490⟩,⟨Z2269,(R (R Z5843 u115 115) u117 117),Z2269,Z2269⟩,⟨Z3521,Z6656,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,Z6911,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z4825,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u36 36),(R Z5387 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6108,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4042 u124 124),(R Z7250 u28 28),(R u7 Z316 7)⟩,⟨Z1108,(R Z4941 u78 78),Z1108,Z1108⟩,⟨Z1972,Z5543,Z1972,Z1972⟩,⟨(R u121 Z2959 121),Z6330,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4291 u114 114),(R Z7750 u28 28),(R Z488 u78 78)⟩,⟨Z1355,(R (R Z5036 u78 78) u114 114),Z1355,Z1355⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5787 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3335,(R Z6512 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z605,(R Z4633 u117 117),Z605,Z605⟩,⟨Z1571,Z5291,Z1571,Z1571⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5863 u115 115) u117 117) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3598,Z6719,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7049,(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z4866 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5403 u114 114) u115 115),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6158 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4093 u78 78),Z7289,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z4961 u78 78) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R (R Z5578 u115 115) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z6376,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨Z1384,(R (R (R Z5052 u78 78) u117 117) u124 124),Z1384,Z1384⟩,⟨Z2200,(R Z5806 u114 114),Z2200,Z2200⟩,⟨Z3384,(R Z6554 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z4702 u115 115) u124 124),Z654,Z654⟩,⟨Z1591,(R Z5309 u117 117),Z1591,Z1591⟩,⟨Z2406,Z5970,Z2406,Z2406⟩,⟨Z3649,Z6751,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3863,(R (R Z7118 u28 28) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4887 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,Z5423,Z1894,Z1894⟩,⟨Z2842,Z6216,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4115 u78 78) u124 124),(R (R Z7578 u28 28) u88 88),(R u1 Z389 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5002 u78 78),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u100 Z2061 100),(R (R Z5741 u114 114) u124 124),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3198 126),Z6422,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z557,(R Z4398 u114 114),Z557,Z557⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5206 u124 124),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2241 u111 111),(R (R Z5826 u114 114) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3445,Z6600,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4745 u78 78) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z5331,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3707,(R Z6815 u111 111),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R Z6890 u88 88),(R u1 Z17 1)⟩,⟨(R u96 Z803 96),(R Z4793 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1739 100),Z5375,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2506,(R Z6058 u88 88),Z2506,Z2506⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3994,Z7198,(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4927 u78 78),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1951,(R (R Z5494 u114 114) u115 115),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4269,(R (R Z7696 u28 28) u88 88),Z459⟩,⟨(R u30 Z1294 30),(R (R Z5024 u78 78) u115 115),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2125 121),(R Z5772 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3293 126),Z6480,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z585,(R Z4582 u124 124),Z585,Z585⟩,⟨(R Z1498 u94 94),Z5270,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2277 100),(R (R Z5848 u117 117) u124 124),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3546,Z6672,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R Z6993 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4854 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1793 100),(R Z5391 u114 114),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2629,Z6118,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),(R Z4055 u78 78),(R (R Z7254 u28 28) u111 111),(R u71 Z321 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4945 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6348,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4298 u117 117),(R Z7755 u28 28),(R Z492 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z5040 u78 78) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,(R Z5792 u117 117),Z2177,Z2177⟩,⟨Z3351,(R Z6520 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4654 u115 115),Z621,Z621⟩,⟨(R Z1578 u32 32),(R Z5296 u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2345 u111 111),(R (R Z5868 u115 115) u124 124),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3610,Z6726,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7078,Z88⟩,⟨Z917,(R Z4870 u114 114),Z917,Z917⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5407 u114 114),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2826,Z6176,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4098 u78 78) u114 114),(R (R Z7359 u28 28) u111 111),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z4965 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5583 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),Z6386,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z540,(R Z4350 u115 115),Z540,Z540⟩,⟨Z1388,(R (R Z5056 u78 78) u124 124),Z1388,Z1388⟩,⟨Z2210,(R (R Z5811 u117 117) u120 120),Z2210,Z2210⟩,⟨Z3390,(R Z6566 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u30 Z664 30),(R Z4718 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1639 96),Z5313,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2411,Z5978,Z2411,Z2411⟩,⟨Z3665,Z6757,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3875,(R Z7131 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1010 84),(R (R Z4892 u114 114) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,(R Z5429 u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2872 u115 115) u117 117) u120 120),Z6232,(R (R (R Z2872 u115 115) u117 117) u120 120),(R (R (R Z2872 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,(R Z7591 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5008 u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R (R Z5750 u120 120) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),Z6432,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4414 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1447,(R Z5218 u117 117),Z1447,Z1447⟩,⟨Z2246,(R (R Z5830 u115 115) u124 124),Z2246,Z2246⟩,⟨Z3472,Z6616,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4749 u78 78) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5335 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6010,Z2472,Z2472⟩,⟨Z3713,(R Z6843 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z6894,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4797 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),(R Z5379 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2516 57),Z6068,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4014,Z7211,(R u7 Z303 7)⟩,⟨Z1077,(R (R Z4931 u78 78) u114 114),Z1077,Z1077⟩,⟨Z1956,(R Z5502 u115 115),Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z6300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z469,Z4278,(R Z7736 u28 28),Z469⟩,⟨Z1322,(R Z5028 u78 78),Z1322,Z1322⟩,⟨Z2136,(R (R Z5779 u115 115) u117 117),Z2136,Z2136⟩,⟨Z3318,(R (R Z6494 u28 28) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z590,(R Z4598 u114 114),Z590,Z590⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5275 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2286 100),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3564,(R Z6690 u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R Z7000 u28 28),(R u1 Z42 1)⟩,⟨Z882,Z4858,Z882,Z882⟩,⟨(R u100 Z1846 100),(R Z5395 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2634 u52 52),(R Z6130 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4066 u78 78),Z7267,(R u71 Z329 71)⟩,⟨Z1129,(R (R Z4949 u78 78) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z5562 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6356,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4303 u120 120),(R Z7762 u28 28),Z503⟩,⟨Z1370,(R (R (R Z5044 u78 78) u114 114) u120 120),Z1370,Z1370⟩,⟨Z2186,(R Z5797 u115 115),Z2186,Z2186⟩,⟨Z3357,(R Z6532 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z641,(R Z4666 u124 124),Z641,Z641⟩,⟨(R u96 Z1582 96),(R (R Z5301 u114 114) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2380 126),(R (R Z5872 u120 120) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3632,Z6735,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7085 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z4874 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1862 100),(R Z5411 u115 115),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2830,(R Z6190 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4105 u78 78) u117 117),(R Z7420 u111 111),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z4971 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,(R Z5715 u124 124),Z2044,Z2044⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6404,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4358 u120 120),Z545,Z545⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨Z2224,(R Z5815 u120 120),Z2224,Z2224⟩,⟨Z3424,Z6574,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4735 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5321 u114 114),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2415,(R Z5986 u88 88),Z2415,Z2415⟩,⟨Z3672,Z6764,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R Z7136 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4896 u115 115) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5471 u124 124),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2876 u115 115) u120 120),Z6248,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4230 u114 114),(R Z7596 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5012 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),(R Z5755 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,(R Z6440 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z573,(R Z4534 u115 115),Z573,Z573⟩,⟨(R u30 Z1455 30),Z5227,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2254,(R Z5834 u117 117),Z2254,Z2254⟩,⟨Z3498,Z6628,Z3498,Z3498⟩⟩,⟨⟨Z758,Z4775,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5339,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),(R Z6020 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3722,Z6857,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z6882 u111 111),(R u1 Z7 1)⟩,⟨(R Z779 u32 32),Z4783,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1720,(R Z5368 u115 115),Z1720,Z1720⟩,⟨Z2499,Z6036,Z2499,Z2499⟩⟩,⟨⟨Z269,Z3911,(R Z7155 u111 111),Z269⟩,⟨Z1046,(R (R Z4901 u120 120) u124 124),Z1046,Z1046⟩,⟨Z1925,Z5480,Z1925,Z1925⟩,⟨(R (R Z2903 u52 52) u64 64),Z6264,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4242 u120 120),(R Z7648 u28 28),Z436⟩,⟨(R u121 Z1276 121),(R (R Z5017 u78 78) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5760,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6460,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4551,Z578,Z578⟩,⟨Z1484,(R Z5232 u120 120),Z1484,Z1484⟩,⟨(R Z2266 u36 36),(R (R Z5839 u114 114) u117 117),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3506,(R Z6644 u111 111),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z6900,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4818,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1779,(R Z5384 u114 114),Z1779,Z1779⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6100,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4030 u115 115),Z7231,(R u7 Z313 7)⟩,⟨(R u30 Z1087 30),(R Z4936 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1968,(R Z5508 u124 124),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6322,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,Z4287,(R Z7744 u28 28),Z482⟩,⟨(R Z1340 u94 94),(R (R Z5033 u78 78) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5784 u117 117) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3323,(R Z6504 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z597,Z4622,Z597,Z597⟩,⟨Z1566,Z5284,Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3579,(R Z6708 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7040,(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z4863 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1851 100),(R Z5400 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6150,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4082 u78 78),Z7278,Z334⟩,⟨(R u7 Z1141 7),(R Z4956 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z5575 u114 114) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z6368,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z4311,(R Z7824 u111 111),Z519⟩,⟨Z1377,(R (R (R Z5049 u78 78) u115 115) u124 124),Z1377,Z1377⟩,⟨Z2194,(R (R Z5803 u114 114) u117 117),Z2194,Z2194⟩,⟨Z3378,(R Z6548 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4686 u114 114) u124 124),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u96 Z1588 96),(R Z5306 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2396 u78 78),Z5962,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3644,Z6748,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7103,Z141⟩,⟨(R Z969 u115 115),Z4882,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1876,(R Z5416 u120 120),Z1876,Z1876⟩,⟨Z2836,Z6204,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4111 u78 78) u120 120),(R (R Z7528 u28 28) u111 111),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R (R Z4976 u78 78) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2054,Z5724,Z2054,Z2054⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6414,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,Z4386,Z551,Z551⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5203 u115 115),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2238 u111 111),(R (R Z5823 u114 114) u115 115),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3437,Z6588,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R Z4742 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5326,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,Z5996,Z2425,Z2425⟩,⟨Z3691,(R Z6795 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z6887,(R u1 Z14 1)⟩,⟨(R u96 Z790 96),Z4790,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1734 u36 36),Z5372,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2503 u111 111),Z6048,(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨Z289,Z3985,(R Z7178 u28 28),Z289⟩,⟨Z1054,(R Z4922 u78 78),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z5487,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6280,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,Z4249,(R Z7686 u111 111),Z453⟩,⟨Z1282,(R Z5021 u78 78),Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z5768 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3260 u111 111),Z6468,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z582,(R Z4570 u115 115),Z582,Z582⟩,⟨(R Z1495 u94 94),(R Z5266 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2270 100),(R (R Z5845 u115 115) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3522,Z6658,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z6912,Z35⟩,⟨(R u65 Z847 65),Z4850,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u36 36),(R Z5388 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6110,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4046,(R Z7251 u28 28),(R u7 Z317 7)⟩,⟨Z1109,(R Z4942 u78 78),Z1109,Z1109⟩,⟨Z1973,(R Z5545 u114 114),Z1973,Z1973⟩,⟨(R u121 Z2960 121),Z6332,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4294 u115 115),(R (R Z7751 u28 28) u111 111),(R Z489 u78 78)⟩,⟨Z1358,(R (R Z5037 u78 78) u115 115),Z1358,Z1358⟩,⟨Z2166,(R Z5788 u124 124),Z2166,Z2166⟩,⟨Z3337,(R Z6514 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z609,(R Z4642 u124 124),Z609,Z609⟩,⟨Z1572,(R Z5292 u114 114),Z1572,Z1572⟩,⟨Z2330,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2330,Z2330⟩,⟨Z3606,(R Z6720 u88 88),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R Z7050 u111 111),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z4867,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1855 100),(R (R Z5404 u114 114) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2818 126),(R Z6160 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4094 u78 78),(R Z7291 u111 111),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z4962 u78 78) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5580 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6380,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z526,Z4338,Z526,Z526⟩,⟨Z1385,(R (R Z5053 u78 78) u117 117),Z1385,Z1385⟩,⟨Z2202,(R (R Z5807 u115 115) u117 117),Z2202,Z2202⟩,⟨Z3385,(R Z6556 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4703 u115 115) u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1592,(R (R Z5310 u120 120) u124 124),Z1592,Z1592⟩,⟨Z2407,Z5972,Z2407,Z2407⟩,⟨Z3651,(R Z6754 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3864,(R Z7124 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),Z4888,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,Z5424,Z1895,Z1895⟩,⟨Z2848,Z6218,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R Z4117 u78 78),(R Z7588 u28 28),(R u1 Z392 1)⟩,⟨Z1235,(R Z5004 u78 78),Z1235,Z1235⟩,⟨(R u100 Z2067 100),(R Z5742 u114 114),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3200 126),Z6424,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z559,(R Z4402 u115 115),Z559,Z559⟩,⟨(R u96 Z1432 96),Z5207,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,(R Z5827 u114 114),Z2242,Z2242⟩,⟨Z3446,Z6602,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4746 u78 78) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5332,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6004,Z2459,Z2459⟩,⟨Z3708,(R Z6818 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z6891 u28 28),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),(R Z4794 u115 115),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1740 100),(R Z5376 u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2507,(R Z6060 u88 88),Z2507,Z2507⟩⟩,⟨⟨(R Z296 u69 69),Z4006,(R Z7199 u111 111),(R Z296 u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4928 u78 78),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1952,(R (R Z5496 u114 114) u120 120),Z1952,Z1952⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6294,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z460,Z4271,(R (R Z7731 u88 88) u111 111),Z460⟩,⟨Z1296,(R (R Z5025 u78 78) u117 117),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z5773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z6482 u111 111),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z587,Z4586,Z587,Z587⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5271 u114 114),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2279 100),(R (R Z5850 u120 120) u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3547,Z6676,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z6995 u28 28),(R u1 Z39 1)⟩,⟨Z859,(R Z4855 u117 117),Z859,Z859⟩,⟨(R u100 Z1796 100),(R Z5392 u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2630,Z6124,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),(R Z4057 u78 78),(R Z7256 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4946 u78 78) u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1981 7),Z5559,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6350,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R Z4299 u117 117),(R (R Z7756 u28 28) u111 111),Z493⟩,⟨(R Z1365 u28 28),(R Z5041 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,(R Z5794 u124 124),Z2180,Z2180⟩,⟨Z3352,(R (R Z6522 u88 88) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z623,(R Z4655 u115 115),Z623,Z623⟩,⟨Z1579,Z5297,Z1579,Z1579⟩,⟨Z2346,(R (R (R Z5869 u117 117) u120 120) u124 124),Z2346,Z2346⟩,⟨Z3611,Z6731,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7079 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z4871 u115 115),Z932,Z932⟩,⟨(R u100 Z1859 100),(R (R Z5408 u115 115) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2827,Z6180,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4099 u78 78) u114 114),(R Z7392 u111 111),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z4968 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u111 111),(R (R Z5584 u120 120) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3060 121),(R Z6390 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z541,(R Z4351 u115 115),Z541,Z541⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨Z2212,(R (R Z5812 u117 117) u124 124),Z2212,Z2212⟩,⟨Z3413,(R Z6568 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4722 u120 120) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u96 Z1642 96),Z5317,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2412,Z5980,Z2412,Z2412⟩,⟨Z3666,Z6760,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3880,(R Z7132 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4893 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1902,Z5430,Z1902,Z1902⟩,⟨(R (R (R Z2873 u115 115) u117 117) u120 120),Z6236,(R (R (R Z2873 u115 115) u117 117) u120 120),(R (R (R Z2873 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R Z7592 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5009 u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5752 u124 124),Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z6434,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4418,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u30 Z1448 30),(R Z5220 u124 124),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2248,(R Z5831 u115 115),Z2248,Z2248⟩,⟨Z3475,(R Z6618 u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z745 71),(R Z4750 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5336 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6012,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3716,(R Z6844 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z6895,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4798,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),(R Z5380 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4015,(R Z7217 u28 28),(R u7 Z304 7)⟩,⟨(R u30 Z1078 30),(R (R Z4932 u78 78) u115 115),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1957,(R (R Z5504 u117 117) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6304,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z470,Z4279,(R Z7737 u28 28),Z470⟩,⟨Z1328,(R Z5029 u78 78),Z1328,Z1328⟩,⟨Z2138,(R (R Z5780 u115 115) u120 120),Z2138,Z2138⟩,⟨Z3319,(R (R Z6496 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z591,(R Z4602 u115 115),Z591,Z591⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5276,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2291 u124 124),(R (R Z5856 u114 114) u115 115),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3568,(R Z6692 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R Z7024 u111 111),(R u1 Z44 1)⟩,⟨Z884,Z4859,Z884,Z884⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5396,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2635 u52 52),(R Z6132 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4077 u78 78),(R Z7269 u111 111),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z4950 u78 78) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5563 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z6358 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,(R Z4305 u124 124),(R (R Z7763 u28 28) u111 111),Z512⟩,⟨Z1372,(R (R (R Z5045 u78 78) u114 114) u124 124),Z1372,Z1372⟩,⟨Z2187,(R Z5798 u117 117),Z2187,Z2187⟩,⟨Z3359,(R Z6536 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z644,Z4670,Z644,Z644⟩,⟨(R u96 Z1583 96),(R Z5302 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 Z2382 126),Z5954,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3633,(R Z6738 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,Z7088,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z4875,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5412 u117 117) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2831,(R Z6192 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4106 u78 78) u117 117),(R Z7448 u28 28),(R u71 Z362 71)⟩,⟨(R Z1177 u88 88),(R Z4972 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2046,Z5718,Z2046,Z2046⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6406 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R Z4362 u124 124),Z546,Z546⟩,⟨Z1393,Z5199,Z1393,Z1393⟩,⟨Z2225,(R Z5816 u124 124),Z2225,Z2225⟩,⟨Z3425,Z6576,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4736 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5322 u115 115),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2417,(R Z5988 u88 88),Z2417,Z2417⟩,⟨Z3675,(R Z6783 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,Z7146,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z4897 u115 115),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5476 u115 115),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2877 u115 115) u117 117),(R Z6252 u88 88),(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4231 u114 114),Z7614,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5013 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),(R Z5756 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3231,Z6448,Z3231,Z3231⟩⟩,⟨⟨Z574,(R Z4535 u115 115),Z574,Z574⟩,⟨Z1458,Z5228,Z1458,Z1458⟩,⟨Z2255,(R (R Z5835 u120 120) u124 124),Z2255,Z2255⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩,⟨⟨Z765,Z4776,Z765,Z765⟩,⟨(R u65 Z1704 65),Z5363,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6026,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3725,Z6858,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38408 ok38408)
