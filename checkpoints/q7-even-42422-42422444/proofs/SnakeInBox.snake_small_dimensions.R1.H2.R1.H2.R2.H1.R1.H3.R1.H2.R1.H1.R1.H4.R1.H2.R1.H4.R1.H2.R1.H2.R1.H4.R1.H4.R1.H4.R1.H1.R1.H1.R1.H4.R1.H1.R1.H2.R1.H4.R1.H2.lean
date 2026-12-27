import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s24998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053928081825431563) (lf 57349) (lf 57349)) (node (lf 3422904355) (lf 8855464070661142249516) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 9371972933313251541088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826438324327)) (node (node (lf 1155211) (lf 1026937269984591883) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 9150566944242804670516) (lf 11745468587) (lf 11745468587)) (node (lf 6107586579) (lf 7969885229540465754124) (lf 6107586579) (lf 6107586579)) (lf 8121147495)) (node (node (lf 3422773267) (lf 8412580074508629049372) (lf 3422773267) (lf 3422773267)) (node (lf 11289650596080848748562) (lf 8855392024062220468288) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53332690034775) (lf 8191291225207982391364) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 9150395803058917769260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341551) (lf 131956831289446) (lf 17114341551) (lf 17114341551)) (lf 61029942616135) (lf 3490135))) (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 8043600170231632674868) (lf 11611185315) (lf 11611185315)) (node (lf 1062970472298791108) (lf 9150666050922397696102) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140203773485231)) (node (node (lf 11611119757) (lf 1117015861950873696) (lf 11611119757) (lf 11611119757)) (node (lf 95119232770189) (lf 8855491096656953032756) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 828753601639006240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693419988264484952)) (node (node (lf 14295408787) (lf 8043735265026314502172) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 9150593972437638709312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1144036915530023070) (lf 3326241)) (node (node (lf 720662262378037388) (lf 8043645201829859950636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 9150566961834990714964) (lf 5033746499) (lf 5033746499)) (lf 9076870067985174806694) (lf 3457381))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9371810779537410097204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 1103512765488545886) (lf 7449862223) (lf 7449862223)) (lf 132507192074449)) (node (node (lf 1695879) (lf 8043555121041219354652) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956297302) (lf 891813892429758502) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1720444884563640414)) (node (node (lf 10256777031044682629126) (lf 8855419025868775440412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 126458065109076) (lf 136902151184567) (lf 136902151184567)) (lf 1013431976446263456) (lf 3309875)) (node (node (lf 1302683) (lf 136350985551916) (lf 1302683) (lf 1302683)) (node (lf 1459221259480481796) (lf 9372062998708729348180) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1117024664621465828) (lf 3506545))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 8855392017465150701620) (lf 11879620745) (lf 11879620745)) (node (lf 12396716473473078771728) (lf 7969687071156861091852) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007267)) (node (node (lf 9731940489) (lf 8633886960198017777692) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 116561118134336) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 972885284000301124) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 14563942537) (lf 9150638988642703196188) (lf 14563942537) (lf 14563942537)) (node (lf 1400987) (lf 128657491050586) (lf 1400987) (lf 1400987)) (lf 15772442787) (lf 3162443)) (node (node (lf 12953329823) (lf 1116987273641639980) (lf 12953329823) (lf 12953329823)) (node (lf 126457663250566) (lf 9150593986731289870426) (lf 126457663250566) (lf 126457663250566)) (lf 16175177963) (lf 3359103)))) (node (node (node (node (lf 548869) (lf 1144000075715018763) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 8855473077860397006892) (lf 15235063971) (lf 15235063971)) (node (lf 14832722117) (lf 9150639026026098540640) (lf 14832722117) (lf 14832722117)) (lf 132507192090855)) (node (node (lf 1155085) (lf 1144030862645379156) (lf 1155085) (lf 1155085)) (node (lf 15771984035) (lf 8634085131775761973300) (lf 15771984035) (lf 15771984035)) (node (lf 14698569923) (lf 8191075026037589147668) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1008911876090413120) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 8560262142076933308496) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 2214830107) (lf 7822239236948668891180) (lf 2214830107) (lf 2214830107)) (node (lf 2089143) (lf 136355146301546) (lf 2089143) (lf 2089143)) (lf 131407277777123) (lf 3391835))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 9150404814656219037748) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970471896088716) (lf 9372063010803357253738) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 8855513644349823500462)) (node (node (lf 647179) (lf 1117021358502264843) (lf 647179) (lf 647179)) (node (lf 792728653582860428) (lf 9372026952319524274228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 7969876233336327274528) (lf 52232775720983) (lf 52232775720983)) (lf 136905775456473)) (node (node (lf 12147990677) (lf 8634031075386093895708) (lf 12147990677) (lf 12147990677)) (node (lf 1396180759362289702) (lf 9371972915721065496640) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 53332689952801) (lf 3162407)) (node (node (lf 990879889489035404) (lf 8633941012189639344172) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 8634085149367948017748) (lf 14161584323) (lf 14161584323)) (lf 66528037642343) (lf 3359083))) (node (node (node (lf 11074084997) (lf 100064618528822) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 123157382692916) (lf 12282290339) (lf 12282290339)) (node (lf 16040730831) (lf 8191102041038283653128) (lf 16040730831) (lf 16040730831)) (lf 1085498367919587536)) (node (node (lf 7600842271574581133446) (lf 8633850931400998748188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433767) (lf 8634031089679745056822) (lf 1433767) (lf 1433767)) (node (lf 16711950553) (lf 999900283486847014) (lf 16711950553) (lf 16711950553)) (lf 140204310388959)) (node (node (lf 10805764245) (lf 8486511165991677591580) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 139652204838996) (lf 12953526453) (lf 12953526453)) (lf 7181475939) (lf 3424567)) (node (node (lf 1826975) (lf 8265096202707324796972) (lf 1826975) (lf 1826975)) (node (lf 15369674949) (lf 1053965465221333078) (lf 15369674949) (lf 15369674949)) (lf 1630363545429098570) (lf 3506547))) (node (node (node (lf 1122313) (lf 15301959780) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 1008905279020646452) (lf 12416589961) (lf 12416589961)) (node (lf 16174948559) (lf 8191075021639542636556) (lf 16174948559) (lf 16174948559)) (lf 2023635)) (node (node (lf 10805715081) (lf 7084369465202851627036) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 125357211287616) (lf 106114751766673) (lf 106114751766673)) (node (lf 990912328639266970) (lf 1071965575314260038) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178761)) (node (node (lf 972878685320429716) (lf 9372062967922403770396) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 532525) (lf 125359358771296) (lf 532525) (lf 532525)) (lf 1603338648727339076) (lf 3211601)) (node (node (lf 15100813469) (lf 8634058105779951190060) (lf 15100813469) (lf 15100813469)) (node (lf 58829979607107) (lf 9371972930014716657754) (lf 58829979607107) (lf 58829979607107)) (lf 16175177957) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 864785695515344940) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9371999926323713490988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906463885) (lf 9150621013826612281444) (lf 15906463885) (lf 15906463885)) (lf 140203907735783)) (node (node (lf 9887652997286160605194) (lf 136348502523990) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288703019) (lf 8486529193584326639668) (lf 3288703019) (lf 3288703019)) (node (lf 48933972254741) (lf 828753600967917590) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8265123235300205346880) (lf 1466531) (lf 1466531)) (lf 123710025195679) (lf 3277079)) (node (node (lf 2214830101) (lf 8412535047308448284716) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (lf 135805324288199) (lf 3318163))) (node (node (node (lf 1597603) (lf 1008905279020367883) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 864790090273521716) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 1103500666699710496) (lf 5436465223) (lf 5436465223)) (lf 1974385)) (node (node (lf 1302673) (lf 1144050653854679160) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 864791189785149494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 7969759141945038684196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521802424)) (node (node (lf 14295670933) (lf 981870486714236956) (lf 14295670933) (lf 14295670933)) (node (lf 12282290327) (lf 9150639008433912496192) (lf 12282290327) (lf 12282290327)) (lf 1585320401054597152) (lf 3326247)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8486529211176512684116) (lf 15235342531) (lf 15235342531)) (lf 15638257893) (lf 3506539))) (node (node (node (lf 13221601413) (lf 981890280943468608) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 1044936277747367944) (lf 14966972615) (lf 14966972615)) (lf 1085497268139327664)) (node (node (lf 3288473613) (lf 7084360458003596869660) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1080963973643943990) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 7969786166841337839658) (lf 52232909840411) (lf 52232909840411)) (lf 140204243271902)) (node (node (lf 14563942551) (lf 9371954881531346681884) (lf 14563942551) (lf 14563942551)) (node (lf 16711622837) (lf 15435874390) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3195205)) (node (node (lf 53328528777233) (lf 9150539918246993887276) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276495052932) (lf 1053967664244621398) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13355938164155175485482) (lf 3424633))) (node (node (node (lf 145136138895364) (lf 16107233392) (lf 145136138895364) (lf 145136138895364)) (node (lf 828759099600830600) (lf 1080962874132316212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174948497) (lf 7969759128750899150860) (lf 16174948497) (lf 16174948497)) (lf 1728691)) (node (node (lf 14027071633) (lf 8412535038512355262492) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 136352327729216) (lf 16174817457) (lf 16174817457)) (node (lf 14832853149) (lf 999913478834339920) (lf 14832853149) (lf 14832853149)) (lf 3293449)) (node (node (lf 1269787) (lf 7822230229749414133804) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 136354475212896) (lf 368669) (lf 368669)) (lf 128108474179749) (lf 3342673)) (node (node (lf 12953329809) (lf 8412724198492798189612) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 9150639022727563657306) (lf 14698537163) (lf 14698537163)) (lf 15906676909) (lf 810733703893778460)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 7084369478396991160372) (lf 55528357404677) (lf 55528357404677)) (node (lf 14832771213) (lf 9372026978707803340900) (lf 14832771213) (lf 14832771213)) (lf 140203773485287)) (node (node (lf 11611021453) (lf 1117012563415990362) (lf 11611021453) (lf 11611021453)) (node (lf 3288703013) (lf 9371972909123995729972) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530437) (lf 1071957876451164182) (lf 119311307530437) (lf 119311307530437)) (lf 17114783975)) (node (node (lf 46732801122309) (lf 128653330300956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 9150566950839874437184) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708908190) (lf 3293467)) (node (node (lf 86322065875085) (lf 9371765739143089799212) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 1080980466318360660) (lf 106115221553312) (lf 106115221553312)) (lf 9076870068535266394278) (lf 3514795))) (node (node (node (lf 1409359877) (lf 1080962874132037639) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8486367063997741006900) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989323) (lf 134705745166440) (lf 6375989323) (lf 6375989323)) (lf 1657386792662138960)) (node (node (lf 1433739) (lf 7084324429206577840156) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 12214517814) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 828759099599880230) (lf 66526426882133) (lf 66526426882133)) (lf 2007261)) (node (node (lf 117110136283269) (lf 1116978477548617756) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 9372062987713613070400) (lf 12416639157) (lf 12416639157)) (lf 123709890961617) (lf 3211569)) (node (node (lf 10805829783) (lf 125355869110316) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 9371981933915436531796) (lf 1613893) (lf 1613893)) (lf 136905372803301) (lf 3408241))) (node (node (node (lf 73735) (lf 704519) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192783) (lf 7231817308207136849932) (lf 62128917192783) (lf 62128917192783)) (lf 811091)) (node (node (lf 5435957257) (lf 8043591149838238384156) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 9371954895824997842998) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 999900284157935664) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227907)) (node (node (lf 12416360585) (lf 8634112140179386712092) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 17046683734) (lf 16711688377) (lf 16711688377)) (lf 15772475619) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 1026915279752052780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 1144050653250650198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071986469458690218) (lf 3539321))) (node (node (node (lf 106507) (lf 17046757502) (lf 106507) (lf 106507)) (node (lf 1044936280432214152) (lf 8412697181293080428596) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 972878683977744396) (lf 5839167571) (lf 5839167571)) (lf 2007253)) (node (node (lf 1812111379) (lf 7822284264148849655836) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 1810645) (lf 1071975470918910040) (lf 1810645) (lf 1810645)) (lf 3244301)) (node (node (lf 10537361555) (lf 8412526040109193527340) (lf 10537361555) (lf 10537361555)) (node (lf 2089153) (lf 131956697071716) (lf 2089153) (lf 2089153)) (lf 9003056068993060733092) (lf 3473749)) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 15772377291) (lf 9372063002007264231514) (lf 15772377291) (lf 15772377291)) (lf 69826572574827) (lf 10469212171))))) (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 14027415749) (lf 8855473106447699329120) (lf 14027415749) (lf 14027415749)) (lf 69826438324303)) (node (node (lf 1269899) (lf 1053958870097805396) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 9371927873127721943092) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 7969930265536739541004) (lf 14698586323) (lf 14698586323)) (lf 8121147479)) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 9150539929242110165056) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701915) (lf 8191327254005001420868) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 1286173) (lf 9371756731943835041836) (lf 1286173) (lf 1286173)) (node (lf 17114341535) (lf 136354877866086) (lf 17114341535) (lf 17114341535)) (lf 57731273252903) (lf 3178841))) (node (node (node (lf 1335431) (lf 864790088797028359) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 8264961099116549947444) (lf 12148056227) (lf 12148056227)) (node (lf 990906280788394124) (lf 9372063008604333998182) (lf 990906280788394124) (lf 990906280788394124)) (lf 140203773452495)) (node (node (lf 6346382602072256233604) (lf 1144037459715145824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 7674593220167616217120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 206716307161192)) (node (node (lf 99516339626131) (lf 8265096193911231774748) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 8634103152771341254720) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843297) (lf 3195173)) (node (node (lf 990879889489084564) (lf 8265006130714777223212) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5570650179) (lf 9371927890719907987540) (lf 5570650179) (lf 5570650179)) (lf 1908841) (lf 3506533))) (node (node (node (lf 4630618117) (lf 1144013270459334708) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137507) (lf 116560312827956) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 5682227753418909384712) (lf 14027448523) (lf 14027448523)) (lf 132507191877809)) (node (node (lf 1433759) (lf 8264916049926136627228) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 909828290939273254) (lf 136904298930389) (lf 136904298930389)) (lf 210015244697710)) (node (node (lf 10256777044239291965446) (lf 9150566931048665137180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515703) (lf 128657088397396) (lf 1515703) (lf 1515703)) (lf 1013430876934635680) (lf 3391797)) (node (node (lf 14966579355) (lf 139649520484396) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 1026940568519524438) (lf 14295802051) (lf 14295802051)) (lf 1925227) (lf 3359091))) (node (node (node (lf 1237127) (lf 15033171979) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 9150539922645040398388) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771728) (lf 8191048000041778364428) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007251)) (node (node (lf 10805715085) (lf 8855247889082935050268) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 12885606464) (lf 132504104607919) (lf 132504104607919)) (node (lf 999920078253867210) (lf 936857586492899398) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 14564139169) (lf 9371999917527620468764) (lf 14564139169) (lf 14564139169)) (node (lf 12013887643) (lf 131956025983066) (lf 12013887643) (lf 12013887643)) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 123708011454623) (lf 1144008871808516140) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 9371954915616207143002) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726117) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 810742494416699399) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 15906463941) (lf 9371999954911015813216) (lf 15906463941) (lf 15906463941)) (lf 140203907735787)) (node (node (lf 80999653353768227677749252) (lf 1144030862041055243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 8855446060660679245876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 8523800631)) (node (node (lf 10403111059) (lf 9371810766343270563868) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 1026926274868330560) (lf 1499315) (lf 1499315)) (node (lf 69825364451407) (lf 8560289168072744091736) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 15944730714125) (lf 819749695953223724) (lf 15944730714125) (lf 15944730714125)) (node (lf 2089135) (lf 139653681234026) (lf 2089135) (lf 2089135)) (lf 128108608643271) (lf 3440987))) (node (node (node (lf 1597579) (lf 954862082686615563) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 9371765743541136310324) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472298741900) (lf 9372063014101892137072) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 9372026984762365821102)) (node (node (lf 81605370723245044590002182) (lf 1144042957273284714) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 9372062981116543303732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 8191237162221244547104) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 14295474325) (lf 8855392004271011168284) (lf 14295474325) (lf 14295474325)) (node (lf 1396180759362289686) (lf 8855473088855513284672) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 53332287299617) (lf 3211559)) (node (node (lf 2214846491) (lf 8855301941074556616748) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8855446078252865290324) (lf 15235326147) (lf 15235326147)) (lf 66528037642341) (lf 3391851))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 125356405981236) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 7969786148149640167432) (lf 13893198023) (lf 13893198023)) (lf 1085498367919587504)) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 981884780365398070) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 1044936279760633894) (lf 136354476007636) (lf 136354476007636)) (lf 17114783983)) (node (node (lf 10134659209) (lf 8634085118581622439964) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 14630469718) (lf 12953526453) (lf 12953526453)) (lf 7181492323) (lf 3522871)) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 1080987063388209238) (lf 14295801989) (lf 14295801989)) (lf 1630363545429098538) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 15436144742) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637881009) (lf 1026919677798563892) (lf 15637881009) (lf 15637881009)) (node (lf 132506252353743) (lf 7969732107153134878732) (lf 132506252353743) (lf 132506252353743)) (lf 2023603)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305051) (lf 972888582535184458) (lf 15101305051) (lf 15101305051)) (lf 3211529)) (node (node (lf 972878684649324680) (lf 6715425585324827770924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 532509) (lf 126458870415456) (lf 532509) (lf 532509)) (lf 1603338648727339044) (lf 3244369)) (node (node (lf 106113677893777) (lf 8855419034664868462636) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175256455500754599946) (lf 9150621008329054142554) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1974509) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 11543830572) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 14832771269) (lf 9150639028225121796196) (lf 14832771269) (lf 14832771269)) (lf 132507192058063)) (node (node (lf 9731940485) (lf 139647037456470) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131661) (lf 8634103146174271488052) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 8191102048734865047574) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 17114800375)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 8412697187890150195264) (lf 1466515) (lf 1466515)) (lf 140202833862863) (lf 3162395)) (node (node (lf 2214830093) (lf 8633895976193365557292) (lf 2214830093) (lf 2214830093)) (node (lf 4362477601) (lf 981901273039814740) (lf 4362477601) (lf 4362477601)) (lf 131407143526599) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8043645206227906461748) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 1103500666968145956) (lf 6376005711) (lf 6376005711)) (lf 62129856913489)) (node (node (lf 1433745) (lf 1144050653250650123) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8412580088802280210486) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 7969786163542802956324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9187586568371679461560)) (node (node (lf 99516339626117) (lf 1026906483659030556) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577388695) (lf 9371999937318829768768) (lf 16577388695) (lf 16577388695)) (lf 123710025212113) (lf 3162411)) (node (node (lf 6375596059) (lf 11543429164) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8634103163766457532500) (lf 14161633475) (lf 14161633475)) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1116998269764829248) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 136351522422836) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 1071957875511640072) (lf 16040714439) (lf 16040714439)) (lf 974947)) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 1116992771199778870) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558297154224275530) (lf 972878685991010346) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162371)) (node (node (lf 14563860617) (lf 8634103132980131954716) (lf 14563860617) (lf 14563860617)) (node (lf 16711622837) (lf 15704342614) (lf 16711622837) (lf 16711622837)) (lf 15772459235) (lf 3227973)) (node (node (lf 53330676293661) (lf 9371900847131911159852) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1080990361923141718) (lf 1630279) (lf 1630279)) (lf 131407546245291) (lf 3449251))) (node (node (node (lf 145136608681990) (lf 16107266160) (lf 145136608681990) (lf 145136608681990)) (node (lf 1044936280432230564) (lf 1116991671688151092) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 132506252353681) (lf 7674638245168773726220) (lf 132506252353681) (lf 132506252353681)) (lf 1108019663920054450)) (node (node (lf 14027202705) (lf 8633895967397272535068) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 139650862661696) (lf 16174686353) (lf 16174686353)) (node (lf 15101305045) (lf 1071971072872398928) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 10404098780955983101962) (lf 810742496698466348) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581239) (lf 139653010145376) (lf 1581239) (lf 1581239)) (lf 130307497435301) (lf 3375445)) (node (node (lf 15101075617) (lf 8486511174787770613804) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 9371999951612480929882) (lf 15772278987) (lf 15772278987)) (lf 1941677) (lf 810733698323546123)))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 100067638165556) (lf 55528894275589) (lf 55528894275589)) (node (lf 15906513037) (lf 9372063007504822370404) (lf 15906513037) (lf 15906513037)) (lf 131407411994831)) (node (node (lf 95118293049477) (lf 1144034161180262490) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 828753601236353050) (lf 119311307415701) (lf 119311307415701)) (lf 17114783927)) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 9371927879724791709760) (lf 99517816152213) (lf 99517816152213)) (lf 1144037465621479582) (lf 3178785)) (node (node (lf 121506572230805) (lf 105564659515436) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1117009263874195540) (lf 1597507) (lf 1597507)) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 2483101701) (lf 1080962874132037643) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8633941016587685855284) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731147) (lf 1103500669920936016) (lf 7449731147) (lf 7449731147)) (lf 1657386792662138928)) (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 7969786164642314584102) (lf 66526963769431) (lf 66526963769431)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 8265123215508996046876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 14227783764) (lf 12416639157) (lf 12416639157)) (lf 1013431976714764496) (lf 3244337)) (node (node (lf 1319071) (lf 126455380754476) (lf 1319071) (lf 1319071)) (node (lf 55531042021443) (lf 8855491114249139077204) (lf 55531042021443) (lf 55531042021443)) (lf 16175145189) (lf 3441009))) (node (node (node (lf 188423) (lf 1106006) (lf 188423) (lf 188423)) (node (lf 15637815463) (lf 8412670159695316156468) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192721) (lf 7305604284502109274124) (lf 62128917192721) (lf 62128917192721)) (lf 811059)) (node (node (lf 3288604689) (lf 8264952078723155656732) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 8634103147273783115830) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610379350171) (lf 1071957878195994672) (lf 122610379350171) (lf 122610379350171)) (lf 3260675)) (node (node (lf 14563844233) (lf 8855473069064303984668) (lf 14563844233) (lf 14563844233)) (node (lf 2039993) (lf 123159932829786) (lf 2039993) (lf 2039993)) (lf 15504007363) (lf 3260743)) (node (node (lf 10625756967207516225552) (lf 1035922479141011500) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 8412724223781565628506) (lf 127007486173379) (lf 127007486173379)) (lf 1071986469458493610) (lf 3187075))) (node (node (node (lf 221195) (lf 17046790270) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8486484157588052852788) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 999900281742016524) (lf 6107603027) (lf 6107603027)) (lf 2007221)) (node (node (lf 3422724115) (lf 864776896133988380) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 8412670166292385923136) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 1044957171689521246) (lf 14832803997) (lf 14832803997)) (lf 3260685)) (node (node (lf 14698127515) (lf 8486313016404165951532) (lf 14698127515) (lf 14698127515)) (node (lf 12953510063) (lf 136354743648356) (lf 12953510063) (lf 12953510063)) (lf 9003074083391570215076) (lf 3490133)) (node (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 8634103170363527299168) (lf 120410416439491) (lf 120410416439491)) (lf 62129856929839) (lf 954848888546885643))))) (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 9371972904725949218860) (lf 11476967587) (lf 11476967587)) (node (lf 14832771275) (lf 9371981940512506298464) (lf 14832771275) (lf 14832771275)) (lf 69826438324271)) (node (node (lf 1400971) (lf 1053958868151468043) (lf 1400971) (lf 1400971)) (node (lf 15772000427) (lf 8412724202890844700724) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 8781623033578455236620) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 10403094675) (lf 8633941003393546321948) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 9371900858127027437632) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 8781587038866296668234) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 18143888236565) (lf 7084369473998944649260) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499311) (lf 139653412798566) (lf 1499311) (lf 1499311)) (lf 61029808136231) (lf 3277145))) (node (node (node (lf 1597575) (lf 864790093561856052) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 8412535051706494795828) (lf 15369281699) (lf 15369281699)) (node (lf 1062963874826322060) (lf 9150666053121420951658) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 9372026984762366017742)) (node (node (lf 139275) (lf 1117019160485757030) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 9371999930721760002100) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 1071957877122252832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 206716307161176)) (node (node (lf 117110136283283) (lf 8412670146501176623132) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 8855464081656258527296) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 53332690018385) (lf 3227941)) (node (node (lf 990879889489084556) (lf 8412580083304722071596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 8412724220483030745172) (lf 13356277955) (lf 13356277955)) (lf 62129454243941) (lf 3359079))) (node (node (node (lf 4630814725) (lf 1144013269854748683) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 12080300084) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 7969624018563054534664) (lf 14027448519) (lf 14027448519)) (lf 132507057856721)) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 1433771) (lf 136351656640566) (lf 1433771) (lf 1433771)) (node (lf 15101272277) (lf 936849888703545382) (lf 15101272277) (lf 15101272277)) (lf 210015244697694)) (node (node (lf 12282159251) (lf 9371927859933582409756) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 131955623329876) (lf 16711622839) (lf 16711622839)) (lf 1859683) (lf 3473717)) (node (node (lf 1302679) (lf 954857684774584364) (lf 1302679) (lf 1302679)) (node (lf 15369543875) (lf 1117012562409111638) (lf 15369543875) (lf 15369543875)) (lf 61030076801099) (lf 3391859))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1368199) (lf 1368199)) (node (lf 15637880997) (lf 9371900851529957670964) (lf 15637880997) (lf 15637880997)) (node (lf 1513271053890756624) (lf 8559982881516640485388) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2007219)) (node (node (lf 11879456909) (lf 9150395794262824747036) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867162) (lf 972886383511928902) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 828750302433935496) (lf 9150666010240467468316) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11946770586) (lf 136354072559706) (lf 11946770586) (lf 11946770586)) (lf 1876069) (lf 3244363)) (node (node (lf 10805813393) (lf 8265123224305089069100) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 8634103167064992415834) (lf 1663051) (lf 1663051)) (lf 1941739) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 810742499986800684) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 9371981911925203976236) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 9372026976508780085344) (lf 13624713357) (lf 13624713357)) (lf 132507192090831)) (node (node (lf 9887580933094851559428) (lf 119855827861590) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1417261) (lf 9150593965840568942644) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 972878684514615316) (lf 981901281160872082) (lf 981901281160872082)) (lf 7986798679)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1035933474257289280) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195727) (lf 8781650096957661364312) (lf 123710025195727) (lf 123710025195727)) (lf 3162391)) (node (node (lf 1946378261) (lf 8043600165833586163756) (lf 1946378261) (lf 1946378261)) (node (lf 2089119) (lf 136355548954736) (lf 2089119) (lf 2089119)) (lf 135805726957799) (lf 3473755))) (node (node (node (lf 1335443) (lf 98965106901044) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 1103500665089097736) (lf 1695823) (lf 1695823)) (lf 9372026984762097385646)) (node (node (lf 1187979) (lf 1144042956669141003) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 105565330604086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 47834326425623) (lf 8560262115688654241824) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521933528)) (node (node (lf 12147925125) (lf 9150539909450900865052) (lf 12147925125) (lf 12147925125)) (node (lf 12282388647) (lf 9150620994035402981440) (lf 12282388647) (lf 12282388647)) (lf 1585320401457315920) (lf 3227943)) (node (node (lf 2214846487) (lf 9150449846254446313516) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 9150593983432754987092) (lf 13624729795) (lf 13624729795)) (lf 132506789404901) (lf 3441003))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 126455917625396) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 972878683709308936) (lf 14966972619) (lf 14966972619)) (lf 1085498367919390896)) (node (node (lf 1140957193) (lf 9371720694350722990108) (lf 1140957193) (lf 1140957193)) (node (lf 1958063) (lf 1026920777310191670) (lf 1958063) (lf 1958063)) (node (lf 1794139) (lf 1071957877524906022) (lf 1794139) (lf 1794139)) (lf 17114783967)) (node (node (lf 14563860629) (lf 8855446047466539712540) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184565) (lf 15033172054) (lf 136902151184565) (lf 136902151184565)) (lf 6913024067) (lf 3350935)) (node (node (lf 53328528793629) (lf 8634031084182186917932) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543813) (lf 1117015860944044118) (lf 15369543813) (lf 15369543813)) (lf 1630363545428901930) (lf 3375481))) (node (node (node (lf 1188959098322862084) (lf 15435874315) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815433) (lf 1035926877187522612) (lf 15637815433) (lf 15637815433)) (node (lf 16175079633) (lf 828753600296828940) (lf 16175079633) (lf 16175079633)) (lf 1859795)) (node (node (lf 14026940553) (lf 7822239228152575868956) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 128655746220096) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853205) (lf 999910180299456586) (lf 14832853205) (lf 14832853205)) (lf 3227913)) (node (node (lf 972878685320429704) (lf 7084360466799689891884) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 434221) (lf 128657893703776) (lf 434221) (lf 434221)) (lf 1603336999258325028) (lf 3260753)) (node (node (lf 123705863938193) (lf 9150566939844758159404) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175328513094792527882) (lf 9371981937213971415130) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16175177901) (lf 774704906874748956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 9372026947921477763116) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906513093) (lf 9371999957110039068772) (lf 15906513093) (lf 15906513093)) (lf 140203907735759)) (node (node (lf 95118293082253) (lf 1053962168632688730) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020251173) (lf 8855464075059188760628) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522515988) (lf 972878684648833046) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16712130791)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 8634058116775067467840) (lf 1482805) (lf 1482805)) (lf 140202699612367) (lf 3244315)) (node (node (lf 88521223397525) (lf 8855256905078282829868) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526449) (lf 1026937269984608340) (lf 12953526449) (lf 12953526449)) (lf 135805726941383) (lf 3440993))) (node (node (node (lf 1089541) (lf 1026919680415924276) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 8265006135112823734324) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 134702523793446) (lf 7449747535) (lf 7449747535)) (lf 62129856716849)) (node (node (lf 1695889) (lf 6641602571436743295004) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 8633941017687197483062) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 972878685588357156) (lf 1777753) (lf 1777753)) (lf 1121530463204868280)) (node (node (lf 117108525670533) (lf 1035913683047989276) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 9150666030031676768320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025179345) (lf 3195179)) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8855464092651374805076) (lf 15235375299) (lf 15235375299)) (lf 16175145191) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1116998270033264704) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 139650057355316) (lf 15637733541) (lf 15637733541)) (node (lf 16040845519) (lf 8560262102494514708488) (lf 16040845519) (lf 16040845519)) (lf 974931)) (node (node (lf 2214731785) (lf 7822230220953321111580) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 8634085132875273601078) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 1071957877793341482) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3187075)) (node (node (lf 10805747849) (lf 8855464061865049227292) (lf 10805747849) (lf 10805747849)) (node (lf 1581241) (lf 16107044950) (lf 1581241) (lf 1581241)) (lf 15369789635) (lf 3162439)) (node (node (lf 10625612834976808796176) (lf 981879282807259180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027664488512300269574) (lf 1144040757645852758) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407411765419) (lf 3473785))) (node (node (node (lf 1122437) (lf 16644104312) (lf 1122437) (lf 1122437)) (node (lf 1044936279761125512) (lf 1144013269855027252) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1080987069898670224) (lf 7969786150348663422988) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2040053)) (node (node (lf 7674638256168252833928) (lf 8855256896282189807644) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 954868679890862144) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843421) (lf 999917876880851032) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 8043591158634331406380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581231) (lf 126459138850916) (lf 1581231) (lf 1581231)) (lf 9003074085041039229124) (lf 3391829)) (node (node (lf 123708011454609) (lf 8634085127377715462188) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 9150666044325327929434) (lf 14698504387) (lf 14698504387)) (lf 1957999) (lf 864776899422322716)))) (node (node (node (node (lf 1335429) (lf 981879285827190828) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7822239241346715402292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832672909) (lf 9150639029324633423974) (lf 14832672909) (lf 14832672909)) (lf 131407411994799)) (node (node (lf 10537246853) (lf 1144034160575987723) (lf 10537246853) (lf 10537246853)) (node (lf 3288702989) (lf 9150620987438333214772) (lf 3288702989) (lf 3288702989)) (node (lf 121510330671253) (lf 8191102050933888303130) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 10537312403) (lf 136349911810076) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319140) (lf 8412724209487914467392) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9371954918371161129118) (lf 3244321)) (node (node (lf 88521223348365) (lf 7822284272944942678060) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8412697198885266473044) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3391845))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 8855301945472603127860) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 1103503968992739416) (lf 6375989319) (lf 6375989319)) (lf 1657386792661942320)) (node (node (lf 1302663) (lf 7822194192156302082076) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 8191147093527231856678) (lf 66526963769429) (lf 66526963769429)) (lf 16376496348)) (node (node (lf 1237015) (lf 8412697168098940895260) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 123159530176596) (lf 12953526455) (lf 12953526455)) (lf 1013431976714764448) (lf 3309873)) (node (node (lf 14966595743) (lf 128654404042796) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 9150639019429028773972) (lf 55531042021381) (lf 55531042021381)) (lf 16712016101) (lf 3457393))) (node (node (node (lf 319495) (lf 704523) (lf 319495) (lf 319495)) (node (lf 15637880999) (lf 8486457135990288580660) (lf 15637880999) (lf 15637880999)) (node (lf 1513262256791076880) (lf 7453178237092054122508) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1666396739890462770)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 8855491097756464660534) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066955) (lf 7969885249331675054128) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 14564139157) (lf 9371981903129110954012) (lf 14564139157) (lf 14564139157)) (node (lf 1466539) (lf 125358956118106) (lf 1466539) (lf 1466539)) (lf 15504007331) (lf 3293511)) (node (node (lf 10805829789) (lf 1053936877918928940) (lf 10805829789) (lf 10805829789)) (node (lf 113263053914246) (lf 8634085152666482901082) (lf 113263053914246) (lf 113263053914246)) (lf 1062978719843958954) (lf 3219847))) (node (node (node (lf 352267) (lf 116557292945492) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 8634058110177997701172) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 1044936278015803404) (lf 6107619411) (lf 6107619411)) (lf 2023543)) (node (node (lf 1812127763) (lf 8043645193033766928412) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 8486457142587358347328) (lf 3691405347) (lf 3691405347)) (node (lf 1810589) (lf 1071978769453793374) (lf 1810589) (lf 1810589)) (lf 3326221)) (node (node (lf 14698143899) (lf 8633886968994110799916) (lf 14698143899) (lf 14698143899)) (node (lf 12953510047) (lf 139653278580836) (lf 12953510047) (lf 12953510047)) (lf 9003074085041038983332) (lf 3359063)) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 8855464099248444571744) (lf 129206509461699) (lf 129206509461699)) (lf 69826572574823) (lf 85770967367708))))) (node (node (node (node (node (lf 286725) (lf 1144000076319801372) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8634112148975479734316) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 8855491120846208843872) (lf 14027415693) (lf 14027415693)) (lf 110621361578709332567638062)) (node (node (lf 1663115) (lf 1117009264881107028) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 8486511179185817124916) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 7674566191972782178324) (lf 14295916691) (lf 14295916691)) (lf 8523800679)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 981890277923536960) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 8560262138778398425162) (lf 69825498701855) (lf 69825498701855)) (lf 3326223)) (node (node (lf 18143888236557) (lf 100067101294636) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499295) (lf 131957099724906) (lf 1499295) (lf 1499295)) (lf 108203214782563847118798918) (lf 3359067))) (node (node (node (lf 1204363) (lf 12080701492) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 8633895980591412068404) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062970472298791052) (lf 9372026982006338224234) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 9372026984762366017710)) (node (node (lf 253969) (lf 1117021359509012586) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 9150666023434607001652) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 7674728328156437577760) (lf 52232775721031) (lf 52232775721031)) (lf 206716307046488)) (node (node (lf 10537312389) (lf 8486457122796149047324) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 9150611986836148224064) (lf 1499191) (lf 1499191)) (lf 53332690018337) (lf 3309861)) (node (node (lf 990878240020267148) (lf 8486367059599694495788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 8486511196778003169364) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 3457383))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 119858847760436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 828753600028393480) (lf 14966989007) (lf 14966989007)) (lf 132507057660081)) (node (node (lf 1695919) (lf 8486276978811053899804) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 139650191573046) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 972878685722574886) (lf 16711885013) (lf 16711885013)) (lf 210015244632158)) (node (node (lf 819742003734659206) (lf 8412724189696705167388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 136353669906516) (lf 16711622839) (lf 16711622839)) (lf 6913040483) (lf 3359031)) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1026943867054456918) (lf 125908377182403) (lf 125908377182403)) (lf 58830516477995) (lf 3424627))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (node (lf 15637717129) (lf 981883680853770292) (lf 15637717129) (lf 15637717129)) (node (lf 15101206735) (lf 8781343810401557757964) (lf 15101206735) (lf 15101206735)) (lf 2023651)) (node (node (lf 14026940557) (lf 9371756723147742019612) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 123158187999296) (lf 16174686381) (lf 16174686381)) (node (lf 999920078253801626) (lf 999907981276201030) (lf 999920078253801626) (lf 999920078253801626)) (lf 3383707)) (node (node (lf 972865490509791368) (lf 9372026939125384740892) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532533) (lf 139652607492186) (lf 532533) (lf 532533)) (lf 57731139018789) (lf 3178833)) (node (node (lf 12953329821) (lf 8412697176895033917484) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 8855464095949909688410) (lf 58829979639883) (lf 58829979639883)) (lf 15906726061) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 810742494416699403) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 9150638997438796218412) (lf 15235113123) (lf 15235113123)) (node (lf 14832722061) (lf 9372063005305799114848) (lf 14832722061) (lf 14832722061)) (lf 132507192090799)) (node (node (lf 9887652990688889487364) (lf 123154362794070) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 9371954894725486215220) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8191291198819703324692) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 12013756563) (lf 10469687324) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1116998268757917760) (lf 12282388627) (lf 12282388627)) (lf 140202833862875) (lf 3227927)) (node (node (lf 18143888187405) (lf 8264961094718503436332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019870683611294) (lf 139654083887216) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 131407277777095) (lf 3490139))) (node (node (node (lf 1597587) (lf 981883680853491723) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 7822284277342989189172) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1103466580496564236) (lf 5436465227) (lf 5436465227)) (lf 9372022478413690945710)) (node (node (lf 1187975) (lf 1117024658043895920) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 7822284278442500816950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 828753601907441700) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933496)) (node (node (lf 14295408773) (lf 9371900838335818137628) (lf 14295408773) (lf 14295408773)) (node (lf 12282388631) (lf 9371981922920320254016) (lf 12282388631) (lf 12282388631)) (lf 1585320401457315872) (lf 3309863)) (node (node (lf 6375612447) (lf 9371810775139363586092) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9371954912317672259668) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 3457387))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 999900281473581064) (lf 16040714443) (lf 16040714443)) (lf 1085498367650955440)) (node (node (lf 2214731789) (lf 6715425576528734748700) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1053942375477067830) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 8781650069469870669862) (lf 52232909905995) (lf 52232909905995)) (lf 17114718431)) (node (node (lf 10805764233) (lf 9150593952646429409308) (lf 10805764233) (lf 10805764233)) (node (lf 1515701) (lf 15301640278) (lf 1515701) (lf 1515701)) (lf 6913024035) (lf 3178821)) (node (node (lf 53330676293663) (lf 8855392013067104190508) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 1144037459110920278) (lf 125908377182341) (lf 125908377182341)) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 1188959098322862084) (lf 15704580202) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637880969) (lf 1053941275965440052) (lf 15637880969) (lf 15637880969)) (node (lf 15101206673) (lf 7969741114352389636108) (lf 15101206673) (lf 15101206673)) (lf 1859763)) (node (node (lf 11879587985) (lf 819740899860201500) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 131954281152576) (lf 12953460881) (lf 12953460881)) (node (lf 1810651) (lf 972891881070067792) (lf 1810651) (lf 1810651)) (lf 3260681)) (node (node (lf 972878685320413320) (lf 98967589650476) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 434205) (lf 131956428636256) (lf 434205) (lf 434205)) (lf 1603338648727093284) (lf 3293521)) (node (node (lf 123708011454621) (lf 9371927868729675431980) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198019) (lf 8855491117547673960538) (lf 13893198019) (lf 13893198019)) (lf 1941733) (lf 810733698323546119)))) (node (node (node (node (lf 1106053) (lf 954857684640038919) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 9372062976718496792620) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366541) (lf 9150666049822886068324) (lf 14027366541) (lf 14027366541)) (lf 140203907735727)) (node (node (lf 10537279629) (lf 1053962166686400523) (lf 10537279629) (lf 10537279629)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 999900282413105174) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130743)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 8855419045659984740416) (lf 3557072917) (lf 3557072917)) (lf 1144037465621479630) (lf 3277083)) (node (node (lf 88521223397517) (lf 9150404810258172526636) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953460897) (lf 1035944469373567060) (lf 12953460897) (lf 12953460897)) (lf 9076870068535266394310) (lf 3490145))) (node (node (node (lf 872488965) (lf 1053941275965161483) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8412580087702768582708) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 134704671424600) (lf 5302214727) (lf 5302214727)) (lf 62129454063665)) (node (node (lf 1302667) (lf 6715389547731715719196) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 828755801064947750) (lf 53332287348821) (lf 53332287348821)) (lf 2007277)) (node (node (lf 117110136348821) (lf 1053928081825906716) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 9372026958916594040896) (lf 106115288719541) (lf 106115288719541)) (lf 123710025113761) (lf 3244331)) (node (node (lf 10805829787) (lf 123156845821996) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 9371972926716181774420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016103) (lf 3375473))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 1712209) (lf 5682272791614206427148) (lf 1712209) (lf 1712209)) (lf 974899)) (node (node (lf 3288473609) (lf 810733700605444124) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8855446061760190873654) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224209946) (lf 972878686393663536) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195139)) (node (node (lf 14563942549) (lf 9371972895929856196636) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 16643981398) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 3211591)) (node (node (lf 10625756950164884652048) (lf 1008900880974135340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 1117021358502264918) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1071986469458690250) (lf 3506553))) (node (node (node (lf 1187977) (lf 16644137080) (lf 1187977) (lf 1187977)) (node (lf 1044936280432230536) (lf 8265123228703135580212) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 936849886958714892) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8043735284817523802176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101304989) (lf 1044953873154637912) (lf 15101304989) (lf 15101304989)) (lf 3195149)) (node (node (lf 10671595675) (lf 8264952087519248678956) (lf 10671595675) (lf 10671595675)) (node (lf 1581215) (lf 128658162139236) (lf 1581215) (lf 1581215)) (lf 9003074085041039229092) (lf 3424597)) (node (node (lf 8265006124671624773776) (lf 8855446056262632734764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15772246211) (lf 9372026973210245202010) (lf 15772246211) (lf 15772246211)) (lf 62129856929895) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 981879282806915083) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 819754093999734836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906414733) (lf 9371999958209550696550) (lf 15906414733) (lf 15906414733)) (lf 140203773485263)) (node (node (lf 11610988677) (lf 1053965465221333003) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292645) (lf 9371981916323250487348) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 999900282681540634) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2039929)) (node (node (lf 12147925139) (lf 139648446742556) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 8634085138372831739968) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1144037465621381278) (lf 3277089)) (node (node (lf 121506572181645) (lf 864785692227010604) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 8855419056655101018196) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266164902) (lf 3424613))) (node (node (node (lf 1409392645) (lf 1116991671687872523) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 9150449850652492824628) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1103509466550960216) (lf 7449731143) (lf 7449731143)) (lf 1657386792259289136)) (node (node (lf 1433735) (lf 774704903586414620) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 126456051843126) (lf 1450159) (lf 1450159)) (node (lf 1549291054346977364) (lf 882806693175001126) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2089087)) (node (node (lf 10256632915856606773254) (lf 8634058096983858167836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 125358553464916) (lf 12953526455) (lf 12953526455)) (lf 1013431976714698912) (lf 3277107)) (node (node (lf 10671579287) (lf 131952938975276) (lf 10671579287) (lf 10671579287)) (node (lf 1459212463387459588) (lf 9150666041026793046100) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16712081641) (lf 3482023))) (node (node (node (lf 581639) (lf 1138774) (lf 581639) (lf 581639)) (node (lf 15637733513) (lf 8634031088580233429044) (lf 15637733513) (lf 15637733513)) (node (lf 1513271052884099088) (lf 7674539165976971395084) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2023669)) (node (node (lf 5436219409) (lf 8486313007608072929308) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 9371999931821271629878) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 8781623053369664536624) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 12416458889) (lf 8855491083462813499420) (lf 12416458889) (lf 12416458889)) (node (lf 1466523) (lf 126458467762266) (lf 1466523) (lf 1466523)) (lf 15772442819) (lf 3342663)) (node (node (lf 123705863954589) (lf 1080958476085805100) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457193447558) (lf 8855446081551400173658) (lf 126457193447558) (lf 126457193447558)) (lf 1071985919098699946) (lf 3416479))) (node (node (node (lf 614411) (lf 1008922873824018516) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 1071957875780075532) (lf 6107586627) (lf 6107586627)) (lf 8523817079)) (node (node (lf 5570224147) (lf 8265006121918684200988) (lf 5570224147) (lf 5570224147)) (node (lf 3691405331) (lf 8634031095177303195712) (lf 3691405331) (lf 3691405331)) (node (lf 1826911) (lf 1071984267011932264) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 14698111123) (lf 8855247897879028072492) (lf 14698111123) (lf 14698111123)) (node (lf 17114341559) (lf 128658296356966) (lf 17114341559) (lf 17114341559)) (lf 1892455) (lf 3424599)) (node (node (lf 2886000675) (lf 8634103141776224976940) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 9150612004428334268512) (lf 129207314768067) (lf 129207314768067)) (lf 62129856897071) (lf 1026906486007955484))))))
set_option maxRecDepth 524288 in
private def p24998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb603f83ec87ab017c1ea43d980be0f620a0c05b0281050e02d8142827f016c09f43eb80fe0faa046c0790119024603c80908f531f4c3e3477f8fa61dfa3a4c7d30e911e7e3e9879e8db31f2c36c47258f961c92384c7cb0e111e663ed87de8da71f6c36947618fb61d823cbc7990f2d1e3e3cc878e8ef71e643bd47a78f7e1eba3d2c7bf0f4d1e863df87a08e7f1f8c39f47918fc61ea23b8c7e30f491d363a687708db71e4436d47858f221ed2393c7910e4d0c063d983008ea31ecc3c2471f8f661c7a36bc7dd0dad1d063ee87508e471f74391465d8f92197239fc7c30cb90c0639f83008db71d0418040158db6005236cc6d900291b5e36b80148da71b4c00a406b81aa01640354d4f81fa016c6da4d4589f6360238dc1ab0e350b0e04282c29a8319d46a04d2f80ce34ba698c0ed1a6115de33b8576864319ec19043238cf60c8a127c065049d0a2e042828a8d5b19d435644a18cf212820a3c063028d028e04080a28aeb19dc2ba457d8cee15f22bcc6770af115ee33b857a894b19e4252449f8cf2127a251c67909450c7e33d831e864b19ec192431d8cf60c72357c6750d5d1ace33a86b28d6319d43584111810604420c0c08303010f7e03383de87c3019c1f04d158cf6354a39cc3ad1a9d1cd60328d1483ab17bc35e406b83aa01aa38dc07b01f206140b946ff8abe00ca29bc7390e690b5629b8d44815702ac21985290dfe1f6c38d876703b60b5423043e380ce0f8a702c0f108e9380e0de851e9c03179c1564dff8a0a2752389c7db0e2537f6017801b07a137ee163862e848f017412340ab81be10cc0554df981e6111c06447078e0e023a170c2e101911c2e3d9870a9bef18d422f4df58eaa1ba236ec05900fe1b746f647578eae1d8e3ee876285db0bb40644db9815636e40a04401810e100210ec21d06ce0b5a6f9c4470a4137c601b808e9bdf1bb439b4331866209da6f6c42f00b20e841eb4deb8ece117a6f4c4710191379e02c81409a6b14a469a4de58dda1daa3efc6ff01551c1638282468f8b1f7c3e2865c9bc301646f04de381aa01ce02c80729bc300ec0354ddf80b236aa6eec059007a01b2387c70f0e291c0600a80ab0e021b5a6edc2c10c5d1d4e3e587528ebf1d343af47078e0e02aa69ac0ab08c634d437f4dd9858219220eacdc503a9375e37686f89bab11f428084d484fb01f413e42a38ee21d3437e404f81020394151804e9ba7079c0d14dd183e6150a36ac6d50ee11b8e371877a9b9f19fc3514dcd8fca1e263ef87888fa31f4c3e847818f021e643f547758fbe1dd26e5c5b50ca1372634485050d89371e2d38d2a8fc31f8c3f08d988e671f6c399472d8f961cb26e2c71d0ddb1f2c3764dc3874e10aa37bc7dd0ded36fe68e879a9b5f19746d7879a809f013c0514db78e561f7439a475d83de0e62397c05d1b7d1ca60d5818701560234383c6ff0fb61bd236fc5f914111b763af86d581561b7c383406f8e521cbc36a86dd0dd21d7403747038e0602aa037cdb700dd1d663e587589b831cbc3c8875c9b7f07fc1234dbd8dee1ce63ee87389b77110c064470f8f961c3a6dcc70f0f961c0a39ec6dd0e7936de00483d68e1b1f6c3864dab80d602ac6d586e88e2f1ecc38b4db19b621ca26dac1b1027d36ce3ed87288eab1f6c3aa47018fba1c026d8c7db0dd136be3f187c29a9b021c6a64dad8fca1eae3ef87aa8e0b1cbc05586dd0e0936ae3ed86fe9b53098c1cc47bd8fd218ec370c6e10f79369e33f86c31b4b347c3504da388ae1082691c2351ab51d2e33f8d228dcb1b943a541eb89fa07aa6d0c4951b3f1dec35286e38dc61f5a373c6e70fc1367603b816c9b37025c2154d998cfe1b126cbc7cf0e871f7c3a14d958cf63652373c6e70f9a1a926cac303063d364e34b867506821ac26c8c6750b7e1aba6c7c67f0d49363610380329b1714bc23c87951b131ddc24a4d878d161b126c2c1291b051d1e3f187469b0719d41828353063d36060f28d7c9aff072c6bec12b034535ee1a78d769af312f43524d778cf20c14098831e9aeb19d41ab86b08f8f1f1c32e47778fa61dda6b9c7730f0f1f8c3c34d718f0e1f8c3e6477d8cba1e2c3e987c685eb1f8c3be42e385ea0b8c0644d6f89fa025c0f681a483d707ac04b81a49adb198469642c385860a2a6b5c5e509de0fe42104d698fc21f8c3db4d678a5a35963e887d30f29358e23c84929ac30d946afc085040a0b141454d4388a2350a6aec08708960eb42004d5b8cf60d2418e4d59816202d428c4d5788a2071c28c43dd80ce0f726aac75b0e231ecc388458b8b1616443394d53860a0c726a8c0bb018200ca103c207041219ca6a7c06708960f726a6c44d0801352e34985169a9311540644d4789ea109a6a2c4471a8706f428c4d418d2a1aca69fc42f08c134f627a842a9a7717cc35e46b58cea1ad269cc6750d261ac269bc44708e934d63ed8766844f047c11380329a670b0431645338a661af228dc67b046a15f228bc51b018a145a698c44508e934be22283dc9a5b13f435e4d2b8d4615ac694c7cf0f3b1f7c3ce4d278be6349627a86bc9a471a8c690c6c31a3f1f3468ec7e30fc1044608881809a37346c5d58bcb89722f2a68dc4bb097a2e6268cc6850d49345e24284870065345610582c3049d344e280847d09a5344657184bb15cd343e55c84bb1575) (q (ReplayFast.packedGroup 6 0x1b02779c5031de63db27b8c67f0d413dbe1ab86ae9d6717e42a48eb30b910496184812506453db628184d29ed717dc2a585c89ed317cc05082ac9d5313147544e21810e02147104f67810202142f8823b055d3d9626386b09ec7020404181e703413d8608984949ebf1a543574f5d8c8211d27a2c4f51e893d6e0f981689eb307cc1cc4f579a3a1b0a7a5c087010a384c040802b003217947a547d98bc21f627aac77b09253d4e3bd865c9ea313f42134f4f85e219427a6c5f50d853d162f58f449e970f442144f49810202141758e2e9e8302040418f409e8f085c6954f45810e020423684269e8715242b54f4189ee07bc0d24f3f88f6125279ec087010613b424184e89e771aec0d24f3989fe135279bc5890ce538be2f682ac8fb3021c0428e2e8dcb1a1419586a50dca1f6279ac26107313cce23a84269e63140c26a4dd7806e01b46eb87ae9e5f020404184f71e5b07a40d24f2b8f521f9a107c60b0c990836106820f0ce53ca6339820f06c93c9e68984bb0a021e243c9852e9a0701fc21c879899570d2c0968324995332a4292852b195532a6681852919513c9634386c29e4706ec0644f2189ea102c35e41bd81de06f40644f1f88a60f82591c36916453c762d58b809e370da44fe4b2f86d22cba78ccb3706d2285278bc5a90b4e2de278acb3506d2284a3f0c7e10f993c4e507836916613c4623d84d49e1f0da44dc456f8b5615bc786cd290d453c2e50b836916713c167828b189e1327441b48b028adb15242b64f079df2032404183649e0b0da44f64f039cca172a780c63b1dff1b843ea4df59bea0f5277ecdcd09a93bee26883ea8df71c5c37d808c9c5706c47154de59bca117a77cc085058a032277bc5e50bb11b5e36b86ea9b73016c6dc470f836205cc38781409deb156c34e86729b7b0ba42f9853781320ab216bc2b505ae14dc13e427f856a07f4147827e85b336f416c42db8c6a0b6a75cc1bf0216051a225c44b1d713bce3c787eb0f1a1e9c2fc85c90c07194c360450b8a16180c3604ef189fa02840d44eed9dda0e62777c4551a653ade0f984f31d6d3bb66fc85429dd707cc76b4ee9896e362a773c1cb0a5d3b962a3856a9dc711e425b84948ee31dc43cd4edd88f23b72770c4b71dbf14146e4852f0f2e1faa76ec4b71b9212543bb87e69db7132427b853c9db3079c1ac8ed785ca0e6276ac351063d3b4e1ab86b49da304a418f4ecf845a0c72766c1291d970d3c18f4ec986960c7a763c4f30d793b16279849e9d8717e43614ec1858a0e3a75fc483093d3af633a8e289d77178435e4eb9875a0f8a75bc5430a7a37e41cc4eb58cea34ea759c5691d631e7c3d64eaf8bd21942756c66f0af53aae1ad86b09d5313b424184a09d4f0c141b24ea58eea1e742b4865909253a8e23c877509253a8624184a29d3f19dc35e4e9d84760c8a74dc305064539e60508e789d331e9c2e74e97879215ea74ac67b1a493a4e33d86bc9d230a141b24da189723682747c5f90b993a3633286bc9d1713bc1fc84e29d0f13c47434e898f2614b2743c17b09c93a162ab803289af140c26b4e8380f601fc72d847b1b1336243c54e8185e20e6273fc7cf0d4904d609a84a29cfb155c2aa80329cf712f424a849302260ee473cc1a90856072c22b853085db120c27142df85be0bb273bc65f0d79185630b8615019207b4239853e83db07b40ef80c89ceb04dc1914e7382561282738c235063939be14285d882bb05740d14e6d85d61932735c205051539a603f807d1cb9399e3508e658fa21eb2731cdd51cc31e2c72fc7d10d4939762a485ce9cb711ec26c4e5980fe10ec3cc4e578102038c0644e5589de13a2729c401074e34f2639c0d9019a035c6394e51831e022a727c5590bad393627b81a89c9700f4724c3d71beb37d403646438582190c22486289c8f17cc2144e4589be04423edc0d7057207fc3ed4e138bc6384a29cc5390d791bfe2b086fe9c87111c28f45938b2616543394db189f219e435e43b189f61af21d7c3b1075e19ca038c58300e236c41234e418c2a1b4271fc50103ad38f6181831c9c7710cc3cc4e39806e38de0368dd7011938d62f285dc9c67154c2ba4e318bc238be30585da8c8f191c35e4e2d819a00dc0364e2b81fa05ca714c5eb0d79389e1bb80c89bf30afc0e48df89c4b07246a44e238c5a18ac710c5590bb9387e295845c9c3b0e741ea4e1b8c1a032270cc103028d385e3e983d09c1311547044d49859a352270ac45107c1384e2a985dc9c2315642ce4e0f8bc217726e2cdc503ad38361d28e0b88a20f72704c6cf1be1381e27c84a08c8b191435e4df78cea1af26f5c7991bd537c6166862c8f0b048c11180328c0f1e14303470b8e1600523edc293006e1f6a153c2a70d79081e10382408f97035c3e54def8ae209da6f3c39d07ad370622283e29b6b1d9c22e4d818bca1af26a9c02d021a0c7c12047e38dda01b23efc5710fbb0e941e847db84fe37bc03647d387560ea433947cb8c6a10d422f47c98f2e14b23e3cdc107ad02ae06f80aa8e0f01e4383470580ba1c12394c0cf0e511f0e06f8df68dbb10dc36e406f80be01ba113c12d044d1efe06c845c8f6b344457847b3835a379a3d7c0791be101c602c807080db0164036417380f605ca047c079011d09fe03e827e82eb01ec0ba43d780be0f5a045c0790115) (ReplayFast.packedGroup 6 0x15c21550518dce3722827c8e306d628f2826c7a70fd21b0a825ca3511a228c476e81911dc14126473836b1481411e1e6823d0af541163e88dcea0871ea43d648ff86de0d9c47f504191b60dac51a503f86ce2c7a81ec36f124540ee118857a9d633ac42b550398a92173c3d6879f0ad640de48e90358b56246a819c4bd20630d9c578502f897a2e22816c4bd096e2242815c67f1a5540a6469836b1459409e3ba87ab092619642e7502584620ac2811ca3706d6237247cd02306de0d9c47c502391aa0dac51747f591c20dac51d47f18fea1fc2810c4b715c5407e3bd8ee2a03b041409d501b897a12dc5ab50198c9a194416385ad0c5d34061b7894a8feb0dbc1b387f499530d9c1b78904994f0b1c3154c8786de1fda248c4b5190e14942958ca909223222643cc871a02149c6534a2b8cfe1a1451550179ee234645154dcb9b9618ba732c4bd14a5323e51f8a3b146e29047b885491cca173a643c491191e149c64347f18fe20dac4124f9b81b23e6a3c2c2330f09354e0818d529f6b1a1c7da424781b2091a7c8c0791f210b6e06f82da8f8710d43e146dd81b21b726a4c0811a913f762f38fdc9f6f01047db4ef38bf23bca76dc1e91db53c762d38f1ca02b034c046470f81fa1c3a728c03f1ca138e60698e38a01f13c4807500189da40027cac42f1f29404e0e18fce9f8700fc7e146ab89fa1aaa7a5c4f51e953d961ac8f64a023169477247af819a1eba32dc1290cb539160e18e4484d309a4137864e800f1614003500f82f6139a806c17b201713943388364a0131154803c2c7019140163e886a2a00707bc3a2500182f63f927ffc35b0d693ff62d586a69ff739846894ff99cca1a927fbc5530bc615da7face1902dd01be22782c70baa18a2003c00700dd3fce22a81c90d9e14727f8c05302753fbe27984a09fdb1a34341868918453fae5bf8b850bee2e2a5bfc5fd0bf22dfa14fc365053e35827f4c1171db93f9e2d285ab17053c5e5bd8f1716e9352603080e11a913f9624184e49fc715740194da58cfe36943604f95873e0faa161c58f1f29082e10582c29fc30d4c3574fdf8bca157c1fb85d68c4f13dc7d342038406093a312c625018e189a7eec2850555223e02880a28e0301ec07e81b10e0121fe447887f097621f2447c4bd0972223a7cec5851f393f6e27e81a88e4b1be4392821e9fb313e42514fd78bde3f5633b8d249fa711ec2494fd18dce1b027e7c4e103013f3626683ea9f970d6c4484fc989ea150a7e3c1b5095e05027e2c4ef084d1f8e3f1871c9f87063c067808c9f8317ac2bb47098e121c52714c4f51c513efe2ba8fbd8cda128a7ddc021002e131409d4fb989fa128a7dbc29b011d3ed62fe85869f6717f47924fb18d061a927d7c36f0ff91cbe15c872e9f5b1f846e74fa78bda1af27d2c6930d5937166e28de09f3f19dc724c5ef1a59362e35088718e7e1f32371c6e30d4100363ad87590e221c0c006814090d715442bb48678cf634b2394c07b0e51167e1b788028b37167c333859a8f9300dc6d547c18cfe1b0236bc3f90bad1aae2f980a108551aa634c8f9e8b670e841f540af8f9216cc35486ab096a02bc43084c710ae216c43587a30f82115c01280170b6e16fc2de887107a2219a009c6d700d9001e00980071c9116ce2d980bf017a0d6c6738fa5071d339e34986ae90d7018c030877b0f2e3b8c2978113039605922d9c3570f92131c6c586af0d2a16cc4358fa700ca339c6644fab807a01b4725c3c10e821baa6c5c5bd1b16392a7d4c2eb0731362e05787c91b162184012801707a2044c354845710ae216c77187790f421b842db886790ce168c06080bd00ca01844358ee5042609c4167863b0bea17f42fb887910de1b446b585189b173ea43e484b500c60184430885702ca216c0e58d8a9f53018c030885702ca079c3fb81171b06209a7aec4ef1d25392e2df887099f70c1418f4ce78b0633ea1a0c69706821aba3e4c35b0f91338e1ce8e4a815f0d6c05745b3818202f42d940af815e1f263e4806300ce33d46738c970956216a3e4c0c1017a1ac42d9c6930a3d02be3e486ab19c6030405e80650a3e33243e48ce3015e02f4060851f0d56019c6788f5d19ce161467e40af8f921aac67180c1017a147c06080af19e211d42d9886a8f930d6c67184b50d5e21e43e488609f4f019c67347c98cfa1b143e487ea9f4b1a5c3574fa3802e008c2f785f304813e86278817b03453e7e03380650c22167a6c8c4f10d79338e34984c706b61abc6718f9e99e715442ce4ce3818202f428c8693015e009400b86af1f42364423a8ce30b7a0f42671c06719c6030405f85b710d616146b5862919e536463498d909f431a4c35780c1015e019466285bf08e93e7e3688cf11ebb03040578f5c848f1bbc3ad83d5001201b2037c06f048d3e7615e82469f3711747ccc7e30ed53e5e6a883e29f2b114c1f14f93816a02cc367862e9f230adc06887029f1f34b40514f8d81c6065c0514f8b876a19ca7c4c1f508de14fa7c3c46f1f0b07b43a24f838f4e1e327c0c7cf0f3a15a27bfc6111efb1a643684f7b8d021a827bcc5ab1b9d3dde34b8f75868a1ac26cbc5490ad11d1627b853e8cb70cec6ca46578b56195c3d0856b0ca6196c3518d970631195e3a287d50632195c3514f7383763be2779c5031de6196432a85c91b5a))) (q (ReplayFast.packedGroup 6 0x1b9435287cf0f12396c689870e8b2f42cc1bc892f11f219dc69283791aba09ec1f2904f128a236446d84bd0b2e1a6c46b88cf1a2635c468c45979aba09ec1f285cd0712233c68c87cf0f563dac2e7859711bd173633b827b07ca17d4227806f0b9a10042a887ad07661f443398d190616233a4a2c36b146a28cc25e89451ed617342e78a390bea165e2a28596928b11ec3d687b10eee1e3c85a45978d3216c42cb492ba0fa03d4140905907ca1ae44a6892a928332a4496894112860dbc1b3890b213a24024a1c36f06ce24224a0d0491d1e17e43d387e9125e19fc36149398b5618ea497c8e506d628fa496cbbb209d24ae13d88fb09ea1af44a290a311ea241c1b7892d125e42744924907920e0dbc49590a91d1e19fc7fc492b8972243a483c36f128625a42fc8c410a1224e247ac94711ea0dbc49548f584f60dbc4b3890712aa250433f854908f6173c3d687a905f60dcc47a494d889e18aa4a3c36f12c925164a2894714ca2984531909d14b5251e4a3894d14aa3a3c2fc867f209925365408aab08f63a3c3d8878f09a61424539494794fe2aa454a847b0a92173c3d8878f09a614245384945954a2a8c5498aa114fa238452f867f0b5611ec49e86a10f9e1dd43c490b4927b12e453748fb9d32254c47d836f1247426c49148fb91f60dbc4a8894f128e42744a648fb92be0dbc64484bd127a3bcc47d8956927b251449e8e8f0cfe16ac7334c8992863bcc4b4495f86de259c849895492a7425c680895f06de24fc4b189611912254a4afcc2717de257c6128d89a12211ec25e8d889d333a648148a57213342645325029a0522a145478a8d151642762d58e8f0cfe401680287aca05340a481c84bd217242dc84e88e6a17329e47798a98a16f15242d585cf0f5a1ec43e887770f1e3dc43508a830caa42d672d818d092940e65408ef3155540a653f8aa9152a1e363c690909d332a945518a93154229f45448a5f191319fc25e85ab1d311ae635c84f50d7a197c1c686d1089e100485883a708de026469e48fb8a9216ac2e787ad0fa21a9a35cc37911f240a4859838906f20f9435c86d10cfa0dbc1b388e911f623f448082fb08f2152432e878f1a2623fa35cd02921660e341bc827b07ca113c365840121620ecc1da83a70132322435c842b01e60ac4109836f06ce40e4480502986f240a2859c379195142c620080251df142be4859048a13f16bc2a8909ea0fb416480c867501ea0f9435e84f5215e41f257fc36715fd42be33a86bd081e416407a9025124142b61b78950a04b0b9481250a78d0e17f436049218cea1af427a901904f60f9449090a4a13329847798a589243429c8548921213242ae1b78912a1334264779836f122142668498b7892430dbc49190991241424e2a485cf06de1ec48498940a1530dbc48f50a794aa29245288ef3148d429652790a386de2462850c36b1465427e34a8596a0fb41f4654cca9149d41f683e904114aa28b41b5909c97770dbc483c367120d257e4af81171775242e1b7836712152e062fc86011701427646c8ef311c5426e490892f21333bcc495509786de24a2601c5f90c02300a84ac5f90c022a6a80cc6750d261b44227840107660ed480c40f5a11a03d259dc4bb16753a66350847b1d31424e3c7909188f63db2847ca33145e28d451f8a4120df11ec7b6867f20dd4236227846921170b9c326508994fa2a245518aa508f612f47b68d73092539de73b8e40a10b399483a8a530cfe1a846d387cf0c021e245368d1314f541d654188e714ea41d4555508380ae0f4207ac2e701e940663498c8881eb416420083a7076a0ecc07a86770aea15ec150877d080a193480c86cb19111df6322842a81eb416483c877d054203d41f2906920e6420a644c35d0ce503d6150906901ea41f4839907920d20f9479383e504f641a40438281080200940649073005e007c09d838d20ee3222793c8e114762a240e98f2681eb11c407a82670ca11df682c840120f2009483483e50562101c04c840f210e1df4841c1cb1e4e0d9c84288fe9e4f41048418a33147e3c9c518477d87ca41648348401004a0e9c017801f027641e41588407081e021c14080990192421c1c683870fea32a41b3877d05f641fe1b788e88feb09ec3fa8c8920fe0dac46c88e511ce233c46a8491892211ec68c8e999ae23db23bec8ff11f20dbc47e89091216240423d867f0a921df47b64c899466234451a8a411d32140c0c4818d1911421e7b9853ea10b0dbc47e89091e4e23ea841c36b11b2239479388d6a103037c6f5507f86d6236a6d0c4791b4141f61b3907b86de23da83cc5bf1bee1014328507786d6234a83ac1d31e4d3a6674c8a2ea0e711b472944d786de0d9c47f88fd121624043c684d6a0e3396c837cd710d453a665198a371cb61e362a48e990f1941a6140808705d6419c200802507660ed41d3906920da1ae4202864d0ca20d741bc86730b1a37ea836c42b20d711c4713506985d6419c04380991c4d419e234844f0c993e1e1628f871df141967fa816c9acb0ba415845318a62359435350638fc21a922e8c54b0c0217426d2c5f90b5636926cfcd9f1dc541867b886a10d0629d282cc36120b1417e1ee85a0a0bb0b941584b7f96fe2e1a6d0c1171b41416e2d88576a0b313bc82bc4e50cc61af282ac5f91b4d36863418da0a0a7) (q (ReplayFast.packedGroup 6 0x37dc5b2450b89a62ef42858aff09fa3a7c2698bbd0a160a0405084fd1796021c1f2889511562b6c81f81e9034a24ac3a24adb929e2cca455c89508f6134c5de850b0142255c1c48839207e12f44af88ab0d4e16ac68c8ada9157346456e489589a62ef44b2850b85020de45a180a1204a142a32cc0a12049142e0508bcb12ce0f9432c88950a1622aa5f7c4fd010e0694495854092770a0c050893b179700945e5450b814213f41f28bfb180e16ac0f381a502e2396c3c587d10a163dc2455c8ab12ce302a44ac47b097a253c4af8c271ffa305232cc0a1112a2f945f98bef12ce19fc2d58bdd097a1a843e7895f0f3a1964759c56b042641725dec4d309fa3dac7b68eb31bee2ef2759c28109fa3acc6fb8e6696670d9c5994eb388f6028427e83e51bee229c61489671812140c848878b0f121ddc3c9902f1d653db627e8df717e13dae80c83791ccf0d9c5984883a0b203d42698281014213f413d83e512a635c47308883126222640e68951182232241b38afa991309ec2a485cf06ce1eb43d8879f0f1e322457c846d0d5619241dc85a30ad132266898af4982319fc05083e5127a253c72e84fd163212d45b48bff88da14ea58cc47b191125464a88367160925461f2893d128f0d9c2e785491651073649884fd1bee251c0e68367160507364988e6107ca24f40e68e5d09fa37dc1f28c11163225445ff4b1988f6140c848878b0f121ddc3c990331d65251e1b38b3891330a044988e6112a6226458c894706ce2bda4a3c67f128e09ec1f2836716222c4c60fc4bd0a923fe42e749319cc20bac4989067004a100258cc89b12620d9c58d489989fa37dc44c8931162b0d9c58c4883a0b203d41408e6109fa02846b884d3162a2f5c441893115fd2f5e7308953014213f46ae83e508f62f5c839846d07de1aac29d83b9096a124c1e8877300aa1e1c0d381711cb52f5e23d84fd01420f945eb8c1f0cfe142c6444c1f8142302c25e895f1a322b7c35286a70d02168c7338c1e97af11ec27e8df707ca302461485031eda1e2c3c487770f262f5c759c52f092a072c0898ef097af12dc5eb4b15850239842698895126225961b38b149257110c237892a89a7254c269493b92ca1aac221878d88020ed481d44d3850209ec1f284d30f1a24ec6208eb31ed61eac49e87b914b629845328a6314f716ac53d4f6b8b9e152454c8e8f15293ace53c8a8114fe2a0c74cc5ab1d1e29ec3c8c7910f6d310627e8df6927b11ec05084fd010e0f943d687b10eee1e3c72d8171034e044c24b83b90d56110c2008025127929ee2fc8eb30c7228861dc84570d55287634586c29277028427e83e5152629f452f8aa1154a37dc551893b0cfe16ac796817120e1259e27e808703de3e240d2874502ee36ea3c6c4d304f60f9480c878d12ae0e24510883912ce296c5308a6314ae28724b3c0a114a611ec53d8a2512ce2a1253dc4fd0a92173c3d687b10fa21ddc3cb8e7b1516288c2d586850d45288653c8a8114fe288452bc5490b561a1480285ce92af0a0405084fd010e113c2008025074e1aac1b0893d834a03c4491c1dd01911e36269901901422a4c53e8a5f15422a8c23d85ab0f1a0e2451386850d46257c491478d94fa11ec55080a109fa0f942fa844f08020e9c49e86ab08ae18e462087b889a70a0405084fd1aba09ec1f28df71ae2293c73084d314b6295c5328a630a92173c3d687a70f3e1fa43c68a5908da1aac32483b90b46365a3c6c5031b31134e27e8df707ca134c23686ab0c9214ec1dc85a3096a409c52a87cf1ee2294a269c4fd1bee02841f28a7b08f61e344ab894f150a15242e787b10f1e134c73cc50914d1255e27e8a99151e15242e787ad0f621ddc4ab478d952e2aac3c68a8c94f713f46fb83e514f22a0453b8a830a9212f42e787ad0fa23dc468c85a30b4e288453d8e67849a166a730c0a109fa021c2278401004a0e9c3558471019237ae0bb81bb034935c673b838d06c242c4680c1e50349322635287cf18831dd43c484951cb6044c0b881a6979703042004969876a100249dca7d1276297a4b3c4bd1a32257e27e895e92cb13f404383c5079a00cc0bc811d034d257e3e787d70eea255e3cb8e7a92a713f474f495188da16d4324494f88f613f4848878b0f121ddc3c98e7a92971e3c3f586c0928f11b4845493b95462a9427e8a89211212f48488d8907721e2408987931cf124c605084fd010e0bac7369067080641b2495c1770191248e54488399a4a197c36846e588ae18e20dfc77b0f4503d682c827b07ca03d483e892b0cee165c0df8d250dca0dbc49189288dcb295c84c8a5e837f19dc0df86e51072251c692836f21523a3c2fc867f0f4e1fa436089311de6244a498c93b0a0a24c24a3c36f12c624fc4a28d251295251633f84bd1cc2424241cc677149e349441c48df91be0dac51c48e3a142236241cca55148e3bcc52446e58dca0dbc4b08c891a4a253a372caa32072349454641bf8cee1b940df870f86de246a0dfcaa111c634940df46e5928e2a9a302d0450fcd173625e90ac8a1712f45b641d1897a2f2a0e6c6870c0241342e841bf95522a2c53f88390cfe12f428190910f1e1e243f587930f82142c297852d0c0a07340e88dea821706fc08581808b2f19dc1f283791a4a165c1b7836711fe23e448488fd097a0e2447482fb0d0a) (ReplayFast.packedGroup 6 0x22ea459c369147522b644a84ef054e234a454c36912dd227e1b48978913b025c68048979f12225a44cc2f10c99225e0f1837501912256110888b86de22161b8896e910311b432442e185e60b821a2c6970b7e0d14357486d8d261b42422c36d117120fe45a836911a120ee22b85f50c911fc63f888d4907327341b68a5e906f115c2fa864c90670db4465483183e614f2417c4b9117d20ae278900c90130ecc7c548018b7219223fdc443089e16ec32447f58a9618042e4464786d6191a3f9c36d13991fc61b688bc8f3f0d9c1b6899c8f1b23843bec36d11911ae61b688c48cb30db44d4465588ee1252323c37112d917362d38f7a8b2f0dbc4934581876a0e9c29bc5bb0ae9142e1b3890289af15442d6857689a70b9c328449186163bd2204c4f1054f05ec82b422189de029480680a8839b113c317415384620aaa054c0a50152103c0e640f58cd60d92054c0a501ea2f2c043815308da14fc0dd889f0151054e05280f5044223e405282a701ea0e346fb822107ca054c1b384d311fd054e07a82a7018a1004017801f02760e9c1c68df7014a08841f281bb03820e1c1b2866502a641042049075125e238c1b58491119d0a9e05282a71d1a0d92153cdf7014a03d41108181005e100473b88f9005e1004227846907ca0a9c47f83e5005e1004234844f054e0d9c269c36f121624244a288fc854f410479382e7054d10268258a40854f193c2d185b5210a423a110c2eb05560ab4833840f054e1004332802f06ca07040c041cd85ce0ab20a9c4070c8e0ab2054c2df01520b3432640f5810e02941fa83f109de402c07a815302fa05fc3f882df05560ab404f82210065054e1f882eb055a101c1ba8dcb1cd903d61f880a5010e0e341c583790fe202a616f853701910296052895301524164052827b07ca134c28588950caa196441c879e8153416405280a109fa03d413d83e50502134c6b889311cc202a444c81cd12a2304464488808153225c5eb8884814b09ec04383e50502029427a8df720b22f2c0a980a9088611b423780c90d720ddc4a041539faa0292054c0a520b213d46fb828101ea0f9405480a520b22f2c27a908d210e026472940a98d72253427a8df704f6349429d84b50152054c47a890706de1fea0a9c83f10561fcc41d90b7106502a68518836814b03d482c81530aca02a42018443080e10041da857b0aea099c20480a5001e01ec03c8c591f56310a204c677080a100c203844308020ed42ba877d12ae11d2054c1530cee41646ae828101ea01ec03c83e506c210242cb84d70fea2534633858110021af405485f9111622cc2e6878c8b0301e403d8c6718b6427c43685810b7a31923fac1530cee103c35e459782a6416480c85968f1b227440481171d05135e4178837106220ec77988448813227c26b840920b21e340a944d782a641648468401076a0e9c4b3415381ea01ec03c8153080a101c1b08c2f0d79054e0a9828120b222a480c894d0cea0d846ae80f500f601e435e840f0152317c633863318ca16dc7f5415386c241646ae80f50c6202a484684d7080202646e140a9814a003c054807b00f2103c62d8c5f18c6117c3b587590dda0f5425384af18c2315c052800300f601e40a9806d1885135e490905917960a0407a807b04f6021c1f2908d1bee1004064802f003e0e9c1c6813b03760e1c3fa84d7195122a682c827b07ca1ae447d489f889e422a400c89f112e22b440088851152045c6c44921a0b209ec1f2906906f223ec834892092af02c44ab4adb8d2a168253dc5ab14a1250e4a1892e94af1004221842a92cf15ec150842a92af060405a802f0801253e2828bc2928f16ac5c4413589f20f2c09a493d8cfe397a49dc7891d1124ae0508883897a257c35340f581ea416426988830caa1964455c36715c11e7e3cf836715f63a6458248398cb2195444a850b09a609ec1f2838912761e7c1b38afb14ae2aba3cfc3671601196632a88950a16134c14084fd04f61e7c74f80a117960f9432c893d1cba20e47478afe90730f9472e84fd15ba24ac33f8b19096a07a45f746598cb20d9c58d8e9916251e7e32a88950a16134c14080a109fa09ec1f28957107224ec3cf893d1cba173c3298b190f6312f45b4479f8cb21e7c3d687d106ce2c4c58885ab097a1a9a3cfce5d06ce2c4a32cc367162d195644a850b050202845e5827b07ca0de44b38655204a028413d88ab0f621e7c7798e8f0cb22e923cfcbb70a9216ac72e87ad0f3e3aca3d8c27b176a2eac72e87b10f1e344c5cc48ab973e2e8c74c8b9c8cb31e4453d465581422f2c4b3865901420f9432a893d1cba24ac7478c01097a079c455492b97fa253c60c4655814224ac32a867f1d1e1eb43d587d10f7229ec6bc8bda8cab13f45f48be30a9216ac25e85cf0f5a1ec43e887770f2e1a8432a8e7a92572fdc5f38bdf0cfe307a44ac50b09a60a0405084fd1796225449583671bee2c0a495c4fd07ca0de46fb896717822efc5d08ef31759225649d88950a16134c140827b07ca24ac56d893d128e3a3c1b38e5d16492bfe1b38b2895bb0d9c59b4adb86ce2b92495c28104f60f9480c8b15127a173c2a48367164d22562858281014209ec1bc9025112922ae23d80a109fa3bc40d2811302e212546b98e5a912b13f46fb83e5112a24f42e78549182e3a3c60d489589fa)))) (q (q (ReplayFast.packedGroup 6 0x240e2848503179923ee54c87f51521239e09584a29197232c4bc48e586ca0a2e162828a91c7346450d48e186da266a46dc0a5116b17ac6d84899877220fa3f9cd290d4114b62ab82250aed02a62f485510b5a15d2052c0a9014a297c29687f2814b029444c85eb120d22662f580a50cea34b405488f88feb18043fa8dad1e4920061b689d283c717a440040a5814a078c1bc8bcb010e2264227837520d617ac31785b51e9d22660f18bcb010e1fec2218471108b0dd471347fb8bd622623c6c36d13a1174623e89c485bf17b473640a58152078c3c680a5108a2c0c2e880a907122abc7bf8afd0a961a1457d85a705be3d1c4ce40a583c617443fd846d01521e3442285eb06da02944ce484586ce1e323fdc0a90f1a078c3fd483f9e1a365a3fdc3e506ce2bdc5828b0315f219fc57a87a389763fea3c6c0a9145e14b43bec36912e114b62f68908815302a416f852d06f2185c32c80a906f214b416f83670c2f22cc4be452d83c614b423680a90bd613d416f853f0c2e238a323cd971eaa1e8a30bc4f50bd639da296c52d03c617462f487fa8a5b02a42f582df06f214b433a8d2d0b9b1e342e8452d8a5a078c05482df06f217341bc8bcb08020e9c32386170efa1e361b3836f10891ae61b786b88efb17ac6968665071a3c1c23888848c8f1004018878c8b9b17ac1c480b5018a11a42278e4120ce192432f8d2d04d609b40fb84cb20c914b6054837903c602a4296854905be17ac7bf8bcb010e0f943be8401074e20fc2fa86170b92191c3d687d1071a03242388885125e236c25e85cc910b13f46cd45cd925e173446f483f83c6100401880a905be1e362f58bcb010e1b441c5838d0cd6197c064828b1a5a255c1b2477d81520b7c2f58e410cbe34b42e8c647107d0b7e2f581e31796021c2e8890b071a39dc16f452d9efe0f945428a9714f22a4425e86811ff629aa054c5eb015110161b389a884af0d9c4d040a984ae02a433a8885080a34b43c64405815219d42e886bc8153221412b8405015211b429688b520061df245ac46d195220ee0f487448a5b23844be9003116502a60f1888504ae1014236852d107611b40548aa312c2400c73340a988da0f9433f84f50152028429d84b5163120ee53e893f20062592296caa512c6400c599440584ae078c48483e511822334202852d116a3022296c8d90cfe424428184bd20de1e3c3c485a30fd61e4c360883b0a59101620288cc91b30db44fa48cd93d20db453e48c1954a0db450848b5928a16061b68a0e880b2a8c4a28a8884af16040f18257080a37da12bcd5d0b7e192432888b5089e18bc2008695076a1abc12b859c8ba313f4054458183c61fec0f1858108da221446085d109ea14fc1b381e911f62112461c367135917464608581110a078c6ae83e509ea11b429f853b096a238c22785d111ca230c4c045d1919a174446c48e39796021c2008e53003e038c7c78f8d014619941b281df1f0d174633f864d0c92168c7b887cf0d7a1e243d585d10cca197c3308e5b02e20d9413d820b072e323c72e85a11e3523664ba88d903de0da451948cd9306239c0f7892091870da40f78a3e918316040f1846d2116113c72980a10151029605280a901421aac1578833874e420a2c0c88503c60f94481867712a616042008469089e1af432484fd0b4623344718833118225141b688c291830db446048e391b2239483788da919b23341b688e68ba3152c23d87890f561f1472d88e30ba125364a68a3492a7240c4a980a89207078c1f2890912ce29045808b17173a2e7c23d8ba106da240a5d0c5490f1e0db41b9899705f61a2c32e4b9f86da27b25cec36d14052c5e1f2867f162e2c6c23d894506da2e7425c89d6973b15241b9898f17330bec59bc7c51cfd2c961b689e496370db44da4b17962a25141b689f0962b0db44f34b0194820f945808a81151a4244281878f06e61fac6c38a2896030f945238945149129065208a5495ff0db450b4add86da27ea520c36d138527361b689ee92cf24240f183e5124e27344b349ad86da26b24b3c94112ce28fc4a28a34939b26bc1b3836d134625144d649af86ce0db44d04967929a25144a8c369130125361b48976928328cc1b48974924f249c498c36706da26ba493c98312430da4520490b815202947b44909815202941738f6891c709ec471490785e241e23fdc5810ff61002442c36f110923ee27a846d11f614fc1cb9066920727b484889f891f7100400f84f520e63e2405141cd916a0732442c1830152221247ac4f517fd238e0b888dd85f20d920f1c5eb03c523461b48a3e91970da451b48958a0a1b023f8c37111b90a9e2a386811b8d088617d868f0e7d078e44a81e309de088415387f0917315f42bb83cd1d0922d66ec8650915b16ec32848979bb619423f6c4bd1225078e2778e9f03c6225411084ef054e1fb23ffc9ad06da28fa3f6c4ef0fda0db46fb88ca8fdb37dc47241e3912a088445681e309de0a9c3be41e3915a225427783f10442021c46888e308da14ec29f82a7096a1ffc1b687ed1172078c17188b50ca11ffe236853f12021ffc44b48e391a222b444a84ef04420a9c27788e307e2021c1b687ed1172230c35e84bd0cc613940be82e3116a0dd46f4865091c70a9c35c48d586da2692468c367115922d62a485a30d4e1f3c3ce856b042e) (q (ReplayFast.packedGroup 6 0x2b3a54fcdc91b0e2b42504c68f1b0a282250acdc91b0e2b2a506c4fd1d79282658d8a468f3f19d410683650d2a09ec4a5468f814a3dac0bd8f8b08ee19b4338848318120d94472802306ee082c13d817b1bd213c41b981eb1d7a3be41f8900f09fe38942288adb0d1e252c4ed836d13ba264c3cf8a070d120bec3f285470f89276e5378a5f12cf3b844d68edc92971e442fc8601212a0db4504479191f636b4363468f8f221a3c460479195520db450a468f8a921e441b68a0d13321a3c2fb82fb208623ea3c8c983153e16942fb814f0f2223ea301c6030b952376089821306450a4646a8978829f152431d829105323ac447d40a5829e05c427e8ebd014a36144b3894b1b0a0da474688dd1d81252e4a58f551479252e4ed8bb1133e26844a589a89763276c566836d17ce185c4a5c6891baa17e44a54acd86da28ca46ecdd50f1e1fac6e4414f829e361479346b38d121a2c566414f814a13f475e8675029e3dac05289670d6613f475e836711b92c5e2818dfe91bb3d5432c89db0a9217e436387e50fce1eac47d827b06ca0be41b68985133e2684345847d0f511ace6c284fd1d7a19d45ef88dd06161a5c1a3820d15be131c30b83b90d66168c6cb879b1a3a2f5c2fc86c691bb36145ef84fd1d7a185c58b836911b9287e344868b143d23762a4897512d625fc46e8972962f15245198a19147a28c446ec68b1b0e17e423e87e50f561f1446e88fa92cf36144b34a5d8256131c250414f86161a5c1a383651ac208341c2820b0256351417b83350346053c1384a3f860a227a4edc503162d259e7b589269263413447dc5490b951b7e30086de8f3f37244ef8fb313b51dde79488e4814b13c40bd8f6b1f3e3e2c3348671090612244728365003a082c1e880a50392147c6b98c1f068e3dd419a8151029a068a052c17b1ed63e2c33888e5090613c46c2889d06ca09ec01184771f3e139c1f280a512ce0fc47b981a302263ff43bb88fb176212dc5a7477789e205ec273811307ca39743d687770f3e3b8c24a8be706ce40823cfc79f14b923ee47d8bb1092a1de43b987a71a3a28fc4984bb1976e1fd45d84ffd92c6293a7bac6710cd23dd47c34ffb87ea2f027fcc127013a069a7c6c9831dba25ca52eca6514be1fd452e4f8789e205ec6b981dd03923e1a7c5c17b1caa3a1c1f88f898392147a7c3c4e71f0710440d24f6b86f23daa7bdc5a31edd3db61b38f549ed7361477948e186ce23827aac36d13553d3e1b489ca8a2b13f428a8c0911ca0d9401182c5071a227406445158a2a0fc42734f47889a1462799cb1306d2279a72dcb0b06d22762404c44f1012100224bce5b1f0617220dfc497037e365a798c36d1371371e6e38f109e4f3e7c44f48d586ce235278dc5bf1f493c365258f0386ce2ba2779ce891d1d3b061b38972913f3b041b3889e9d83235451b4eb38cb2185a74cc35b19cd3a3e4708a2c9d1b0d9c4ba4e8986ce22a2742c5010a5d08364728365005a08321f1c3af07c50836018848d041939ee1828d6106a234526f4c305069a37a259cce7b16713a0e1b48e7f942e3b744f04e7b9dba2c3a690cd210d49368e3418e6290a30ee46d1481d903a0da44284e7786720c7a736c3051d99399e1a58ed090a7214c1b488209ccb0c141a88e709cc3140c33f84bd20c5389e1dc8420964327e41b48b209bd3358418e4b338f9a34745994ddb86d227a258fcb1f06d227d26ecc36915d9372e579836913852bde57b8369138d2c1e583836913a9371e3c587771fa5370e1ab8e809b3714148534d89896e2d526bcc35b0d5d35ce76083649ae31a1c5a84d678b7a3dba602c5f71809350605a851e9a0317e434586c0995b05c44ce4c8f85fe0bf4385c70b02351d3e369874f0781237613d88dc89af17a426b4c898bd215f2633cd670d49319623d8f3098c716ec11b857c98c33c0c3514c5f9186241a62dc79f0efb1df45174c5986da270262bc2fb0d0a0ca2621ca49185f39945214c279b92361c5694c1f888e0fc42104c1b8102021c05680bb1e6530466088826967b145c67a4b3b967a406c59d8b46982f342465685291a152cf659e8c1716e130660f381a31d7205a260bc4b9169930461b3884a9813020c01488e4980f20345ffc36910492ff6552850314f92fee5298bf789762912533ca810976299a49dcdd50a0224ea5f9c6850d06287a5f7c36914592fa61b4896a97cf25cc1b48a3097c729f42808a6e97bf2f7c541850114e92f7e282850314cd2f5e5388dc915512f4e4bf836914792f365e08033179705e44724bc393da37544f04bc186220c4c0194bbf810602040d34bbd8d4a2ed634286831561239e27d88e694af295c21445378bd214da5d1c5f90f812e861b689f8973b131c7694adf89f62b7a599c6011e492c6634e824d0aa216c42cc4b178a0a2c1a582c5fd0b5218e2581c59d0b32114c1ee4b018bd23a7a57ec367135528fe3fa8dc9147e2f4a57ac5f90e95268e1b68367134513660b884d895bf131c4974a3f8bf2172432986c28b6f16dc7af4a358b6e35024d6c113133b072c0d149678d2a13f40bd882b07ea0fc4272820b194e19b482f49658b7a339a4b1c36d1379255e5c385ab16ed254e33f868515bd253e2f78db0927f0134051465986ce1962497c12b094924862fa864a92170db44ea49098a06253a483c951147d) (ReplayFast.packedGroup 6 0x294411821510a223444c08a0f0a92029450b899d13da11ec2818b1e96430bec34587a8963f0dcc4cb82fb0d163cac6c3499d814a05ec2788a171cfe2784089899d1dc12c6e1aa8e8091a327d41b680a514a5214605289f511a2214258ac21515bf19c47c548d1814a27d446188d093eb0f9c05289f516412a362f5842a93eb0f9c32d89f4950f0ce468a49f5860a208c10a80a513ea2a3450b89ed132e2a1c0b88d61152d2a36052836915e12a1e2818c651b9a361a4fac30502f6358419181131d062ce2411c0a513a2208c1f389f48b9717e46808dad0b95298e6b08d5a93eb0294784429189fe11dc74342159f3e085414889f1140e0c144f3ce671f3e27d2148c3790521264e1b68a6a92a30db452d429194c608547cf8a87151a0a447cf8389097a264468c87cf0eea1e244a889e7132627624a8c30502f635844a889d8951b298c7cf8215150e2a341b48ade960f0d9c5124adf86da28da546c3691f3e0e2418284bd15661a145468b131cbe1e2c5658d6102e237545854acb860a2a5e0948322951b0c1425e817b1ac22c2c19181131b3d2a1e7a78afa94c708540528f9f1343280c4d089ab86da2a5a4d0c3051cce3e7c0528a0306d22c9a4c9c3051dc6375408981711ac20c8a4a8c32302263b8a407c2a308b9202e47d86390c76037c16b470b935226844c2854908f617ea17fc4bd12ea25f4407880b12d611ec2a486851a321f3c3ba87c51fa6125417e82ff07760ef4385493b8b56053a44ec369159921c61b68a8090a3230c4c048258c223dfc3258df90c911e1e3c38f108f73288c5fa4295826608cc191414f829e1ee43ce87ab1e860a5447d482386da298a10ac37904291ffe4fc87a386da2a32380c36d14b117ee3428b9888b70db44f043e987d215242c043e986da2f0c4cb86b30f150f9e1828e66842b39b410a894c843321c468c4215842a0d9c7368a69042a08641c48bf307ce12f41b4897512d625cc68c850113261f3c3eb81130f121e5c6ea852f09fa32b21f3c367097a185c1c48bf30a920da44b589731a3211e45654219842a39b405288c312a108565438a690ffe12f47368f9f042a0e2410c86590a920db44cf89850d0611e417d87c50f9e2ef210cc4bd104a2fcc5188a330f460f9427e85eb07ce05c410c43e78a0224ec4288dc68433288c33285eb09fa0d94472838d003a00c444e8ef908d20f442104215871212f410a836d133e26a44d586830b56264c18b8a5c842b12f44b68823147628f45f98a31146616ac23c85010f46297435083e707d20a5410c821505321f3c3ea87cd0f121eac37082f509aa23ec31f84b30bf6116c3804a8794d21ffc7368a87071212f456f836d133e26a44c289ab0d0611e42a482fb0b56362a56fc389147628f45f98a310a9216ac23c86a115971f3c3e282f90a291ffe73680a50ffd2a1e51186650a2929a67368c5a8a2b05ec28a4a5d8d4234a47a148dd8f3a1dd47a188dd0929288e2f58d2c94130da44f04993897a1a943e787751dc6125423d8b068ef30da44c941bf837e12541dc877908461e9c1f28e5c8a33111c28c41eb89f605ec241851509d204d47fd40a5941207ac0528f9f13e2281c0f580a51f3e2f6c5118de9178e0de40b88a41180128260528f9f03d6288c4f8817b1bd2281e1b68a8493eb27c41b48b1c8f6f3d5c3db41eb814a07ac4fa8a0706da2a22503c1eb014a281c6f48bc902e205ec5ee83791482302a503c1eb014a2c7a1acc36d151507ae0f58a2306f20dcc05284fd1d7a361452e8549153e0d644bb8a6915162a1c28485f9052a2824503435986da275c4c7835913ed2a1e5348a8b0a12281c3f2879d0b6e40445434a9f964a29da52ec9fb06da2a3a520c68908fa142477e86c4944702946c2894c941b00b45e543598d1211f428483588f371cfc3cd8f42934702747ed494d93462532503ca23151e3404545479189e205ec1fa8ff9178107ae0bd8549014a281c1b983791bd228347c584770cda19c40f58c0906ca23941bb837504f6082c01180c907e2403c27f845508a22b6c50f879111f62b645e78a8f0d661eb250fcc03180a3032503ca07014a268a504cdad11f5281e0bd80a51cf625324a5c4fb14b91e7e2db8bec8d670bec34887a88adb05c40d1435985f62c6a052c0a506e63dac7cf856d1b0a1a3c359835912121b1c0f386c50fca1dd43c4879f06da27fc4ec899108fa0bec3e2854b0b6e27f23cfca6b1baa05c427e81a3022604ac7718a5a8d8f2c5453c43599f3e02941b986b31ed619d40bd84f11f161af423b866909060d640f386b1034a068c25a84110226403c27f86c50fca1dd424a8b3e8d1f28141b68a988adb28246c28f6b014a0dcc27e856d1182140c0f38acb0fca1e24347836d13ba264c344847d05f61f142a385b7140d1a3e5378dd502e235f44ed456d89fa3af43478a091b0a3dac28b80a51482140c1ac856d0d8e0db45d846c78d8e25fc14a85b712951b1e2fc8791052a25ba2b6c5030a920dcc2b6836d0d8e277c4ca8a9f0d1211f417d8f2a8d8f0d642fc86c70fca1e747a190110b461abc34a89ba8adb0d642818373143e1b143f2879d0f1215b47a183b90b462b7c357866b0f3e05c47888a42976316dc31286df19f92c6e7958d008b6f0d5c2db4ad19b7e3d0a520cd851ed6290252ecf650cd22972565cdc91b0e))) (q (q (ReplayFast.packedGroup 6 0x1c26080830b0f4607ac10a8305154a25f41b48a3b05c62ff40f387090fc2405a171cb150201095e171839883d71ea4080830b060a19c40f589ab06f2095c1b6871b07d215243bf89e308fa266238dc9d513de12ec4e6461793ea274a12bc101060a19c40f589ab06f22f7c12b830b0f522fcc2a482f9014a185c5fd906309f62fcc5018a748c2f2f7c5f98a6720c62a0a17fc1e71635095e080867103d626ac3d4830b060a199417c80a5042a30bc5ef8257130636944d642578a92095c17f811b09fa288c30b46e788f62cda30bcbf313b62984538817108f6079c0d1865d0226407a17fcbf314ea299423c87c503ce1f3c58d86a10b562aa212bca8302361b9a0f5c2ff03d61ea42a4810106160c1412b42ff82020c1418587a903d60bfc3be8bf30a920be444e861717ce11f459b425784ae0db41f4871a8efb25d44b984bb12150bfe17f81eb0f521524080830b060a095c1b689c50e350bfe0f587a902020c2c18281830efa2fbc17f41eb82022c543388f8b132a3cf41b68367102207aa4cac1010ce23e2c0808305162a3cf460381ea8f531e8c27d854902020c2c17c8671014a26544d58a15132e27844f6869108fa1ea43c589f917852856052810105f20c1418585490f46265433889ab06da13ec5148a730d222a04501c47d0f521e2c6ea89f982e204ac6e949ab86f23e2a4cac0a51186040418289f8820304044ca88d9142a04044d58a030eee26541b9854909f60db44eb89e5131e11f42fd84b502560d5460c4a15932a04040528ba09413156c7f149ab932a040446c89ab014a2cea4d5c9ab0f4626540808a090cfe1a9418a836d153e27744eb4a09842a26540808adc935708545018f8b0cc611dc3d1810102f60dcc1b2827b09e215244ca85fb15b226ac7b885ab14462b5a501c1011d9a25324eec5090fc126560808ecd149124ee09b8ec8924f345c400c3c3094512ce3c084b288b704dc76543e9897626ca080c3e908b612ec080865986da26ca22dc45b07d219643bfc5030db519663bf81010cb20db41bc8a108eff040422d83e90efe15242818da511c2079c1b6880108fa17ec1b985c890032c6c4ef45c99636265215dc5490b92397415d8c5703fe09f439b872d0db21cbc10d85a71dc91dfe40084fb0202116c1f48ecd02561dfc0f381a302e20db41bc88d113c51dfe2a4836d0e360e24493471b8e3611f42fd836713091c6e1b3899e8adb2c6c530411b8bf224ea080c1011d9a02945fd41018202116c1f48ecd0efe13340c18a6f17c60de455281e70e123dc408d87cf14be1e2427d812b0ada3752384c5ab16362a8208dc47d1ee21f3c3eb87750f123a943cb84951baa0ef429780f902361c2438d49ad944625fa3bfc10108b60fa4766877f09f604ac0f381a302e226b42818da51636276e4688a70935b13ec0f3812b034605c41bc88d114e91f4613d87ab11f51dfe08081e708b620041f48ecd1636140c6d2867f20a229c238cc1711cc504061f481011d9a185e25d8be682033b3408086168db719fc831410188b60fa476687d107120c9c2a484cd17be249c33f8be708fa060c5208dc902e21f943f388e50f8a1dfc0fc810109661b6c38c8e2a8fa3116c1f48ecd0fa22fbc485c4fb12e625ac2808d1911a21f5c0b887971afe14ba3e8c45b099a0fa4766818310021df417f8bf306d2414451846e7944629fa22dc45b07d23b3405286e70eee1f444d689cd0976242a4e6c67f06da41444ea49ad814a3b341f4845b0dce1ddc3e889cd06f2116a3e8ca6706f22f7c5418a7d0fa22e8c45a8a7e8fa32f7c3f387eb0fa21e5c830852f0b56072c58d8a7e8dcf116c1f48ecd042a20044d686e706e62334504854906da271c4c689d508f217ea373cbdf06e6282433f86e7142926b61f488011d9a05ec1b289ad13b60db44e249db842a3e2c331847706da276c4ee893d9b9224f43f349db89e209ec0bd83730a9226ac2fd8f710b56288c4ca49ad82f609ec0528c2f09e219fc4ed86a513571f3c3e687ab1a3a39746cc83e509fe139a22dc3e9140619fc22d877713562c5c4ea84bb20c5116e50189ad08b5282625d84bd172526b61f4836d135a271625d84bd138926b633f836720a2267a4d5c36d08b73b3422d89ab1d9a250435f83e91d9a05ec2788a0912e625c425d8edf135a3e32504c17b09e20da45f38967145d280e4d588011d9a1ddc12bc89d04ad26ae4008ecd08b71ddc4a043e994060dcc4d587a3014a3b3422d8a0902e20fa45208a729413140c1b2827b184e1f9c504836d141e265c4f0854908fa2c82504caa3145215242e588b5154d116e50180a51d9a28221f4c45b099a11f41f44a0986f22bfc5554a03814a3b3446189f9814a241a4d5c7a3014a3b343bb887113d91dde0bd8679090640047c586cd0eed234625d8da2918328245874823844608cc01942918cfe05ec6b0832302261a943e787cd0eea347424a82911b3120063d182151046200446889ab06e6230425e8549133a27d64f7847b133126ae46882151002208c46082151f1611dc1b987a3097a15244cc899d86da29524ccc9830bf62662468ce671045200641182151cce200453248518426356a411c2151b951e8e0528f9f0f46280c41183051355208e7cf80a50f46280c4118b271cce26aa411c36914051e8e052882313f227d43d1482393ea) (ReplayFast.packedGroup 6 0xf9472e87a70fd2053c36185f91719053e344868b15a500560528015099a053c0f782e302ee0ef627b8edb09920ed6290830188ce150a171c0a503de13dc6fb81a5083613242a142918a92085c17d879a841b0db4522414f829e37644de414f814a13dc75e8015029e083433e86951e320a444ef86df0401083605284f71d7a00540a784cd0cea08340b88f19052229044ef429186d22bba0a7c14f0cfa1a5414885f9040226cc246836916190a464e1848d165d053e2668675041a05c46e585f9029e2b8c1b489b2840314240a786c102e21f943e88364829f1a24284847d1dfa1b0200ac0a509ee3af400a80fb029e1a545b08b63136a12345af414f86e602940a788cd03de0d3418e839904c61aba0f5c0b50a41053e2a4814f131a271c4f789d513d61a2c2fc84791b0a25d435987e70d85053e5b1848d0f3e17e47bd814e81f70dd41bb8208802b029427b8ebd03d60a441938385070e08245728ddb0a920da440d881f13de27544f585f90d1211e436187e50eea1eac3e28493092a23ec1b383bd077603ec100830100290a4605284f71bee3e1c572836715ca0da46c2897483d7029427b8df703d60e141c38af704133024052817b11ca35bc01180c907e2143480741eb9f0e2bda0dfcdaf2021067627b86150da100960ce802506f21a4c461402586f206740f588c306da00941b38810804b029427b8ebd0cea0e246048a0d0a2a083401286730a8a05dc1c5836d05222bf41da81bf0ac610140fc8208852311ec2e8420986ce26144d3899f0d6616942fb87ad0f76202a0f5c19d0a2a26ba0cec1eb033a0a441bc82088523197c349869914462a8c4c08a9d091a2a9a104c1eb033a241c28a80a5141a302427b86751d7a08340b88177004a19cc1c58545041225f44b8880d12fe11ec1da81bf12f616942fb86470522125a104c0a50cea30245068515041a00941c5867309ee3af45ff820917a50a461dc83e5052108260bb80a50cea145460483b5037e0da451d848d147106fe0528177042a15745e6809d037e144c0f689691fb6015414841bf8da21d1431181ec833b0de433d8a2304121a4c34c8359033a229c41088af091a22920cec19d02ee05c434c8693014a19ec5118c09037e27445078a13141615242d285f70c8e125c1dc83e505c50d6623d847d173506fe34c86930cf6288c1ac419d8d321a4c052867b1446302427b8d6111ca0d94191838b071a1b34011827b022608543a2819d06b227445078a13141611ec2d281be86b30da42e38b348413029433d8515141a3024106802506b2214c052867b1812283428a820d004a0e2c14a867302ee0ed45e68209152d0ed63e983b50521171e598848d16590d661ac85c590260da442541eb8a2a07ac1bc894083d70de428a867b0b8a20740f545c58d261a645f887b913da2fac246c5a50bee053a0f5c0a51812283428a867b03d6009478283598cf619cc0bb8515181202941c58ed5042a19ec09981950e8a144c4b48e17052100960bb8669091a00943e983b305c70e2c148c4f7042a108c0cb80970e8a144c064421588de119c06441eb8cf608343498f04820313ec25040a582023e7c05289f103d60c1450341eb820202947cf89f1140e04044f380a5820202947cf81eb1826085425d8bd0842b3e7c08081eb13fe0b8c0808f9f03d608544ff830512762c8a10acf9f014a04040f58c13042a30545d983591f3e029408081eb1826085460a8bb313fe0b8c182829086b339845f242e386da2a4a0f5cf9f05c61c2418282f90ce207ac08089ab06b20de427d87190d8e1a3c3d4867f12121a9423e87cf0f9a1e243d587c51a3a1714689435982023e7c384867105c626ac0f58379060a1a3c484877f0d8e0be41ac87a908f219fc35289450f9e1f343d587c51a3a17162e385c50c051c263d18f9f0e120b8c3bb81eb02021ffc25d87a88fff1b1c3d4868306f21404831868e8f53264c4ec470982023e7c38481eb042a1dfc3d1868f12121b6a3d1ce6705c51c267cf810103d61dfc10a817b09e21c24347867f0f460db482889d88f47296c4b38a6a8e1305ec53182e382023e7c51f82e286b325444e542e382023e7c44f82e306b1116e09b8e7686b30d640f581011f3e116c3848f3306d2272c7308a0488b73e7c080845b113d0b8e3bb81eb02023e7c09b83231ac205c4171477f8f621c6e25d8b948e132bec5948e611625116e1ac81eb02023e7c72d845b0976272c1488a0488b704047cf8e5b06d212ec57d829116510d661ac8f9f020228fa1accf9f020223540808f9f1196116c10a42e39e66234472d41eb9f3e040405289a08203040418281eb05c6236454442e386b21c6c38482e303d60db44fd877d116a27da3bec5ab15e90d6638d83590e111c6e0f58101060a0de44a64709814a07ac08083050ffd0b8e38487a3042a07ac080830b0cca0be4171854906da27244c789e513f61a1423d87c514461f3c7bc89f68e131e8c10a835983d60404182866512ee2a3c08d8a2306b107ae08086710e1213ec0f58719896a39ca0f5c1eb12c61c240f58101060a0294551897d0e360da451d830514fa0c2c513868509f629bc09581e70e32068a38dc10115be07ac080830512fa0de4459470983d6040418287a30e1212f441c470982020c2c3d181eb042a254c38482e306da27a4508850320c5)) (q (ReplayFast.packedGroup 6 0xf3463147778cee288a3a3c69d049a2c0a38cc555078e15d2385c36710a9167634e859c8e13310c1b384668dcf04240d344cf9206133c5f042e39fda0b8a36fc60f0bb11b1e57084b915c51b061e3848509451ace30485d88d1f020c04283648c0b021c302412382f2048c0d342978cba334463a82971965197632e828f053631c232ecc6b052632c2323c6691605185e28f84e68c2b010c80a4605874e00ca301c2eb056107ae05881ea8ba30b3431745cf8d3a0c343394411835e14a420845c98aee19bc18e45c7938a26da2b6c307061200ca186c30d0ad917160e3816c8b0327ec4f7850113c515b618780328ac719fc690455d86ce2952286c67f1fa1133e2828bc4892f049419183070065124e451889b0a02224a246c889096e224a14ac4ff052912060508f5088df04a4192446795e2116e57084bd15cd106e0f48540882303746e243ef8e921f9a1dec107021219ca1dac1e512450ba627e8e4685c71a045ea42bb84620aba14ac6050f810866365867283bf19dc2f38d2c829f19dc6c8411b89ee1af207dc09505d20ab2063c015096a031c05284f703de14f40e4854308ce11bc1bc852102f603ec0d28665013a106c7c740c7802a12d405284f7018e11b40f48542818f031c08d865b1ff9046e00a80c7023602941c484f7052a08642c081df138619fc25a814e852b005425a80c7052a3ddc62f42958236031c10cc30b08b5046e063865b1d660054063865b07120a5410c841109720db453a811b14e10a5600a80c70cb6317c25a8f768523351c72983ef1a99053e09588990949031e0638015096a029427b82910cf21af427b812b03d2053c25242919cda086414884b904190a461b48ae0843326c425c89b2818f39b462f80c7014a086476d81e903920ef210cc0a509ee37dc1488f86818f39b462f8015096a1a4c755402586d2204a00ac0a5002a009426280a509ee19e435e81ef0a8614f420a841b0392127c0d2848306f2031a012c015014a13dc0128671043239ca012c0150576009414a8015014a13dc10c82e30256129435383b90f9e1e746cb8eb285c7009417185ab1ed90b8e10c8025052a005417183891d66029427b8549025612945e983b90b563e0483043138b4e16ac54d42e3852a3acc10c8025052a005405284f714f6209c17190170f9e1e746cb83b9125d0b8e60480a5071a0e2c2404219802a131405241df8b5626fa09ac27b03bd009614a802518bd031e27b83b5043100961718025002a19e405284f71bee031c33883110626128424f813507863c8420a8d510a76150c0e4819509d21482063c2e31eee031a0a7c4150a85031e052801509ee37dc1718679004a053c10c817b02ee1484063838e83bf0f942e7414f814a13dc6b981c903be053a10cc4f70432065429e4025814a13dc00a82e3052a00943388e72804b0e341c58389014a13dc33c86bd1812120401188e5091a06547f784770cd221d401286ac891b14f42a186cd082a21d424f86ad08ee00962d1882710de211c42d80251025120627b821503db14ec2a1851303d911fe1d283de86b311ac2398f0685c70a5400a80a50986317a14ac015060a04dc18f834905290aee33c8a22852b005418281370646283460480a509ee0a542e28223124e208a10cc4a5082a14ea00ac0151ffa0f9c10c40158576199451180a509ee086415d86650d7a0c2c18282f90ce215240f78015091a0de42b182e30c2e0d6433f86e685c70b8c1b6847b0a92295433f8b3685771524052821903de005424980fb0aba18c41bc83730a1a185c15d89b50b92029427b846d092e346215dc67f0a92271c40b881912e226242fd847f09021a943e787cd0f3a1eac68e87470576133c362450d81f602942b685c70ba219fc05284f708da14322e8c3791339171e1b68a468adb18c40f7836d0ad9157610c849301f6152400a855d06e6158c2c0835908f625bc2fd89868b030db452a811b14a10b8e1b68a7f05c62a0a2b1c5490822273c3be861688230db42088a608abb0de410c451586923a02249ce6704310d664f589ef05c716ac82a421986b20c1475983590cca288c534835906160c1417c801509260b8c1b3854906d225d44b5847b0d0a0862171c3590ce20b8c052449394d20d64185830505f219c400a80a509260b8e10082e28927124c566847b06da152451e8a190b561a146c5450d8d4a125e2f587cf0fc21dd427f8fd311b6389a249c70b12d9104608d8a6486b33b347448ecd1d1d0826411831c829f0d640d24015802a08240a7435989ee1af420d8744829f0c2c182866505f219c405284f7082207bc35e8a530f1a0de42468581014a07bc27b85491722053c5cf83590e7e19743b9878f092a044c7ed81a3083605c479c9002891b05ec7c184e888230c1462f42e3861619c405284f702f63a1c2748511010e0e3c05f8790841308241af82e2852319c40bd84e908223cb2104c3051de508062878e86804b1a441484015804a029427b8015041207bc07d820108da14fc0e4852108aa029423687fa840308241008a0f06da399c551420184122e442468b570d12399c10085f914260db4553448d81f627b47338870880b1a2425986c0858b1dd47b042099e2608242f5886718bd082678582091e0a3c542fc88c10d120802104cf0b014a05ec1b2827b058a08242888387201e) (ReplayFast.packedGroup 6 0x25461098fdc928319a42238d4b0a3e070c427460d8cea178435e86490c1a02bc4a084eb128b072429049418bc2192430680af1f1124ee3448d7091230d9c526486d86d20dac45d48158992145a057c5e11f4a1f64305889110da192427f8535015d03d607a88148e170bc413c42bb826e24ea07ac70b057603d249ec24d04ed0aee15d8815902a23cc1b68828927713ec5df487386760c0c73840f581ea21cc2d58868925f11e425c8494924f17bc27c83c9085107f606f81fc8c2f02ec05b80870106185a491c2e70c9521062f38e20900b17cc69640f591e603d2385c2e7124503d607a8841100a1c2a491c081010a38ba402c0f5108220141aa80bb0172021c040808501063d040f38e811e760e641728379014a242e71185da900b0dbc40240f58b4603d474c8903817202dc481838e81eb021404180f51edd24262f78c1a857717c404080850575241e27584e892070c2c34748fb89360f42479c08501063a9a397cdb70e5d22e62f788b891cb112c6e0842691b317bc2ba446f845a11ba46ac4f907923ef440847f38fe6365a468c5f11d3d0d8e1b18672855708b4155453b8a761aec32448cd889e37c2465c6770cf6292c2d38a4c8f071d543c148c383de14f2460c26d073122ae4558a428443151c11048b381b23772458c1f316351b7e33086b70dbd22be1b38ae28f731ee432448a795a23b0a448c5e10c161924448864a8a97152c2fb85a918c1229616787a0876319e41d848a38766137420040d781ae3782450c2310be215da44cc4f90792127a3dcc4550f71225e1fc900e83b314a40ec48919bf221b243cc5030f8112ce34484b30d891cee23c86891b92141425b84b28e57015424f472388aa21e2359c5590d650876395872d0e461cec10e44e58bde15f2084c10502121392446c6091c9d001e21f8006911300f41cf8e4b019a01b2443c44507c121fe19e824d04e521f627c84a4906316fc769462b8c563844316463f906218fa392c04105361c943fd4879859a18aa3f1c0370fc51c8607e814087af03f40ba42d78e421d3422e428f874210dc1eb41fd83fa0a3c16b4871830e010404648558aa216bc2bb47e18bd21f82246c5e30919214e2a8905a909f0fe472a4847885e117a421c6130b31146e1a7851a905b12ec49e48238ada00cc08f831e8a3717a411a852d0a3615dc19083ab00aa047c019481b8bca37da403c5590b311e963d287e88fc30bc42dd864a8c5f0ffc27144d786921f82165c2f109ae16ec328864b0aee11242a9862f05960d5413947fd9f6636fc80847a78b6e0d5c2de83410e6a09ca19bc3371c791e862a487a10f4e208c2b5460580ae1812220c43908661104682477b89a2326a140c28705020292352c1b7010603c46dd4655833206022cfc43d1c39124e21b83a107a912362a985d886b7182c2ec434789da3f920b3c06300c2226205ec0bd02ce216c25a88611f621f3468e8dc910f1072e2ac881c82cf21d405fc86110a602ba05ec06300c202f40b5886110f202fc0e58d8f0f9a34746e480bd105a018c0308166839702fc43080bd00c6018425d882d02cf059c1b3836f109e079c3fe40bf90c221e47e58505015e21d205ec35b1086201c1ad889302262154430806300c212344448ee30ef61dd43eb8793017a05b40e5887f0a5d02f644980bd017e3ec44588d75068e0e3a1adc11310c2167c1ad8505015e206c28286db1dba221a1adc021002e167c09d88610226030405e851f10aa20b443e8493111a19544238d7506b613c405f80bd00ca018c030816d032a13943388335071d195625e867f0d4a1f3c43887750ca9223643080c1017a147c057902d06ce2284427449390c2124c44680af08f640b444884950cfe1dcc68e86c48b3f216c44b849311462294057812b0b3d22964528860914702bc4578860912f218406080bd0a3e228c0578897114e22be452883c914f02bc2418861114a0dbc44d8802914b12ec36d48978906225a451c483018202f428f88610a0a225e438882c8d9b19a43668e8690ff019c0318ce5095e325242ac78d10aa212a123c43f03f6091a42ac87f06f2225c44e885491430d5467a489d8db621e243fc82710aa218425d8669096a21fc7d7889b89f639ca403c12b100d22660f3812b02c9225e1bc8897092613fc413866910e1225e4308505092613fc41386691d0e201e1b7880690e33a1c7d7486f88f212c2249c86109261414281888c90ab218443a80af0d26214e42d850510f1211e4588505112120e61aa816c90633bfc35142f985f21cfa411c8fb042609ec155481f8bda0bac325481d8bce39ba40dc87f110e12dc45042db856e0b6a359c5e10d650ba605082e8903317a463148178be6411a408c5ef1d2d20360e48d488ff703447db47c7819e39423d9c4ed1d7d109634b83470ff502ae0d780aa801b016c0064423884a1aec21142478b0a1f1c7ce4005848e1c443d98011000a37d2405c11b01491ffe34987fb89921ac2184c14706120c7a3f0c22d1a2907d60fa83808fa313147f747bb91e60dac55a47b9858206f21c0c383070203223d6c4c510611ea644b86488f47140c6c3479f812a35920d0c05100aa0682062c0b3016a18aa061c0c3018a18aa3cdc677023510a6040808708511e462258dc108411e3e21c84d10b651e361b388268eff051419a477d8bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x94031806103e605b250ac4ed1d41273607e89cc8bef16a42fb49cd899a05d2340c22d1ce917de34085f714290096012834f182125e605089cc909704a40b24827898a3b123f8c85b0972215a3c6c5a30dc50096425878d109634541b38827045a00922a7c5ed1d2515362a6854e8ad3151c2d285688d731ae43f88978951f2a241aa816782ce321c41348498d061a14424498b8d061a144c5837111dd14861aa852095130d2c6bb4a778bde0f2427c8fbe92af13ec252420b8562082a4a3c9571826251c6124a6797be299c53b486b8bde21aa543c3a5016a0f72541c07900fe3172151c42f08ba0a8c0474a818d062972245c48b091200ca53fccf90c6a335a0fbc1bb03ed15ee7f887170af5152e340854a889f26b4227881c92a30b3c4a84a7d95de29ee1b38a5094e70dbc54a4a6f850a3802534c0852011299e73c8a8e94cb140c2808b5894c7346468f8a1c94bf171c4e0497d886a25f252bcbc11ae528fe6aa81fa80fb01f415a87028f9303cc23a40a799f232d46778ce5014e331a1ecc7c907b11d5e2d98757092507d60fa8398945f13d42368651084e0394447448d850a12324f8c66b0cde1662447c427111e10824f3c0a10be6295a2d0c8b90b41226644c866d102116162da8584938b08c4173875f99121d7c20b82b0803f00bc00f813a8fbf015c3ef499994f6294a4b8c5bd114122b681a8954865b04344c043118cde19ac196859880cf0c44033489586ce293a19dc3671489019e1ee8067017621c405d867106762f02446c4cf17f121c6090812f006519560788654904b280c51747a58b4a1e92400c35513e114d60e485348ebf17a4456400d81ba0032398c6891129033e0678870859717a416545dd8cda1772063c565018d00562b280148b6710dc2d9472d89ea279a391c5bf1ffd1c8627c880088df0d3c23746038d9e1c8a2cfc4a70b3d0d6e2f0835a85c71a7c17142ed8bda180a0dbc4ed05d906560ca81b68e0b178c71946a98bc22232323c4c51d6d177624486468b0b1aa441245318036354a171c67f05c5136e5a58b670a0a2d6a15ec5d70bba114c803424789c2271210ec0531b1907ee0d88720814f029c1238c78814f136c0fd8f9d1b661ba43968585057a10fc02080d312e21c1462680a719ee08741368cd6848f07ec7ce87310ebe16144cc8ce1048e103467542478742091a26dc1fb1f3a1cc43af858500f201fc63c8ceb080e33bc4cc840d19c1029e053876b05b318cc22f419b838604140cd84da858f0b1c2ea8e6a8117034416c808a87270e4c2984a3d88f2257a51dc4f91a7528e62f683b0945f2014052474f8b7e3a622a7c5470a9e1d3a506c81f141a274a514c4f71dd9289e262889a942f17cc1d84a159e021a8a31ec6c31ad218f2461c4f71185284e2648ffe8f5b1a546ba465588921952279c4f30f59054e2f882e502a5284666a8c7f0526336a3e4c7c91842180461247c98bf217f460e43d9984630ac2fb8c28828701e402c80cd0f910046066803700da1ba4386875500f201640da843d1f8e12bc6d58011028609141ec421d83f60a6c0688041043928362248e8101e219523d2c547214e1e947da4a0b8bba175c163862c8f6f1edc31c47b98f721942503c4f9093d23ee02a88fa84230a241084a0584e2093e164824e8f270d34297c31d0cd61ac20c8c7890f26064429742a784260a9a501c5e51a5914860f88520932f178c4cb49ff936212dc4d946538a8a194c7a685d893f712ec7d849f98dfe383a34cc5ab172114861778398834b07243678699034a11540bd8520800b10c400249f7835a075a34cc4f109ee3fca311c6990a26188c36848b9875e0f723c1c02d006222e41e844bf887a149c25383d50f0612fa4fac4391df527c60f88d9c86a30d4476749ef9cfa08ec4d749ed820a06020dbc105036e060224bc34919f50c8e11d86bb092e3ab419149eb8bba103415749e9899e303a36bc5e50dad279e32f8d3a93c316ac3a546fb8086033c0c386fb02e9277e73e85788473179c14282ae826704cc11c49db890a1d1a4eac6090395274e2f682eb0ca127463078e1a86770f2c7ec432186060cec0968320939f08b454349cd8be60ac211cc2391d35271e2798542938b070c7a34497878e0f3c24e8496935f17c42bd49ad8bce0a142ee49ab87f238d209cc23902720c8a4d3c5e50be60292240c5f3090126862f8823110a519561668f2281b7041432a400f81b6003a4cec0dd1c751c9e78b8f1d1fce2e32299c6250c5a113c2ee44db89b6060210fc1fb007625c410f87270de1003e15b8702801b10c40d684ab001a003c299400d835a12ac00649998862379a4cbc5530af526561d282c2932706bc68141eb8d9e07aa4bdc1af12f5263606a806c801b00341ea4989875a0b0a4c1c0d91bbd26060e2814692ff10bc1cf83ec92fb18d4840497b886634d24bbc06101d6032229ac4490d9e14d428f4975875e34ba4b9c03b12e3036403640df81be18dc23148a3889a228a4b6c0df000f0af4003496b81be10d431a846092d3163479b42ab8bda0b9c155496789fa10824a9c5131c8125060668dd6900f013409d471780aa04ea0a0c1b10e221c5c38f81411c7e05d2356c0d91f32118a306c609100d14ce6dc800d06cb00441ea41c183820d92057c675015e18342f0853312821ab435e84ef1029) (q (ReplayFast.packedGroup 6 0x11f411041898e8a062433c8a3b0d49108627c86790ce6202424c84208e8b0de40c484fb0cf21d143f88ae88e8b062427d86790fe21d14787474f825613ec0f484c50352150c20b89568e8b285c0c44681860a1a022d0cee71de10fa61f489b688cf2fdc52444278cda276a1adc66d0ce216820c4c37903110d4e521836f12190856525819d86de24520c8c8d306da22ea0c4c189033a12d478d819d0322062459d868d115506760c88ae106a606740c88ae10cf62094213419d8312064459f8ae106a62b8433d835b084d06463a78215033a28b483d8189042a06445788467033a17ac5168ae715c611e41c4836d13361d145de4867814a173210ac2150e9f1d3c0c44017802e29a210ec0170439216e00b887090af005c52b42bd802e0af232ac0170ca9213600b8a288f73005c3dc484b802e2832170c01705c10c8e00b8322908b005c4ef483d802e27ba3c1c0170f05208e00b8a089043005c4e84605802e18122e7c0170b9d1ffe00b8e7c8a37005c28d47f7802e208a1dac01707691e5600b88448adb005c2b64359802e0d62186c0170619095e00b82568f1b005c5e041bd802e06f23c5c0171e0d191e00b86468f0b005c72b4627802e1e122a7c0171c49089e00b82268193005c0644033802e00ca148c0171a2d08560c88189033a0cec59d821507121e3423c85eb06ce20f4471419d831217ac4338626832306240ce8ae9032223dc3468290832321340c8419d8a9e0672366c96f1b4226ca32fc2630c99189e0f686a48a9f153c0c48f2f03210d6e27b86271d7600520cec78b0429064600b819d1c52064432f8661018e0e341c5895306b603241b08d6e833b005c28786cd071a06723c5c1890d1b19ec714454f8f0e062437384f70a9e3c3a0c4c18915c2109c7368352884f0dac486435386ce290a0c4c1890f160d4c47b868d05210d4e1a981890cea20921a9c78b15d206243ca8353084d1e5633a84f70fe11a3634686a48f171e2c10a878b0d4a1a340c4435386a61ffa3c5c1890cea20940c4867509ee1fc41b38369149626e4346c30506a107b6182834f1d9d074e05f881c831307b44258857167613bc0e982010d1a1a3c3c5836b15ce0624572478b860a1fdc352878b0d0611e448d8913122220846ea81711d21074e59d8b7b15d22d3c5b4891516ba074c74287f70f29215e27a81ec909713f40f64803869e33ea0f6c1ed100521261b5891a904316ac35087cf11ba2bb41b5891883db07b44d3882115c60d9c4338a44904307b44d3882116762124578836710ce294a424c479134e1a0c7368a7d0b561a8441e8a2d15ce1d14470483d86ce3a243a28a4890432cec5748b4f16d2269c5bd847906d226e4050895f1f6107b60f688038d1e19ec69d86a48fef1a0c25c8e5e8d4b21b447b837113351a3e10a842791ee0a461b78a2c842b0d9c83b420195e20dac48e41ed802e1a943f886630d6e1994347838d071608540f684b5084e005441d80a104020a420f6c01703d9109e00b821503d220ec28980c9110a025c726842707ee23ea3f8cd3b1406031a3c6c36714a51a963528ae88f0f0dac48a46a586ce292c33d8d3b1e1d1a36571836b121d06fe2a3868d037d069e00b80a11de21aac17486a5034d1d16050895e8dff09ec1678f6889b304a477843e581420ba40d383e509b11b9e1b38a4a832311b42f580a109020b9c833820f1ca5063627e881a831314040c68f3f1dd21dcc0c48786831b06340c88f108c5f0b944bc46198be6028415745c98dc2229431d4539958616ac562438195de16ac57841f5802e3df431185f5059a1b947c2417f802e0e0417781f48127005c427817f1d160fe42f0836113f2176c712847101263f121d9c3b306c2213a245c4550a3d0ece2f283f91356176c2ac8e0884eb3a2c3368274850705ec427427589de0fe44d5836109cd082600b848b0c5e00ca060c8d3042e245205fc0170dfd02f61b7890e80cb18640e54063802e0822030c4ef1b01004e01e80d50025009614184fd014200941d483b31c8d009600b803306c21b9a011c3c3140d005e012801706ae005c54d802506f202fc00b4021873a0efa00bc06500461e34012806300c209ac13180c1002e0e5c0b24017804a005c09880bc802f008400b8d15027503063c6802304d60194012884b017b0de405e40658046168c43a8aa7152612d40328aa302262a5c42b87cf0eea24bc42d4065804a21247b886a106fe1a0c449402381821e3401282e510420d54032806104ea008c11a836d1079008e060878d004a0b94410835500ca018413a8017004609044258802818303043c6802500c601841cb883882cf08ec2f885c881830094060834b10961e3401287f705ca1fc2060c4b5004a03045538167154607cc7dd874509fe22741bc802482cf2a9c0128167099503063c6802500ca018400b8023154e0304172827504823e8c33b8538818300943c680c105e21f22430c5ef1d29204e2f28e9490070dc4401478d8f1a2a3c01247f186e2204a3c6c875154e2a940898aab10c21fc4032806110ae216c13b86830f1a3b8a555cf5900492aa60f38398954f0d540124aa580c6018455184cb02d52a8e012806300c207cc0b24aa189fe230a54fc1371cea19c47dc484990921a8254ecebb0149212e012806300c2079c4254a9b89922a4a54bc4c51527) (ReplayFast.packedGroup 6 0x14fa23ec2270aba0ebc19084b114a90ebe113855d00920c441b383af096a15bc36343af844e01241b38ae30aba2bcc18a8311049a168c1a183af15ca13ac2ee847d0b360cf439c845109c511f630983430b461a74126860d01ea13ac2ee859d0a2211f42a7459d91b6138a2b7c343049a1a7418780f50b4615ba19ec24d0d3a27c42cc859b0cc222e2024c33d0b460bc449e887f0092093434e80f5061e0df403b882306f6210c064455d849a1a742d186111efe156e2cc859b0ab6382a188c31106422954522882d149112c62fa856286230c5434f83110b4609341a183670f6a2bcc5718ae1075e109c5728f8b0d1d1206480837113490c46126869d044e03d42d18343061e0c441be837b05e224f403b80750192208c4214311849a1a7411380f50b4612043088f7f0b0a0c442cd84510d6e22e2240c321068609342d1848106ce2b9c57184b115e512065248a550962291223ec2e100ee24f2190c343049a1a7418780f50b460c821e9c36b15dd0ce62d5904f0b562eea113c69f0e4e0f4c113869f06722662190c67b06060c84411848087a70dbc2ae43af88fa1a741d785090cde0f4a2b7c4270fa23b1409788230e8e0e942ce455d86e6089c34f856f0cb615744cc456f844e16ac456455d844e16ac298c36715dd12ce1b7895a896311e428284bb0d3a0f4c3378335027a1cea1e9c67f0d3a16742cc83d30bea12c43c087c0875f142423e8335027a12ca187c30f0efd089e113865b0a190ce619c83ae8a1b0dcc78642278a1a255411389cf06e22802113c2270a1b24542d4850d0672273c1d7837113f914361b9836b06de28da1d7cd150466273c33d830b01ea168c34e824d066a14c40318823075e1672240c59d075e1d1a190c23306410e0628284bb0a19089e539895483a72ab41b38a1a834f11b44bc848110661aaa091c22703a6048c1c089990b56069c0e8c36d137d069e113889303a6048c0d38381133216ac2ae870f0b5607445a284fb03ce04ac7d081a316aa2d8c0b88a4083a316ac39381d106de246c32b89470a9217ec23c8b548abb048c11382e503a60e044cc85ab06de157448d43818b562d541a48cfb09ae26fc1c08b6f022627ec3e7877506e23b8c48d813716890e0626b88130b5626fc0638638844f0e040e981a70246089c2b78191014a005425a889c8adf089c0c481a711160e042b781908dcb0db4621456f8e9617d42f28d6d0dae15bc1b68a4713ba29122b7c9b513ba26ca113c18911161f3c3ce81d302460c142b786e5044e2e1a372c56f0312069c445838103a619fc06386e50f9a347476146e5937a0dc448c456f8702048c2b789bf07ce18e61b8891a8c4f17946d8456f8ade048c0c481a711161f543708381060a356c1a482230466179474a88f30eba115c31c85f51fbe1fda2b7c1230312069c44587d50dc2074c33f85e511e60c146ad8349042633ec2b7862707723f7c1fb85f50dca259a3aeca890eb91fc648b837113751d761828d5b0692132c3a585f50fe233dc3ae85c68fe3098c34c8a5f0ebb0dc43f6469994fe33ba1c0c6990702246c091836f09ae29421c0c123034e074c0c4888b0faa1a641c085f3109a24641b784d7149d0e060e986990312069c44581230eba1fc41428dbd039621041c047f189ae1e1e48b836f14991d763ea86e10f9e1e742fe901112a224e234cc12305ca0d545544657908215120e9c1a703a6048a317c35503dd186e1aa8f5883a7074c2e4c9b906da0dc452583e71229074e0e9891506de135c52541d396f2074c2e48b6913f62d3a2e4c2e50abb0d543ae45458bce0a140e580fb0701074e33f87cd03a634747618b7683a721a42f3828501f6074c5ba853983960e0630d879483a71f3468e87d50dc2429c58284ff08ae20ac80188a516b9069e091818916fa1a640e98a55171e2b1c44587cf0f3a1a141b7891f06da270c29c8b8507020db44e186571a5615bc7a181130a8a0ee45c5881d0c3a13f40d34539a0220e06109862e844f21447a141d38312074c48f837113861a6444587cf0f3a0c145be887b02460e041a58d5b19f6084c1138f430ab62e2c1fb89ac87030c140c48b8f16fa2e14428901083a7062433d8b7d026713f43f84123824614e4342813303a62ba41c08aef0b921a920e9c1230f0e074c1b5903683a7048c09988490e9617d42fe85f906d20dac45d891703962462099c1230312247c1b58af2824704cc736855d1cda048c29c868503a62bbc516836d133617266e787cd1a3a1d2c7d98ec30bea2bac0e58aec8abb26641b3838083a729ec6e787cd1a3a28742fa86851f663b0c1b388a9149a072c527413395d21b9c574836908de26e2091c18916fa2e3c34c8af30aba222c3ea87cf15e6240c1b489c3026602842f985c90bea238427e812303a62e2a470c79d1e86084c56545c98dc224e42e482cf14de2e2a29cc189158e2b0c55e8539155a0da44c3874b0bea17f42fc8abf03962b02469c1f311851fb63f6890c918711b47e448ab89b6140c2848b4c914b140c5b4484d8bf21722162c2c50fc907be0f78f41109a230a44ecaa11f59224e29c8abc8d3306245be8699171d222e3518dcf0d0a2b1a442c61b0c3a03220c8c88b032121d64dc8371122921c6526886d86da26ea412ca390cf213ec54e48098bda36c20c4c37903111d161b78a508443))) (q (q (ReplayFast.packedGroup 6 0x2762251c1ed060a3b34352449f91d20dc44c242f98a920be2204c929125e24da17cc47905f223721f7c3ef13520dc448243ef86d20dac464435b8cd20d6a1c7c1c1071d0f6e0548b8b16fa2a045ac438796b212e45a4433f871a0e2c3c54063869e15b4031432187de3b0a13cc9cb06e2249211fcb0b125e2bea0ddc5f914c5018e3fb802d00c504de09b8a9f1f7208fc0dd417f8c4605fa0b6c16d04f226020e2c34f03e641940e28838846708cc655431383e605ba164c925125e24ca155c4b306250a4646f836f0a1509e60b7810302d905f60be81c909cd09ce3d8838684930bc4101c27904ee0b241014237802a227a113c3690b8d0856029803282cf089c19f865081531a7c2d180a9042a08dc3938167015208dc10a869f0e4e0dec11b82490b520f6a124c0a90fe1059e1a78166846f085433d80a9046e09242f5880a8493085412480a9046e168c11a8fc10cde348c3524249842a02a411b87f10b4e21d211bc0490b460aac11682e70e6a0d3c13942158152012434f8249042a048c11b823106de0a444bc82e5064216a429843218152127a10ac249015208541908a4d0b4e1ddc52543218eee02a42d182e70812127c2d38f02842b09242f680a90b461e1c2d382e706420852248c23112f1109e33b88048813207c4e98379089237ec7b443fb8bda2712190c2310ebd09260c880a5049212d43178ef2849302a412488cb046e29342d38a4b0bd2202c0c8424981520c84436836d04910c860c880a509ee00545808f308523245c2d4891a837708ac14840a9809206ec34f83210152048a1edc639137d0f161b48ae8870317cc6d8437b846a2b2a054c5a30aa202a2190c8b5037706ec4d081bb064208d40dd85a310d50c860dd82579f3e06420ddc18900921a7c091869f037612d41908b3a8377095c2f681bb16fa2d3c1e28ae90db613fc2848b5d06d6102448a41bb84ae17b402485a303760dec1ed838116910f6e024825703760dec1ed8b5917162bcc17384790a9217ec52a836b045a25e448f43db84ae06ec024837b0bda168c1c0ca630bea248a1bdc1ed03a506ee12b85ed0b46094c1bd838103762d221c0c3c516b22e2c26b84790a9217ec52a437b80920f14563425787020f6c12b837b0d1a029212bc3db06960c1468a82571ac10f6e1c0889f07020bfc35c4381802a0e04182834f1a2a3584352825781ea0d2c182831d19f6014c08f88230b461454178806304ae065424483db07f6184c1db864b082a193a1e2c5ed01ea168c0dd884a870300540c84331960e2aca12bc34b06ee1e540f88256849316a44df420b878a23620e6c5ef0aed01261c48048818b154410540a987922362024c1cd018a02a402486770b4621cc198823794a216a452641cd89f202a402485a3039a154c45081d0844b121c16541cd8152109c31280c5009203d41a184a3170e2d545c78601044a0f3c1e3847f070233a45b78583199a09240e642258152128c5c78b870c022d54062804901ea124411b822505220e044138b6e8947109c054836706e62caa248c0f50b4615e42be866d0aaa155c35d885b0945109e06280490cee168c198c551084e12443a340c58092031425883310b5221cc5264331809202a40628330896301242d1869d049a33cc2a884b10e8d031606284f986ce16a418a804909f20dcc57544f99342138e1b98ef2818b01242d180c50aa6228405481d0818b0db41b380c5015226fc57783431dd5031605480c50c4a1a7c68d8b8f09962e1c5c0834319f10316054804901ea168c34e824d163233cc06280c308a6032416085a30d3a0934679855101ea0d0c1878273059612c61d288d8872b08d468a433190e62942179c36d06de029446342cb846e089401942a9860604c473b41cd8522216c3e840a9809217a42d189c5015105163bb85cc815301240a287770152168c33b84f51d760732105c3c5160507de34f84ca83770e544908562828b01240a282310d3e17a425884cb03760f341e280f50b461ddc186851b0b9a17a42d182f10fc20cc43284145809206ec1e683c501ea168c2f4852d006605141a1830d0a361a7c25884cb0eee15dc1658667061e07dc12c85e90b463fdc25887771d5e1a7c59d84cb082e082c154829711761b344d841f784f205b417981f684a73ea407a85a30497207c32a89d283771a7c02485e90962132c07a85a309ca15d4333881906861ffc187814504960944129816d0376120432844b181ea168c38c83c914ee15d4252c55710b512062388469019102a605485510b460f143a343af88262c021bdc37d090101261b9804915d214344e78f0e80930dcc02485a715d60dec1d7449f86ce2baa1d7c36b122d07361d785eb08da0734517437d86d60da4462437b8cb6224219fc65507310cc61bd837d067e03d42d1844901922004076833088fb13140f989c688d702c46a043cb8cf2120c33943359d461f920b1c16302a20cd21c3c71b17490e161c2838701910f0e27c83cb0942127c1e1885a879713e4242829110b60f2c2524451969e12e459f43af8bd6220219ec72b09410c8607a85a30bd611b447a87b911850c4633f850318cd089e35d864a80930ebc113855d00920c441908a45067a12d425c856f14850cf6113855d00920c442d1847d0686093434e89f10b360cf419a846b08a2192435d853b02a2) (ReplayFast.packedGroup 6 0x3b745a241a98352293a112c305053e34520d4c1a9044a2e2425a8a89069635d46c987930cd60c7c11f81c516a62d0c25b8b6c844b089c4b081ed0449089e544834b044e339c35a86af099219ac18f8113046f2d4c5a18b8b1dba2db2113c227046d08fe0aa8f34846f0d2c6ba866b063e04b43c9852106a2098c12a82670446028c66b8cc7189a31e43ed828b19a5089e2648e6516da2d4c5a1818917163b740898d82844b0dc450741d396fe2e2a0d4cb31060a0d441f741719dea208c2e741258312295200ac125002a1eec00a812502e22ad40e982370ef105c600a8125159e00540928ad5097602a434186a103a602942f980a10d0228f45644125844a05c4092823f002a02a424f851b03521444341822683532ed415781a9156108960b8837b047d05c611f8225002a128c0d383e6824b08fc112801502e20492157caaf09722ac211fc23f044a00541578ab306d60da4478823713210abe11f867b044a00541578d27093d0abe11b80c6847f02a400a833109460f9c2878bb506ce2fca112c1d3002a07b4052849e83a700540e94125893e049425141d58996331a00ac225002a0fbc73681d4844b07b41124227897206a637181a8844b0054654846f03ab075400a889483ab005457641bb810a0204157404586de23f200ac015008a06ec25a8225044e07b41bd81d4844b00540228225037508de0f484d8844b089433d8e290245089625a80a90d3e089459d822782620f2443e4225844a089c342822504e615246958213107e0ee435187cf0f5604d41b587ec844b12d434286a30f9a347409882c910f907561b58369105e142a092c131024906ee0ea81bb10c201120fac5ef1a49075611281d503ea011411b801483ab39b402241bb802a01140fa81bb03aa08fa0d4c23b035108fe0f6823781520df434286a30f9a1f3c1b4836b0a160be445f41a98352358a112c1ed008907d66bd80448377011423780a48273290c25c8a44808b01147eb8138834f13dc4684139802a04e41919076827306ec0d3804501520c8c43385ef03ea04e44d08a4c83eb2a2c5388a6108f224aa0ddc86707f601120d3c323008a005483b83c9124e04ac47388d509ae0892022c015015208fc0d38367008a29ac25c8a5a808b1a1435187cf0f56152441f8d2b1cd20ee40228213148612e41ca813517cd069e11f80150152069c1b383ba834f0c8c11f839305d21a1405486a30faa1b843e78775046e296c41a81e9034e2a540dd8ef10272044c5488f3f03ea29e20d3c2e7034d0ba611f801501520ba419183bba0461a1435187cf0f5615243f98a5d1cd201141cac6850d461f3c3ba87cd06d623e43f7839511ad0ba611f8685002a02a435187cf0eea0e4c1dd8323152a2a145358a5b05d2358c510823687770e4c11f832314d6296c54280a908f202942f6892a872b11e41dd892f191e1cfa1c9c68501521a8c3e78a5d04261fcc1dc87ab0a9204d411b42c9877220fc164423f847e048a191c36700290ba61c9863e847f08fc40485cc85c30b8432642c9969e2da46e484f8847f1d3c51c886683ab0d3c1ca41a9925e0ee408981d5135d005600a86a503da06a20eac66f1d3904961918f670476049474e86c1079e15b20d4c0150d1d04de1658852802b00547eb813682e304ac26283c912ad04de34280a90d461f3c3c4879d002a07a409b817103521b1c7788803046d06a634286a30f9e1eac3ba879d022604a411f892f0a92365c7a182c9081105c605480150d0a1a8c3e7879d0f1204dc3d58afb0d8e14ea09bc4f703d2289c09584c51d5211dc0d481a312ae05c41dc8d971626135427f84170835005609b845b0d0a02a435087cf0eea1e2400a81d515f22c2427e84791602358c49783b90226029427e8ef107ca1aac17481e516220fc423a41d5802a02a409b8ae10bde0754050888308f22b8a0eac37b10cd0056342813703aa02a4342845b0d421f3c3d5879d002a2c720eac0a908b6029435087cf0f56143405085f315f62c2c23c8882826f344409581d50a7e13ec36083c9026e28544f3894c8a7f14fc58e41d589f619e40ea854b0d0a02a435087d70f2e04ac29f8b0b014a2ca428285a08a9713ec09581890d820f2409b8a1513ce219a29fc685015213ec0958a5d107e084c1dc88e7153e285424289e7046d146e28d8aae8a230dac477450f8d461f3c3d58549107e0b24695450986ce29620fac50f03e9127e284849e8947128c83f8a1887cf14441f38a188a771434063451b86d623b2288c36717d1143652e854905921fca285c36b06d222f2284c36b06d222da251c36706d6233a204c99f06da28c209cc54b0dfe17da092c125081226bc337813887f716ec1fd41238d3e048a00ec02900390aee06e84a283b303740ec400581aa001209bc2bb026d13e60c48b7c8417155410544e780f62a0a196c32f0659135e2428720828303f40a044b3856e25f200ec01d0f0512c60d7899c894710c470f41d9835e0762191cf67064510267b3883c87cf0db44c242c98772084c09a40158a92365c7a183b90426005409ac619026a0ba20ddca99144a06ec54a427989460dcc13c84b509462a241a4869f1676186c0e282611a2909e625183e709462a241a480a9060a135c68a8cfb1a46262c10981130d421f3c3ba827914ba10241b889bc84f309e4164892f06e2)) (q (ReplayFast.packedGroup 6 0x13d41428fa70dbe19941c74307850a0e3a155c5cd00c306c403080a90322168c07a83070556156414a42ab8b4e16ac155430793a611a4238879480c306c403042ed86de23b2030c37905da01842b2812485db018485442af89de185c049422193e6263c4eb822113c901866e787cf00c20abc3ea879d1e86084c18185f31e920bac17687a1013217d416f84690f2901860d88061149e0dbc030891885f31d846da42af83620642030c1b10606064403082f90bca0bac6d88dcf0f9a347433f82af06de244448985030d890abe6e787cd1a3a1a7c6218a47055e2922181c5650245024e1fc89ad0cda024a17cc5e51b623d2c27a8d810cc2064414ac285089e36f43ca406180c2198c33086d71d1617d414a42ef850a072c30e838e85d315642e742e3833a06c452541d38d3e074a108c561042103362af80cc8047121401142e187961082009c0590025081e0d8820684eb03744bd4025810a0092049c093076609d2164c1ab0df50b162f382390f3e020404d8795089e19bc05f81791d210a8e33c82a2857b179c142881d0382221413c42af90f220dc18842a38bce3b1a11ac69f04690686333830f0ffd006600c83b503410a2e34f870881a7034c15142638cee19cc25284a0849f2dcc25d8b588497147c72184550c9908fe08e81a2827304e4363423b8bc61e6a11bc9450a7908d63728a5e843f09b430d413986ce04e20dcc28513d505be65a8cc719de087c626416b82de05ac0dc81468467168c7fb80a8825b0fcc064411f823e04b4019422d8c42187c064420f8bc2083a115c5eb0c161f6424082e0800f337c6258cdd197631cc0034227990a31d46228c83190225b4637422388aa282a0fec1fd0c7506c61a781b08413171483241b183620c14768417b82f613c424483ff09d107c62a385870ee215aa0f6c0b3016a18b20e9cb851722169c27c41b183da00bc35241a9806e3e6a0bfc65f0c91058e2f28d3c828716fc35a412987b23432066c3f71c69030e26789e9111a14045ec40a387ee384a017c49702522a24017407184963ea2031c17f03a500be1a48d15035200ba02ec517047d013e4c18ddf019a31da017c3491a2a01c4017851503c2148411988f300c620847ef402f844608cc1a48071005e013c7ac82770186132c59d80a3055e23cc0f881e100c6017412740a38692088c0618235127a028a061c3410b6e089a027c397009d028e39382c4809f0d24027837302d9013e02780711026132a027c04f05de00bc119834900e2170c2db8e9901861abc35a88f30cd6199c031831f0736055c14585e51fbe3d74505854f04a210b40d88c4f00e638b406a8c68805f08d4119834900e2098c01785c1073207c40f088f300c601764428fde805f0d241318f5904aa08b4111823300e2170c0a185b7046e058c29088f30146018c017839b0abe08ec6ba8d3900ba08ac2f28f5d1416352c216825105d206c6374876107da33b202ecd39005e26042af80a303c20b2439c83e11c2a3c7c15e842d0bbe1aec1b0820904a233c4171805d03620ba66278c7300e506c63768c9f18f6325c67e8cd903623e42171c4e7197a312464e8c93199e01640d884b2859319a42af83b705170ff43ca423b84c608ec11b42798a66176211fc25119e908de1a6839882cb01541e8407180e20d2c0b2827903530d2c11f8cfa82cb08dc1a580710e1601c411b816506960c6c76788b10a2a055c35a8b3b058a02a4145416586960c7c3358fe102ca07840f984cb035105961a5816484973d241254237869601c411b826704f30c940aa8e80846f0d2c03888b10a2a0bc42da85bf099607840d48237066e0c741838a04846f08b410980710b7e16ec4588b3b0b6a168c0898189051608dc17183db14ba369c3008b748353365413c4011802233d2038c391062a01c40d44279861205aa0d4c27903510b161a48cf6857f164445c42af86963d64265816c80e309e41c88070853f11143e4428b923a0dc44e0422b8c0a0e9c11583d084a322ac26d8a6516e5059618f832d02c9058e6c983030d2e058a0bfcfeb02fd089e1278276828716dc44380c30466050c11386b10176110c334866700c60a2c1db423b82ae360a112c5f90f6d071620a8db0833716bc7af417f97022e3a038c34b00e207cc7ac82cf018608ec0bf8b9116ae2e342fc868919f618f422b8dd10a82066c112417f86963d6415f81f306fe0e0c0e28261063a19ac479817f12ee144c2a086430da108ee03880c3069612d411d837917222d5c5a385f90d1211e467d82c50d8508ee5c680c386963d6421284c90a5e09840e24071869601c459d84cb06f22e345c88b5716e217e42828cf919ea030c2454071869601c43c98d390f5a084c1288b6f16d6244c5b987fd16d208ec1b889b684a30d2c03887931aea19ac18f8d390f5a189435a82511fd633e4096834b0a4208b413180a313fe357c508428b882a104c6fb425186961eb469c8b8f168a2e046c48cf8844f1f24702839880e316dc1bc862500e2287c113834b0d5e19ac6ad831f02ae056c0a68399194a314c64c804f01aa06b463f87e303b5089e1a581439b0634540ab8da880e318941a58d83060a3454089815702b605341cc829f009e09441b08263044e3fac67f8c99199a33546528c5318fe06b40ff82b9028600dc038842d07c233a2113cb8f16aa) (ReplayFast.packedGroup 6 0x212401ac03516f219d4099419795de00bc3a241678b7a1ad201ac197059e00d40e440ff836229ea01ac1b102ce03fc7ac839916de079c01a8b450b7a2e720cbc1b114a2074411885f10392059c07f8855032e06e431282e519b506e62f885530372265a0e4c1b114f9065e2fa848d00c5059e0d88a5106ae14c207fc1b114a21a4c0c485bd1ede14c205ec37314f9029e0e480bd06ce2b8c07f8b4f06da029c4d940cd87120332038c35700e1056641885bf1b86058412440ff8cb205645a9836715c6059c5a98ab902ee2d5c1ab80fe80e316fc03840ff85f60a340cb8b510aca06245ac86011276151c42e88590d8624c43fa87e50fce1f143a483a306560ca407f8243048a09f439b87590db2124c10d81f10ffa094c5aa4167832e15940c48b5912762d440b38b570b4e2ccc3514167832e15940c48b5912762d441a28b550b4a3b0c3f485f310990566457856503122d640cb8b5110be068c5ab816716aa1ff4109821713660dcc0ac8fdc82cf0d5c33a85e105e216fc0b386bc83470dcc03041978346065a0e4c1b11489065e0e4818916b2072c5aa8b4f032e17d44f08b56839707240c48b59032e17d430481a316ae02a43a541c9934226cc0d8820c832f065c2ac81b1148a207432c4197836229140d18b570392065c5a789a10cb1065e5a985650a9206240cb8b588393068c5ab80a916a606c4522821303922d3c0c4821716b226cc6e787d50be6072c2da884d16a9072e5a98b57015207245a7818916b217cc0bb824d0d3a16642cd89f10cc225d4426864916a907262a885b10399068e2db8ae303620cea0cbc0a9205505fe3458321065105f611e8229006505ee02f807f086e1c0a0bbc0610029057e10281b1048105762f682eb055a0b7c20385da82b30a142f382dd05ca09e4337838e819b19dc0498553091a0a1440b80cd0f1a0b3474881c1060e044410c412d8b1e3c7a068c0d100f904a621787be824f1c343aa84af087a0d947e3411b807a01b445980d51945036634b86b08193385478f86d0814f0b94248409f8cea201204ec5e90b7614b43be820b0065026624187b3067a0f1c186826281170ee401840818b5e1aba03ac3a5059501ce0c48af280cb16943de8f2480bb1894094403596aa29445c78fe9123500c619a8730805714143d240179d161b5c4d5884f08d6070c00b401b8bca3a2c1fc8222800f011400380a10606018400a82e714dd001e181800708e211b402284fd00c200540d8801b01ea169c43885590d5204b42038dea803706c4181800708da018400a85e5008a006c1d88234803700d40d8804500c2240c181800708e211a427e801500ba006c3078821076a288c0bb8c3902ba30fa00dc04500c20054181800712060174236803100ca222c3e6847108d201cc201802b0cda239c34f85170996006c68540738bca13f42eb85db05020ed40e5809f017d0176238846d09fa19043228661005700ac0ee8080806b0c0c003847108d201145118665067d00c62ac86b30c121aa4015828107e60ed2015c4fd0455001e003830300c200540228565107607a43a78f450bca13f408d81cb013e08fc330817d012e0172003c303000e2094022401b94ce0db404c8580803306c47794007800e06c41164007808a018400a8303006207740f285e50aca006441086490606018400a8045006207940ee85650bca07dc00c882109fa16d4003807502be099c12f8072800f018400a80450aca1794003801989fa020c01580b9017600642144007860616d4030801503ee0114018817f03ba079431885e5030620840538fdf003600d404e812705060f7c0b58f5104d609741f98007044e032415982870cba022a053c061002a0c0c4108fdf008a13f42b283d1151a065c42b40318606011427e8061002a15940fb817f01b200c2039c5e51fbe029c1e8879080bb0724410403180c2005418181f702fe18c402284fd006233dc039807702b209a40d18bbf02ee2082018c1f7008a00c41378c37026500c61818061002a07dc0bf81b1008a13f40c18565013e01741e8803102f6090428b8ebb187a30cc61d8c31082230b202ec045013e018400a830303ee05fc2f284fd085235ac4b381cb07ee00cc02e878d04ca0974108417f8bca083c30587d91fbe19240bf858504d6096c1ef80a681b303d42d381cb013e02fc0be85f50c12074c5318abe80e7315468480d900e61bcc3a6846508be305c217851707f2341a141c4fd013a414a11fc5e509fa351c2158e4d07ee059200cc01907a1088e11185d6845b01844a684bd18b50196141866d00c908ae04f81cb02f90886628894118f9072e0bc823e82fb3f7c77b8289006504b64428080813f049c4d1406180c20c0a04ccb17044102062f28ef70bae0a04096406589fa0fe436b889702fa122a030c2ff008b06c4022806500c20ce2032c061002a01944ea85cc80cb01142d38061052101160308015008a17340328081054e0a42040c5e5050a08e404f8099019a02043c681c1067e08b41f985da808b018400a8045215e24b44f085cd0bea17f40e58290808b018400a82ab008a0a14718838d07160fcc115404580c20c24157830f06ce0c241578061061e0c448578fad0a060112188c06111fd0c3e51586a30f9a3474857904120ee28cc3d18a18855f018400a82ab055e0c2603080150556)))) (q (q (ReplayFast.packedGroup 6 0x34e05880b3016a0344662852919421e1463680e91282311a028c0d1198a14a465080ef197202c405980b50f0a31b40748c4708660e8402887af0df21bd43ac8761092614041f5405181660a3414d8293195e32dc73585c307da07dc3b2400b9992002c660805118da034c65080df81d206e2069c07900be034466284330196034c2588db481a7037c0688cc50866034c62380eb19720ad465b81dd0ed21d8c37b810919860e844fa80f08213032c05985d50ff632bc735828d06c207d404840df999a037c65c80eb0371037e03c805f01a2331415b863512d609d43b58ca100ff1bb407481d280a3002c660805f1992034466280e501c632e465080df198601fc0288ccd056e18d413a405181c2311c0688cc5199204240288cbe821310cc01e8f9a80a3330c03f80e3194206bc0728cb901c2311c02f80d1198a02d40598051196e0ad436e82750afe18c40f686291c260622028c0511986038c65080e5197203840688cc5021206a41508def02bd06a66238973195d04260d7805f01a2331421980cb0dd21bbc37989930e3e1d3423182d303b5037e06f86f30e9a034466284330351037e0708c4701a207a4662400b81a233146648433001607c4661810918da03840728c471972037c3b586ed03d310340f441099992002c0f88cc301a2331421981090df21bf4376874d01be32e407581d28213332400581f119860eb405680d3188e03ac0748cb919420adc15a8ccd196e17546ae87fb1f8613bc6578c8b0212081410a41f78dda38b20fac187193507c60688cc5086607743b587690dda1d8c0f88cb901ca03ac0e98c6c83e3034466282b5196e07c45438cbe83e33e5426880f083d322cc65f41dd81a233140d4c0cb08b9002e0688cc5199210cc0058c6d01c203940718c47197206a406f8129198506a66238ca101a2331406580590ed61d9c37684b1000601b206fc0d1198a25ac06f8ccd1312332a005c0d1198a3324219800b194203a40d48c468373311c069c03701a233142198f9a801701e40688cc5199210cc05981b90ec212c402c80010016311c0758cb90e72330c06983ed051a0a6c14985c3195e39ac65b41b981a233140658db483431ce466140ed991601be0dd8cc2809703ac65c805f01a2331421880e118da039c37a86fd0e9a1d84065804b199201bc66183a10b660fb426685c31fe6180c29186311a7d01be0758cb901d232840708c6d186a0e9c0798cb701da01ba025c0eb1972038463680d1198a03a465080e70dfa1d3421880cb0a5206bc2308631009503ce2ea835d114625a47c940ed80821ccc03c80d1198a02d415a827f0e5212c42e18c9b1992138420040e78ff601be1338cae80970344662843100be039c661804b01c231b403c80eb1972032c1338caf00820a6c03786f5011d01be06880cb186a1e6415a8cb70baa01bc205835d0b1a16242d882e11c2d039e02580e118da03ac65c80d1198a10c402f80cb016a02cc61a83a104ce32bc02087fb05361bd43838761056a0fb465b85c3194e18a41ae86cb0b6225a43e981b881a3039c0768c6d188e034471640f186c2326a068c6eb0dee03b462380e718da00dc0788ca101e632e406580d10356068464d41bb8306061c64d81051f9d03460798cb901ce31b40768c470376333437586f701a225043fd828d052632bc1638cb681a3330c06881e9198103460ee8cc70dd21d5437681bb199a03b4623805901ce31b40798cb9016210dc249828f01a2129c2bf8cb719923e4c70486cf0ba611cc12541e9998606ec66680ed188e039c63680f304ee2654320858f197e07b444481e58aca06220eec1bb199a03b40788ca101ce31b40798cb903ca322c0ee812d04ed079637586f7053a1f1a0eeccc10376333437485351992049c0a68c90837703b462380e718da00dc065806d03ba330421f80f319720adc0768c4700b2039c636807901e2328406586e903761e640d58c9a83bb03cc65c82b701da311c02c80e718da00dc0788ca10e72330c21d8729193606ec71641d39c5a311a0ddc6eb0dee03cc65c80ed188e039c636803701960686047829306c232da0b7c62519fd030e0e38e4280bb17c4118805d09ca19dc35e841d03a606ec0b783cd1142199c14681a11af2030a0d0cff7046600541a181a104b208820b7c2e503a501761fd89a10be219dc2de816f0aa607740f286bd1fae253c277837900b9030e0d88427128501760618b3b0996145c02e41e5884e07742de820083bb0e042de867703ba07d426541dd934205bc2a985bd07f617c433b81dd03ca189435e8fd709de2cec28b82511a1907960b7855303c907760b7855303ba07961c48379002907764d0816f0aa60fec031416f846217c433b89af02de074e35e841d056105be33b85f1046226bc7eb88110d7a104c12d826b046209b42de828d0aca132c59d816e8147077c05141d186f20bac4e9881f08921e542e880e714dd073676187e90dc224c445381fd0449072e1b7891c8393129c2cf875b0ea213020e0ca4d0b4a292a0dcc49907a1069640681a4832f1794447411186d20db4556802f143503fe52a8965024902f601a8b8d01fe2bbc0178111017a048a088c677032e392448d40a38aa6205c33b8093050a20744d680a30f1a2334748829503820bbc08882e8832f0dbc528802f07a500d601a891b032e) (q (ReplayFast.packedGroup 6 0x1c74376800a801f000c06880cb008632840378051197e025c623811b0dd21bbc389871f0072326c00781d70a463564266817501fa01a2007c051197e03440218097188e046c379874d198a017c63680e51972003c6ac852312d607ac666400f80be31b40218ca10072326c0c28c8b009a000c0838051197e025c00780d1188e046c374876100ee331405684cd1f2a330c1d6856d00ce201a01cc051197e03440218097188e046c374876100ee000c66280b1021e0604809803880bf014465f80d10086025c623811b0dd21d8403b8ca100063314058818700be326c661810f030213347ca409780ee01440218ca1000602c40708c6d012e061c0c78c9b1916043c1828181008e04ec0ad87b2812f014465f80d1198a038463680eb1972000c0218ca100de185437a86fd0e261d343e18ccd065a0d7c0f58c91139a326a03bc18301a2331403b8c471c72025c63640778306014465f804301a2331407580e1197231b430a86fd0e9a1f0c0d28ccc80a3014403b8c4680df06b4034c32d1921017e0c7805e80a3000c03480431942383466080f101ca32e402c8051192206b40688cc50862032c6f186ed00fa015e1ae8cb680a3000c058810d0616051a021c043197e02b405a80b3037a32e4058878518da03a46238e2d0dd61bdc01b80030cd619c406580ad186a25043fd808d051a003465781831936015c103818b0f1a0f1c182801f1915010e05680b5016606f465c80b10f0a31b40748c47000619ac33880d1198a032c61a8043193638e44a0818b051a0a6c6458caf020e014c10e8207073615947d54043816202cc05a878518da02b40de8cb901d2311c00689408073133401c400d800619bc3358671186a0a4c00640399f2a330a006c363196d002e6f18c468013060c0d8813a800703b465f8043198e0024623806f18da038c65080d1198a14ac0728cb900b2002c06580b1015a30d40288cc1086203cc66682b70c6a25ac00686ad0ece3244001803900761e647fa8c8b195e06ac081833319361f4c10e84df01b503ce068806f18da010c071800b016a1b3c0f58f8909d6150a076c043198e0024623806f18da038c65080d1198a14ac005800f0236034e379874d02520682037c0d3197e02b405a800b016601bc65081bd1972002462380d1198a38b44a086e90de60a3414d82930ec21d346578cb70f9639ac66685c30baa25fc66140d3815a02d400580b300de32840de8cb90012311c0688cc51c5a2504379828d05360a4c3a68caf196e1f2c02b815f1cd633342b885d501a610bc661406f8012311c01b8043198e002c0688cc50a56263437586f30dee1d340688cc5019602c47e1808d08ba322c217806e80bf06ec64540098086331c00580d1198a032c05880e101d231b4650852b00be32fc0048183031e061c6458c9b037627b466184cd085e0be47ca400981c231b40688cc500be32fc0048cc10086331c0748ca10a5603ac65c80cb0c2a1bf43a684650f8618dc666812d1995017e0048a87198100260688cc5086203a465080e118da010c663800b05761dac3b487590ec61bdc7e18c8b00be00241ea80e78956052c648405f81c231b40748ca11f86322c06580b1011a03b40c18187099a012e4f68c9a8087002c0288cc100be31b4079804b197e034466280eb1972010c66686350f8602f43b4864f0dee039a021c1eb00860344662839d099a042464d84e119863e543b2875302c607941e0410981d2328416480f90211012e07980eb1972017c63680d1198a014466084310196064c65787fb0dfa1d343e1845f199a18dc0258cca832703cc0758cb900be31b40288cc1001603446628163031215c42b98ccb0c6e194405e416381d232840688cc50862032c235852308ba1da437b8fc30213056c64540f380be31b40288cc10016311c07880ad016a02cc65081bd197238b437586f7053a1eba078cc6d188e00dc0688cc50862032c0fb86f90eca1dac22e85231ab21334076c0cb01623f0c04685b301d902260c98e3880bf03840718c471942378c0688cc500160144660800f197e10c406586e90de21bcc39e874d01e2118c29180e31942039465c80d1198a032c0798ccd01120adc02f8e59039e0b6a079c6cf08d503c63aa800b00a203840078cbf01ca32e462380d1198a33043188635199a38242bf8ded01131034661400f81ca32e40708c4701a233146608431019600f40788ce300da15fc37986ed0e9a003c31886351c123332007c0d1198a038c65080e5197210c402f80cb186a211c2318cc30a46091c64d807b0356003c03e8ccd01e632da028c00b016a30d4028808918da03c607080e504ed022661a80b5001601446658e0d01a2331406580f1197203ac623816302123334044844b07c6330c36488470c6234ca084c43505b102260688089001630d42c981090845058e0fb876a8213137445181631ab103c600580d1198a30d405a805119960b3c31b8e15117202f42ca864e80a30afc70a400b81a2331405a80b1016630d46648433001614a465080e90f0a03bc6238c6d1972014466080d3025a0f841ad858a81a7034466280cb199638b431b8de480a333240288cc3016202cc05a80d1198a14a4650878518da01e40748c4700b203bc65c843301a60a3414d8293195e32dc1638e6b199a170c15b863509661f0c28386070edd) (ReplayFast.packedGroup 6 0x38e46364017830606640cf8c9b1d7a01ec0d580bd02b603740008c35188e016401e88b300d61ba437783910e3e075c22c879905660b4c65c82f7054a1af2007c00d000a00040ad8c4701aa005c64d800f033e007437487611d7a34dc23a840719921114661878f198100760018cbf000a056c6ee8c46801f000c65f800502b6311c01e8183001d005e0018cbf000a056c623803d03060664007ce3718d900360028009099500160048cc71676331c0018cbf000234e40068005198a029c00780e7198228d470a400f8a2e133462388b30dd21d847ca8cc3089a380c2e2851e801b332469c869f198e00340078ca0801b0524006400f800632fc29381c919821ce4661839f0872003c623803d01aa01b412886e9099a1d841f5400f8296003664884a9014d000e0068cc10006331c0078cc9094e029a007c0030012331c59d800d1982029c07384ab1922052406c8208800b1c8c69b4003800a10542098002800b00240ab8ca1029a32440d6815b188e0354265800d198233142188005095e3324007816503120ea41d583a7102a330c2668e55002e16cc0e187610a3e1d9c22a845f199a2b6c7f5400f9982331406a84cb001e00d400e8571195e378437486eb0dda1d543b086f70042330c206824718da033c64d402182f60a3c2d985ff099a3fcc666401d9996339c31b86331972333416084551dde1a54315400f8bd216e40f180af19ce11540cd87a8801b01540048c350fba0034007847f0aa20ef434a8b3b03a9003e0d88716801b002402a83a50fba13f40068029004e03d44848f970b5a332a006c11d001201543ee83a5084e003464d807b0066003c6638075003a2654666802102aa052c1368ca10b7a02747058c911972297c6988cc900b60adc0558cc4804317bc03a801d132a33346578cc703f20e942b28c470076008404e81371c160a7c2258cc9198a11042928f9a8043311c6578cb901ae1c943798c6d0e9a105c3e58cc4801f002402a87dd0306003464d8e0d02b605340ab8cc9188e324465080d50282003c3ef847f09961a54062400f8dde03546f08cae801b002402a87dd010604143ff83a50bde003427e8199026e2392006c0550fba17bc0d8857a80130024098812b21562922004c0211982003c1d28009198a003466385251c163322007c023188e0024662800d198e00846608cbf0f66003c06988b280470024662800d198e008466080371922016c0aa80471942048409580dd0a5606b4431803f0082008c01c4041998e3314650852b199601041308cb90c6e02f435a8b711d02012402280150e0a2da2020cccb197e219465788450ace2da201fc009198a00346638021198200dc6488155194214ac43181ad01ba04ac02d83a50072332c01f82610d6a2dc4024804504662da201fcccb198a32e431b80bd07ba114c327403984da0b0c65c8ccd12d610d415b86d4806f00346638009198a00846608039199214940958739006d00e670687b31aad00de6618cc9036e2d6c085877a804300346638009198a000461a80a7094e12ac6648c91025e04840958149038e3864650852b10ca00842768483061605c45b580370a3e2dcc2268455199a18045b68093032d00de27681890d360262010c3890a2d003e29585251942350c664400d8012331424d8cbf091e056c623803d11661bac3a08021077e002e660839f03410026004800b1982071461a8a070cd219c44ba400b8012008c663800d0f66002a006c00d19420024663848f08060f2466183a1001e062425f80c31991003e2018cc3079200346508009198e123c64884ab0742062425f84930eae33243ad84cd088e147438881c303f6326a006c009038a331c65f87b305aa06540a48cc9193632442548a3f0b3d002624d8cbf02b6311c247815700123282005cd2f1982029c25584a7192233240e385188013035401e806d0dd61d0401083bf19820e6c6974003986a1af2000c00118da038462380e51972003c664800b1942034466280cb0012000c65b400980b206bc219807d0dda378a001c35d000500060078cc9001632840688cc50a5210cc065807908ba1da43b3876d0dee1c7c00481d9011a00040208037096232bc623826119720b440484009801a322c0058ca1001202c40c18187009500360688cc5001e33240058ca10a5210cc065803f031e203c046400b801e332405a80b101661e140778c6d1972002c64580390e2a010c0068c9b0366062c07c8172808700e437c80b1016602d43c28c6d01d2311c01b80cb011d00e605880b3016a1e1403f8c6c801700240078cc9032a326c0d98003016202cc05a878518da01e40748c47006e03bc65c80d1198a003c6648433009e0ad402b4009899a002c02f8c9b007231b40c3818b1942322c07480ef0012014c138400980061334005805f193600e4636818b1916041c0078347001100e60078003099a017c1a38c9b0016060c0718ca1030a322c0838305100d002e0688cc5001e33240058c6d007232840748c4700861494663805102a2324403383d700be326a033c1f70e29017e1af800280a3003c6648003036606d464d8c91065e3ae2021c0391942002c636800f01be332201cc00f199206bc0688cc50a52032c0eb800f1992034466285290866032c16b400b80060cb40688cc5001e33240718ca10a5203840658c9113ee))) (q (q (ReplayFast.packedGroup 6 0x3b5c000816106823d7c17282028023109c0524003810a021c05c80bb121500061ab86b50b7e06c40008d931436000c35a85bd003e02f435a8001105200f42fe85a30d6219f4333866b1a720e443fe852106ea1b0c00287e9149e1b8415e863b053225ba001c0011a722952000c001028602f2000c01d0d6a16f401e80010bfa0ee4358867d0d861f943ce8569002d000600d8d390002029c5b990a9096e252c5a440019b26000c0b680030036007418a81e703c228d435a8d930cea16f4013816b028e1c5c24e80011bee1ad412d82551b2628d439a8d391d6a107c14b89c2800311fc31886bd072e107c20a800119ca313464a869918f238240084003800600c40aa8c8c803b34e46c9802b158e029c6c9802b007e2aec0f7801c807f000c35886691b263b745038ab6805700f402086b50b7a1ac401f867d05f6005c05385470056366c3f287e70f8a1d24256832a808334e41b7836d123e3b644e1403f82ce0bec01f836f06da244c76c89b6807f029c18a803d0d6219a40f78ec506a6005c18a847906de06fc060872d117500f601e8315146a00fc76c8786807f00fc01e8a3506de0db4179818d118d00fe01e86b1146a07bc1b7836d0e5a231a01ec1b1146a2932018c8c10d69006e0f986b51b2600f2001c6b10cd6044c18f8031146a2934021803102261ad42d186b10cfa19a451a8d391b2600fc020801b000613d446981f31eb637441808eb908ae08dc48383f9008a045c5a0404592b608944ac401b9a7228d40188043007e0104291801a8083257408b8bb88007000c4a4401b822600fc02280310d62199c3348a350d6a34e428285bf008e045c23c84b712b601042fc895900362cf2023ca350062010c01f8596808b00c4358866b02260c7c3348a3514da01145cb810106de24d2022c6b10cd6044c18f8a35006229b408b803f126900c601886b10cd6044c18f8669008a381c52140458d6a16f4418803102261ac43348d391c0e2d2405e8017062e1ff2018c045022e00c469c803f123d011601886b10cd6044c18f80fe806300c408986b5043e0c4a018c0a7006220c405e40418a0a0104398403188f21ac43358113063e17f40188a49096e14146cd8041880a1fac09e87971dce05a2018c0410d6219f408b8115023200fc17d89130bfa11e425b85051b3600c420287e500b61f143fc854c8083364c01f8041008a045c4754045807e010c0208d9305d9010e35886690226381a020c1131b261ac4335831f143500fe35a8d9303ce00f6460816c8077169405e4015802a0d5401e803b002a13cc23e83790c8e02dc79e8df2802b00f401d874f002a00f4154868e807b00f40d88138807b00fc01e8450807f17bc7ea803b807606c434f8c43007e09cc020842706da171a020c1b10d3e00ec0208c42807f00f401f404186de1fb201fc03b03620a2a01ec37302ed00ee01d8177002e06c405384bb149200ec68782fb0d06005425a80a91132084c1b786a30f9e1d0c18c81131226029444d8f63090e12140be889880770dcc0d8846706ce344201cc5ed0b7e134a016c6870b4a0012013c02d004e0f0c6fe403780921a8a006c0a306f2003201ac1331f3e005a019c1df002d00a61b9868e80470d9c5794021802e00742138111130d00761b788ea802f005c4dc83c50b92005e010801715d200740388b7a803b008400b8ae910d213e401180a91b9e0b8c0148665006613fc00e8b6920060dd41bb835880671f3468e8d9909f100a6511802080470a144ea81d10b461d2c2fa815c8043007c55e801706e62ba200ec01d09f1007e00b8ae9005e292c0ce801715d20c9c0918b7b0cea00bc525836d100a26e200ec505014d005e0d886e680270b940a982310f4d003e20c8a6e801b109c066400b99ce05ba001c117000500260d88a52800b17e40e64003801600144e4800915f201c42db800d0b7a2e941bc8002801b002c0048af90b6e0d5c00289c900e2339c35780030cce25c45d2400b975a00340078ba500c2002a007c005139206c452c8427207900361b9800b95f200260d8850880072ebc5d5800500062722002c1b10e01000e5d385a50bfa0e4434382e50ffa084c0e68fdd17510006002800102ae3282000c005029a324400680a702b6311c06a8003197e000434981890aca02047d580c9073a3302000c003197e00041ce800a80030004002815b188e000c65f803d01aa01b437587410dd21d8400784b502260efc23c84950ee60bd40048cc10e72330c0098c9b060a005c12884391f99005e66084b5186a33244378e151c8a19f42c9858b0ab5004e3b0870d1a9e27d4348886e801300140ad8c47000632fc01e80d500da1ba43b08001001a049c6648815099a13bc2d986171986091c1fa8c9b023e01ec07e81f900250006007800502b6311c06a8003197e00f40068009003e053464881ad000234bc660839d00da029c37486eb095e1c4c3b0874119920f042b281891c8620540e184cd19360f5c2d981871986101c6364001800a0024007814d192206b4006800102b6311c0018cbf007a016425a8113198a22cc05386e90dd61c343a08017009a24fc403901d01ee326c09f807b0d220074661840f1d6900763b0839f12fe3e541e083bf0da6152423d8f3f05fa3d4a00bccc5011231b2007c00502b6311c0068003197e060c0078cc5002e) (ReplayFast.packedGroup 5 0x5a000c019005e004400380011486009c52a85bd014e00545098a488003001c00c8001005e130c31380248023001c00c8001004e0db44e1801d0992029c4d889b7002a004400b4015800e000425a80050042359c2de80bd0cce17f4045857480230064003800b805e19d40998190800b06c40028009800e19d401a868e800b17cc0028007005e1aec004881b149d002635d8007000a206c4b1400586e600bc00380050b4616dc1ab8009017a006c2f78017038200ec436400586e6001405e8009800e16dc1ab8158800b001431885c3005e00240c4812506da17cc4e14009800e0d5c2db8d670b7a1a4c031800a800b18c42e180070bf2001400b85b706ae16f4005400586e600241c880070b6e2afc345800480130e443438004800f002400881b1000e17842f385e309c6048a003c0090062001c00a87cd1a3a1f3c3ce801f00661afc01480110012240c14281df002e001c01b82390ca6084c024856a800f00a4008801f03be001c0044037812a026c18583851d22113c0bc80be8063007c01480310346002200fc1b1001200cc01480111de6068c00b823b003e0db44db8037136a140c36d8029002206c477980090346005c11d83e8806f00a40d88ef30012068c0a78016803f00a40d88ef30012068c00b86771b2200cc01481b11de6004400481a3002e08ec2338d8f0f9a34745248373003e1e8c5234033836200a400880331de6077c092836700e500ce01480110012009c52a836d034600cc4e1402983620024008868f03220a140d18153002d004600481b1006e00440148176806f00240088177002a1f3c3d5879d015200dc2a48d971e860ee41098135018d00de004801102ee06c4527836706e62bb2008c0170362004402e80248063109c00b4025814a0642008cfd7002d00260049031005e294c0e58031017a00dc5b880110312005c5c8803d171202942a489a701420b9482e8f69045e09ec012803f06e6172c562403f89fe140c7438b64807b00440c48b91002e00c405e802f14a621dc62c8285058a179c07d82130a721ff45c14011805e294c0088b8903be3162008c0370b86004201bc02f14a631641b98ac506f22e443458391006202f40d38017006e00ec3fe800504260b145c44037851a0de45c8868b006200bc52982fb017a21dc5c18545171217e40bf893103fe0ae4397827c80630024818836f05fe2472003c007002d00ae0d8868e804f062402e81890362095a010c02105e206c41fd8144804316e42f486511af2199c1d78536803f008450d4015871201243538dcf070e06c40248dcf006e1a0c53a836d13c61a9c00a82a3049d007626380008037)) (q (ReplayFast.packedGroup 2 0xac002c0051882001a005c0010016027c003400b804e247c1b5836f15e600bc52a40038006009c0d88a550046000c013802f14aa001c0c690a88007002c05e8fb30fca1e742fe8001004e0014001801720222544032400380060032005c007000200e41738005000e19d400786bc8003006400080070016) (ReplayFast.packedGroup 1 0x6c40038009000200142db8786800300340178005000642940068391001600040038071002602f40168016801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24998 : (runProg 6 (evenMask 217) (s24998,get4 s24998 0) p24998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4107,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z828 1),Z5300,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1923,Z5842,Z1923,Z1923⟩,Z2836⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4567,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),Z5395,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2102 57),Z7018,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z404 1),Z4985,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1256 u29 29),Z5614,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2402,Z7809,Z2402,Z2402⟩,Z3384⟩,⟨⟨Z647,Z5206,Z647,Z647⟩,⟨(R u95 Z1588 95),(R (R Z5699 u36 36) u100 100),(R u95 Z1588 95),(R u95 Z1588 95)⟩,Z2619,Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z5319,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1971 102),Z5866,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2866⟩,⟨⟨(R u102 Z293 102),Z4666,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1108,Z5412,Z1108,Z1108⟩,⟨Z2185,(R Z7413 u28 28),Z2185,Z2185⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u76 Z470 76),Z5013,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1338,Z5636,Z1338,Z1338⟩,(R Z2453 u107 107),Z3475⟩,⟨⟨(R Z699 u94 94),Z5239,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),Z5766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2665,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z5351,Z915,Z915⟩,⟨(R u7 Z1997 7),Z6706,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2910⟩,⟨⟨(R u71 Z329 71),Z4929,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5450 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7590 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z515 u12 12),Z5033,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,(R (R Z5667 u36 36) u100 100),Z1427,Z1427⟩,(R Z2505 u128 128),Z3560⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5256 u36 36) u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5788,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2713 u100 100),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4486 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5379,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2054 u38 38),Z6928,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z361 71),Z4948,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R (R Z5588 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,(R Z7744 u28 28),Z2336,Z2336⟩,Z3335⟩,⟨⟨(R u76 Z590 76),Z5052,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5683 u36 36) u100 100),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,(R u121 Z2551 121),Z3661⟩,⟨⟨(R u76 Z790 76),(R Z5283 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5821,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u126 Z2800 126),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5304,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1955 102),Z5848,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2852⟩,⟨⟨Z247,Z4586,Z247,Z247⟩,⟨(R u93 Z1067 93),Z5399,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2126 121),Z7079,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5618 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,Z7844,Z2413,Z2413⟩,Z3415⟩,⟨⟨(R u30 Z655 30),Z5212,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5703 u36 36) u100 100),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,Z2640,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4268 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5325,Z897,Z897⟩,⟨(R u102 Z1975 102),Z5871,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2874⟩,⟨⟨(R u7 Z310 7),Z4715,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1123 u94 94),Z5416,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z7464,Z2196,Z2196⟩,Z3105⟩,⟨⟨(R u76 Z478 76),Z5017,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5642,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2463,Z3498⟩,⟨⟨(R Z704 u94 94),Z5243,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),Z5770,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2671,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4334 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R (R Z5356 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2013 71),Z6815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z333 71),Z4933,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5469,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u76 Z2287 76),(R Z7594 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3254⟩,⟨⟨(R u76 Z573 76),Z5037,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1431 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2512 57),Z3575⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5270,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1755 102),(R Z5798 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R Z2740 u54 54) u61 61),Z3840⟩⟩,⟨⟨⟨Z141,(R (R Z4492 u36 36) u100 100),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z5383 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z2059 102),Z6943,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),Z4953,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5592 u36 36) u100 100),Z1222,Z1222⟩,⟨(R Z2346 u125 125),(R Z7753 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3351⟩,⟨⟨(R u76 Z595 76),Z5056,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5687 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2581 u54 54) u58 58),Z3690⟩,⟨⟨(R u76 Z797 76),Z5288,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1888,Z5827,Z1888,Z1888⟩,(R u126 Z2809 126),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4202,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5309,Z859,Z859⟩,⟨(R u102 Z1960 102),Z5855,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2856⟩,⟨⟨(R Z271 u38 38),(R Z4614 u107 107),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u30 Z1078 30),Z5403,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2151,(R Z7217 u28 28),Z2151,Z2151⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4994 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5625,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2431,Z3427⟩,⟨⟨(R u30 Z664 30),Z5216,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1606,(R (R Z5707 u36 36) u100 100),Z1606,Z1606⟩,Z2647,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4287,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z5343 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),Z6334,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878⟩,⟨⟨(R u71 Z320 71),Z4730,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R Z5434 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,Z7508,Z2210,Z2210⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z482 76),(R Z5021 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u95 Z1384 95),Z5648,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R (R Z2480 u46 46) u64 64),Z3506⟩,⟨⟨(R u7 Z716 7),(R (R Z5248 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u84 Z2696 84),Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4438,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R (R Z5360 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),(R Z6846 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z337 7),Z4939,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R Z5478 u107 107),Z1184,Z1184⟩,⟨Z2310,Z7639,Z2310,Z2310⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z579 76),Z5041,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1435 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2535 121),Z3633⟩,⟨⟨Z773,Z5275,Z773,Z773⟩,⟨(R Z1762 u100 100),(R Z5803 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2745 u61 61),Z3860⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4502 u36 36) u100 100),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1017 84),(R Z5387 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z2072 102),Z6978,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z369 71),Z4960,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),(R (R Z5596 u36 36) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 Z2384 126),(R Z7760 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3357⟩,⟨⟨Z599,Z5198,Z599,Z599⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5691 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2602,Z3696⟩,⟨⟨(R u76 Z801 76),Z5292,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 Z2816 126),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z5314,Z883,Z883⟩,⟨(R u102 Z1965 102),Z5861,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2862⟩,⟨⟨(R u102 Z289 102),Z4642,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u30 Z1087 30),Z5407,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2164,(R Z7256 u28 28),Z2164,Z2164⟩,(R u121 Z3055 121)⟩,⟨⟨Z460,(R (R Z4998 u36 36) u100 100),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),Z5630,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2449 u107 107),Z3447⟩,⟨⟨Z683,Z5221,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5758 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2661,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4301,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5347,Z907,Z907⟩,⟨(R u7 Z1992 7),(R Z6562 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4924,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z7578 u28 28),Z2245,Z2245⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,(R Z5027 u107 107),Z486,Z486⟩,⟨(R u84 Z1422 84),Z5652,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2491,Z3546⟩,⟨⟨(R u71 Z736 71),(R (R Z5252 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,Z2703,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4477 u36 36) u100 100) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2038,Z6924,Z2038,Z2038⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),Z4944,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z5493,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7694 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3321⟩,⟨⟨(R u76 Z586 76),Z5047,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2544 121),Z3645⟩,⟨⟨Z782,(R Z5279 u107 107),Z782,Z782⟩,⟨Z1791,(R Z5816 u107 107),Z1791,Z1791⟩,(R Z2767 u125 125),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4510 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1022 84),Z5391,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),(R Z6997 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),Z4981,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5610,Z1235,Z1235⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7765 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3375⟩,⟨⟨(R u93 Z631 93),Z5202,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5695 u36 36) u100 100),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,Z2610,Z3712⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u102 Z1905 102),Z5837,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2827,(R (R Z4075 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1951 102),Z5844,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2839⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4574,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),Z5396,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),Z7027,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z415 65),Z4986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5615,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2404,Z7812,Z2404,Z2404⟩,Z3385⟩,⟨⟨Z652,Z5207,Z652,Z652⟩,⟨(R u95 Z1589 95),(R (R Z5700 u36 36) u100 100),(R u95 Z1589 95),(R u95 Z1589 95)⟩,Z2623,Z3725⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4261,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),Z5320,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1972 102),Z5868,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2868⟩,⟨⟨Z294,Z4670,Z294,Z294⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨Z2187,Z7418,Z2187,Z2187⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z472,Z5014,Z472,Z472⟩,⟨(R Z1339 u94 94),Z5639,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2454,Z3489⟩,⟨⟨(R Z701 u94 94),Z5240,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1677 1),Z5767,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2666,Z3782⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5353 u36 36) u100 100),Z932,Z932⟩,⟨(R u71 Z2007 71),Z6715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2914⟩,⟨⟨(R u71 Z330 71),Z4930,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5451 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,(R Z7591 u28 28),Z2280,Z2280⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R Z518 u12 12),Z5034,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5668 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2506 u128 128),Z3564⟩,⟨⟨(R u71 Z746 71),(R (R Z5257 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1743 102),(R Z5790 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2719,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4487 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),Z5380,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2055 u36 36),Z6929,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),Z4949,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R (R (R Z5589 u36 36) u100 100) u107 107),Z1217,Z1217⟩,⟨(R Z2342 u125 125),(R Z7749 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3337⟩,⟨⟨(R u76 Z591 76),Z5053,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1490 93),(R (R Z5684 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2556,Z3663⟩,⟨⟨Z794,(R Z5284 u107 107),Z794,Z794⟩,⟨(R Z1817 u107 107),Z5822,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2803 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4189,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1956 102),Z5849,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2853⟩,⟨⟨Z268,Z4587,Z268,Z268⟩,⟨Z1072,Z5400,Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z424 65),Z4990,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5619 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2415,Z7849,Z2415,Z2415⟩,Z3417⟩,⟨⟨Z657,(R Z5213 u107 107),Z657,Z657⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z5704 u36 36) u100 100),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,Z2642,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4275,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,Z5326,Z899,Z899⟩,⟨(R u102 Z1976 102),Z5872,(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2875⟩,⟨⟨(R u7 Z317 7),Z4718,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5417,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z7465,Z2198,Z2198⟩,Z3117⟩,⟨⟨(R u76 Z479 76),Z5018,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5644,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2472,Z3500⟩,⟨⟨(R u7 Z707 7),Z5244,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2677,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4422 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R (R Z5357 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2016 71),Z6835,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2926 u128 128)⟩,⟨⟨Z334,Z4935,Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5473 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7595 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R u95 Z3255 95)⟩,⟨⟨(R u76 Z574 76),Z5038,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u57 Z2518 57),Z3579⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨(R u102 Z1756 102),(R Z5799 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2741 u54 54) u61 61),Z3854⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4494 u36 36) u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1014 84),(R Z5384 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2064,Z6955,Z2064,Z2064⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4954 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R (R Z5593 u36 36) u100 100),Z1223,Z1223⟩,⟨(R u126 Z2377 126),(R Z7755 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3352⟩,⟨⟨(R u76 Z596 76),Z5193,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5688 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2582 u54 54) u58 58),Z3691⟩,⟨⟨Z798,Z5289,Z798,Z798⟩,⟨(R Z1893 u38 38),Z5830,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u102 Z2812 102) 126),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4206 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5310,Z864,Z864⟩,⟨(R u102 Z1961 102),Z5858,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2857⟩,⟨⟨(R u102 Z286 102),(R Z4618 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1079,Z5404,Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z7224,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3045 121)⟩,⟨⟨Z440,(R (R Z4995 u36 36) u100 100),Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5626,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2435,Z3441⟩,⟨⟨(R u30 Z666 30),Z5218,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1620 30),(R Z5753 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2651,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z5344,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),Z6386,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2884⟩,⟨⟨(R u71 Z321 71),Z4731,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5437,Z1129,Z1129⟩,⟨Z2212,Z7518,Z2212,Z2212⟩,Z3121⟩,⟨⟨Z483,(R Z5023 u107 107),Z483,Z483⟩,⟨(R u95 Z1386 95),Z5649,(R u95 Z1386 95),(R u95 Z1386 95)⟩,Z2482,Z3517⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5775,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2697,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R Z5361 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),(R Z6847 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4940 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,(R Z5479 u107 107),Z1191,Z1191⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7648 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3317⟩,⟨⟨(R u76 Z581 76),Z5043,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u121 Z2538 121),Z3635⟩,⟨⟨Z774,Z5276,Z774,Z774⟩,⟨Z1765,(R Z5808 u107 107),Z1765,Z1765⟩,Z2749,Z3861⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4504 u36 36) u100 100),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1018 84),(R Z5388 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2076,Z6987,Z2076,Z2076⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4962,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),(R (R Z5597 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2386 126),(R Z7762 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3359⟩,⟨⟨(R Z620 u29 29),(R Z5199 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z5692 u36 36) u100 100),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,Z2605,Z3707⟩,⟨⟨(R u76 Z803 76),Z5293,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1900 102),Z5834,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u126 (R u102 Z2818 102) 126),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R (R Z5315 u36 36) u100 100),Z884,Z884⟩,⟨(R u102 Z1966 102),Z5862,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2863⟩,⟨⟨Z290,Z4646,Z290,Z290⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z2177,(R Z7322 u28 28),Z2177,Z2177⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z461 u12 12),(R (R Z4999 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,Z5631,Z1322,Z1322⟩,(R Z2450 u107 107),Z3469⟩,⟨⟨Z685,(R (R Z5235 u36 36) u100 100),Z685,Z685⟩,⟨Z1659,(R Z5759 u107 107),Z1659,Z1659⟩,Z2662,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4303,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5348,Z908,Z908⟩,⟨(R u7 Z1993 7),Z6674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4925 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z7584,Z2248,Z2248⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,Z5029,Z491,Z491⟩,⟨(R u76 Z1423 76),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2501 u128 128),Z3547⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5253 u36 36) u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1720,Z5783,Z1720,Z1720⟩,(R u84 Z2705 84),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),Z5376,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2050,Z6925,Z2050,Z2050⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),Z4945,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),Z5495,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2325,(R Z7696 u28 28),Z2325,Z2325⟩,Z3323⟩,⟨⟨(R u76 Z587 76),Z5048,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5680 u36 36) u100 100),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u121 Z2547 121),Z3647⟩,⟨⟨(R Z783 u12 12),(R Z5280 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,Z5817,Z1803,Z1803⟩,(R Z2769 u125 125),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4512 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5392,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6998 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z395 1),(R Z4982 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),Z5611,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2393 126),(R Z7766 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3376⟩,⟨⟨(R u93 Z635 93),Z5203,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 Z1584 95),(R (R Z5696 u36 36) u100 100),(R u95 Z1584 95),(R u95 Z1584 95)⟩,Z2611,Z3713⟩,⟨⟨(R u1 Z814 1),Z5297,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,Z5839,Z1908,Z1908⟩,Z2829,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5302,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1952 102),Z5846,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2840⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4575,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1058 93),Z5397,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),Z7033,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z418 65),Z4987,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5616,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2407,Z7836,Z2407,Z2407⟩,Z3388⟩,⟨⟨Z653,Z5209,Z653,Z653⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z5701 u36 36) u100 100),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,Z2632,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5321,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1973 102),Z5869,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2872⟩,⟨⟨(R u7 Z302 7),Z4702,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,Z5414,Z1118,Z1118⟩,⟨Z2188,(R Z7452 u28 28),Z2188,Z2188⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z476,Z5015,Z476,Z476⟩,⟨(R Z1340 u94 94),Z5640,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2459,Z3491⟩,⟨⟨(R Z702 u94 94),Z5241,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),Z5768,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2667,Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4311,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5354 u36 36) u100 100) u107 107),Z935,Z935⟩,⟨(R u71 Z2010 71),Z6727,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2916⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5452 u36 36) u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u76 Z2281 76),(R Z7592 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u76 Z522 76),Z5035,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1429 84),(R (R Z5669 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2507,Z3568⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5268 u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u102 Z1744 102),(R Z5794 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2731,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4488 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1011 84),Z5381,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6930,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),Z4950,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R (R Z5590 u36 36) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2344 u125 125),(R Z7750 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3339⟩,⟨⟨(R u76 Z593 76),Z5054,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5685 u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2560,Z3665⟩,⟨⟨(R u76 Z795 76),Z5285,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,(R u126 (R u102 Z2806 102) 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4190,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5306,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),Z5851,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2854⟩,⟨⟨(R Z269 u38 38),(R Z4590 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1076,Z5401,Z1076,Z1076⟩,⟨(R Z2131 u107 107),(R Z7133 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4992 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5620 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2429,Z7850,Z2429,Z2429⟩,Z3422⟩,⟨⟨(R u30 Z658 30),Z5214,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R Z5705 u36 36) u100 100),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,Z2644,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4278 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R Z5340 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,Z6014,Z1977,Z1977⟩,Z2876⟩,⟨⟨(R u71 Z318 71),Z4719,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R (R Z5431 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2204,Z7484,Z2204,Z2204⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z480 76),Z5019,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u95 Z1378 95),Z5645,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R (R Z2475 u46 46) u64 64),Z3501⟩,⟨⟨(R u7 Z710 7),Z5245,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2693,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4424 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R Z5358 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),(R Z6844 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z335 7),Z4936,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5475 u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2295,(R Z7596 u28 28),Z2295,Z2295⟩,(R u95 Z3256 95)⟩,⟨⟨(R u76 Z576 76),Z5039,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1433,(R (R (R Z5673 u36 36) u100 100) u107 107),Z1433,Z1433⟩,(R u57 Z2521 57),Z3613⟩,⟨⟨Z762,Z5273,Z762,Z762⟩,⟨(R u102 Z1757 102),(R Z5800 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2743 u54 54) u61 61),Z3858⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4495 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1015 84),(R Z5385 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z2070 102),(R Z6961 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),Z4956,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R Z5594 u36 36) u100 100),Z1224,Z1224⟩,⟨(R u126 Z2380 126),(R Z7756 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3353⟩,⟨⟨(R u76 Z597 76),Z5195,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5689 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2585 u54 54) u58 58),Z3692⟩,⟨⟨Z799,Z5290,Z799,Z799⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z2813 126),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4208 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z871,Z5311,Z871,Z871⟩,⟨(R u102 Z1962 102),Z5859,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2859⟩,⟨⟨Z287,Z4634,Z287,Z287⟩,⟨(R u30 Z1081 30),Z5405,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7253 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨Z450,(R (R Z4996 u36 36) u100 100),Z450,Z450⟩,⟨Z1288,Z5628,Z1288,Z1288⟩,Z2441,Z3445⟩,⟨⟨Z679,Z5219,Z679,Z679⟩,⟨(R u95 Z1637 95),(R Z5755 u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2656,Z3760⟩⟩,⟨⟨⟨Z35,Z4292,Z35,Z35⟩,⟨(R u84 Z905 84),Z5345,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),(R Z6410 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2888⟩,⟨⟨(R u71 Z322 71),Z4921,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5439,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z7527 u28 28),Z2242,Z2242⟩,(R Z3123 u128 128)⟩,⟨⟨Z484,(R Z5024 u107 107),Z484,Z484⟩,⟨Z1391,Z5650,Z1391,Z1391⟩,Z2485,Z3519⟩,⟨⟨(R u7 Z723 7),(R (R Z5250 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5776,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u84 Z2699 84),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R (R Z5362 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2023 71),Z6879,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),Z4942,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z5490,Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7651 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3318⟩,⟨⟨(R u76 Z583 76),Z5044,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u121 Z2541 121),Z3642⟩,⟨⟨(R Z779 u12 12),(R Z5277 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1787 u36 36),(R Z5810 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2761,Z3862⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4506 u36 36) u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1020 84),(R Z5389 u107 107),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2081 u100 100),Z6988,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z386,Z4963,Z386,Z386⟩,⟨Z1228,(R Z5608 u107 107),Z1228,Z1228⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7763 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3372⟩,⟨⟨Z621,Z5200,Z621,Z621⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z5693 u36 36) u100 100),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,Z2607,Z3708⟩,⟨⟨Z804,Z5294,Z804,Z804⟩,⟨(R u102 Z1902 102),Z5835,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2825,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4222,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z5317,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1968 102),Z5864,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2864⟩,⟨⟨(R u102 Z291 102),Z4647,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u30 Z1090 30),Z5410,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2180,Z7329,Z2180,Z2180⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5000 u36 36) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u94 94),Z5632,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2451,Z3471⟩,⟨⟨Z689,Z5237,Z689,Z689⟩,⟨(R u1 Z1663 1),Z5762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5349,Z909,Z909⟩,⟨(R u7 Z1995 7),Z6690,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4927,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5448 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z7585,Z2254,Z2254⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z493,Z5030,Z493,Z493⟩,⟨(R u84 Z1425 84),(R (R Z5665 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2503 u128 128),Z3550⟩,⟨⟨(R u71 Z740 71),(R (R Z5254 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,Z5784,Z1732,Z1732⟩,(R u84 Z2707 84),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4479 u36 36) u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),Z5377,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6926,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),Z5503,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2332,Z7714,Z2332,Z2332⟩,Z3326⟩,⟨⟨(R u76 Z588 76),Z5050,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5681 u36 36) u100 100),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,(R u121 Z2548 121),Z3649⟩,⟨⟨(R u76 Z785 76),(R Z5281 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5819,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2770 u125 125),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),Z5393,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),(R Z6999 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),Z4983,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),Z5612,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7767 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3380⟩,⟨⟨(R u93 Z641 93),Z5204,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 Z1585 95),(R (R Z5697 u36 36) u100 100),(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2612,Z3716⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,Z5840,Z1909,Z1909⟩,Z2830,(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4118,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5303,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),Z5847,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2849⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),Z5398,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2119 121),Z7077,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z421 65),Z4988,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5617 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,Z7838,Z2411,Z2411⟩,Z3390⟩,⟨⟨Z654,(R (R Z5210 u36 36) u100 100),Z654,Z654⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z5702 u36 36) u100 100),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,Z2634,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4266 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,Z5323,Z895,Z895⟩,⟨(R u102 Z1974 102),Z5870,(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2873⟩,⟨⟨(R u7 Z304 7),Z4714,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,Z5415,Z1121,Z1121⟩,⟨Z2194,Z7463,Z2194,Z2194⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z477 76),Z5016,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,Z2461,Z3495⟩,⟨⟨(R Z703 u94 94),Z5242,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z5769,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4322 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z5355 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2012 71),(R Z6808 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2920⟩,⟨⟨(R u71 Z332 71),Z4932,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5453 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2284 76),(R Z7593 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R Z545 u107 107),Z5036,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),(R (R Z5670 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2509 57),Z3572⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5796 u107 107),Z1746,Z1746⟩,Z2738,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4490 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5382 u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z2058 102),Z6931,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),Z4951,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),(R (R Z5591 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2345 u125 125),(R Z7751 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3341⟩,⟨⟨(R u76 Z594 76),Z5055,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5686 u36 36) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2576,Z3689⟩,⟨⟨(R u76 Z796 76),Z5286,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1885,Z5825,Z1885,Z1885⟩,(R u126 Z2807 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4191,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z5308,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1959 102),Z5852,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2855⟩,⟨⟨(R Z270 u38 38),(R Z4594 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,Z5402,Z1077,Z1077⟩,⟨Z2136,Z7164,Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5623 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2430,Z3425⟩,⟨⟨Z663,Z5215,Z663,Z663⟩,⟨(R u95 Z1604 95),(R (R Z5706 u36 36) u100 100),(R u95 Z1604 95),(R u95 Z1604 95)⟩,Z2645,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5342,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),Z6038,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2877⟩,⟨⟨(R u71 Z319 71),Z4722,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5433,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R Z7491 u28 28),Z2207,Z2207⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z481 76),Z5020,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1379 95),Z5646,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R (R Z2477 u46 46) u64 64),Z3505⟩,⟨⟨(R u7 Z714 7),Z5246,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5359 u36 36) u100 100),Z969,Z969⟩,⟨(R u71 Z2019 71),(R Z6845 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z336 7),Z4937,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5477 u107 107),Z1182,Z1182⟩,⟨Z2306,Z7631,Z2306,Z2306⟩,(R u95 Z3257 95)⟩,⟨⟨(R u76 Z577 76),Z5040,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u57 Z2522 57),Z3632⟩,⟨⟨Z768,Z5274,Z768,Z768⟩,⟨Z1758,(R Z5801 u107 107),Z1758,Z1758⟩,(R (R Z2744 u54 54) u61 61),Z3859⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4498 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z5386 u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z2071 102),Z6967,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R Z4957 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R (R Z5595 u36 36) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7759 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3355⟩,⟨⟨(R u76 Z598 76),(R (R Z5196 u36 36) u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5690 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2586 u54 54) u58 58),Z3694⟩,⟨⟨Z800,Z5291,Z800,Z800⟩,⟨(R u102 Z1898 102),Z5832,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u126 (R u102 Z2815 102) 126),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4213,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5312,Z882,Z882⟩,⟨(R u102 Z1963 102),Z5860,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2860⟩,⟨⟨(R u102 Z288 102),Z4635,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7254 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨Z459,(R (R Z4997 u36 36) u100 100),Z459,Z459⟩,⟨(R u30 Z1305 30),Z5629,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2448 u107 107),Z3446⟩,⟨⟨Z680,Z5220,Z680,Z680⟩,⟨(R u95 Z1640 95),(R Z5756 u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z2660,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4299,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5346,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1990 7),(R Z6554 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2897⟩,⟨⟨(R u71 Z324 71),Z4922,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z7568 u28 28),Z2243,Z2243⟩,(R u126 Z3204 126)⟩,⟨⟨Z485,(R Z5025 u107 107),Z485,Z485⟩,⟨Z1421,Z5651,Z1421,Z1421⟩,Z2489,Z3521⟩,⟨⟨(R u71 Z733 71),(R (R Z5251 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5778,Z1706,Z1706⟩,(R u84 Z2701 84),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4474 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2030,Z6901,Z2030,Z2030⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),(R Z4943 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5491,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7693 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u76 Z585 76),Z5046,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1438 84),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2542 121),Z3644⟩,⟨⟨(R Z780 u12 12),(R Z5278 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1788 u36 36),(R Z5812 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2766 u125 125),Z3863⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4508 u36 36) u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1021 84),Z5390,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,(R Z6996 u28 28),Z2083,Z2083⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z387,(R (R Z4979 u36 36) u100 100),Z387,Z387⟩,⟨Z1232,Z5609,Z1232,Z1232⟩,⟨(R u126 Z2390 126),(R Z7764 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3373⟩,⟨⟨(R u93 Z628 93),Z5201,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z5694 u36 36) u100 100),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,Z2608,Z3710⟩,⟨⟨Z808,Z5295,Z808,Z808⟩,⟨(R u102 Z1903 102),Z5836,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2826,(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4223,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5318 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1969 102),Z5865,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2865⟩,⟨⟨(R u102 Z292 102),Z4659,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1103,Z5411,Z1103,Z1103⟩,⟨Z2183,(R Z7359 u28 28),Z2183,Z2183⟩,Z3071⟩,⟨⟨(R u76 Z469 76),(R (R Z5001 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u94 94),Z5634,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2452 u107 107),Z3472⟩,⟨⟨Z696,(R Z5238 u107 107),Z696,Z696⟩,⟨(R u1 Z1666 1),Z5765,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2664,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4307,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,Z5350,Z910,Z910⟩,⟨(R u7 Z1996 7),Z6694,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4928 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5449 u36 36) u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7589 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3211⟩,⟨⟨(R Z514 u12 12),Z5032,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5666 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2504 u128 128),Z3559⟩,⟨⟨(R u71 Z742 71),(R (R Z5255 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5786,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u84 Z2710 84),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4480 u36 36) u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),Z5378,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6927,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z344 7),Z4947,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z5505,Z1212,Z1212⟩,⟨Z2334,Z7729,Z2334,Z2334⟩,Z3328⟩,⟨⟨(R u76 Z589 76),Z5051,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5682 u36 36) u100 100),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,(R u121 Z2550 121),Z3651⟩,⟨⟨Z788,(R Z5282 u107 107),Z788,Z788⟩,⟨(R (R Z1815 u100 100) u107 107),Z5820,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z2771 u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨(R u57 Z2100 57),(R Z7000 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z402 1),Z4984,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1251 57),Z5613,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2401,(R Z7768 u28 28),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u93 Z644 93),Z5205,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 Z1586 95),(R (R Z5698 u36 36) u100 100),(R u95 Z1586 95),(R u95 Z1586 95)⟩,Z2613,Z3719⟩,⟨⟨(R u1 Z823 1),Z5299,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,Z5841,Z1914,Z1914⟩,Z2832,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24998 ok24998)
