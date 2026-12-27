import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s26576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85768618377244) (lf 155653) (lf 155653)) (node (lf 1351817) (lf 8456699976) (lf 1351817) (lf 1351817)) (node (lf 112713566560397) (lf 765688908372852748) (lf 112713566560397) (lf 112713566560397)) (lf 1040449)) (node (node (lf 81000833945388945089052676) (lf 819754092523339828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 134699301781512) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 855785090176237624) (lf 48934106488855) (lf 48934106488855)) (lf 3359035)) (node (node (lf 12147990681) (lf 1008906378532094006) (lf 12147990681) (lf 12147990681)) (node (lf 35737953558553) (lf 1130514568150859812) (lf 35737953558553) (lf 35737953558553)) (lf 105785658223678075989245982) (lf 3539307)) (node (node (lf 103914386186381) (lf 6711476288) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 1130534361507938372) (lf 46734412161093) (lf 46734412161093)) (lf 16040730801) (lf 8456552459))) (node (node (node (lf 1204363) (lf 6863008545114027376684) (lf 1204363) (lf 1204363)) (node (lf 129204227498147) (lf 1008922873220038740) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 855766397270605846) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 385041) (lf 963869282075672628) (lf 385041) (lf 385041)) (node (lf 1450157) (lf 1130500272888872972) (lf 1450157) (lf 1450157)) (node (lf 66526963769431) (lf 936853181466984510) (lf 66526963769431) (lf 66526963769431)) (lf 3342663)) (node (node (lf 47832447000599) (lf 100064014663734) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629418) (lf 1130517866820010022) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123709958095056) (lf 3473785)) (node (node (lf 15033663640) (lf 1053958868151468096) (lf 15033663640) (lf 15033663640)) (node (lf 98531217821735768226848774) (lf 1130525566220091472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056439) (lf 810731500105793560))) (node (node (node (lf 11074084997) (lf 1008900880973955116) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 119855223980122) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448525) (lf 792723700276658212) (lf 14027448525) (lf 14027448525)) (lf 3195163)) (node (node (lf 1140957193) (lf 918833286875807796) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1130496975025029142) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 3473749)) (node (node (lf 1253527) (lf 102261427077178) (lf 1253527) (lf 1253527)) (node (lf 12684992669) (lf 134701986136112) (lf 12684992669) (lf 12684992669)) (lf 13208400238163494748198) (lf 98964502642699)) (node (node (lf 55528894275619) (lf 123153356161088) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 738665110377365512) (lf 58829979623499) (lf 58829979623499)) (lf 8523800679) (lf 1008889885857677336))) (node (node (node (lf 79791760533807327459983364) (lf 963864885103083564) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 1130480481410842632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 8781505956480817807402) (lf 14295916691) (lf 14295916691)) (lf 3309867)) (node (node (lf 1204243) (lf 98964503052340) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 137999044624410) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832853149) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 981886980193992762) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 1130525564609478712) (lf 105015844192430) (lf 105015844192430)) (lf 1941709) (lf 8053587979)) (node (node (lf 12282290339) (lf 116556286296136) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 7453367386077380771848) (lf 129207314768067) (lf 129207314768067)) (lf 2056381) (lf 1008889887468552216)))) (node (node (node (node (lf 286739) (lf 954848891365916700) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 981896877409255500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 7453313345080875483148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162371)) (node (node (lf 112709673787525) (lf 8264961099116549947444) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 1130517864806744072) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 882806687940509752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3506491)) (node (node (lf 14295670937) (lf 100063611715638) (lf 14295670937) (lf 14295670937)) (node (lf 66524816023605) (lf 1103512761596231716) (lf 66524816023605) (lf 66524816023605)) (lf 122610245099727) (lf 3309935)) (node (node (lf 2080595991) (lf 963882476215304256) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 16442392646) (lf 117111747289283) (lf 117111747289283)) (lf 130857723101360) (lf 8456699915))) (node (node (node (lf 1597587) (lf 7527109346167288709164) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 1053958869091172436) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 7674728322658879438870) (lf 14966972619) (lf 14966972619)) (lf 3195149)) (node (node (lf 647199) (lf 98962892128308) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 137998105100300) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 999903577189843006) (lf 53332287332425) (lf 53332287332425)) (lf 3375437)) (node (node (lf 118209782161559) (lf 1053942376819408950) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399583387) (lf 1130500274902138922) (lf 103916399583387) (lf 103916399583387)) (lf 6778806339) (lf 3219847)) (node (node (lf 2617548835) (lf 1008923970718318656) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 138004682096728) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 810731504266543128))) (node (node (node (lf 1351813) (lf 94566456229932) (lf 1351813) (lf 1351813)) (node (lf 103915728511147) (lf 123153356193888) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432081) (lf 936838887815823396) (lf 14027432081) (lf 14027432081)) (lf 3440925)) (node (node (lf 5435957257) (lf 954862083760619572) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 137998776188950) (lf 169328347856932) (lf 169328347856932)) (lf 1558295504352788506) (lf 3408215)) (node (node (lf 12416393367) (lf 8043699252721969889338) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244511) (lf 1130517867491098672) (lf 35738356244511) (lf 35738356244511)) (lf 1630363545429098538) (lf 981886982408585274)) (node (node (lf 11611185315) (lf 8456536128) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 7674611221371986198536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647) (lf 83571339952152))) (node (node (node (lf 684626317392527492) (lf 981879284820557868) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 1103472077786349576) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 882798991359115306) (lf 14698569923) (lf 14698569923)) (lf 3244337)) (node (node (lf 1237139) (lf 837769590544482358) (lf 1237139) (lf 1237139)) (node (lf 105015642742935) (lf 1130525562596212762) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3457381)) (node (node (lf 837755303000948874) (lf 102262635266106) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1441187619047669808) (lf 1130514569895690302) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 69826438324327) (lf 9329164352)) (node (node (lf 11879637157) (lf 117655797940296) (lf 11879637157) (lf 11879637157)) (node (lf 8634058123378647646346) (lf 936823494653034504) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1941725) (lf 83571340410904)))) (node (node (node (node (lf 1138821) (lf 85770363666460) (lf 1138821) (lf 1138821)) (node (lf 58827831861283) (lf 1053954471044661324) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 7453367388276404027404) (lf 5436465223) (lf 5436465223)) (lf 3227907)) (node (node (lf 112711552966797) (lf 819754096684089396) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 1130525561388253192) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254360342678) (lf 7674755362948341383224) (lf 135254360342678) (lf 135254360342678)) (lf 3326271)) (node (node (lf 14295670917) (lf 954863184614424630) (lf 14295670917) (lf 14295670917)) (node (lf 12416639157) (lf 1130500274633703462) (lf 12416639157) (lf 12416639157)) (lf 122610177982670) (lf 3391859)) (node (node (lf 6375596055) (lf 112157031759936) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 138004682096710) (lf 116561454579844) (lf 116561454579844)) (lf 811059) (lf 702645112806801432))) (node (node (node (lf 872488965) (lf 837764095536480300) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 981902374967394390) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 792718202718519322) (lf 1712209) (lf 1712209)) (lf 3244303)) (node (node (lf 1695889) (lf 918833285130944564) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 134699570364428) (lf 12550840499) (lf 12550840499)) (node (lf 48933972287513) (lf 114355115524166) (lf 48933972287513) (lf 48933972287513)) (lf 3539277)) (node (node (lf 7896026202252887867526) (lf 981886979388473402) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 138000118366250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 128658095751330) (lf 83572212826136)) (node (node (lf 11476967587) (lf 117655797940288) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 6493884492663606050824) (lf 48933703852101) (lf 48933703852101)) (lf 1728691) (lf 819738703521300504))) (node (node (node (lf 188423) (lf 94566456295468) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 8053899364) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 7453250308979743342630) (lf 5839167571) (lf 5839167571)) (lf 3162407)) (node (node (lf 11879456909) (lf 963869284357554228) (lf 11879456909) (lf 11879456909)) (node (lf 12685090997) (lf 1130534358420930582) (lf 12685090997) (lf 12685090997)) (lf 122610245001371) (lf 3440987)) (node (node (lf 1269787) (lf 918836587021303866) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 1103512762401538096) (lf 69823216705567) (lf 69823216705567)) (lf 131407411765419) (lf 1053944574500093963)) (node (node (lf 12148056197) (lf 128650914381888) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 828737102924939272) (lf 120410416455883) (lf 120410416455883)) (lf 8121147449) (lf 83571340017688))) (node (node (node (lf 614411) (lf 94566456524844) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1130496974085505032) (lf 7449468971) (lf 7449468971)) (node (lf 186922681647172) (lf 7231979457584931782704) (lf 186922681647172) (lf 186922681647172)) (lf 3473717)) (node (node (lf 10403111059) (lf 837769592960401462) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1130496975964553252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3408231)) (node (node (lf 1286173) (lf 102263037935674) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1130534361105285182) (lf 13624713411) (lf 13624713411)) (lf 13503584176538449985582) (lf 119853613269003)) (node (node (lf 11879637129) (lf 119855223881800) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 7231799293808627335180) (lf 44535388921869) (lf 44535388921869)) (lf 8523800671) (lf 810733701544968220)))) (node (node (node (node (lf 1138823) (lf 810742497637990444) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 963886876543598676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 693636811892932630) (lf 6375989323) (lf 6375989323)) (lf 3326211)) (node (node (lf 7527046286980976582794) (lf 837768495193604148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369129474381430800) (lf 1130493675819008012) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603593) (lf 7453367415764194721854) (lf 48934106603593) (lf 48934106603593)) (lf 3162439)) (node (node (lf 954862087250788484) (lf 963870384271835190) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 101717040857240) (lf 134701315047462) (lf 101717040857240) (lf 101717040857240)) (lf 123710025212113) (lf 3375481)) (node (node (lf 15100780689) (lf 963886874261880896) (lf 15100780689) (lf 15100780689)) (node (lf 56630687883331) (lf 1130525565817438282) (lf 56630687883331) (lf 56630687883331)) (lf 2056437) (lf 774702706844860440))) (node (node (node (lf 4630618117) (lf 918828887084367916) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 117656200724566) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 7674611236765148987428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543)) (node (node (lf 1695879) (lf 98964100153396) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1130534357749841932) (lf 12282388643) (lf 12282388643)) (lf 66526963769369) (lf 3342673)) (node (node (lf 31337759301641) (lf 1053944574500143162) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 1130525563669954602) (lf 12685107373) (lf 12685107373)) (lf 195719848296484) (lf 94567060668460)) (node (node (lf 12013887651) (lf 119855223881792) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095364) (lf 7010438362724686807048) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8523817079) (lf 83567716073496))) (node (node (node (lf 1237127) (lf 918828890439909420) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 128651317035110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 7231979454286396899370) (lf 5839151123) (lf 5839151123)) (lf 3309863)) (node (node (lf 14026940553) (lf 1008905281033994292) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 1130500273828397082) (lf 34638441930791) (lf 34638441930791)) (lf 9224362949183415074970) (lf 3277151)) (node (node (lf 50031738707987) (lf 8043744288718243676218) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 1130514569493037112) (lf 105015911309487) (lf 105015911309487)) (lf 9224435015574619766954) (lf 102263910547514)) (node (node (lf 10846928735012479320070) (lf 112158642372680) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 855758700689211400) (lf 129207314784459) (lf 129207314784459)) (lf 2056411) (lf 954846692342661144))) (node (node (node (lf 1663115) (lf 1053936878858616876) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1130504670667014152) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364932) (lf 7231979461982978293816) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408183)) (node (node (lf 14295441555) (lf 918834384642506806) (lf 14295441555) (lf 14295441555)) (node (lf 1515577) (lf 1130511269615927332) (lf 1515577) (lf 1515577)) (lf 69825364451415) (lf 3391851)) (node (node (lf 1286299) (lf 112155286896704) (lf 1286299) (lf 1286299)) (node (lf 15235375299) (lf 1130517868833275972) (lf 15235375299) (lf 15235375299)) (lf 131407344681134) (lf 9060679780)) (node (node (lf 12416589989) (lf 128649974808648) (lf 12416589989) (lf 12416589989)) (node (lf 1495237412451287052) (lf 738667309400621068) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826438225983) (lf 819740898383806492))))) (node (node (node (node (node (lf 286725) (lf 1053928081825726492) (lf 286725) (lf 286725)) (node (lf 1515697) (lf 954875279242330188) (lf 1515697) (lf 1515697)) (node (lf 114912724033677) (lf 7010555458514021908492) (lf 114912724033677) (lf 114912724033677)) (lf 991329)) (node (node (lf 81000834017446539126980612) (lf 7822239241346715402292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 137997836664840) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 882806686732550200) (lf 52232641372183) (lf 52232641372183)) (lf 3391803)) (node (node (lf 14295474329) (lf 100062269538358) (lf 14295474329) (lf 14295474329)) (node (lf 66524816023607) (lf 1130517866685792292) (lf 66524816023607) (lf 66524816023607)) (lf 123710025195735) (lf 3162479)) (node (node (lf 1286285) (lf 8053653568) (lf 1286285) (lf 1286285)) (node (lf 55530505183301) (lf 138002265882694) (lf 55530505183301) (lf 55530505183301)) (lf 1941713) (lf 128652189614186))) (node (node (node (lf 1335435) (lf 819749694476828716) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 116556286427220) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 855766398478565398) (lf 14027448523) (lf 14027448523)) (lf 3227913)) (node (node (lf 253963) (lf 981883680853590068) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1130507969470382092) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 104459510792254) (lf 66526426882121) (lf 66526426882121)) (lf 3490121)) (node (node (lf 84022336846697872777953286) (lf 100063612026934) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629402) (lf 137999850078246) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859683) (lf 3506553)) (node (node (lf 15033663632) (lf 116556286296128) (lf 15033663632) (lf 15033663632)) (node (lf 98531217821735768159698950) (lf 1130534362313244752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 810731500642664472))) (node (node (node (lf 1155205) (lf 94564845617196) (lf 1155205) (lf 1155205)) (node (lf 1351104630041640972) (lf 1053962167626055770) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206735) (lf 828752497295687716) (lf 15101206735) (lf 15101206735)) (lf 3293467)) (node (node (lf 3288473613) (lf 918833288083767348) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 1130500273559961622) (lf 31339638579237) (lf 31339638579237)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 10268893321) (lf 1053944574500208698) (lf 10268893321) (lf 10268893321)) (node (lf 851282596235411612) (lf 138000521019440) (lf 851282596235411612) (lf 851282596235411612)) (lf 1925227) (lf 98965375664180)) (node (node (lf 55528894341157) (lf 123153758814272) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 7674584199774221926408) (lf 58829979639883) (lf 58829979639883)) (lf 8523800663) (lf 83569729339416))) (node (node (node (lf 9740205138888510980100) (lf 8634040091381441675308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1103464381204840456) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 882798990151155754) (lf 14698602707) (lf 14698602707)) (lf 3522861)) (node (node (lf 1812127763) (lf 1053941276905127988) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1130514567479771162) (lf 105015777091735) (lf 105015777091735)) (lf 15101305045) (lf 3375461)) (node (node (lf 102814874558611) (lf 8634058113476532584506) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356228145) (lf 1130534360702631992) (lf 35738356228145) (lf 35738356228145)) (lf 1941677) (lf 9329115200)) (node (node (lf 12282355879) (lf 116556688949320) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 7674728314962298044424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007277) (lf 83570937593880)))) (node (node (node (node (lf 548883) (lf 85769960849436) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1008918474770874444) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 7674674273965792755724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3187075)) (node (node (lf 112710479126669) (lf 819754095073476660) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 134699301928968) (lf 16040583343) (lf 16040583343)) (node (lf 135254830145746) (lf 8781532985775163473976) (lf 135254830145746) (lf 135254830145746)) (lf 3211583)) (node (node (lf 12147990661) (lf 100064014368822) (lf 12147990661) (lf 12147990661)) (node (lf 66524279119897) (lf 1130534359360454692) (lf 66524279119897) (lf 66524279119897)) (lf 123160269373654) (lf 3342703)) (node (node (lf 4228112411) (lf 981896874993221696) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 16845045830) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 9329164408))) (node (node (node (lf 1597603) (lf 7822257251347178405932) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1053958869493825620) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 82469278236694) (lf 16040714443) (lf 16040714443)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 1053941275965259828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1103492968776024076) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 936856480001867844) (lf 66526963769429) (lf 66526963769429)) (lf 3440973)) (node (node (lf 118209782145171) (lf 100064014827574) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 1130504672948715562) (lf 105015911211163) (lf 105015911211163)) (lf 7181492323) (lf 3416479)) (node (node (lf 2885984291) (lf 117654455763008) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130534363252768862) (lf 48933703852103) (lf 48933703852103)) (lf 2056371) (lf 6863008534118911098904))) (node (node (node (lf 1613957) (lf 918828887084433452) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 123153758847072) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 90165859631140) (lf 15101206673) (lf 15101206673)) (lf 3490077)) (node (node (lf 5436219409) (lf 8634031088580233429044) (lf 5436219409) (lf 5436219409)) (node (lf 169328549208100) (lf 1130514567211335702) (lf 169328549208100) (lf 169328549208100)) (lf 122610379350171) (lf 3424599)) (node (node (lf 1253513) (lf 918836585410691130) (lf 1253513) (lf 1253513)) (node (lf 69823350956091) (lf 134701986283568) (lf 69823350956091) (lf 69823350956091)) (lf 1630361895557480490) (lf 981886982677020730)) (node (node (lf 12148056227) (lf 128649974825024) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 7674638242969750470664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986667575) (lf 954846689523990552))) (node (node (node (lf 106507) (lf 981879285223211052) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130493675550572552) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 936842186350706730) (lf 14698569875) (lf 14698569875)) (lf 3375413)) (node (node (lf 1269907) (lf 7822257256844736544822) (lf 1269907) (lf 1269907)) (node (lf 135802505322647) (lf 1130534358689366042) (lf 135802505322647) (lf 135802505322647)) (lf 14832803997) (lf 3506533)) (node (node (lf 981870491076804746) (lf 102263037919290) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1130517868430622782) (lf 1597507) (lf 1597507)) (lf 61030076833871) (lf 9329115208)) (node (node (lf 12416508069) (lf 117656200593480) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 74772696842248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1941693) (lf 6715425576528734748700)))) (node (node (node (node (lf 1204357) (lf 810742495222071340) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1053954471447314508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 882782498684698636) (lf 6376005711) (lf 6376005711)) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 837768491032854580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 1103512759717183496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145686) (lf 909828285704781880) (lf 135254830145686) (lf 135254830145686)) (lf 3350935)) (node (node (lf 810733705035399300) (lf 954863185017077814) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 101717107974297) (lf 1130504672680280102) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3424627)) (node (node (lf 6375858207) (lf 1053954470104891456) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 1130517869235929162) (lf 954875284410613892) (lf 954875284410613892)) (lf 679987) (lf 774702703623634968))) (node (node (node (lf 2483101701) (lf 8633913990591875072044) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1008923972329013334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388905489) (lf 828746999737548826) (lf 44535388905489) (lf 44535388905489)) (lf 3260687)) (node (node (lf 1433739) (lf 954862082686779444) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 137998105247756) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 122052099637318) (lf 66526426865689) (lf 66526426865689)) (lf 3178833)) (node (node (lf 963870386017198214) (lf 1008908577555349562) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224218816401005428890) (lf 1130514568553513002) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 195719848542276) (lf 837764092583575559)) (node (node (lf 12013838499) (lf 117656200593472) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 7231754255613330292744) (lf 44535120437257) (lf 44535120437257)) (lf 9224480056518695862450) (lf 837753097870065688))) (node (node (node (lf 319495) (lf 8043699245025388494892) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 128650914381924) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 7231979452087373643814) (lf 6107603027) (lf 6107603027)) (lf 3211559)) (node (node (lf 14026940557) (lf 981883682867068980) (lf 14026940557) (lf 14026940557)) (node (lf 12685058213) (lf 1130493676758532122) (lf 12685058213) (lf 12685058213)) (lf 9224371956933029675210) (lf 3473755)) (node (node (lf 50029725442067) (lf 954865382295502906) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 1130534360165761072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9224444023324234498250) (lf 1053944576715079738)) (node (node (lf 810742502000967812) (lf 128651317035072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509478091) (lf 7674674271766769500168) (lf 129206509478091) (lf 129206509478091)) (lf 8120901689) (lf 918817894920978456))) (node (node (node (lf 1155211) (lf 1053936877919060012) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1103478674856214536) (lf 4228243495) (lf 4228243495)) (node (lf 186922882998340) (lf 882802288686039088) (lf 186922882998340) (lf 186922882998340)) (lf 3506485)) (node (node (lf 14161207443) (lf 837769593094619190) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1103478676735262756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690034775) (lf 3424615)) (node (node (lf 19059154970) (lf 1053944575440011322) (lf 19059154970) (lf 19059154970)) (node (lf 14161584323) (lf 134703328313412) (lf 14161584323) (lf 14161584323)) (lf 13503584176538181550126) (lf 119855223881735)) (node (node (lf 1450151) (lf 123152013983816) (lf 1450151) (lf 1450151)) (node (lf 42336231399437) (lf 7453160222693544607756) (lf 42336231399437) (lf 42336231399437)) (lf 8523735135) (lf 810733701679185948)))) (node (node (node (node (lf 1204359) (lf 810742497772208172) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 963886876946251860) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 738672808166719510) (lf 7449731147) (lf 7449731147)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 98960878862388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 1103473177566429196) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 7674728344649111994430) (lf 66526426882133) (lf 66526426882133)) (lf 3211591)) (node (node (lf 954862087519223940) (lf 981884782378696758) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1531963) (lf 137999849930790) (lf 1531963) (lf 1531963)) (lf 15101321437) (lf 3408249)) (node (node (lf 15100747921) (lf 981901273039798336) (lf 15100747921) (lf 15100747921)) (node (lf 56630687948871) (lf 1130534361910591562) (lf 56630687948871) (lf 56630687948871)) (lf 2007267) (lf 774702707247513624))) (node (node (node (lf 4630814725) (lf 954857684640202796) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1053959968602800214) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 765702102512386084) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927)) (node (node (lf 1695919) (lf 98964502806580) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1130488178931875862) (lf 12282388627) (lf 12282388627)) (lf 66526426767385) (lf 3375445)) (node (node (lf 48929945346057) (lf 102262634971194) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 1130534359763107882) (lf 12685107357) (lf 12685107357)) (lf 61029808136231) (lf 98965107179572)) (node (node (lf 15235113123) (lf 123152013983808) (lf 15235113123) (lf 15235113123)) (node (lf 12101460469257547055112) (lf 693629115311538184) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8121147495) (lf 918817891968090136))) (node (node (node (lf 1368199) (lf 954857685714108460) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 8456700006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 7453340383171314171946) (lf 14430150867) (lf 14430150867)) (lf 3162411)) (node (node (lf 1450129) (lf 98962892423220) (lf 1450129) (lf 1450129)) (node (lf 34638441930775) (lf 1130504671874973722) (lf 34638441930775) (lf 34638441930775)) (lf 15101305051) (lf 3293535)) (node (node (lf 85231410240267290920763402) (lf 963872582892437562) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819316918) (lf 1103496270263746616) (lf 12819316918) (lf 12819316918)) (lf 1941739) (lf 128649974513675)) (node (node (lf 10847144907794593103878) (lf 963886874261880904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 7674701293364533772296) (lf 120410416439491) (lf 120410416439491)) (lf 2056379) (lf 963853891194765336))) (node (node (node (lf 1155085) (lf 1053936879261270060) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1130507969201946632) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 855785088968278072) (lf 1761367) (lf 1761367)) (lf 3424567)) (node (node (lf 12147990675) (lf 954863182198341686) (lf 12147990675) (lf 12147990675)) (node (lf 35737953558581) (lf 134701180829732) (lf 35737953558581) (lf 35737953558581)) (lf 69825364451407) (lf 3441003)) (node (node (lf 10537361549) (lf 116553870278720) (lf 10537361549) (lf 10537361549)) (node (lf 1017928978064244931) (lf 134703328460868) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1958125) (lf 9329115236)) (node (node (lf 1450149) (lf 8053882952) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 7674584201973245181964) (lf 114912724082885) (lf 114912724082885)) (lf 14093884494345342271550) (lf 819740902141902876))))) (node (node (node (node (node (lf 548869) (lf 85769960554524) (lf 548869) (lf 548869)) (node (lf 1450121) (lf 954875279644983372) (lf 1450121) (lf 1450121)) (node (lf 8707854109071898132676) (lf 792710506137124876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 991297)) (node (node (lf 81000834017453136398098442) (lf 7896026217641687826484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 1130514566271811592) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 7453367412465659838520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440955)) (node (node (lf 12147957893) (lf 100062403756086) (lf 12147957893) (lf 12147957893)) (node (lf 66524279136281) (lf 134701180977188) (lf 66524279136281) (lf 66524279136281)) (lf 123710025195727) (lf 3244399)) (node (node (lf 12684861581) (lf 8456306752) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 134704133701702) (lf 55531042054213) (lf 55531042054213)) (lf 1941681) (lf 8456699911))) (node (node (node (lf 1597579) (lf 819749698637578284) (lf 1597579) (lf 1597579)) (node (lf 102816082649251) (lf 116556689080404) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 8191210135125922136086) (lf 14966989007) (lf 14966989007)) (lf 3293449)) (node (node (lf 253959) (lf 1008905279020466228) (lf 253959) (lf 253959)) (node (lf 1450129) (lf 1130511268005314572) (lf 1450129) (lf 1450129)) (node (lf 48934106505241) (lf 999903577189695550) (lf 48934106505241) (lf 48934106505241)) (lf 3162443)) (node (node (lf 84023517546408279781031942) (lf 100064014680118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 1130525563401519142) (lf 105016045559963) (lf 105016045559963)) (lf 6913040483) (lf 3539321)) (node (node (lf 15033630864) (lf 116556688949312) (lf 15033630864) (lf 15033630864)) (node (lf 44535120453701) (lf 134705073340504) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 7527082313574408159256))) (node (node (node (lf 11074117765) (lf 1053936877918748716) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510409228) (lf 1053962168028708954) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206733) (lf 7231979450987862016036) (lf 15101206733) (lf 15101206733)) (lf 3326235)) (node (node (lf 5435957261) (lf 918833288486420532) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869924) (lf 1130507970141470742) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1558297154224275482) (lf 3539285)) (node (node (lf 12416393367) (lf 102263037689914) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1103492971191943216) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 102258876825607)) (node (node (lf 55528894275589) (lf 6845923392) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 738665111585325064) (lf 58829979607107) (lf 58829979607107)) (lf 8523800631) (lf 1053925882802470936))) (node (node (node (lf 9740205143287027277830) (lf 981879283612598316) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719403) (lf 1130485978969063432) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 7453367404769078444074) (lf 14430134467) (lf 14430134467)) (lf 3178801)) (node (node (lf 3422773267) (lf 1053941277307781172) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 1130517866014703642) (lf 135802505339063) (lf 135802505339063)) (lf 15101305037) (lf 3391845)) (node (node (lf 120409073885339) (lf 981886981804605498) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592305) (lf 1130511271360757822) (lf 4362592305) (lf 4362592305)) (lf 15906480301) (lf 9060728896)) (node (node (lf 100617059360931) (lf 981902372551442504) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 882780299661443080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007261) (lf 83570937610264)))) (node (node (node (node (lf 548899) (lf 85770363502620) (lf 548899) (lf 548899)) (node (lf 32438613270563) (lf 1053954470105088076) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 7231979437793722482700) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 112711552868493) (lf 8633895980591412068404) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 137997836812296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060220809366) (lf 936849882932101176) (lf 122060220809366) (lf 122060220809366)) (lf 3244351)) (node (node (lf 14295474309) (lf 7822338321638029361206) (lf 14295474309) (lf 14295474309)) (node (lf 66524816023577) (lf 1130496976098770982) (lf 66524816023577) (lf 66524816023577)) (lf 123160269373646) (lf 3482023)) (node (node (lf 6375596059) (lf 1008918473160097856) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366530) (lf 134705073340486) (lf 116561924366530) (lf 116561924366530)) (lf 974899) (lf 6641530511643681980440))) (node (node (node (lf 7158066364012550996100) (lf 7896044227642150830124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 116556689244244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7674755344256643710998) (lf 16040845519) (lf 16040845519)) (lf 3162383)) (node (node (lf 1187979) (lf 98964100087860) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1130514566540247052) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 107758045675588) (lf 53332287332377) (lf 53332287332377)) (lf 3457357)) (node (node (lf 819738705199775878) (lf 954865381221597242) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150620029098) (lf 1130507971483648042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15772442819) (lf 3383707)) (node (node (lf 2886000675) (lf 117654589980736) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 6051162634893771505672) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 819738699360550936))) (node (node (node (lf 13221798021) (lf 954857684640268332) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1053965466563592288) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322190992) (lf 909817290588504100) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845)) (node (node (lf 9731940489) (lf 954862085102796852) (lf 9731940489) (lf 9731940489)) (node (lf 12685058227) (lf 1130517865746268182) (lf 12685058227) (lf 12685058227)) (lf 122610245066955) (lf 3490135)) (node (node (lf 1515673) (lf 8633995063081749282874) (lf 1515673) (lf 1515673)) (node (lf 69823350956087) (lf 138000521166896) (lf 69823350956087) (lf 69823350956087)) (lf 130307900137643) (lf 102263641915450)) (node (node (lf 12148121765) (lf 8053899328) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 7010591485112017682440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577650871) (lf 1008889885857742872))) (node (node (node (lf 221195) (lf 1008900881376870444) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1103473177297993736) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 7010591507102250238000) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3391797)) (node (node (lf 1466515) (lf 7896044233139708969014) (lf 1466515) (lf 1466515)) (node (lf 7010591510958326464662) (lf 1103473179177041956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738461) (lf 3539301)) (node (node (lf 981886983818403978) (lf 1053944574500454458) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4765294659) (lf 138001460691006) (lf 4765294659) (lf 4765294659)) (lf 69826438324303) (lf 117657073287254)) (node (node (lf 11208532105) (lf 1008926169741606984) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 7674755336560062316552) (lf 1679437) (lf 1679437)) (lf 1810621) (lf 810733699129049116)))) (node (node (node (node (lf 1335429) (lf 7527082324569524437036) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 112158642733132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8191237151226128269324) (lf 7449747535) (lf 7449747535)) (lf 3285391)) (node (node (lf 7526974222789667537028) (lf 8633913994989921583156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369129474381430828) (lf 1130534357481406472) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 936849883469054008) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522881)) (node (node (lf 954848893111255172) (lf 963870382661222454) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416639129) (lf 1130507971215212582) (lf 12416639129) (lf 12416639129)) (lf 53332690018385) (lf 3506547)) (node (node (lf 10537345169) (lf 112158239719488) (lf 10537345169) (lf 10537345169)) (node (lf 116561924366468) (lf 134703731114058) (lf 116561924366468) (lf 116561924366468)) (lf 1666396739890462770) (lf 7822194189957278826520))) (node (node (node (lf 4630585349) (lf 837764096744439852) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 117655798054998) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553310987325458780586000) (lf 855768597501820954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455)) (node (node (lf 1695883) (lf 963869282075738164) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 1130525561656688652) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 1071978764487606360) (lf 66526963769417) (lf 66526963769417)) (lf 3211601)) (node (node (lf 963870385950048390) (lf 102261292793914) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 1130517867088445482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 195719848542244) (lf 837764098019508268)) (node (node (lf 15235063971) (lf 119853613269056) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 7453115184498247565320) (lf 48933166948361) (lf 48933166948361)) (lf 2007253) (lf 837753101628162072))) (node (node (node (lf 581639) (lf 918828888829296684) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 8456700004) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 999890383050309670) (lf 6107619411) (lf 6107619411)) (lf 3227943)) (node (node (lf 1187977) (lf 981883683269722164) (lf 1187977) (lf 1187977)) (node (lf 9002857885867424759972) (lf 1130494776270176282) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224371956933029675162) (lf 3490139)) (node (node (lf 50031738724379) (lf 954865383637680186) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1130507972423172152) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9224444023324234498218) (lf 102263910498362)) (node (node (lf 1368103) (lf 8456699968) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 828737104132898824) (lf 120410282221763) (lf 120410282221763)) (lf 1693419988264353848) (lf 8265096191712208519192))) (node (node (node (lf 1269899) (lf 94566053888044) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1130500272620437512) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 7674728336952530599984) (lf 14295916741) (lf 14295916741)) (lf 3522869)) (node (node (lf 14161240211) (lf 8633913996089433210934) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1130500274499485732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825498701915) (lf 3457383)) (node (node (lf 156132597514252) (lf 1053944575842664506) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235326147) (lf 138001863196740) (lf 15235326147) (lf 15235326147)) (lf 16040943823) (lf 119855828156506)) (node (node (lf 1515687) (lf 123153356161096) (lf 1515687) (lf 1515687)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (lf 8523735103) (lf 810733702887145500)))) (node (node (node (node (lf 1335431) (lf 810742498980167724) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 1008922871475208276) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 7453250300183650320406) (lf 6375989319) (lf 6375989319)) (lf 3449251)) (node (node (lf 139275) (lf 918833285130879028) (lf 139275) (lf 139275)) (node (lf 11879702701) (lf 1130494775330652172) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603545) (lf 882809986475393086) (lf 48934106603545) (lf 48934106603545)) (lf 3227975)) (node (node (lf 954862087519273092) (lf 981884782781349942) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 34638576050203) (lf 1103492970520854566) (lf 34638576050203) (lf 34638576050203)) (lf 15101321425) (lf 3424633)) (node (node (lf 10470228112) (lf 1008922871206674496) (lf 10470228112) (lf 10470228112)) (node (lf 98530627489893313900199942) (lf 134704133767248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007251) (lf 6715425574329711493144))) (node (node (node (lf 9463472261) (lf 963864884029161516) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 117656200872022) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 7010555471708161441828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3277079)) (node (node (lf 927837190414745734) (lf 7822338320538517733428) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 1130493676490096662) (lf 12550824099) (lf 12550824099)) (lf 1794139) (lf 3391829)) (node (node (lf 48932092846103) (lf 102263037624378) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 1130504673351368752) (lf 12685058221) (lf 12685058221)) (lf 13208400242012121219142) (lf 98965375615028)) (node (node (lf 8338730055520019054755) (lf 123152148201536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 963853888912883736))) (node (node (node (lf 1122313) (lf 954857687056285740) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 128651317149802) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 7674701312056231444522) (lf 14698586323) (lf 14698586323)) (lf 3195179)) (node (node (lf 1712273) (lf 98964503035956) (lf 1712273) (lf 1712273)) (node (lf 31339772698647) (lf 1130507970409906202) (lf 31339772698647) (lf 31339772698647)) (lf 14832853205) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 963872583295090746) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819316910) (lf 1130517868027969592) (lf 12819316910) (lf 12819316910)) (lf 15906726093) (lf 128652189450304)) (node (node (lf 10847144912193109417990) (lf 1008922871206674504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509461699) (lf 855758701897170952) (lf 129206509461699) (lf 129206509461699)) (lf 2056429) (lf 963853891597418520))) (node (node (node (lf 42334217805837) (lf 94566456688684) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1103489669972656136) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 7453340390867895566392) (lf 52232775721031) (lf 52232775721031)) (lf 3522871)) (node (node (lf 14295474323) (lf 963870381587300406) (lf 14295474323) (lf 14295474323)) (node (lf 31339772813337) (lf 137999715713060) (lf 31339772813337) (lf 31339772813337)) (lf 105784551419033653416149022) (lf 3457387)) (node (node (lf 10537361549) (lf 117653516124224) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 138001863344196) (lf 1613893) (lf 1613893)) (lf 1958097) (lf 9329115238)) (node (node (lf 12416491657) (lf 8456536136) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 738667310608580620) (lf 121510062301387) (lf 121510062301387)) (lf 1040505) (lf 819740902544556060))))) (node (node (node (node (node (lf 286731) (lf 85770363207708) (lf 286731) (lf 286731)) (node (lf 1515657) (lf 963882478497087564) (lf 1515657) (lf 1515657)) (node (lf 8707854109071898132620) (lf 7231952416195958210572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 794689)) (node (node (lf 95117487743109) (lf 8043600170231632674868) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 1103496267042521096) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 7674728341350577111096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473723)) (node (node (lf 14295441541) (lf 1053942375476887606) (lf 14295441541) (lf 14295441541)) (node (lf 35737953542169) (lf 1130525563267301412) (lf 35737953542169) (lf 35737953542169)) (lf 123710025162959) (lf 3285391)) (node (node (lf 14832345229) (lf 954875276826345536) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 138002668585030) (lf 55531042086981) (lf 55531042086981)) (lf 1712305) (lf 9060728952))) (node (node (node (lf 1335443) (lf 837764092986343468) (lf 1335443) (lf 1335443)) (node (lf 129204361715875) (lf 116556286443604) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 7453367393773962166294) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 385055) (lf 98962757910580) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 134699570216972) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 936853182003937342) (lf 66526426882073) (lf 66526426882073)) (lf 3195211)) (node (node (lf 100615582834835) (lf 1053942376416755766) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399648939) (lf 1130534359494672422) (lf 103916399648939) (lf 103916399648939)) (lf 7181475939) (lf 3187075)) (node (node (lf 1335331) (lf 981902372551442496) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 138003608223832) (lf 48933166964805) (lf 48933166964805)) (lf 2023603) (lf 810731503863889944))) (node (node (node (lf 13221601413) (lf 94566053576748) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 119855224127578) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 882795691616272420) (lf 123709085556881) (lf 123709085556881)) (lf 3375389)) (node (node (lf 3288473609) (lf 7896161325630509187124) (lf 3288473609) (lf 3288473609)) (node (lf 169328549208114) (lf 1130511268676403222) (lf 169328549208114) (lf 169328549208114)) (lf 1558297154224209946) (lf 3359063)) (node (node (lf 10268893321) (lf 7822338323837052616762) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 1130514568956166192) (lf 35738356244535) (lf 35738356244535)) (lf 1630363545429098570) (lf 102263910039610)) (node (node (lf 10773132750418740527108) (lf 8053882944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 6494019600652427411464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679) (lf 83570937298968))) (node (node (node (lf 10268844169) (lf 8634058105779951190060) (lf 10268844169) (lf 10268844169)) (node (lf 3288719399) (lf 1130488177992351752) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 7674728333653995716650) (lf 14430134419) (lf 14430134419)) (lf 3211569)) (node (node (lf 5570256915) (lf 98964503199796) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 137999044771866) (lf 101717107859607) (lf 101717107859607)) (lf 15101304989) (lf 3424613)) (node (node (lf 120409073868947) (lf 1008908579568877626) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362543153) (lf 138001460543550) (lf 4362543153) (lf 4362543153)) (lf 1957999) (lf 8456241163)) (node (node (lf 819750800901554310) (lf 1008923970718318664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 8781532959386884407304) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007229) (lf 1053925883742339096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928083168247836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 112158239916108) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 882782497476739084) (lf 5436465227) (lf 5436465227)) (lf 3219847)) (node (node (lf 112711552835717) (lf 819754096281436212) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 1103503963624030216) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 101160975908920) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277119)) (node (node (lf 14295670941) (lf 8043699250522946633782) (lf 14295670941) (lf 14295670941)) (node (lf 11511308765289750364184) (lf 1103478676869480486) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 123160269340878) (lf 3359091)) (node (node (lf 4228112407) (lf 112156897542208) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 138003608223814) (lf 112163408068740) (lf 112163408068740)) (lf 811091) (lf 702645109048705048))) (node (node (node (lf 1089541) (lf 8043618180232095678508) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 981902374564741206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978771065200842) (lf 738675007189975066) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3211535)) (node (node (lf 1433745) (lf 98964502741044) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 1130517865075179532) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 936856480538820676) (lf 66526426865737) (lf 66526426865737)) (lf 3490125)) (node (node (lf 963853893275631750) (lf 963872580610555962) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 1130511270018580522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15772442787) (lf 3408255)) (node (node (lf 11208532131) (lf 1053959967663112256) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 6272523563778688778248) (lf 48933166964745) (lf 48933166964745)) (lf 1859763) (lf 819738703118647320))) (node (node (node (lf 73735) (lf 94564845682732) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 123153759010912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 936838888352776228) (lf 1728595) (lf 1728595)) (lf 3195173)) (node (node (lf 1187981) (lf 954862085505450036) (lf 1187981) (lf 1187981)) (node (lf 12148170917) (lf 1130525562327777302) (lf 12148170917) (lf 12148170917)) (lf 122610245066907) (lf 3359067)) (node (node (lf 12416393353) (lf 918836586618650682) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705591) (lf 1130525564072607792) (lf 69823216705591) (lf 69823216705591)) (lf 131407411962059) (lf 1053944574500093959)) (node (node (lf 11611185285) (lf 8456552512) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 7231952413996934955016) (lf 113813212455107) (lf 113813212455107)) (lf 16577642678) (lf 83570937364504))) (node (node (node (lf 352267) (lf 94566053871660) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1130494775062216712) (lf 4228243499) (lf 4228243499)) (node (lf 186922882998354) (lf 828759093157494832) (lf 186922882998354) (lf 186922882998354)) (lf 3424565)) (node (node (lf 1728659) (lf 8043618185729653817398) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651925158) (lf 1130494776941264932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8265136760400524181660) (lf 3359079)) (node (node (lf 981886983751221386) (lf 102262635282490) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 1130525565012131902) (lf 5033746499) (lf 5033746499)) (lf 13503516619794991923246) (lf 119855827959898)) (node (node (lf 1368229) (lf 119854821228616) (lf 1368229) (lf 1368229)) (node (lf 44535388921925) (lf 936823495189987336) (lf 44535388921925) (lf 44535388921925)) (lf 1126034063100707004) (lf 7822230220953321111580)))) (node (node (node (node (lf 1597573) (lf 7822230229749414133804) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 8265105231896812109908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8781532961585907662860) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 837768494790950964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 1130488178260787212) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348821) (lf 882809985267433534) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 954862087519273106) (lf 963870383869182006) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622745) (lf 1130511269750145062) (lf 12416622745) (lf 12416622745)) (lf 6510338129) (lf 3252619)) (node (node (lf 15100780697) (lf 112158642372672) (lf 15100780697) (lf 15100780697)) (node (lf 56630687899719) (lf 138002265997386) (lf 56630687899719) (lf 56630687899719)) (lf 2023669) (lf 8043555118842196099096))) (node (node (node (lf 2483134469) (lf 837764097147093036) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 117655798071382) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 936833390794637338) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326223)) (node (node (lf 1433735) (lf 98962757976116) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 1103512759985618956) (lf 12550856883) (lf 12550856883)) (lf 53332287234073) (lf 3244369)) (node (node (lf 1253401) (lf 102261427011642) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 138000118513706) (lf 12685107381) (lf 12685107381)) (lf 1603336999258325028) (lf 1053936880133685292)) (node (node (lf 11476983971) (lf 119854821228608) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 7674476113383164837896) (lf 48933703852041) (lf 48933703852041)) (lf 2007221) (lf 837753102030815256))) (node (node (node (lf 1122439) (lf 918828890037256236) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 128650914381926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 792726998811541546) (lf 5839151171) (lf 5839151171)) (lf 3260711)) (node (node (lf 11879456905) (lf 1008905280631341108) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1130496975293464602) (lf 1499191) (lf 1499191)) (lf 9224371956933029609626) (lf 3539291)) (node (node (lf 50031738740763) (lf 954865384040333370) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 138001057890360) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9224444023324234301610) (lf 102263642112058)) (node (node (lf 56628540137507) (lf 112158239719496) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 7231979435594699227144) (lf 129206375243971) (lf 129206375243971)) (lf 2056427) (lf 954846691940007960))) (node (node (node (lf 1400971) (lf 94566456541228) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1103483072902791176) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 936845484885590064) (lf 14832804037) (lf 14832804037)) (lf 3359031)) (node (node (lf 12147957907) (lf 837769594302578742) (lf 12147957907) (lf 12147957907)) (node (lf 9076653868811560468630) (lf 1130507971080994852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825498701911) (lf 3359083)) (node (node (lf 19059154956) (lf 102263038083130) (lf 19059154956) (lf 19059154956)) (node (lf 14161633475) (lf 1130514570298343492) (lf 14161633475) (lf 14161633475)) (lf 16040943791) (lf 119856096591962)) (node (node (lf 1368201) (lf 123153758814280) (lf 1368201) (lf 1368201)) (node (lf 1495239061920104516) (lf 7010501415318493364236) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523604031) (lf 810733703289798684)))) (node (node (node (node (lf 1597575) (lf 810742499382820908) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 1008922872817385556) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 7010591492808599076886) (lf 7449731143) (lf 7449731143)) (lf 3547567)) (node (node (lf 253969) (lf 954862082686713908) (lf 253969) (lf 253969)) (node (lf 1450159) (lf 1130496974353940492) (lf 1450159) (lf 1450159)) (node (lf 53332287348809) (lf 8781532989073698357310) (lf 53332287348809) (lf 53332287348809)) (lf 3293511)) (node (node (lf 1237015) (lf 1008906380142968886) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1130514568285077542) (lf 32439015923739) (lf 32439015923739)) (lf 15101305041) (lf 3449251)) (node (node (lf 123155772539024) (lf 116554944118848) (lf 123155772539024) (lf 123155772539024)) (node (lf 98531217785703672605851654) (lf 138002668650576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007219) (lf 6862999526919656341528))) (node (node (node (lf 1122437) (lf 981879282807078956) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 1008926171352268890) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 7674638258362913259556) (lf 123709085573325) (lf 123709085573325)) (lf 3293463)) (node (node (lf 1187857) (lf 918833286741590068) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1130494776001740822) (lf 12550824083) (lf 12550824083)) (lf 52232909905947) (lf 3424597)) (node (node (lf 48932092846089) (lf 981886979388538938) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058205) (lf 1130507971886301232) (lf 12685058205) (lf 12685058205)) (lf 13208400242012121219110) (lf 98965107228724)) (node (node (lf 1351717) (lf 1053965465221333056) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 6493992579054663139336) (lf 50032947060803) (lf 50032947060803)) (lf 8121147447) (lf 981868287690801176))) (node (node (node (lf 9739988966106397196292) (lf 954857687458938924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 1103458883646619656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 855777393594843178) (lf 14295916739) (lf 14295916739)) (lf 3244331)) (node (node (lf 14027202705) (lf 98964100399156) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 1130511268944838682) (lf 34638307581975) (lf 34638307581975)) (lf 14832853197) (lf 3342687)) (node (node (lf 85232590957989897477251082) (lf 8265123232001670463546) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819284142) (lf 134702523154488) (lf 12819284142) (lf 12819284142)) (lf 15906726061) (lf 9060679744)) (node (node (lf 88859811120685952352403462) (lf 116554944118856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 882780298453483528) (lf 129207314800843) (lf 129207314800843)) (lf 2056413) (lf 981868289704280088))) (node (node (node (lf 80999653353768227677749252) (lf 6863008549512073887796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1130511267736879112) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 7674701319752812838968) (lf 52232775720983) (lf 52232775720983)) (lf 3309881)) (node (node (lf 14295670931) (lf 981884780365217846) (lf 14295670931) (lf 14295670931)) (node (lf 66524279136309) (lf 1103492970386636836) (lf 66524279136309) (lf 66524279136309)) (lf 105785658228184424664121374) (lf 3506539)) (node (node (lf 14832345243) (lf 123151745351744) (lf 14832345243) (lf 14832345243)) (node (lf 55530236715075) (lf 1130525565414785092) (lf 55530236715075) (lf 55530236715075)) (lf 1958065) (lf 9060728934)) (node (node (lf 1515685) (lf 8053899336) (lf 1515685) (lf 1515685)) (node (lf 114912724082829) (lf 765688907164893196) (lf 114912724082829) (lf 114912724082829)) (lf 1040481) (lf 954848888547180572))))))
set_option maxRecDepth 524288 in
private def p26576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c1184d418cb21b7434f465780a6015458d463d8852144230ac1a704690f260d681da813b355405183c91aa602fc30a8059013a00f4053c14700d102765888d49165206b46948ad9017e027413a80530bb229d40648b49014e333c1048b4f008a18f430786531aed18f60398d750cba1a9c6b88295168e15142608215079608dc1f68096852b01cc2ec85d7052918566a980bf013e0f240518d55162209d40298ac31a922ca40d68ceb1a822b640ec80e30cae185431e8123026e34fa6a9c3c900e6355458880a31ae635245948cbb017635bc6a98d6c9adf06b413a80531ade35de0ed853b168535be6948ad91aea09d402985d90caa196430986170c621a7c055818d169e333c6b78b489ae7176c2eb806d00de2b645948d1d0506009c11a4d6d9aea09d402980ab0c62184c32a8d4100a6176c2eb81d9014a069c5948283046935062ed8d409aa733ac6a943c98bb60d6c6aa80a307922d245888d350be22ca40d6827500a60b5c0ec86550c2618c4550806b1aea16ac2d08d6d0156030453a8d73040e0bca6bac41f168535ce550806b0bb2333c5a784210156030453a81470bb2333c02c85a90b4203a46a34d718842108c5a38b430a8a0dbc26083cc9adb17646b68d2915b206346678b4e87932c4469a85f1165206b413a805305ae076432a86130c622a8403580c5082a02ac6b68d2915b206341e48b4e9a5301d469443c980d6105432c86170d3e194c30786a71ade10a45a38b430a8a0fc41b783c89adf105402985d90a2211ec5a68b43075614ec1d04d6d9aa635ae0758d1c9ad3032c20a8d269acf18a46b2c7290ccd358e03c84230179358631d8d5f8e2e18c26aec189031a2b3a6adc005073d3566036806f15ad355e06580c7151135561438cba903715a440d4d4f9a9e354411c8d5395b206245614d5195ae06245604d4f957a06245694d2380e6060c6914af995f229ac1d48afc9a9b176c2eb81b70469352e141835c9a930a0c65d4d47891604ba6a2c26700a6176c05586310c260d6c32a82d703b1350e0528d4185ae0d6a416c82d0ca1028e0518d3d0bb616ac2d0814106ba053469dc28705e5028e0518d3b1a7f060c0ce4ceb82f633aa69ec5db06b5028e0518d2d1a6b17842ee85db0bae09741308077050634d269dc5db1a7302bc1ae4d3784c234d60d8823499af103c31f436d87da176420083ff17222e045d1805508220db41d28d31175610a428685110a2611ec66b4d338e4e1a62698c41100aa0634055862d0c62182c30986b30d3a10d4279839c9a5b176c68fc27d06b933ae2ed85d902db01d40b640a3814632ee2ed835c90c703a409640a3815e02cc2f88b3b014609f45a98239161608ec55c80450306024a416c7270c41028e2ec80a310d6180441f40a381461e5e424860510f91c4e396870e8be3176c2eb831f80ee1e5a14ac3ff07cd028e05185db06b60d7416b82e904c609f41418b2716a62cec02981ad03b2194430586650c020a52051c0a30bb61764568831f17560d7405d82830a222cec23d85f101c2038c68f463f999e2e8a30ec07919d50c7e56880a30bb6176427c831f09822bac03a816f1a5a038459d85f180a2176c1ad835d05ae098c1438125164e18fc0d681d90c2e196218fc4f909e221c42ed85d90bae16a42d08b9b00f234b424a8b3b105a218c29385470df61874389831f15d605bc01483eb097f02ec1ae431f897e0c7c2f88cba8df31cac37c4d2f8cb202ac30b86349a53176c2ec8d289a5b176c2eb8797850608c20c8cccf1755028e2ed80a306b9029e2ed82e306b502960d681d88147029c05280a3013e176c2ec80b301760a1c13e828303222c9c5a98b3b175606b4288835b05ae076432886530c16183c332865d0526084c3cb8aeb1a5703ac0b747978bb206240ab8ad105c604a45b18797061a21a20c8c5db0bb206440c68ad115d634a6078816e9a4f0a4c692c0ab0cca1c9c3164d238086024a690c41d1721347e5758d1d8bb6176403a816e8cfb176c145835c8c3f187c33e4d1b82520bca68cc15502e5345e38d866d8e5619b268ac5c7072e1212689c1b3005919de39686769a23114c23742e182420b82687c7130b29343632486bf8e3e1afa438c8710bfa21ba685c4c506461b5636a86e10d11342635d86cf8e5a1b3a365c48507821b2c261861d0da11b1e39686c69a0f176c1978331057a08ba337c71f0cdd34162bd85ee9a07009c01485309a030a0c1164cff850208ba67ec55d09be0f642024cfb893233e6228846c99ef0cbc199807703620a0c11742cf859e03b40894cf5828203a40894cf3852e194439386648667176c1994cf181621432677c05701aa052c0344ced866e0ac416a41b5816a02e401641b3836606d42d94ceb88520faa674c0d5028e0672673c42d0179339627284068873103c21c4ce3897a333c6684ce181d2045266fc4e50815337642483391279336e4238339127533662eb85db12e9335e1ce84350d32335639386b28927124c2d2848c99a7147c2f745198a3217ba668ca8509822a42665c07906e2332a667c51d199b10942864ccb87f6108c1f14cc989da0d042f74cc789da17ba662c1b70459330e38d86e58e561b92660c5a90b3a159465fc4e50bdd32f61e084c89977149c2ca40f581ea05aa65cc45f08c200b265bc2ad068e0c821dcc3970771) (q (ReplayFast.packedGroup 6 0xe60d480a3013a08342f8860f1aaa15bc2ee85d90bae01e401c853b0b1210c421183ff07d601ac11f802910d634743814039813a196c0d48053014609ac0ed86510c16188401c8a830066017c09d8b8a8cb7031c0618d57052a298201cc0a3083e1944305862700f202742ec85d70e0a35c414a8423199629841f38a7f00d608fc01c865a8e0b1944305862700f217642eb80330c2e0eb41d4870516f232ec1b880bb07d51c1603c85d90bae0a542118ccb154a0f9c035823f0cb70fb4041460f80a609ac2ec8acb157a299456481a9018e107c29d81db0c2e0eb41d48acd19962b1a2b7c20d014602741358d550bb616ac2d0835b05e615bc3078abf03fe2b2455e853b047221ca307cd55013a08342f8856f00de16842d585db06b60bcc16b80a30bb2175c028870500f2183c65d80bb07d600a432d8d1d15a9183e6aa85a1014602742ed835b05ae16ac10682f30ade0144105806f04d606b405286530c1e197410a82390476081c0ff8a9915fa29ac675841f018e353c430470580de09ac58f81ad014a194c307865d042a08e40ff8b008adf361402885db06b60b5c051826b19760a0c5868b31083e14ec0ee86550c261c142b743ff8bb2175c03c83e715520ffc5c345f19a8a34d42f881ad014615140298071013a09ac2ed85d706b60b5c05286530c1e197410a82911a8f27442fe89d29a8b028c2f885451aea35bc69a841b00e2027413588610312351411c823b03fe2b4c6758a989a8b06b40298d4690c3014c13585db10c117c6051809d041a01c420d8d351ade361c6a285f1017e031c0618a71153e015c0a78d51807a01a26a2c5f11a8a35ac6a84d459a8a06a40ff8af09b0f35bc2f085dd1a9207fc12c4d759ade34d4051820d013a35d46c2cd49158135d6038826b0a8a06b410381ff14ca2af40638239042a359632e8d65052d35be1068d550bb616ac2d08d429abf08e454c4cef807e33ba69ac20d1aaa176c2d585a11a6a350e179835a9a6b028c6aa809d1a922c342a285e10bba175c0ff825915de08e45bbc87b0c022112106c5db1a960832108cb1f0a762e0a106cd29014602741358d550bba17642eb8d5916ee08341088b1f00f2219c2c482950846332c54e83e7162e08ec01c83ed052e34966b3808299c71ca43144a459a4a0a5a32dcd55013a196c433c0cb01862c8414a8a9c8cb7028c6aa85d70bb22c6c20f8657013a09ac2ee8a45052e1994305865b10ce20c469a4a458bba08ec4188a9c8423028c6aa8d29042208343818b771ab2028c29d81ad00a6027413585db17062914671886b814614ec04e85db0bb215ac2b48d71052a34d4554886b106e030c0ab8d44948b028c29d809d0bba08ec4188aa890c302ac31886130caa350a106cd2904223554051820d0e072b5429d8ae0841b028c5bb809d1aaa21846948d590a8a17642eb8657148a151420d83bd04d6083432d860b0cca0a5c05f80c71abd196e316865b042a085c0d5815715de02ac10080c714dd08362a2841b04d6176c2eb823915de08040ff8a6f1626031c1b382990cca182c3818d750ae208342fe897290c3028c5bb854508360ef46948d590422027413585d700a606b429d88611ade35d43058665053235f63008d778c0a29726bac62d0cb602ac0ab82189adf17642eb8a4490c317642eb80bf0196031c5c38861148b29142fe8a429abf177443085889a8f176c671c2150cba183c3298d428e27165438986e2974f17cc5224b778422028c6aa8b0d14b314ec598487781a60114049487380de014c0d683c910cb085432987290cb9213e6af86548423028c04e85dd0bb635bc4278073042208dc11c858901a60a544328545041e2e0c5808941008a080404b8a8508060ea45bb48658bae2192418c2950b1108462ee85891ade08444278d550cae028c04e82950bc21774105825904d6175c10088310a8a219652c85fd14ad20c658f8a850792031c6794211909e35bc0378d551a52027405185dd0bb617642eb8865106221cc43b82110a8a15b42c480d3052a2c7c57181571a8a031c430cd5b19c5213e04e80a30bb2218442784150842107c5c38875999e2e3a430c0590bb216a42d080bf0196031c0618aaf14c2333c0a380690026351a427cd351ade355404e80a30bba162432b8d2904d617642d485a1199e35d411d886510ee213c245887510c213e42518ba69aeb01bc54e8a97156a35d41e44d6f9aaa195c051809d04d635f46b78b0d166229c420f80c71aee2a7c6bf86a09b0318b439386269aef36046be8d551ade29c459880731aee0eb41d48b35165e034c2018d83808e025a6c0cd7d1aaa35bc5388b311a6a35dc6bfc3af166d35be2ed85d700ee0a0c1188d6f1a6935f66b880d91ab535ee061823f052d35e6039803d0125356e02c803f014d1a86018861700c6076c310800d0c161a641cf429588460a5231bc41b083e2e0a30dc6a10156186c31b46178ca2196430586170c421a7c6ad4d779aaa35bc0398657014602741358b0d166229c420f80c71ae2034c6bb80bb052a2ccc1b7839f0d321a7c30586170c421964031800303b535de6948ad71ab201642ed8361017a0b5c21281dd167235d632a818d1ae7184c31880aa9ae317742c44d6f80e6176c2eb828304620d8412782e3041135b6055862d0c62182c30986210d3a356e6ad80629aa7) (ReplayFast.packedGroup 6 0xc0314d899a7e09a45964d879ab22b5c0d68d2e9b0b0eb421d4d81883a2d9a6bbc2a1046135d66ba827504ee2c526bacb2704e62dc26b7c5d9165a2ccc2fc84c1148135a629d83c89a6b14ec69a4d2f9a5e076a5d3c545174d1cae36e865903b51c4639587110b2935860d6831d046e084a43dc71710f5348e2ec85db1a460d1c1a689649abf17642ed88ff13720d3c4984d4d809e35321a9c31d06a519a609286689a9f11ec289850a9a9b00cc02f4d459676091c5854d3f84de099459f4d3d84ee2cea16dcb6905b62d6269ac3a9073d34862108d20909f213c0ee4d238bb2176c48e834b11dd345e31a82130dba198266cccd915d5091e0d8824699e71a741ce4cd9863a2cea5aac2791619092e03985d70bb6092c1184a4d9a2e2be249ccd81015524a6594831d167d23d603b875c848f175c2ed8077048e08ca44ac1250c55048e0718122911b09e411a475d8bae176c3ae46838e561a0a3aec1b7050208d23adcacf0bf22b423a7c5a10b52122a38ec60714991af638f871c8b331cac35e435185560b1a0fcc2ab064507a60fc81e90b320d4239bc20714f5166639b8d4486a32af42eb85db15ba0d443a785991abe33623a7cabd15ba0d443a74751999e2b923a7c5d70bb61d721a8c74f03d22b6455e8add04d207e416b81e315aa014c3a8828515d62b6413485d90bae22341b289d306a217e45748ccf15ca1d6c6b4488d95d617642ee8cd90bf22ba4432cccf0b111d460298ad71ab206b443280a48e9f2af40f481f90ea22b7439b85d70bb63534446874f106522362f085dd03de09623aec59912711cde2f085dd0bae01dc039825d0e6d1d4656a81e915b22af456e826903f217842ee85d70bb61d7466c88330ea61d4449c834d06c623d444a8adb0caa0c5438b865f042e2b5c11a81b104c21e0e0678d3e8ebb2af44468ad503d22b6456e81f90eba02fc0638d5b14cd1d762cc82d704d2175c3ae834b0f0633cc44ac0530bae176c44a475d80a6175c2ed875d052619a438b8655112b02940ec861515ad223656a8add0b5616842eb85db15760bdc16f859911e921ee32a81d883d334b40f442dd84060bca0f4c1e90b56168416e8add0b32080c69a484584060bba3a7c87b069621122ccc5d71a46175c494834b120d0b761018d290b56168417881e90bae166448389d3069e0b7456245998b56168417881e90bae16641a58347125116662d585a105e22b1416e81fb0bae2d542f085990b560b544468309124d0b765aa82dd03e62c520f4c5e10b3216ac2d085d70bb6336449c8d2d0e9e34a410182f111ea0d345628b5505ba0bec58a889503d20b523a7c2031a7a2b720fcc1f91a5a1d3a5cbc655014907e63a781f9172e080c6a74d5f869a23d26a7cadd0bae176c49c8d3d99b216ac2d085d70bb60d3469a88f4972f33642f085990b5616842eb85db1a52080c17888f512720d345628b5505f60b7444a8b1503de0b523a7c1f919b216ac2d085d70bb62af43a78d29172e353c59f8d3d1271353e2eb85db12722e5c6948cd90b5616842eb85db1abe34f61a688f503ea0bda5cbc2371a9e34a466c85ab0b42175c2ed82f1127223d41a68d3d167d1d3e0fc8abd0bae176c56e8ad90e9e2b6c1b189388e9f2b640fc8abd15ba175c2ed875319b208dc2ec8b97015e02ec3a78ad3047208fc56b8a9704660a1400a8aeb012e17e4574850d0bba334622285888e9f07e455e8ad90bae176c3a9823703d607f453380c71aea2b5456e8ad904d2176c2eb87510e9e336456b81ad0432197c32e87170e52195433380a5069a0a625cbc5db0bae07e43a9823704622b5c11c81ff15a507e655e81f895f30aac16241f9972e358459f8203172e07e456e8af90c0233426b0cb9715ba357e11b8d4f1a7b2cb411d8d6083f32e5c6af8d6f05ae34f411b8d4f165a34a456282dd03f208f46b04d4f80ea175c2ed8d4e83f32d5403a82370bae176c57b81f9167e33ac551823b165a35d60d882329adf0b5c69e8b151ade07bc57b4d6f9a3a0b5c69e8075046e175c2ed802704662cb411c81f3167d35866758aa29abf0b5c5cb85db15ba2a941b04d4f8466009c68e4d458bb2176c6954d4383de0bba69ac1f305dd348e1a7834713a52e5e57c834b172d334669485ab0b42175c1788906972f2be42eb85fd13a12be62eb8d7713a52bc656e8ac780ea34aa55ec5db06ba2a96145827d007129fe156834f064529960678d2294b32b5c2a28ae290e73344533486b8bae15e2433c427017921861b7800e8e0b03346bc46818cfa1a02171c05905c51a06147803885c70b8c096465b8c0a2122106c20d1abe2a7a31dc5d90bae0f9c1ff83ed00620202309c053014a29640ee45f18156213c052426b818e030c530420d847e08ec57841258e2e188a04ec545163d014602880ab1ac2049201ccd550146176c2ec85d7013a09ac10685f100722c7c55f886700f2014458d841f1a922c34037835b05ae32ec05d83eb0052347456a818901c602ac31886130c76049423d84830a222c9201cc20d1aaa176c2d585a10072350a307c0cb015500e60ff80388c171cb43404039840e17c4051809d04d6177401c8b0115fa196c20f853b0b1229ac57e80530bb20a546658a9915f21a8201cc0a3013a17c4029826b1aaa06a401c8a85042218dc5c180c703b6185c2b7c3af172d))) (q (q (ReplayFast.packedGroup 6 0x2d1c1258aac824b00642608d21031a01b40278b930192373413180ab0c661c1c3478dd3166604946ebcaa516d1049605785dd024a09ec2c44125898204945cd4dd5842225c26e9cd2100da06345c980c9009e098c055862d0e4e1994141827916d209b61368b469b9b13045c980c900322e6c690818d00da013c6e68dcf166609c405586310c661c5c38386550d1e374402d8dd31aaa2da26e9cb9b0bba176c18e85f90eb202f406d85889ba309c42ed8b1f1ba22da41b082d71a613746138818d0bb60c742fc87590eae0d5405e80db06ca2d1a6e7c04f0bae176c03b875d046a2c7c0d38275042234ba6e6c019085d34c602780a482b307cc2c44125863a063413885f906ae13042ef8b1f05be0b646d48b59029214840d2401980da013c2ec85d7003205646988079085636f41f58b8f16720dc45bf8035075237345d08295156a030439a826304fe0a245a78b25047606b41098063024a197a39ac079085617642eb87349b9b01b402780c9082221ac131828b16de062c6d24d318afa05645cc806d009e2e84064840f1a62098c13f828b169e2dbc0c58d809a6334c44354dc9881e013c1b78dc89b97013c6e4c3ad073d34c60ac8b991742176c6988159171e0eb405880b5081e032400c806d009e062c5838b3904de02ac316862f0e4e1ca4359865d086e0fb41e083ef07e2085c5bf8ab51b0708dc6c14b07809e175c2ed875d046a2c940d882731b462c1a0acc57d02b136fe027841d1ae636fa6e3c0c701822a826dfc04f0d3a19541cf83a907922c5a6cbc18d00da013c6d68b31165e0304018841d1b9105660ac828b04c602ec05984c10bb2175c6cb8b6716d22dac1f383eb07da0dac6dc4d9782b209fc13180bb016613040c6806d009e17642eb8dbf07ce0fac1f6836b06e2371c5a48b8716f2031c20e8d969b930ea46d24dc7831a01b402780c9082636e40558b750c5a0ecc39386b3086d37161d48d6c9b7f013c5c98b470192104c6c0c0ab0c5a1c9c332826d86ca0a620acc4c10bb6056413684271b0221862ec85d710c109b643581591b7e13040c6806d0bb610342158b8316d209b45c983611b52032416b80e3090601441328dc19a5a2d1a6dfc4c10bb636ec6de835d165936ee2ed8d8186ba2da20acc57d02b1218603c873587d6007c6e245f18bae176c03b8235003a36fa0accdbb02b209bc39a84c1031a0064036804f0bae36a45c980e30192104c055862d0c5e1c9c39486210d66190432e815b0af22e4c06480b501622e0c1d68d8110c2084a0acc4c1031a01b42ec85d702b217c403c842b003e0faa39ac4c1003217842ee85db00b2370421385811b7e37145998b4701ba02f40398aad04ba08ec39a4dc58bb2175c03c8dc507cd36fe2f085dd0bae176c03b8231046a02f40d88dbe9b83016400c85f104de36ec2eb857900da13045c980c9031a013c20980ab0c621c5c34e862f0e521974320862d0e4e1acc3108059016a02c45c183ad1b02084c430815b01c2002c0008db7873a01846c5c47b026e04ba6c0c04f1b1521860b885df0bba08dc43080930132011c20248619726104c2ef85dd0bb6101c556807d12a213d421a45f18982063403681591b7a36dc59841599726104c6da8b828033055c0ac8861003202dc14585f116dd00662ed80191a630d745b740198bae176c18e85f11672007400c823490c305540ab806d009e218469884311b82098c13f828b050a36345968d81167e0304018823b127201fa6c8c01f017934c6430806d0bbe17642ee85d71b2201e421583e707d60fb41b58371081601ec6e08263051636346988b669b8336446ddc42b10d5364643084c10cfa2da2430c4c10bb2175c2ed831d1b76007400c801f016e02e411a8d908be301b42f085dd0bae176c18e8b3900ee1d7414282311b7a08d45928b99034e06c41398b07006617c45d084271b8117c602780c9081e02ac31787290c1a21845c7426d9726104c02785db16d22e4c14580c906c20b5c1748b1f04da17c26e2c4490179370e06780bc9b77130418e8dbb166236f45c14dc1817a16046dfc0d304c136f62ed80770bae0a1411a802b0bb210ac1f54dbb863a055c2be8db7883a130403685df0bb217742eb8db500f210ac1f383eb07da00ac1b58371081636dc0678db9017a0a1459a4db5809e175c2ed8b33172601dc3ae8285019236d26dcc06d1a6303241d68d309b6f175c2ed826304d202f411a80d1165136d611a83ad163e06c41398b011b4702ac0198da29b672eac2418ad0946316a42d084950bb22cb45608b391676120c2fc8a309b632ad414a8ba09b5f2ae414a8ba29b3b2e6c5cc85f91b3936365b78b6b154613046c64dad96722a7c59a84c1052a2cca5d3cba716d136ae5688b7101c60c740b04d8f863a175c2ed8d8e9b532b3c2608aca8eb735642ec85db1b5225940b080e30eb536a666c831d15822ce42fc84830a01369e2fc83569b4b02ac6d1c62d0e4e18840314da187da0f9a6cfc3ed086900be027802f00c536762d484f10b4212542ec85db12ca257426084831595366e0f48a5915d536665568ab909820f362a283cc9a7b09bc69e4d978156365631687270c42013c6c9c0350752018a6c8c3eb1665363e2a285f512e90f16137831d001600340b083c5043135b60278d6c8c6f18dc5c884171735363614a8b689b17) (ReplayFast.packedGroup 6 0x15cc1aa836d01450d5e03c804f06ad1d5e1d68079009e17642eb8b6286db09ec5b8806d031a09c41b6868f9a5a2daa1b6c74f009e02ac31687270d6618c438b869d00f20d5e2ec85d7075a10ec21b84f307da0e741b583e886ab0634036831d0eae09ec6d6875704f609bc1058d21009e02ac1b686330bf21c1c3478d9706ae0d5469a82950bb617842ee825d106e07bc0fa8977041a0c0c59e475780b601e43ab80bf018e032405e842303e62d223abc26f1a42013c05586330e0e1a3c0f9836d0bf20d546cb87571a6b2d241b181f516b92d8e6e583a106d613cc430cd9f07d10db6690826f009e02ac31987070d1e18c438b869d0c5a1c9c359862717222d4c430836d06aa0d8c0fa8b6290c301e42ec85d71b5e2e8c3acc23b08461a366d08dcc8ae7021409280190ae61a3443080c7018203246c6827d0eb1218600c8125010a15cc34680a300f217642eb80bb07d60dc41b582631a420634036804f015618b431887270e2e188434e886104fa35cc6df853b1b262c5a430c0190146013c5b38b151a6a2d92346c20b068a0a7c1464573824a1a342b980c7018203246c68d2d0eb115ce04280190d1a028c13885d70bb2049403c8d21031a01b402780ab0c621c5c32a85731ae6365c430842307d6007c6ce4d978bba10c42c44d7380722d9a2b9c0191a4201b40c680850d1a028c138804f015618c438b86550d3a18b439386b3024a2dc46b98d970ae51c2629d87088ae701b40c68271009e02ac2b987089b2f0db43a74d7390c22e1a2b9c5730e9d1c266968b148ae718d436e870904e215ca5b8c0790bb2175c6b9486184e2013c2ed8b2116d606b429d836105ae077a3a7cd2d16cd1a3600c8125010a063403685db063a09bc5b885f912e21d5c3a780c90d191d3e2fc85dd0eae1624690804f015618b431987270e0e1acc347874f06ad1d5e21188608e9f17e42ed85d70bb21d5c03c85df0bba1d3c1f383eb017a21846c8c37101a2102a3a7c5f90bb625c469084231b2214ec3a78b209b232c6c16c820316ad1d3e2ed83ad087613cc3a7895c96e32dc406080c91b5d2dc659381ad04de175c2ec80791a42013c055862d0c5e18c431987270e521c5c38386210d66197434e868f04262dc45a98d9504760dc455c840107d12dc62eb85d9172201e46908b7106da2e8c6b9c42301be34c66c883ea86db013c1d6836c96e30d5c16c820316c50db603c85d90bae13e427a839d086a0dac1f683e8810b02141b688f51aaa2cb21b6c019010a028c09280791a42063403685d90bae0db45b880bb04c60a0c13c83eb16ce2c5459f83710a76031c6e28b6496e30db400c8085014604942ed8dcf16e20d746ba4b718bb2175c03c85db046a00ac1f483ed07d6108c11882371a420634036804f0bba02ac31687270c4e34c2346cb210a762e1a051c0a316e10db60428125003234840c6806d009e2cec5868b2d04ea1a346e78d7306d91a3600c8b3b161a09d4598812500f217642eb80bb07ce0fac1f6836b06e236e46cb436d8caa09d42ed836105ae184a042c12500f20064690818d00da013c2ec85d706da02ec13183eb06e2021447a827b16622cbc59480350752031c6d24085824a01e42ec85d706da02ec1f5802b04c6176c3468279046602146d6c0c701921d666e382951691021611b80190b42175c2ec812500f20fac1b883e71a420634036804f0bb616a4055862d0e4e18846ca85f91ae210c414a8085088a259c279848b12b90216036804f015618b439386270bae01e42ec83e707da0554042863b153a14ec3ac4d95809e2e446c98b808d1b049403c85d90bae0db405d83eb06d60f9c1f6826300322cc459d8db90d1a03046d6436d824a0064690818d00da013c2ec8dcf06da23d45988d3d015637446658d95165d37462ee81589b9f01e42eb85db017e031c06080c91b5a08d400e80bd08462d241258aae86db00641a28d750bae176409280791a420634036804f0bba176c055862d0e4e189c1b6868d046208d411b802b07d60fa421183ed1a6316241258d311b9b00c40414d31955e2a7455483ad10f714ec6b6468d8bf20064690806d031a0d146ba804f015618d436e870916622c342b9c53b0ae50db603c806d0bb2175c2ed8b3b046208d411b802b03620fa458583ed06da00cc0418ab8824b13040928dd7098234c4599812504c600645cd8d21031a01b4027831d0bf21a3413d8b47018e02ac31987070d1e0d941aa468d803213045cd85f91a622ccc18e812504c602dc0c68b1f035a1a3416b82df05b236a45ac814910c51a36027835710f61a326e0c47b026534c600c8d2100da06340928263009e130413c8b47018e02cc3ae8b9b05062da42fc82110eb302ac31a86dd0e1215ca092c125003213045cd8d21031a01b40278dcd166609c4698875916d2370405586310c661c5c38386550d1e35546e84dc1818e37023accb330bb60c742fc87590eae367606e80bc9a6300642608b9b1b9a2ccc1388d21031a01b40278d310156031c5a38d2d16d20c742fc8dce9a6300642608b9b1b9a2ccc13885db0c621c5c32a8d9d16d20d8416b8d311aaa2c7a6cec6330e0e1a3c5c180b9173609c40c685a10b520c742fc835706aa367416b8dcf168e0d8c5ac8149091604ca6e7c1f31736176c6ea4dcd803213045cd8d21031a01b46e780c70182)) (q (ReplayFast.packedGroup 6 0x1b4042427f885a2e4210bc00d063a176c10b8d8f0ade17d44a2426d809e001403142178032175c1368217173610b46aa4217801a09bc036818b009e02ac31887170d3a18bc394865d0c8200642ec83c5042e02ec1448b630a2109b613f800d04de01b40c5804f015618b4393866504da0034137806d0316013c05586310e2e1a7431787290cba190431687270d660c741058345003217641e28b2f112a2c5c288828d08f60e741d7857d173d09fe006826f00da062c02780ab0c5a1c9c35980190bb209fc13d8217173610b42be850d1726144c6c24217801a09bc036818b009e02ac31887170d3a18bc394865d0c8218b439386b30c420c7400c85d90bae176c1e28b17075a0d541ce83ed07820fc423d802f0ea6085c2888237016210b404b8ab884ff09fc2bf8b9a84ff0034137806d0316013c05586310e2e1a7431787290cba190431687270d660c7400c85d9078a2cbc44a8b170a2209fc5b1c47b1ada0e72597c04f0bb20eb41aa839d078211ec10c8511035a10b45934b17809e17642eb88950a2211ec1ce83af0af22ea244ac425085a2e8a1aac04f0bb20eb41ce8d4f086900360c5801900da17642eb85db001a01e421483e707d60fb4015837106aa1cd46de8235046609e411b889517222d0c5ba8415006a0ffc6928b62912b107c2088b811b5e365401a889501051cd62ec8b310822333c59a43558bb210a4288847b00f2175c1f5837106d6007c0158345009e176c1aa875d1b7a08d46ba8279015618b431887270e2e188434e8d950e6a2b2458d4735809e0e741d183a90a762c5a1aac5d90852143428980790bae0fac1b8836b07ce0fb40278b31165e0d541d486990d3a1c9c38b86b30c6210d40558b3504c61cd469e400d8032176466b800d082a106c6a9cccf1725003666b827703160064036804f015618b431887270e2e1acc34e800d11ea2ccc59888f5009e17641b78355084a2cd41d68afd8876353c1ce4355809e1764288847b1afe0e72006ccd704ee062c00c8d53024a00340c5806d163609dc02780ab06aa02dc564c0770c621c5c32a862d0e4e19943108277009e175c2ed8b4316c608dc1198027034e06c40ec8afd05ae0b7c6a68ac9026e04b25b1c277052d2c066678b8686ab01dc2eb85db046208dc31687270cca09dc5a183650525003603b827700da062c02780ab0c621c5c32a869d0c5a1c9c31085d70bb60d5458f821103b607740d3800d00060b5c16f82350746017c56580b708f62d8a1aac06d009e02ac31887170d3a17641b7835515de02ec288847b16020e72577c0770c5a1c9c310804f0bae176c11a81b115de00cc0318b01875e2c8a1aac36f00ee013c05586310e2e1a742ec85d70bb614ec1d1847b0a2202ec11a81a71a5d049603b806d009e02ac2eb85db04f2091c1258231046a08dc0d3812506aa2e0a54cc0db01790d5631787290c1a18b4393862700da013c57e8aa900660d52092c06d009e02ac31787290c1a18b43938627153200cc3ac8b1f153a0dbc0924759809e1d6254cc62f0e52183431687270c4e01b40278b0115320dbc0188125824a01fa6a9c27700da062c02780ab0c621c5c34e8b33161a2cc402785d906de14ec1d18dc908f62cd4212851099af00644b685d91736335c59d80770eba0d146ba818b00da013c055862d0c621c9c38b86210d3a354c5c84d7388f601426a9c36f1aa635b61d78ba89aa701dc02785d90bae176c1ce806308f600c4019851115722c2c05d8d529a8b18c438b86550c5a1c9c3108b3b00ee1d7459383451aea013c2eb85db1a8a09e40d48d4d046a076409b801d004e0b5c16f812d15a125b62eb842d12da3556144857892db15fc69a896d1a9335245c1840f0afa2e1a6a4c417082215f45c94d3584d209cc588496d885a062c036804f0bae02ac31887170d3a25b45988b7f850a15e24b6c5d9085a144423d804f0bae0db41b7839d075e15e41428b3686db15f46da408581c60b7c0284019803202141b6896d0e9a0efc5b747598a7634ba3a6c75900da062c18e874c8eb303040648db08e9b2eac13885d70bb22e3c20f8079009e02ac31687270c4e1d345a78d9717420a54211868d15691d363ac8bab171e107c138804f015618b439386210c621c5c34e865503e62eac1388b8f083e013c2ed8b25035a14ec0ef874d073e0e8416b82df000a11ec567806116c704dc099496d803202145d5836d171e107c03c806d16721d7459282750a762d8c6a48b6f031625b25b1c08516720db40638dcf04f22d3a4b6c7591ada2e3a3acc5d9171e0ea41d68b7f19962e821b6c08506da031c5a780c90b0e2e822b9c53b12d9092e13c824a86db02145cc836d16de00641dfcd2d00710db600c808517560db447a8d8f16710db600c80851756106c036818b009e09dc055862f0e521974592836d1672151418e81ad04310db604280191756106c036818b009e09dc055836d169e09dc6c0436d80ee18bc394860d0c5a1c9c313808500da013c2eb85db04f2092c1188235156a08dc0d3803106ab373403f83bf024b054c007408580320494042857306aa0db406080c91aaa36321b6c085003204942b98355014609c403c8d21031a01b402785d90bae02ac31686310e4e1c5c31386b30d3a0db46aa8b3f16ce0d5c5b587591b191a3611d868c86db00646908085024a) (ReplayFast.packedGroup 6 0x342ec85db078a0c740b0896101c2002c00080e30a760e740308d8b15a10f16036818b009e02ac43d8d44824b04941e28b668827104c5c743c5878a0494006857f0e111d3e0b0800100c51c262ec85db171e2e442fc89650eea0c7459886b584f21ad235bc04f015618b4393862100c6000c69746b58bae176c03b82310d1f0a8c05e43c5824a0f145b34651879a0f1c59683f104962a8a1e2c125001a013c1e2862a8c7f145c27f45018bf21402315c0bb016a00342ec85d70bb62e3c5c885f912ca0c746bb8b30878b062c20680bb016a01b42eb85db08562e0c58d8273015618b431787270e52189c320865d0d4e04d41e38005078a0e66598824b04622aa411b8082826b09cc05880b500da0fb41f783f116ea2aa412580471662358404b4125801a01b402785d908220eb4092857f1aea04d45b78b150146063429d80ab148218b431887270e2e1acc34e843b09ee0e8209ac1250afe35d41d68411001a01b40a8804f0bb216ac2d085d7031602ac31786310c661ca438b87070c821a7436c83a108f6036c1cc807907d6007c01480bd04f21d6c09a812f02920bba1ccc6310e2e1a7431787290d4e1044006806d0732372c31582110a760f1c31dc3cd07e22c341258a9c8c572eac23e8ba8873317641b7839917322e6c2b7c5f914810e861ce83a106d60dbc3068211173504961d68411001a01b402785d9024a2dbc58a818d0afe028c6ba853b0156290431686310e4e1c5c359869d087613dc1d043bf9546092c5964125875a1044218806d009e062c2bf8d75085e02ac31687270d660efc23d856f028202e405a85d90bae04bc09280290a2621822b7c06d0316013c05586330e0e1b6431787290c8202ec05a800d02a2175c2ed875b1b662c1c11a8483034e1d6455f43bf8c621c5c34e862f0e52190431687270d6618840c580b1016a0eb4208800d00da013c2ec85d7073a0dac002800b07d201840ae83ed026e05c421a8513033d0db623e8b22824b02c40d24019809e18bc31887290e2e190434e839d03160034036800b06de058418e836c801b00640068125018e03243148d2d0c1109c62be80a2824b09c41df8125001a2d9a138c00d024a19f45b341258ade09c40068019024a00e4314c5d90c5104962b78125001a00642ec886b051618a66678b6a8adf09c42ec8019024a1434289851108f600346cb8361875a1044027886b0516054c1ce836b06de18345b4427183e609c2174c2e906c109c6006801904e21764667868e8803107c2ec851108f6013c200836b06de1834108856f074118362ec85d7087b01e41f54401883e1764288847b009e0e741d183af0a762c8a138c00d0afe028c384804f024a00642ec851108f61434289800d0afe028c1d6841f02a60e820abc39d02a71a6439386b3087504960068019085a04945b38039001a1d3c092c00d003210b4212812516d600e40068019084a1a3c092c019085a10942ee8589001a0064214815702a6003400c842d014604941d685d70bb615144a14153803210a4006815302af34b45b44153881a01b40068019085a028c0928271009e055c05586310e2e1a7431687270d660eb42ec836f15f9049600c842d084a17742c4800d024a23d421e4125801a006421680a30852109405d81251b76054c306800d1a5a2a8a0a9c5df0bba01ec1f884070bae176c4a689510ad2252a092c00d00321034036815702aa10040a981250c1b092c21ecd2d165904960068019085a028c214840d153e049454e4401801a006421680a3085210345998b1f024b09d4092415380620dbc1f880810c5618a438b87290d3a1ad41aa400d8032176400680c902a62c0210bc425170d054e00c800d018203243068073018e182421e831d017e17642eb85db042e188c2bf81531b5e0a541f38b21080214ec10c89408c47016c13d80bc842f006421482168c1b17646678aae82a717642bf8ccf17262e8c2a281528c1317646678b48887b1764667826f955e092c59a4217801a032406080c70032109444a8b9316922abc1258d8f1669054e2eb85db0ae62c82006c217001a01e42ec85d7003210a41f5837116ea143428983e707da2c0401a804f0766018c31187170d6e10f2006c1530032085c214800d0bae107c208860d1aaa051603c85d90bae10a41f5837106d600a400f8ccf04de01b40278b2116f206b401a83a900c6188439386090ca2003c05280e305ae0b64566812d028a2d72306c5d90c7e00620a9c5d90032085c214850d0a26144423d80790bae0fac1b8836b07ce0fb4006826f031601b402780ab0c5a18c439387170c4e1acc34e8b1716ea00d40a98b1b0c1a2d0c31d83ff0476020a31dc3b30869183603c85d90bae0fac1b8801f07ce177413d8b71017a034466f4153842e01e42ec85d7003210a41f583710a1a0f9c1f6836b0a2211ec006826f00da062c02780ab0c5a1c9c35986310e2e1a7458b8b75006a18bc394860d0c4e144c0d6800f02a618ec5c583b708692c5e027839d04330ebc1d48b7c842f006410b82191706006410b8219081e25162ec8b008433176420b84111aa5085e00682170432363c5c14219842e006413f8b910ea608645c147538bae355210cc5d9003209fc2868513001a09bc036818b009e02ac31787290cba18b439386b3063a2c6c0d68219078210e458040858316)))) (q (q (ReplayFast.packedGroup 6 0x18cc38386d90c621c5c34e818d164e2c34138840104fe2c92138c0bb15dd0636006800300ca04cc036804f1aea02ac31887170caa18b4393866500c2175c2ed818d00ee291414c82371a4608cc16b81a703b106362ec85db1676184c29d8961069e2902073c23501ce08c2099c18b0c520632032c1330afa049469f8061000600342ec85ab0b42176c5908b6b035a062c18e806504722c0c0ff82ef1a4624c2099c57d00c2000c2eb85db16422cd45b5827300ee0a1411a82310316039e0d3823700c901860928061007201841a28003024a2d242b3827080c304945a18125167e062c036804f01ce2d4c13b80ab0c621c5c34e8003001a04cc47a806082672d4c5a4802f084a1002073c125000615f45a44061965201841d78b4c8007000c2088415172219f420a8411081e2e44209840d001a17642eb85db16ce2e0c03c83eb1b7a1cd41b8831d16ea0ecc49f40e586960a62001c431024a1774001858880cb01b402780ab0c621c5c32a800d1a4e076416b8d22800719f4001800d0bb2176c03288f50ea610b41b64065800601940c58b6680cb000c5b3800300ca159c006806d009e17642eb85db04d202ac31787290c8204cc18e896312ca058407380e512c214ac2e0826d8a7a1c443784133800601940998b310bae2dfa099c00d00da013c2eb85db016a02ec216818d16362d9c13980ab0c5a18c439387170cca19545228299046e348c11882d7014a2cc2032c1251685000e21881250bba000c2c4402f8bb22cfc5888b53169e00662fc853b1481000e00c85d7000600161458578800700643a985d90006062c0c685110a1a11ec2898360800700641d6812500da013c2eb80031a7e02ac316862f0c621c9c39487170c42190434e8655005e0c7458a80a500c6019416b8005026e15e41ce80b708f604840998ac480c301b402781251a7e02ac31887170d3a18bc39486410c5a1c9c310820b001a17642ed89290e920584070800b0002038c1ce80611b162b0a001c12504da000c69a82671629000e1368019075a175c5bf806d009e02ac31887170caa18bc39486410c5a1c9c3328621001a2c3459680630002000c0b081d9068e0a62136c125167e2ca46de896d0a2e2d3a00cc431024a177400c8588805f0034036804f0e9d006632880bb0bb610b400c818d05d2357200cc0bb0bb60d74215842d016202d41d68125001a01b402780191a7e02ac316862f0e4e1ca431086b30c8200bc21d843707da09b45cc8b6f07e20c7455a815f02e20252136c3ad0a2a09b45b64019885610b432888f5075a0494036804f165a2ce400c8b288ca310c409285dd0ca2162234dcb3f0c762d4a328c0bb0bb610b4328835d031919462ed80bb06ba10b405d80b5075a003403685d90bb619445b78b0716720c7449f4651817602d41d6812500da013c2eb85db0d36194411a81b10a2e2c5459f8af704ce368a28bc3ad024a01b40278d35015618b439386b30a2e10ea34dc42b016202d41d6812500da013c69f80ab0c5a1c9c359843b086e09b41f68b69167e0fc41f78a451546360c5b2465188560494036804f16522cb400cc2690156006423e8b36842f085c598862b16ce2e3c31dc5d90bb60c742fc89648c572e442138b868c2b10b42138ba08bef12442884435801a01b45d58b390e9a2e641e6c36f07990e862ec85db12ca257c27b8958824b07cc092436d96ce2cc409a8b8e831b062c0c68b6e84db00342ec85db00320c7427b8964824b34b409241df909e02aa092c12503be161c5b541df824a00340ef826d0afe25142ec800d02a2176c20f863717462dc466582790432336449f426d881a15fc6908bab083e1c220efc1df024a09b40c5806d009e15fc6ba80ab0c621c5c34e836d080225121b6c5d90a2211ec0278b911ada0e82136c00d0bb2176c2128895042e2c8429d896114820d2c4da41df824a00342ec85db03be15fc1368b2516422c9c2fc80df12ca1dd43bb80bd063a2d52136c18b00da013c0ef857f1aea02ac00685d90bb61c24136853b0ede2584520831d0bf21ad459c41df8afe35d4315818b00da013c05586330e0e1b6400681df164a2c9c13fc36d0a01077e0c5806d009e02ac31887170caa02ec05a800d0bb2175c2ed827f0a762584520831d069e17e459c861503bd09fe0c5806d009e02ac136c00d0bb2176c5d58d45026b0c742fb8964824b09b409a8b15024a176421a85110a1a15fc23d851316ce0eb40a9827e886b0034036842d08522d9c0518b690a760dbc6e4865107971a6c1e2c7290d4d04d609a826d882210542bf8b90826b049409a857f1aea09b21ccc07704f202f2136c5d90a2211ec2bf806d0316013c05586310e2e1a7413f862f0e521a9c31687270d66188428685130bae2e445c583b7086a0fb41368b8306ab01e41f3426d801a01b413683f1079a2aa41258b3084ff013c1d683a0826b062c092800d00da013c21684291aea02ac316862f0c621c9c39487170d661a9c34e813516362c7c593836f0c760d5209ac06d0316013c055862f0e521a9c32e862d0e4e189c21480bb016a00342eb85db078a0eb413f8b83026a0f2c1e38545000a0e621e2c06d0316013c055862f0e521a9c32e862d0e4e18842168429017200341e28b83026a09b41e343c580da062c02780ab0c621c5c34e862f0e52190431687270c42) (q (ReplayFast.packedGroup 6 0xbdc24a827901ce01bc0a2854504222e6456585f9032105162ec85db00ea05bc0708d29000600345688db3164e0b7c02880c1028903260018ae515d62b54574827101be17e429d807704f21dfc05e400b8afe000c0068d750bb2176c56380c90c6e000c5758ad515c614ec005401b8bb2176c00d42718006366a04ec1f30139039600181e915ca2bac5b88a58813b000c04e826f017602d40f485d90bae176c072862b15c205bc0138235166215145c18b71170d09be05d80b5000607a42ec85d70bb6109444a842915ca2e4c0b78545004e08d459a40e58b4215fc04e80bb000616a40728b7117462b945908ba10a7634a42fc8acd092a06462418a3881cb000c006857f1aea02d42ec85db1a560392073cb39024a039a072c40d017602d400181e90bae176c5758ad515c62964038824b046a2a5c0d380c10eb10276072809c831f000c57040e58afe03940afc5db016a1764695414599d62ae2092cb3b0a762c32073cb3b161a2b042fc82df12490396064840d000607a40278aeb04ee039447a8d5914b210a40068ae9015617e431686310c661c9c38b87070d661a7436c83570c7d03960018aeb04ee0eb4064840d03d2176456a853b01ca29642148ae9014615ba072c003009e092c3508a968147000c5758ad50a7609dc0648431081a013c006842f15d217e43c080ab0c5a18c439387170d661a743ab409d816a027200dc07502de006c54c40a1800603040648aaf19d62b9204ec0030bb2176c030cd2b15c100be1ce8d330c4100360c78193159e34a4574400b809e01c430d8dc88007000c005867d0071002e696800380060324063800d001600bc03086090d362d3a030c1f3005e003400180c70182032400580610bb2175c04e86291546028c5b78295174d00be0068003018e032400580a11b8e182459480730eba00bc5a140a1800603041df81f3013b00342d585a1108a0632030c5d90bae176c5a48b6b174609bc18e896312ca15a44b0400b8006031c006800b0b022cfc0c6800b084e160400180c9018e018459f831d0bb600342ec80bf1b8e01cc3a480bd05122c4404f80a100da013c2d585a105ae0bdc17780a50292057a005c00301920304063800d16922dac137831d03e62dac2ec85ab0b42176c590820305de2d7416c88ee8007049400180390016000c2eb840d0009000e005800d0bb2175c2ed809d028a34840738003063a258c4b2856d0321000e00581451a42000c05180e516dd05162be814482bf196436e819d0c8605c40af4217847620ba0a2c09d00062dac5c3800b081a1d4c0018417083a2e4c0a28ba0831b348c6af409d8016176404e8d2101ce063420f8874831b17640c84133862a0bba073c00b1a42000c5d18ba101cb107c4a2409d80160194598841d0e6a2ce2032cdbd1a9101865a48b29050a17c2005c125001600e433e800b80c2000c092800d00da013c099806511ea3624055862f0e52190432e809d01ca002c5b382171b1204cc03685d90bae176c18e89630e9605840af8d71001205c41098237047608e41ff818d0a8a2e0a005c0e5013a000c099806d009e0184092806511ea3624055862f0e521a9c31687270c4e00342ec85d700162dac05183cd16d201e414a84230d1a2a8a005c0e5013a000c099806d009e0184092806511ea362405586310e2e1a7431787290d4e1974320800d0bb2175c2ed831d12c625943a5816102be002c0048171042608dc11d82391ae2039c0c6863b0ad210d41d1847b0a21063655c88771615039e2ed85d9001a0c743a5896500da02c42128423086a36642fc809300922c2a072c003026601b40278061024a019447a8d89015618b4393866501ce039459840e7965a3624595836305310396072806511ea000c59a8b2d013a2cec099806d009e01840928d89015618cc38386d90c5e1ca4353864100b600340a885d901ce333c3ad84350292370428040e791ea01b42ec82d705ce28c4560851101c635ca072c06511ea000c59a8b2d013a2cec099806d009e01840928d89015618cc38386d90c5e1ca4353862d0e4e19940068425086a17e427f860705310276001813300da013c030812500ca23d46c480ab0c5e1ca432e86410bae0a2407280e7013a2daa073c003001a01b42ec85db063a1d2c0b0815f001205c41098237047608e42be8aaf16061d4c02480b10125039614488f50bae2cd404ec4270af10196001813300c201b402780651aea02ac316862f0c621c9c39487170c421994320865d0caa06340738b67001a000c10582171aea04cc03685d90bae176c18e896302c20024109823b07fe039404e8b2681cb000c099806d001a0c740b0800101c2176c2ec874912ca013c05283c900be0b5c0728137025a36aa073c18d16ce063458d818d000604cc036804f00ca35d4055812504e2039c05b8ac9172103962ec85d70bb615a4072896284e3063459840e780ee01842eb85db01cd0636001813300da013c0328d75015618c438b86550c5e1ca432e86410c5a1c9c3108061024a35c40c68271063a2c546b480a284e3003403685d90bae176c4b189650e9605840af8961001205c42b482131b2a08dc11d804b1572034c049418d80ca35d4001813300c201b402785d70bb6063458a8b2d014601dc29d8d2f034e08cc11b8a44831b00340018065026601b40278d750156) (ReplayFast.packedGroup 6 0x333c69a818b000629c45948b0d1672015c02984190982028c0a78d51000629c40a785d9199e2ce406e806d153e030c055862d0c5e18cc39387290e0e189c32086d90002067c28984fd166e11f45984001818601b40b8815d03fa0004106807e81430d3441b81fd04b102160508b4e805f006469a818b00da17842ec85dd0bb600bc0428b21161a2c4420780cb063a0324216850d01ca049411b825903fa2c4c1b187451a4d03965888b0d164217842ef85dd0bb609742038a9d07e208ec41440c9961a0c740738b24810b00640178d35031601b42f085d90bba014c01a842d0a1a0214064831d035a049411b825901ca084c0fe865d0cc21ca436e86350d1604d45ae836305b20d4a09ac40f0c1d049601e80d500ae35e40cb806881cb06b418e80531a6a01b42f085dd046e096410981fd0cbe2cf438b82d9172d032621685d90a2211ec69a818b00da2ca459a8b3701960392042c42d0bb2144423d80531a6a17842ef85dd0bae176c12e8407024a0c740428b49155e08ec419882f078220a2042c053031601b4207808515422acc06580ab0c621c5c0648aa8810b103c18e80d500ae176c06283f1010a20a411d823d15862bd40a3804100d1049621685d90a2211ec69a818b00da2ca454f8b35166e030c072c40f015618c4598871701930dbc1d58cf2806b014c69a818b006a032418e81ad01ce2e8420780e481cf177c2d085a90982122c29083a081cb01b45a780cb015618bc394865d0426037e11b8a6481932ce4050c4c1040e028a01ac5e10bbe17642ee85db04ba101c01a831d015202845a48ba10476130441740a98bc2177412e85d90bb62a8455a84c1105e08340fe80a38b561684177818c814317642ed83f11052252411d84c1169d00d62f085dd04ba17642d585a10bb62ca454f8b39166a13041f8885312922824106834f03fa0bbc487402f9a6a062c036800314de2a245388a7500a6032c207831d035a02ac31787290cba084c11b823b14ca298200dc035167100660018019040a299a00cc0030036176c01785d700ee09e411a801d048e092c11882370afe01b40c582050c6e195c0018a850142006406f84250179006600185d914de2a54541887300322a42050c00314de2a245358a6104e600dc1f880c51272020a04ec4c11b520b7c592402f805e15fc04e8d9a813f0a7c05e409d840a018e00185d70bb629bc53d8a85152a0c742a285731505018626080030bb2176c09a8a7a806b2cec59881251add00be001820514e1006e1028a7a801b2c7c16c8b588013084c00481ad02c22c7c2608b24800f0a1c1ae400380062a9465d8003800617642ed800715e1002e2168752800f002c001804f0bb2175c00d8079000e016c47a809d005e00d404f80a9001a10a4288850d0c1a0f9c050847b06d60dc41f68d2915c2086428e839d15ca1a6466a80a2806b175c2ec8079000617742ed803515c205bc014806107d500d62ec80790bb600d4695806281470eb421b40638006013c2ec8ad91576356457580c7083e02ac31887170d3a018c306836b06e22b7c1d4839d08f6120c2888ae8806b000c0278d2915b2356457580c7083e02ac31686310e4e1c5c310869d00c61834014836b06e22b7c01a83a91b6d018e2ee806188461622017c42b0ea5001e2ec801b0006013c003809f0152003421485110c1a028423d836b06e234a456f8ae1043200d40178062800f176400d80790006176c030800b0036175c2ec80790bb6001c0b7802902be0faa003cd350192000c0278aeb15b22b54381841f018e361c051860d06e22b7c1d486b70c2e001c0ed40a380062bac20f870315aa1764211842901ca2b9405187708193000c027842b1b7a183401483711a3a2b7c56c8ae11ab200d41d480c700c61884393862d015610442be8ae48037032400d80e711ea35ac13840e78016006c6ba8d6b0c6e000c2ec85dd15d62b8c56a80e710ca0032073c53b00e2000c56c80c7009e34bc0ef81a905b22b4c0ff8ada81cb01dc001804f0bae176c05d8235034e34bc0ed800d0c2e0eb4137401b819235ac00d40a1800617642d085a90bee003200dc01b00062b8c3a9836f082e002c0018ad9018e028457385d90a1a144c288847b0006013c1d7839d02a61d42050c00315aa21ac1428ad7035a105c0388269018e07a402785d90bb60034055862d0c621c9c38b86650d6619542be829705320764572820f069a0eb421b83c112c9006e00585d90bb602d4695801a813b34fc6c48b288037000c216800d084e0284206804f15b22b8c5728ae915c209a403883ad015618b439386b308761454573400b800617642ed8af10afe177c2ec85dd0bae027400588f504f6006c0728271086201e41f383eb1b22188a005c00b019317642ed8ac7031d002e2bf8d75013a000c02785d90bae176c005851108f6032403c83eb005600a41b58d1d15d62b54381841f07461a7c36e8659111a000c02783c915ad032604e85d90016144423d857f1aea16842d480c91a521242064c6370006013c5758ad515c609c429d836f048e0e8c569869f03521caa005c57f1aea0274001804f0bb2175c006800b00f20fac014836b06e2347456f8aeb15d21c0c1d4841f0bf20e7c3c0869d0e2e18c405580c101420a5454b400b8b4215fc6ba809d000607a42d585a90c6e002c0648d290036))) (q (q (ReplayFast.packedGroup 6 0x14c42d943c789d617ba1e1c33f01e90efe27284048747114c261408383523534416808287430abc07a439f8aba055a060c0c10062013a1cec51d03450db61af82b706650d862ba80bc86af09541c843538516339a19ac55b02ad0cc61558320865f160c2f7432d80560e3a12dc4e90bdd095e12d85eb04ad0c761328d6504290bd60c2809285db0a2c05e426b84d607c2174c55f04b9061e0c281870bdd09561ba83730b65021612a808485cf037422641dd825e173417741d985da169c17a405583ba350402a415b8bb633da02fc00310e5013e027805e80db01b40ad408380a60762035c06b01050856037821480ab01541cf42db80aa0e8a0eec05303b90b6603883c6810301ac04042d58e3e343a167c71f0de50a5e38f867a852b1c7c37341e98e2e07a2148c7270d4909fe34b869484e71a5c33a42718d2e198a137c6970c9909ae37086cc84a71b84361424b8dc21aba123c6e10d4508d6370864a84671c3437e42318e1a1bd2117c70d0d5908b638686e883d71cb40f542198e5a1bda10bc72d0ddd084e349870a84231a4c36f420d8d261ae2103c6dd0cfd07f6394864e83e31c542ca41eb8e1e1652007c619001d07a6308800e83cf01dc67f41df80ee34020edc049059d06b603c83e2813701cc04d409780e6025a0d3c07907c9067e03c83e88323175c2aa418f80b6079a0c6c0770469062e03b822c82df01dc117416b80ee08c20b4c0771989058603b823282bf176c197415d8bb213520abc5d70ab1054e2ec84d68293176426c41458bb2134a096c059025902560398094812701cc049409980e60262098c059026104be02c812e826b16d423c41258bae155a091c5d70aa503d62db82d481cf176c19a40e58bb60cc206fc5db0659032603a80f4815701d40b540a980ea05a2053c5b719d902960018a8c8147000c53c40a1800629d204ec00314f5021612985ee80ff0a2c43340698a5a00b2031c55d0bdd015e067819c806b0504017c05910c5006e286850f08c6136200cc029072500066b58000801703ac01640018006000400581f714cd002e0008003003200040fb802f063a006c00088f5000617642ed8a75006a002c02b81eb14f20d8c4984057800629d42f085d90bba176c53582590141002e001800b10e500d600185d90bba2a54432807e805f000447a800303ee29c200dc0010afe006c0f88003150a363c54a401b800223d400181f114e100660fb8a7a800317642ee801900022b8c0178ccf0b122b642ec8ccf15ca032c2078ad500a610b428685110a2611ec573801b15c100be000801915d2000c53380d515b22b5456e85ab0b4216a401782ef15b6028c1b182d9121613e447e8d5b091d00be001820714cd0006000800319de29ea00dc36f0756055a006c0030e6d002602b803f00d1000600080190bba176443280010032000c2d585a100122a145a38b9b173217e410382ef16b200341b1890a8013000400c80030b5616840318009003600bc5488b25040e0bbc5b0836305b20212017c41b1a6a062c2d585a1098217e4051818d05ee0524103806d0f0617643b9802f04d602bc05581a50c66144c38386d909fd006e00c80010012018c2ec85d70bb601fc00d8b25167200d418e8545013a02a200dc0190002018c260863b0146006c586407f800629c4439863b1521018e69a818b00da000c2d585a1152a2c9c5d5805701aa014c69084c1014606340a781fd05ae0bdc5858ce9035206940b881d90a26196436e86430db6057427e80e108f604ba00dc019000201fc05280a7000200642ec85d70bb6006c031831d0a8a00d404ec09d12c5029e00c807f000202a400d40a5800617842ec85dd0bb62a5459d8cd9175607f426082591616028611c882e80ff000c53a8b11165201fc01a40858bea242a032c05303b500be03b85e10bba175c2ed8d370461000600c8d35031601b400185e10bba175c2ed800100ee0a141188235046e00740d88261019e019405e802f084e2a145a38b930cae081c065808516b100be2ee85e10032175c0008077050a176c118823503620984067801d046e34d40c5806d00ca02f4213842d0cae002401782070146130430a8b61019602161b18d26805f176c14285d700ee08c411b8d5714890026001808514e9000600c8d35031601b400185e10bb216ac2d085dd0bb600045428b1f168e2ccc02981ad063a00bc004842d0a1a049412c81fd05de2d64006836311d100260018a85007a0c7458f80531a6a062c00487290c72028409b8147029e2b2c16d812281430354030c05700d100be5998b470bc217642ee85db04ba2ab411d80c3105e084c41b865d0e5218bc05584fb1732333c5c984111705000600c85d9005e333c06e800100fe02a40308057007a0274051814f00d1027601e807f063a17646678d35031601b42f085dd0bb61304592805300121ca431786530d160324055809d06c60a445b080a10149027602b80dd0bb2333c0c58353014e0272064c5d9199e105c5c7400980da190432e80df001101862ec8ccf0006018454840a9863a006469a818b00da17842ec85dd0bae176c12e80c9015208ec061882f0e6620cc26083c3164a02ac0d68d168193000c2ec85db10e6085c530407f863a176466780030bc217742ed8a75169e130405181fd04b22bd4417823d14ca2a82000c0dd0bb2) (ReplayFast.packedGroup 6 0x2e03c813506e2002a49cc371026924c637d82950c5d24a60cb887a8eef1ddc43d490f921e18042fe89b6921f26e447ac605148d1dc647a86010ee123d64d28605145923be43d88d989ca1dda44acd7d1a8d21ee43d888d8c0618142fe89c290f721ec3008607149d21ee4ea85ff138121d643a88778c0a1aba43ac8e70c0222b2439c029002e046205cc01f017106560ca8118817302e421e486b88e2219e12986ea90cb10ac142818d005610f2431c5ad0b46122a430c71b0cda1664163859308dd128625084b513b511b623385b28833114c20c8d0908d9152e293854b0a65214e2fe8806909f10ac2c44845850610da419c8330c02181c5254833939217fc4dd482d8c0220a630289768a9713042a547b98f7218043038a208f7326742ff89a48f47233c300889e8f3f0e5c29e478f85aa1bec2a547698ed21e3646c860111491e0e35f84708eff0e1467d471d8efe180438e477f8efe26fa3c0c15d0b3a176421d477f8bfe274a3bcc66f058d1dde22285208eeb259c30089328ee712a425589fa8ee317f44d1476f8bfa27223b4c6070bfe22ba24bc4a90956125c4f44757915a1abe2fe88ae8c7f176c357463b8c7e18ea394c3830d151096212850e80d7157c3944037806e01aa347c4e30d1d1a662da86988ea313843ab474d89ba1d3232bc4e50cad17de27085f682d30a040b4409998d6319c1d48bc8812f158c2ad85610ea21da40588099012e1d5400b819e8ed3158c2ad85610ea20d540d38755002e026a3a8c7510eb6025a3aec04503a511e61aa81a700560ddc23c81608eb7005400b875982de02ec0d3475782ca054a3aac5eb0bd21d4e0b2815d0b620cca3a8c0af016205bc01581a68e9f10b414280bc8e9b05943994435886a1c023a5c2b705dd1d2633d803485eb033c17a47478b620bca3a2c2b1066e057a39dc04902351ce618683090f3d1cde1c385f48e6b171c2de85c314b50fae1f5889b06161ee21f5c309061a1e8a066c0cd07d5050e01f80e902860452399c45d02b9079e0cb84370a0e04ba0dbc1b703cd1cb62ae852d07ae048a395c4e706821c1a35cc01706e21a8c15786b88e53088c12c4727808e024a032c53b00c91c96229846c8e3f137c20347178b9a0bda2c6c5d50b1a0eea035c23f00d51c561078cb68e231c445e883b519051c461d783a7179d1c3e1d68c948e1b0edc646470b83860b2c384c6430a7107f60fe86668e0f158c2f7470397da0fcc5db46fd8baa07ac38c46f78b5a168c24846d98b6e1b622c6c2470e450f2e1e2865286df164c2c6848485b70f6409142d986de0b6c1e582d88deb0dbc16c46f384061622377c7390e76070c3bc46e78dce2f42374c5250a651b9e1d683b319051b8612984728dbf14542c146dd88b6124236dc3370bdd1b6619f8cc68da713842f7426b8b8e09ac68a46cd856e1b0e19c815e80cb09d403246b98232044c2758134807b00f406680608d6f1e443c783090f191ad605880af0af11ace1b881ac8d5f024c04b86ad8676331a353c19304ee369a352c0cf02f6024a351c4650d430de42d9469f828204ba34ec2330da51a6e13987250ba905de03e81768d33116c34bc5cd0b651a561c2862f8a4e14ca2c5c58b0b1a18ba349c3830a651a3e22e851d07c60572346c38509f91a2e292853307ee19fe12586ea8cf7173424546758a4e199628b85468cc708642a3466186821594048825c82ef05dc68684708033004c00c465d8a4e14d428ac5150dd9184e30987548cb319645fa83ef17e119661f883f3185118e627286388caf01e40398025002215743264655870e07c60f8865184a611b2327c4ed080d18e62b086388c9b0e44204464b8a6a190e11686708c830aa4163463f847a08e4601463b97ee08ec61e463980f201cc22284068c6f149c29a463580f201d426e862885c3172c17042df841e0f0462d8c1d05be3142319c527041e18c61e0854a8c5f11bc316c2c70c5709cc362462988ba0522312c7630c021e2a311c56304b9188611986868c3f08b4299461b815a068a103c2070c49186630f87248c2f181430ac5fd0ed1184e30287468c2306e40dd85b2883716cc0dd833285b7106c1b7853b05b5183e0d8818a808301040304609945a18044d145f788c611e22fac5270a6d15162f880bd00ea0cca1e6c6bf0df506262a283cc81c7012408c406d8312038c03645f180ee0a0c05e45dd8aba06422cac04d0059085613281ab047208522c1c5250a69160610b86e28ae7138c2f7456f89c604d22b6c46302b9047607580a8822f047400981168ab30a0c1af45578a0a069a2aac45d0269154e2ad85ee8a2f14cc260c2950df50e5626083f8871b0e3400b83948a2b09cc162450d87b20f92280c2b1066513f62cc86e50a66163c23644fb8afa048a26cc5cd05e1135e2e6812905e11356218852089a71afc34244cf89be0f640a244c989c211e2260c2190d5111e60b2815c889b11740a2429d853a1a3a21dc3390bdd10de0cc80bc886b09c4121442f8c16191a213c223032101c60d8816e80df01c4037841d8a4e152a20cc453099110560398dc2882717ac2f684048823137c0a4440d808e0252200c355087a0ffe1b88cde873b03741ce43eb807a02521f4c0f101510f9e26780c887cb118c26d850302890f8e075817901510f3611c81ab063901a629780688793)) (q (ReplayFast.packedGroup 6 0xbec4e0485f86e2069a42ac593058d212e17f83091201211622a894090770dc40cf481b82f202aa40cc5630875205e3218582853f0a7c10441e583ca0d640ec40978bb6025a2aac4dd0aa920562958a508fff070c3ff480f80860344049480d89f213d45194801836e037a0dcc2b7037203ac19940b98666057c141816e812f0adc34c400b801602e41aa8801012d02e600580970b6a1584274887b087602e2400c87b09c625b21fcc5af01bd02e6274856107f225b405c47ff8cde0b223fbccc30ba91fce26e845d026a1fc61b8804b071d1fbe4cb807d10911dde1be8134803f25342fa400b812e002c26e87768017025c22e84dd02ba21ec4b681a70056007c00b800a8ea70d7c06f46ff85420982356c4510ca30e1434a86510dd51aae2298451145d1aa61838798836b180c30289ba812f025c0da85e90ac20d5421184348d4b063c104467f8bb61ab2331c7530fed17ce50085ff13e906d60da809710f60fe44da84e70a4113f652a8601138d0fe621183f8817302e403c843d0802005c06782f50c7e1a94049859f066621140af44d5809a0e421fec38709f90fe62228354836b06d41fc83fd0eed0fe643d84e50a4106d61fc809706aa067c05d802b005205bc21180bb02e206d42f684358a4221ea1fcc09711de0d54150884e86db05bc06f41b9856e02ac19941b581560db40724097886a025c51586011341025e0dc85630ac206d421a87ff012e06e421a83bd07f2149c26a81c30be601f433f838313c618044bd45f38ac22814300898689ab158c42f860110750fe65128601133d025e0dc85630ac206d421a8097077a205c45e88cb0fde233c464807d0a4e0e34459838307f2305435485f30cc511e6105841c886b06e42b08563077a06d423c84350ac217a426a86ab101e284c30089928d5715842f48a0d00fa1aac1c089f889ab158c5bb447988f213543f887f303860e1c37f47f38372158c2b081b50fe6203430088008c5b18b423947f38fe213540dc85e9077a01f435583810fe618044c047f3837217a426a87f1077a01f451847f188f213540dc85610fe21fcc0e186ff070a18042b089788fe718044c747f18ac21d563328a148dff25942fa46658c0a265a28bc6e10dd513560dc83bd0a2e19941c385630bd20ef437f85ff12521b8c375821904961d6c1fb84d510d91bfe2b187968ccb15842b1885510b21d6c37d82950d2a212a28bc56310e111e60dc85630ac206d41de86650dfe149c3aa838708f21fdc3f985170eb51d5637f8561118a23043ad86fb052a1a5445846ff8ac222fc46e88db0fe21d6c03e86ff049622da332c1b90ac615841de8819102a0e1c2b188190a4e206c33241b58bd206d43aa48b787f20e0445b4a0b855217240f5479f8a5615a43cf496785520b124a6c643059519ee231867a9297176c19d8165148906e64a581b891cb149c325409f854a027a40fc967115d206e40d881e90270aa417d81c3058919fe1fc867f0a6d203e1c3807d0d5520261fc867f0c5d1ffe40486010ffd06e60dc8770900710c42b385888e03011404d4435901e180440141b9886a1c040dc89610e02214a28ac2ff0a2a1cda3a9c5fd0fe91c06270833b0ea506e60dc88948d430ddc35046b191ca180445541b983721c041de894d0d62292c2ff8a5909b6282c03e88131491282e2ff8a0a94b31c040dc8a4b0c021ac41de894d12b201f440986ab07022602525c6b1077a1c040dc894d142a01f44098a5494631aac1c089fc8d631c040dc83bd129a1ac43008701108d1ac6380887c8d570fe435586b10d7e09bc2388175089e05440ae494d8c0a17f432d899700fa2724409c1c3070e253232dc5fd0cb51d6e29585690a8d06e638081b888f3149c23c41b9877a1d6c2938951070e204c03e81b89027207c300881292a32314300889c8eb7229c30088dc8eb301f41fc447980fa0e1c0dcc3f912a21aaa0dac7590eb606dc03c8479067605942fb80bb07b606d40ae8d070372169408c869f029a28c2522c15d148316742f74a3185e60d7a21ac4350ee128860e1807d048528262fe8a2a93b709cc1644929870e18ba2a5c42b017910d638087590eb610d42a589db100a24a408c49db90f6180440884c1832e046221ac70104160ef42a58435132a274445689c7108e149c1c3841d0386130429b44358e02152c10583bd12b2225443a860110fa29540e1807d086a10722a5c20b077a152c44a4759804e00a43ac499d808a0252380c77112961c044ce8894937f190c164499d8672267443a49b592c2214e3028852933b26d44ac89bf0c0226744e349bf933a29524dac6050bfa265c4e4899d870e267439b89658dd61bb4139825312ca0b224cec1bf054209624b6c4230a41259e2b488a892cb164c23849638b7a26ca4a6c7370cfe0fe2380c7010ee11e061c3853286f30de42984701912a082c4a58781077a21ec26d894d0b3a05740a8854b12b21c044b0c8110c022012380c701138e10741c386ff0496257e26a83f68e03180452a841d0e0209bc0b94959932a180450a454b8bfa18144cb854b1391254614a8532929b136c21d484f8846213a2a5c3870a951e0627081650f01252e26f877686db02ac1b649498516162221dc5db08751d263a48492928b0a842c4494380f232e409a837101fa00b24a0c4f9098524fe21e84230815) (ReplayFast.packedGroup 6 0x15a44b7483f8b9a119c15d85b2902717bc273887a8fbb173468d47d98122193a3e8c12903b11ede2d882ee841b1edc10689bb11cd1ede3e489d5061622ba106c30904191ea61a5834d11d91e561a387b68f2724b41a788fa8cff0d341a588f681db03b407785b28c57157c2eb85ee80b301641ae81d8893b16ec51c42dd8abe0d042eb822589ce17ba0f3c33b131e03d20b1c1e702c612c424c87dc83cf286c3ec84a513c5058e4f5849d0fa1007643d84e706761e5415b88bd02c618ac2b084450cfe14842cb81990f2605ec19980b902be06dc112801d06a6079c16e85888f3b261425189b28c570adc4a545578c56155c258849d13d11d363a68ce48f2b21ec273833b0ac2111433f85210b3e252c2ac817b0f27101c3a6c401079e1872384c84b05fe1282377c6ef095e12cc3c946ef909a12ec3ca465592f6128c4cc46458fd212c4500462b94321f5c25289e08aaf1f3c24c87da88730ac43a644198a22148208cc709058901b608c806d08320adc081862b087110660368419023216d419d867f0aae10e42fe8605112a243c42489970c8a070c1e0898f1899191644f800a8c5722c42fe8605112a242c289c609109110e620c88748837149c349420d915e0c343d441838f3a0c34182888080db106408c85b510f6139c33f806d0b620a9c15e82b7026a040c086837d03a60c641808c430dde18ac4a18c93018a060c43c81c311c5060e1e088d30dfa21a2062c165029101b608c85b5067601b422d874d0b9a05e420d406d823216d443d867f0aae058c20c8197025e21d432a874d10f6144c19d81710636060c0bc815b02be02e46178bfd18360d6400e802b00da15140cf8645189e313410680c507e210e22abc87b067611740b280b90056155a3a6c1791281155e273874d0aae052232ac655038626fa39bc60111cd195645681c3108d18ae42b81c311851516221844b0a890c0645b83008bef149c2a34515885624fa180c79d115a0c044474419821e0462172c3c1140d065638d85d48233225408c82b70562167c15381950a4e1dc4302867f05ca106428a84530bee208c47c81c30e6d145641f88ff1316070c28a44199146220444e84530b7e1952172c59f0cfe0b9208cc895032a18140ca81190bfa212208cc1950ee218ac08c887b067621d420c81c313f118ae30285b70cfe0cec31584198bfa243c20c89968c570cec0b2815b01ea0c444a045f78a4e17da304c2a911dd13264c980f48487114c22889a6832b06542cf867f056e0ac4172860910ea090c48789f503862404260c38712b1090e43c8a111486249c4e8838704850b9615882bf0b6221ec27381650992052428281a7002e1302121c8130c561c920cac2e5048606544fac847137f180443e4195832a21ec2b0867f0bb61b644fa8875038626fa502ca01129b18044c14901929a1c92121c24305cb0cec3b882e5121e225420c895885cb225419d81650ab20464172877082330cec43d81650172065c08c42e5867605940af8333050602e400e815b117a16dc07a82e50836113c43d820b08de1b04119841d077a1d4428284368487225419d887b0bb628142b086d9129627d403d890f088e21d430088471362070c27c824302a2131436882950c6d090e199820b0485091648082449297158443d833b02ca252c00e80b8940b21ec2ed887d0f0e158436c88e70386252c4fcc9f50cfe26fe0bd89be93eb15842228ce5001610a420049bf8676056c582494b89ce0cec0b2894b02be0ccc0cc85050be1111e2298455143110fe223843f01791a7634e8cbc832b0cec2ed816508c627d40ca80b9066617342db861092cf259c16246fd838626fc2fa4495913e12522fbc5bf0df906560ca89f48a13164c262419582c60cec0b285f702be02e42848359002a00740ca854493eb0cec0b285589377275418387e8934326dc17d891a9327072c0e8802c931f05e40ad49818b9a0c5468d48678ac2102a39bc3870e6e189e433872485230a4431349319262247a37ec2a905fe1bf233fc5610cfd25e61de841c8eef113c3bb49678c8617d24a6c8670be9200615b88010e95058e19d802702c5250619d8558927f01e4698491f8a4e1522121c1c30486240431b441b8bb6106c05c490184e21bb2477c1c30cb918a623888670c5d11e627581650c510fde1e083f68423070c4b3400f8422003a20cc3c1070e1c9420c86c102a208cc23c833291bb0e1c39288db90ce14e208cc015004e046245cc043023122962e3845103e1143e058850e896f12dc4f0489f88520d52444c4650b65220e1de837d08091afe35f87248ab30ccc2ac815e90db10a40d3422f87ee08bc360471782521c5a425c30911f512b625684a88fc312ac25784b30f991e9e4528303111112b625684b113e91e8601a848c87d70fac45c87cf060e260a254c7e10f9e12a43eb479d916e1e743d083030f4d1286466889f0606220a24fc84b10d9125e46d84970942127a46dc8ef11ba236a477ca17143e128c4ee48dd893612bc4f348bd80ea008c05c48b7916222f445b48db93ea1264519449f9432127c4f048cb8b7216fc2dd89249193057c07280771181231605681a482c7058c05c48c1857a0afc01648bf8b7e16f447e4495825a125245ec30905f60c1c3d748b792120bf43e348b185fe0c2c18487ac90e324fc204486d923e))))) (q (q (q (ReplayFast.packedGroup 6 0xb22560c155068e34642178322957f070c55dc6e50cda272e4e585348fc31f842d6896c866b01a419a4ab98a9614c46818015022504661558118943f10a450f4ab597c60fc45f04ab38cb2309a557c015004e0452556c0af03392aa602583568c53011c1ab4423884606b2310c3870c5115262a4862106412a965bf800501bd293e07580aa91fb010c04a449f8f5223f2180c301093d235e2568a4e893f127c46b42db8aba0b6a551c02b03160584142872c954314bc3f04245848a14d254fc561197d1bfe2b181cf0dfd154e2eb855286c315dc1b04313855e0c4c26b4a9d855e0c4c3ee4a43867a07341d04a338aca095c13085ed0672030c2034a1f86e210f22a5c029002e044a144c07900b60a242a549bf80f210a405e49718b4a16c4178496b89560ecc5f549258ab6287c09149218bb2137c481c5b7137d23ce2af822302ad206e016852f04561f861ec839e81a7034c04947d981d6206a3eac5650fb11e562d785a305dd036606c8795069a0d3c3d944cb899602aa2cac611031912d612a859486ef10a41bb44ab89562f941d68cae89570e941d48bee895312a425587e1097612d43ea48c381ea012408a47a58f4a230c18583071329230e44e830d118523c64d2893d137226ec40348378ac60a845194827948625c41a38924904b24844e4834712d5208e4118903069e24d2411c34d069623c2410ca43069a0d2c47947b18f62208c413834f10911ec64108825068e20da18ec0cb06391e5606c87950f91036606c87b091c719fc471479b8f3617f43cc4a858f9613623d2c7d30f4a0c243dd49f393e62e724aec04302351eb6542825e8f570dc41c842e78a3e0b9a06cc7ab0f59002606c80089227244c4ab8347134924664ae8919068e26ca45dc8bb0c02226a54bc1551a1511be228849b08dd2a5603c807700ea039407385ed0b620522542c01100462a12548c07300ee0ba2542c2a103a5006e2ec80b500f201d400d46238aca332211ec07300ee188a11cca85047a2eb411c8bb0847b08ec11e8bbe951b01e403b8334951301dc03a833901c9140603b8075066e1402542cbaf177a08fc5e34a83805211a40548410919300b40b388c894f70f4428281449493097c068809494670cf40e68258808303540204a1d8bfa26ca4f9c3ad1711277e17f830911f9181e51986071361272e2c882c492971fa430087c692231c4c299470983861b7a250c7090942244417d89a2926f166c2f1894a9087181432a477394461dcc524465d895e19723a8c9f30ee6277a32ec4b5143913363008a3c878f16d41a083c688db0aa432e437786ee133421e40f38b6a0bcc0798699025d0cb65e183af18910a4e00a832c84cb010c04d41fd88da00b20e3c3d90ea106ae42189cb041e24da019c0c704ca06ac0198239052607f40e34a7988b629d62e68129092129c62da85d909ba17ba537c4db09ce02aa535c5e90bda0972533c4e314c3012c09a4a59869e0ab41904a4b81d603bc0ae43a186220e821dfc445077d29162fe87c88f6f16943db4a43939e24dc1a78904947f0a140c64a3b8b26121a518c0dd0a4128be012838e945718440c546b388521aca512c4bd0155287e1ba838e9437004c50d4323855a0c8a50dc029071d25b61ec841090b314144b6814490af216442b404d809a074a50bc0f7005921662fe8858942710a40d6484f909e15d40914a0d8aea0642503c61d091527e602686908dab1b5426249e99246273417d88de850301dc14080bc8e6713743994865855607aa213c42704460fe2213c55f084d031627080c481871544432406b867201aa01bc0c3006d250e26d89428d3f03a434f46b986ee1ae24eec33d039a03d24dfc33d0bdd26ee229846f1a1a3462483c605120d269e03980790811263e03a8079029125ee095849088db1f2c236488792f6242c17f88ae8e7b1cf444388a29317049c17948ff83c60d72443c2ff11fd1cf61848303110d1cc610685fd0e621d8c183873c92fb24ac4ea82fb11cd1e9e3d38874916f17f410647a78bfa181417f890a8603127c3d34183860222dc0c1497b86060c2444847098e1212824b9c9cf0a56274a2abc5af0b460bc20b1c5570bfa058a4b7c45308e11eae1a587aa901b040c46244ad901a12b451f48e391c62752444c5cd1111127639a849c929715dc0c84241841e090232ac655093612bc4be49438a0615b2340c5fd0c0a1f22050c6810141250644f8000927f176c19d8224925b0e5c51e492780ea01dc199469180f21a4247dc8fb18ae301411e8c4091f723ec11c823f180123ee5fe823b187520861a6834b10411a5e23186968037006c0a9427984f2062a096c1b102c103c6078812c85cb28bc1728a3a8d230dc4016457186e2213c0d642138ae2084c34847cd81a21f32306c60d000123b609782f29103220443e48e392ee0d1c49548bd8926125a458c101055e07760ee81d891572f2c63a83a918ed227e4278354909b176c19d88128cff19fc42640f385e603cc2d9488194ba083c4bb446d8b9a11b243cc1570aee062a434c0fb00590ad615982b500591f2e15c87ca80b3016c05b80588f9b1ad42c447cb857600b20bec17d003512e633e8000895712ac3e584b913b912ae25984ab0f99213649d834f121112de6a582ee895b13dc51744a9895a12a425b8a1e903f207c455484b92e6) (q (ReplayFast.packedGroup 6 0x16cc235c46b08d200b232cc65915662fcc1fa8c2c8e2f112c2c447138abe14bc110819085d30ce411182e8863f05a418f82ee8def01dc3a7423b98722fec11d8c3e8daf13d427989ea8dab29342ea425b8b6a096a35fc00b08991a6e231848e8cff0e1c28b878088fb11f423f8c208cdf101c39384048c8f142429287128c2b1acc66585208a13149434944c786822582262c3970b8e17ac37186eb042e091c5668803077112361c28acf08e50146028887a885f1a6c1a842f7806e359c6bd42879466162213dc685070a1afa137c7cb005a14bc34c40b7802228ba02dc42b0359014605b805100b60d1c1568a7b06820cf4137873705f60b1c335860b0e860c8a137c60500a1016e19c805a816f014405b86010c0a24aa0fac6010c0a1e1a05bc341067a07d4094812b016d07d62e68493092214740fa426980e6095a0fac5b1067217ac0fc82f703ea25c20fcc35d04fa252205bc11712d6044a056c0ad0339016e416805080b31ce456f83070f6901461a0833d0672179c2f0823700b225ac05b805b00a209a43374051816e17842f38339067a0d0453d805903f2016c2e9805083f302fc1be896b08b620144db89d502aa09a43d089090cfe13c453f80db0d0a163c14a8533138d016e2f0833900b2016c05b826f0bce0cf41a08a7b12d608dc163866b0c161cfc13d880503f226da13dc2c70ce608d42fe88071a3226e2137c2a705520aac34c88e883f327540aa81f90cfe09a641f8a79022502de02c896b06820cf467a86f680b70cf43ab405980b217b41a08a830a1201660288a7b06820ce411b84f100b2016c3df899b096626da02dc771136a016c3d984b319b5016e2298155098a1b5c1378d1880b3014402c89a513aa12bc4c2405994f6243c02c84530ee101663b8805b00b213c41a089b50bfa055422284c51306265436883810f05016e11b85fd19b501662788a7b06820cf419c805900b6221c05b405b80b229ec1a082370bfa016a06dc6d50645016e66d8805136e24240aa8173085e29fa02cca7b067213c41a0833d046e016417c805b0bfa02de403893d115e09a44dc405b99b620144568269136d016619c80590336141c02d81290bd6078c14d894903b1016e05e86150ec5016609485cd00b602dc248835d0b621c5a028c05101b617b4323819b0a42141c53c805882db02cc3e584c680b30ce40a6805906820cf40b68d1f06ba352c14387dd0576257439d825682db05340948341067a179c2f085570fa220fc140811b12ba1cec008827b04ad036e0288647067229ec1a0833d046e12341ad85ed0a4213c40b680db105a1cfe66d85fd1279036e06d873f068e181461a87438c0225f239fc0db0e7e247444887fd04d30554134473f8bfa0d2c3fd891b02aa30d206dc0db0e7b242c2fe890881b705346198c8101b60d3c0aa89b8891b29ec1a0833d067208dc39e848d0e7e05543a187f90fda0bfc40247438e82181417d87f48e831fac18487fa8e7f19bc39f887f061223da39fc60505f6225a337c8e911260bfc66d448d86720d6c53d834102da30d419e848c8c8f014428e8509892604a401a430d8392073c01640db861a036c40344c78b9a34ec542448d910e17f433f40db869e1fe2028c0db06820cf44b5811301d2014419c8aad06ba1b742e685fd03060c6433f8c80881f333c24640db86820cf408b40bf88b615ba028cae114f60ce419e834100a2067406a80db017e0d26414893c84d305cc32486470cde1b3c28482c6817f2ab41ae816d017e26e43e4815511e22eec0b9896b0c9233d43378c1902720d4205fc11712d633d405f8c3502aa23d205fc347017e2474070c5cd0db902fe15581551a3230c432483630ef101465708a7b08f60d0419e833915ba13c4283816d115e23543a188990e821cfc4dd8155119e25ac556851d033a044c67a8a9906ba30dc05f80e11582346460c8c31186a191c13483490d9e014420784c695c734e40ce4ae1868226d2246c45b09192b7e39c889695bb0d042f68a839462067253dc33910f60d0435bc94307d2140c249430d86960d1c3fe430b8d6e0c2c3fa830d0fd90c2e35b830b060e2012412c50311b115b6231856d07d21232411c82310490f8e1f189428b2b169c2cf85ab0b621652533c0a90291121622a84f909091b2e22a84f90d9527b62568a4693cb03e4083802c80ff037403f453f8b8214fa42cc3d51505213e26d88588deb156c4274417882e1bd2490c5651241268626d8a7a877f15841df428180b60a02226c4dd089925ae22d8a668d73173435c48798ab621e20f3c2b103cd1a5e2ec8696893b16e424e44f793ca27c427b89ec8e7b1cf44d088d289970124689427b84f62a620bfc0eb02fe132a3a3c4d10c39015613a8054895716943a343b1876212ac1d783ab074e2f8a1d8c96b15ba0ed41d88be895bb32ac1db8bde92d725ac65646e78dce323256dc4e30a412b5e292849b15ad2b662b183c6830313b40a481810e3d2b5e5678cf895ab0ab41704ad3959e1dfa21dc56508752b4622d87a08ae716d42b94acf8c3e1b02566c5250a792b2e1c3845102ed25ae4b58cb095870e341c8804719c9190e29a8643158525f652381551021221e443897c80ab107c29d80549593041450b453f8a5615a429f4a3f84c2095c19c8a3e958f13a409a4ac588ba140c3a44ac38556) (ReplayFast.packedGroup 6 0xbf44d4437f801e0c160cb888c85fb128c35642a38bfa21d428988c28463228441e86091355003e340800f097621a2029c2a900a5075e1cb858c8357176426d875e8327158c05782a30b2a0962007c605122a003c44a4053855a224a007c8c3001e18142df80530baa1c6c372869510d104862fe8996801f1dc4302800f00a70c14522400f801e1dbc2df85d50e361b94029406f817e21ea029c62f06fa02fc446400f80a6241c2de8053001e282430281210baa1c6c2cc806e82430c0c18287c480df11bc4d740538c0a17f44d9800f0ee211444348651118500ee2db8852801f22540078ad30bfa181418287c8801f2b4c2de85d50e361b9422782fd10d2230c317837d0b7a175438c86c70cee1c84118871b0df21b942fe86030c0a18dc317841b06fe00ec00788310355003e03785271062003c41e8989077e1cfc1de83f5125d003e1cd83970a8214f402981d70ace003c37387ba801f048447484870912116422a8193001e13fa17ec5bd0baa1c6c33686050f7a149c2b587c111520bf43e147c18e4208c442a87c111351ef64e287bd114d1f061cb881f0a79113e38c86c70e361b9430186050be606d43e089a9137a18bc20d8121072e0df44c68487089e2b1a3dec52b10a915ae3de82fd11410e6e295856b073614f242ac71b0cda1c6442a8a0a8dcf1fb422285610b1200f410186e68357264439f83bf035625e2418c563039a0a8419e82610b6a138c2b9881906b6000454c88308feb0ac43fa48038bb6200a031c5d900c512162e1848485fb0bf432047ed888a1fb21fcc33907f11ae601486b8830317ac0c0488b952a2322294c88b13d10dfe1bf85290a652bbe19c875295d7158c2b94a1784c2097c14d818c823b27ac0d3811d142d28ee0258392933326644344947870a0e0c4a349998c0a17f43b888c315a61f244cb84af0b7e0c140ca47f7860a1fda39cc3f10a2102ce059873891d3048451d82e08e6f1cdc4cc42b5862e0ad44744ae988be13224cfc9ab08de267a474c8e9004e13223fac317066e1fd21f3c3e70b6518b6154862c8277307c09d8bcc95cf16dc42648278e5621ea410c821104d16f62dd85bc9117222c17f83031151222e482830911152b9648589b3127a2b543e440df81be072c3e840df8786042c15a407186be0ac419b80a700e2037a56fc01701252b763028a1c95a7181448ac5fd121516f62de85bf12292b3e2818ad0933b267412c4ac9819e097255ac56504b52ace159897e95331d7c41b8dbd00012a5e54f887a950b136c5334a7f85fe0c0c45340ed81da045253dc08d080d119e233897a90a70cfc11247ef8c0a1fbc4294a4d89c610b429048cf919e0c244d2497b8b9a25ea4cec99d04b928ce2248441017902c605881a280db176c03648c38c0a1dba39fc5db0e7d20fe15788c31a0620fa517c2a100d5143e287866e9457136c2f74a178e6610a44f549f98d3e07624f5c45d09ba279e53380eb029127960218260937f0d6405e497f822225fa4ddc4e9137604d41c489489377117c4a449b9880a18a4203499b92d60e3c05f4993957a18324c5c19b05d9260e2eb826e8cf7140c33d497f81fe00b24bec2bb1315109e19c842692e303ac08a496d90d2281234dc5030d35186630c85d492c30f8409144f589ee13d427c89e690d317f43e5c60513091c0e272886882c318440b0465982aa115432c469d85521b7a32cc69d0c650fd6107841c87e702bc0d143f1816206721f7c6590e0604e41f983f507e20fbc60343f5990a0fd460447038f961c0c1f783f517690fce6058c9107e6321a37bc7f3089902461a0809083eb07d437b472783ea1c9a235c1f508d507f60fa81fc84df07d413744cb83ea132a186c1f5061925260fa89e482db07d40b6407f83ea01fa48ec1f51591027e0fa809e866b07d419a491b83ea26fa1b0c1f506c123d60fa8d62896b07d425a48f183ea27e2176c1f505d923260fa88c891d307d450b469183ea1a4215ac1f5056910fe0fa843e8a8b07d42a248c183ea264a456c1f511810e660fa8398913307d454c45f183ea17c214ec1f5053910560fa8414886f07d421b435383ea0d4a05ec1f5017900b60fa802c912307d465c473f8b6e1cfa444c1fb0b1101b6273833b0e56154c03643cd879a11c243fc2b1062e2772434c56512050ff62db833f0aa506561fe81948be717cc302860312fd1876337861d01250bd627284450ac223643a680cf05ea19bc30ec0170c39134e0aa8d1109a60c8a414c04705e902462b2809104bd1fee1e08674899f0e241c587fa865707d44b68167099e0f642ad832b066a04941a9844901121c7a1fcc22307f223ca40dcac319f9200e19d86d28ffb278426089fa8ff707d41c7896d02ce206a3fcc5b300d307d403447f581ee13260fa84c880c7137c03147ed8ac2337a3f5c389158d1f460fa810b10d11f2e55a8bb28f7f158412d47b3896619fa3d0c3850a4a2b4a3c3c2950c911e0e26d85528ef30d0412c4481890230923b2c3410122159413047638d82187e292861e8e9f2fac09c8c2a83eb07d43a7475f8ac6240a3a7c75f0bfa1d923a1c48118451cfe19b8a9e81931174064473b88aa2a5a0c4c12302ae0a1451540cb8196062239cc50106b9120e19c80de83fb22240fe44818902120c23f8ca2890332942408ca88e6f11544cd47278bb2))) (q (q (ReplayFast.packedGroup 6 0x25522b5c1011189127e29683d795460f5a207c52d0cd50b9e173891886cf08041d842e7893e0d3c3d4892e80e31d4432e8772809f01c402782b58e7e21ea159c2851825064e4e6860114b501c6038887b009e04241c680a70a021fd401482b10b6e08040c983b10ce615645378553001e25320c9c5db0a3e0cba0c5c5fd129904fe1f0837a809f013c4ee85ab10f61c0c43d804f13ba0acc0e680710542064c2b1883704c2087406686a4827b292412c413b827a04fc511404f90f60d6c03881050b6e013c31c8a9f088a04ec2b082b50bb2000400783cf0802238c382809c809f01c4082810912da0e3404d835b009e003c2b688e3027a30340c5812d0ad5062e09e8b650b6e03d42d885a702c215aa027c04f0313230c27e404f92da01c443d8109071a16dc2a984db0ab6041404d835b026e062c0c48771070a303463c820103de07ec5eb8c5318e200c41b3804e83130d6c084838d12da136c0c585d70b6e03d420785b10b4e16bc0c483dd02960b9c04c418b92da20841a684c903160e14313890e8adb003c27e456b98b214ce4408285936a1804423807d132904ee08481050c12195c09d82b5039614b414245138a0615b2264c8e3095e0d36489879306960d34475413b8bae03d408285b10b4e16bc09d440f81ea03dc08285af05662a3401642e5993a0b9462f4381827a0d1e2c185f514ad0b962c7813d027e144a142c55d073e0a14091413f87020e14507413d87060e14501413b8b6e18242ae8188827304e409e813a815b16b4546889080e333bc05682b1014e0744038811501d61562038c0ad0562277443d85b709c6154c5568070815b02b409f42df801e252a09fc13f09ee0a6409f84f706b621ec2db82df07e2147c306832e85bf0ec44b6418f8bb228aa0c5c5250a6614241c28947121a0d1c4c3413f90f620c443d84e30b6e03fc0888695026a13241c7868d05260dc401a813f0aa6003c1ad896d0c7a238c09c84a5027a0b9463e413998462f7409c8c80827f2ab40c580350d1a138c1ad840f12da063c2a9800f11c61a6c2b582df027b04f409f8bb88d37329c5ee83ad19451a562d88ae889930e24264468d8fe627aa339c7cb140119ae2ad8879024519a634888791249196601484dd07c2299a055c0ab0ab119065ee83a9194518f63f387910fb61f7c3da87e30fa619643cc401b90b2137c00d802c89a7291c49584d3145917de51e8a1514aa28b4565881089a7204426989768a8f17dc40a85468a9b2a340fe43d787ae0e7a279c54d066512b625688d713da13cc51e4495817e09544cd43b3821e12a405243a5892a00a40cf423b8bb2250204cc099074a0ea41d98ca08133326c5eb83ad192d00ce11c809907660eb46398c630066311a04cc23911560264019823a8c5b1bbc42e84b10f311886014839082d705ac0de45bd8f7e0e3a16fc7990fce1ebc3e987b505be1f7a1d2cbd9074a2f6a285c56b0b7913d650681ac80ab142c1d884f5196632d402a8c548c3b13a4204460980f20f5c15a45bd991e1c3c5ea4285850a062a2c6c191024a01e403440ed809603b21f7cbc5189e0eb4625429980960e42133c58d0bfa1f3c1f789d6809f099c06382990cd2013a2c7ca290702284227bc029002e045227ac4f509ee1b5c4fb458d93c627f44ec88dd13e109b622a826c89932acc264456b8ad62f4c1d58bd08ad70ebc3864487890e3222289c953041e216a27fc3850a2e1a52250c20f10b909b61cb826c893703d40248ce0890f2f541d48c8e88db0e1446d877e82531734094869a88c7236431e83be86ff1b9437c862f110617da1b1c4450e9a2362007c00f15a509061b18240854713a42da843a84bf1b942cc85330b1e11c2007c8950c0a003a0dac07700e6097a029c561090d003e231800f00a60a8c0da837f111a11b417ac4e50b6e1584222882511b20bd41ad819b0bde141c3a68adf0c1911b6151888d0e7e06d2231c00f036a0c140c9888c836b118c151856100a6003c23681b5090f1394222882511b2066c30e874c88db118c00781970369118e0298051054615840078489111a111446c819b0a0e0a742c481f504b206fc2fe88c310ea221c23642a38c0a014c446800f0546118c08484a088c7140c23187488547181424385fd110e0a8a243c605090d12262b1807700e61222243c88d090e126c0d584a18bfa1dc44e48997121e114c310449b8bfa21a43b888af110e272425783850c5912263d6825c890f223402980bf15a22b3c2b186b309c616d4028857308df2064227c35b00010fd62ec86d2836b180c0da876910820c0430440538c0a014a17fca650fd9064e18b81930b562772121c243095e128c4634243916a126c4594231813e1622029c0531185064e2db833d0ac621fc0e682a113ba2a7c082826103260252029c5fd00a626cc17e886880a7014c3b841eb84861cda029c0530212003a029c05303d60bfc53f84a111420bf444d41eb80a608c40f5867304a6267a118c0530b7e195443485d50e361a343b841eb8c82229a029c05305fe21d2029c88d0b7e21a402982310946175438d866d07e9014e02984e30b6a16fc237844f03d626ac45384a3103210bc49a41eb8a4e14cc3bb81ea889f16fc376822d04e61c84227446f8b7e19ac38c844f8c82175425188a080a7138c2da881900a50fd632088748737) (ReplayFast.packedGroup 6 0x108c27d42798ab609e409181ab835615d42884279942606aa0b7c0ab014e16dc00682af07860e842f68105021203dc2ad81690b1a00d40b741ab8a4222320b7c5750afa1064446416982d2077c13c816f03b100d605d8069035616944f383e107be00b40f081bd044e0d740ec8143006902ee05d8a8c853700b41f08334852f163403b806912c200b2142c5890012082213dc0b3151a04be0978556834f0abc17780a71a3e069a119c8590a621a5a0e6c7c9096626920b6c013025613640b6835c83571c9c0f084b70379069e179816f8286082206cc5ed0bc217ac0648531005a16cc23a89a6819317ac1c486a10c3a034c20940bb8b5a263a055c311001901ae22286f2801b003403588e30c0a00bc035800d11c6208c2fe83170156265c4b6838301b102ae035800d10f600bc471816f001d003643d806b06b600bc18b80ab017603242b181ab1062003430084d30c8a28b2064c0bb015621ec035835b005e0c5c17c80c912ee1fa452a892b10fa069c273800d07fa1584440835714ba28543428687052e08cc56a841d0c6628f41de83e5148d069e017892b062e1fa4035897705f220440d3888106ae29743428687052e08cc56a841d147a0ef456083e5121d069e0178811125601ac4bb85b70ab62b0448782d1031d05be2eb85b705a22a7a006c00d0075032630080aa81771814055c87b00d600bc18b80ab0f8e271c484893b055a02ec41b81ab1062082c4db89a312da0c84258827a817721ec06485d70ab600ec05d40c98156271c423890900d624ec15689d513a2149c10785490ad2273205dc0ab005e20144e3806b1276275448483170f8e21ec17c85d70ab6273429280bb121e03243428689052e08d456a89b1128614340a8828502e9032649d89d51212271c3e38a590646082c0a889430fc226c44ca8ad50cf21b94284896c81770ab44ea85c502aa0c8c34282d508a61dc41688572815721ec035802f062e0be400785d70ab600ec2fe89c9121616fc403893d0f92273c0558685064605440aa890f128626cc57284a70c3102ae48585bf0f921af414a82970baa1ba457284b306fa025605f877080d702ac03585b70bb6209a035c0ab039a0cdc2b182a104c2010c035887b0e7e025405cc6b50e2d02ae21c802f062e02e406482b1066e2a9405d842b085a009c0558aae8263116c3f5897e8193156c19b85db019203c62b9887a81930cdc2db887b0aa61cfc2ad818f005e0ac418b80f1026203244cc84fd0ee2243c0c984c10ec63442064c49302c502e60178317066e0ac4101829b10f61cfc05c8aad0ab203243a9856f052605ba05cc73f05620cdc2ed85b709ee2abc05c80bb059a14c407581a714de0f9419785cf07ce1482166ca4f01710a6e19b85b70ab621ec2a9851f0b1107c6527833282ff24f4156890a82c30e1c435878080d70ac40e6822300d60a6c57740f181e21562098c17f0ab102ae22680aa81eb17dc43e40bb81760d7c1b6409982c219bc0678ce4809f111466f87ab0cdd00be677887b005e173c02785ed066e0cfc09881f112da0d6c07a8445013217842db82cd155103d6027833f066e0d6c2f6813110f607c407a402f809e0cfc19b835b067a17ac017887b05be17b409881f119de03d216fc2f50c7208e622288d90336141c118c361046103d64b6838d01e907c64b6834d11c6132441185fd070a2b4c30285bf127a208417282ad0a4a07c42298513121d04e6015840e826304240174035813e0822017c04f067e04c414c8cef009e17ac169813110f60b3419e833f066e17b42f0896d06fa0d6c06c802f00460a4c2228a65033a101c34d8035155a0fc444c81390b121ad42a8879b047218ec1db8c5c805f03fc025837d0b6e1a4401785cf04aa0e3c31c802c805f25b406c835b005e1b7409c85a30cd60b7a06cc82111c6036441186e9119612ec3fb8ad2853313dc14c413199de013c19b896d02620d6c17380f512d90b9e410834d0992208c292848c826333bc43d80bf009e0cdc4b680ff06b603d409882e712d90d5e007887d001e29744bb89d50e2a24aa07ac38101ea1902065c35701960e32173c82105ce03641cb84a50e9e323a1c0cc9717ae0ebc64e42e5904620841a687a105cd05861b883f1087903d61da83a717b1037e4b4820f10dd032e1c885a307ad0276212850e809f013c43d809d09ce16dc2a9881903cd0276027887b0b6e0d6c04e80cb0ac22a7c31c818f0002037c1b88462819721ec02784e70b6e154c06581cd032e0274096835b001e238c08782e4813b013c43d84e70b6e154c00788e306b6065c07a8561153e18e4222818f0002027406f83cf007a100207ac87b019625b402784e70b6e154c00788e3021e073409681bf06b6065c1c6813b18b212841f1813b0ada0e04375825308e211cc22984b10fbd032e1ad804f10f6139c2db8553001e065c07a810f0b6216ac2d3872b153e058447180cb05cb0e344b6816305c9032e027887b09ce03d42d5810f0b4e16dc2a9800f11c62a7c112872b0b620d6c0cb84e1074a15b43b880f50b6216dc2d585a702c2043c007838d12da13046228c5919320cbc2bd8585193616bc0658c7089c3140c245446982ca138423483e102910d7e05d835e8c4f28a45138569145916be64f8c61070a12822c7c84b12ed1606292853d0b0214d2250ca290942)) (q (ReplayFast.packedGroup 6 0x5440df80a08127006400682af00420cdc05580a70396056c075850103a200b42db80930ac21cfc42682cd09be0f54235809d0289024e055800d004200641578337014e056c0a881bf0126043c050c9b5118617f444a87ef0c6e1e1c0ba40938032008405581e7015600340108019055e0cdc05381cb02b603ac28081d1005a176c2db8971059a11ac1c681ab14de0cbc0ad80eb14de1484268850506f6168c400819b137d008600c800d055e02ac010826702da024c0118025016a14c44c986988127042408784e90b9a158415785b7022203fc049800901a60bd4015838901b210241d086a30b0e07bc05082ee85eb00b446081e104dd024e07f811109d2043c2e68561055e08cc015838901b2219c1d0809303de0bb669c82ee84671734157802d03c207e4177416d801a099c0108019015608cc2e68561055e11140b683c300760ab6444867d1a8505b6272856100a605b2119c00d0042158415780ab046604041e186d904020eca119c2670042158400c800d01560ab40b685b70bbe17b441f416d855e16dc27b8aaf053208cc0b6887100860452175c6a313710ab613380cb0019099e0108267021e158400c888d021209e60e6819c82d70a7c0b540d98b6e044407f80d884cf00842b08019001a0abc055826704f211140fc81cd033a03ec1e181ef116109e600c81aa84df161c10442678042158400c8101020a22340eec4e5009f034402781cd854a02e2068c09301a202e20d5c6030c0a1ee438e8833073621a2019c87b0b9a0f8c05f883b092a2af40004021803200cc08788c30bfa181444a87ef132e26141c18809077a27ac010416f8bfa18140e6413f8d2e0de41f24033801a00cc00c80cb118617f4302877112e6265c3d987c881970c4c47f8a9c8067006443488c30bfa18143b8889505fa26ca010c5fd0c0a243c44a83c1132d006601082b5006600340558019018707bc061405580aa045200cc021003200cc0e881cb001a02ac06580ff01db09ec15640cb804200cc00685b703a20abc2eb80cb10f6111467e8462804300cc010855b0bae0b4c2b9888c804304fc055800d006605bc0618021003207440fd820101d904fe055800d006605bc06180210ab62b9a076c163071a0cdc0df855b055e16dc38084f712e2126c0af82f306b2168c4468545031e1bd41d881ad04cd030e0e881cb0bae0abc2db85cd0a9a0bcc177852d025602cc4604021803202ac006803302de072c0e881630ab60b4c0df85d70b6e204c2ad82af022a126c061802103b20bcc69c81df0b4619ac0c883df05d901562db82af0bae1534296816c80330064006803301560ad40e881cb03de0b4c07b8609055a19ac0598794803300340148109003100a61898a9d04f202cc0f180290fea0d7200cc033001a04040e881cb055e16dc16980f702de006428087f500d201541b0838d0aa604fc0cd84ee80ab0dac034855b0bae0b5c14b858d0246293c11488f10d420f740af80bd013e144417580670e2e22f4277832f00a9006601981cb03a200640d580f7006607440e581bf0ab60a5c076413f88d604fa0d5c2010afa06aa00cc019072623c4207416f83de00ca076c843018717f44618605121e1dc446e89968067156c2eb800d055e02ac2db83a1078617b40b7803301861734076811101fe0324137807700e601e42c6857d080d03b62e682af0786029c1d085b7155e069c0b482f50afa2abc2e685ed0bae077403c854f03fa03b4021886685eb078c2ad812502b2112447a40c3806605bc00683a10bda0abc05583c3014e156c17a811101fe09ec09782ad00d207840de8317018615fc2be832384121c142034317850a0a940ce42f5806605bc00682af01560f0c06a41dd8bda156c2eb84070c52104a06ac29905fe0682019c00d055e175c06a8033022203fc34c861700d100ce00680d50b9a05bc15780ab0786029c1608aaf09ee05a40d381dd044e15f455781690ab607e426c814309ee28ec01942278ab604942118158834f0abc1e181a683bb078c1ae84d907d2250c43d412f81fe044403482af0786029c22e865912fe07840de822703b9035600680ab01aa03fc088816f04f601a415783a10bda175c097802b03c203cc2d2838f026907761ae81dc825f003405580d501fe04440b7827b00d20e842f680a7015a00b449c866a806721a4132857f0bfa1814019884881ab05bc00682af01560f0c053855b155e13dc0b48a3b01aa004c01f82e703c606ac2be819106ba04ba173c55b11da08242d1857f032106ae1d8886881ab02ac00680a7055e0f0c0b78aaf02d213dc1d0855b022a03540d584230afa04920d5c0e90ab606ac0fc81d8835717b42ad81ab02b1035600680ab055e0f0c0b7811501d2029c55781690ab603542be81910b46155c47f82f281ab003405582af078605bc08a80ef074217b405389e7149610a427b802114762abc0b4826502c617f40ce809f01aa23ec1d8885082df00341d085ed01560abc1e180a70ab616dc082810901ee00d413c816f05bf0b4403482ad07ae07840de82df05cb111443d42df85be030c1c8841285bf17b42ad85d70b12203c065886685a300941c889a6855b01a41eb802c84f304142eb82af0b6e0c4c54e80b303c201a40fe416f8156029c2db800d055e0f0c1d085ed020a042407b80350ab605bc015852f04f2) (ReplayFast.packedGroup 6 0x4041d085cd021603ec0e58561005215ac3e8802f076607f425a86a305d6218c204844102f900a600c8561067e0e84157831100761114156402380320024006887b0ac203ec19f83a102020abc188803b03de1684476401b821e0026004800d14860064011801b03a221ec2b081dc8037008c004800d074221ec0068a430032006c08285ed0ac2013a011c0190b6e175c01182d3152d008e00480190ac2003452182af062216dc1d085ed004603dc082803505bd008e004800d1486035400c401b85320bfa004c00d003600a400483a103de00341d081cb0b9a0064157831105de02cc0984009822203fc00c8109001a17345218561055e0c442db85e101b2032401180088053044407f80190036042400685cd055e0c442db80df0c7221ea00dc0190b6e00a40e581d101fe0b4c01985d9153e006a019c10900520744019800d14860064274856100aa111406880990815015608481a0805300cc0068a43003213a41578311074203fc08881090bc200a42d18cef00aa01a40f1809b10b218d44bf409b89d2158404d8159088a068204dc5610d6a15f428a866e80d31584104826f054a203c3378691081501560f0816a80670034521801909d21584157831101fe0444084803304f603b403481cb03c206f402a82850b0e06ac0d040558ac215f42a8857f064500fe4968a0080530abc00c81090f7e03fc47681e101b10066055801905622774014803f03cd00be0f682ed00c100662db8019007e02ac0178a43055e00a419f8101021e0e840df81cb025a02d402a809b027e21ea04dc1ad09f901561c68163016a31a4250809d0a2e0d1a01fc87b00520cfc2db84e70aa500a601f80ab0052029c15889dd066e056c0a881bf003226d40c981730c920a542c184fc807f16dc0148337007e1e0c43d403f805202ac01782b1007e029c0e589dd066e030c166403f805202ac05381cb0562277419b82cd03e208a43808501003200fc2f4809b09de01540508545111215d44c540a18fb21d1204dc03f09c621ea02ac0b5071a058c15980f4807f02ac2db80290562029c0e589dd066e154c1664033805e117431a81090cb203fc460812e805300a401986b710f500ce00c8029015600bc5218055020a026c08480b501ee03c401981bf039604b4065803f150a07bc075403f816a125c0508832806703c402a80f700320424055802f0052290c08282af05820e840a181e306ba00cc34f82f0806706dc0f181e103aa17b42f5809b05ae16944f3898f077a00b401f83db0af205640fb8431016a0e3409b80c10c4e097c3788193112a256429f8032828702ac01783a10bda00640148055021202d40788a43020a026c0d385a513ce263c1de816103b20fa40a1815d041210a404f41618bd60d74141828b04fa00fc2c4843103261a2c4ac40f180aa03dc00c80ab005e290c014810501e206fc0e5855b052e159c2bb860f05361db43b5877d0ef61cd4079c3970b0103c602a80f7015600bc0148109020a0abc2db83a10bda00d2075c46b01661eda065c3bd007e0d1c3718219032605b444a4055803202ac0178a4300aa058c1c680b501ea099415940679432289c1cb89e080ab1a34014403f941e202c4378a3514a202744fd807d072e2ffa019c729140100a6055802f007e032c00c8033071a02d401480ab005e290c01f85cd055e0c7c13284f7033e019a014c033015600bc01f8029155e03ac0e8805481d702ac0178a43007e00cc00c80290ab62abc27b816901d6148c05a89b50ee2243c4ac845302c205dc43740df80d2037a019c0f1015600bc01f82af0b6e00ca004c02f0466002417a40f1815600bc01f85cd055e16dc2eb849510f500fe00c80f1007e02ac0178a4301e503066458be7182e0c3c10380c081e713f4079877102ea1aac1e640f1803200fc07884fd015600bc52181bf01e606b61a386e3043205d20d5c73915b505d60c98895121e25641e0816d8eb6220420e40f389fa25641c18a0481e321ec055802f074200fc08485eb04f102d609d87fc80cf22544878959078230442998c64807f02ac0178019148602d401f81cb0c4a019c48e840f077a0e34502813b06ce10c43b889590d5608bc2384067805e290c16981cb055e13dc24d81ef0ab60bcc0ec85a303be03aa01fc0ab005e290c05a82af0032019c00a8013002e041401f8169071a0b9c113857d07622812033c0ab005e0e842f685eb148602d400c862501e203dc034806702d200b4335858d07ba03cc43d41158afa0ec2079c5110afa1482033c02f03c20abc00c862501e203dc03481bd01e6050c102806703b21bd42f840f3805e078401580190c4a03c407b8069074217b42f5820905ea15fc0918a13086903c601783a10bd6290c55784f7022a05a407480eb0b46155c47f81a681d713d433540b5815600bc2eb82af0b6e03fc084811104f601a42ad80df016a0b4c07840df8bae03cc2d981e1015902d6055802f074217b45218111021203fc13d80690b4a02d43348134816b0a4c09a40a1868e1bac3dc825319f2181a04ec0df14a5024e292845302c100860c881250a5a06b200cc0191486003200cc0ab0b6e003415780190042176c2808337014e056c0e581d101d600b404985cd0d46200425a835903ce0b3404e84df0ac228cc202409d801a02ac01080a7066e0abc00c815b03ce)))) (q (q (ReplayFast.packedGroup 6 0x94042887b0ee2064c4fa85250386029409480a1121e02d4229886b0a6d029605680a508da062a050c197014102b626689b0814b28042368a3c808b0114069409d83860912042c87b00120be40cb80851376078405982a10392052c104408585f221ec012819709c616d453c80851032158c150868d014e02740f180a4814f110c5268588813b052c0cb84e30b6a206434682a1001208240df81c9039e02b4448856f06fa25640c98875121e225429287fb0c86163a042c87b004a0be404e81e303c229e40cb84e303e6041c4a488910ade0df41ba808512b2064c4da890f0dd21bac11a80a508861bd452681b7112a03443fd81b91a32163a052c511146202f204ec09d029603e408381970ade0a4c348800900ba0df4104829f054a15fc05e8925109e25640c989b5112a243c3fd83c10ad2202403e887c810b078c37b8505033602f201fc03f14b5009630b8009116e174c0128085111a29e40cb80a50143030c0294085801221a405086050bfa0e140538084814317f405088ce819716e44b140a18142009417c888d032e02ce2b084e90b6a11144dd80cb11b2066c33784291236264c54f834302820792050c00901420362053cad7136502860048025111a065c00182f900ba15bc22f8949035e02760a084aa804b0be4012888d01660a842b180510012119c0cd8197014e01cc0018259020207d446c40738ac6014400481cf03de1f74039811a810b238418489ce804b002401288b680e716ac2cf8224804b0c1400488b701420be42b182a101ee0094446810100e607bc0f181e1009e158c08082a10012073451f8289011e0efc1c88373025a0274302877110d222540f5865080e7139422282a10ac6013c0e680850b42165c40c81f903b2049c0398147041101ce272807306190216042874b06a62362042c4450542158c04281f90412051c0ec408592fa13942228563061a07e409985ab0b3e01ce04283ff19c9009603b8011004a01cc03c8a6b0c9903de00480a101b30274052c5fd0c0a03dc4cb40a18b6a002417c8563014a13a44468639088a040440c8a4d131602842bc81e313f1029615085630b6a000c0e481cf0402223427188190d1a02b430285d3014a15cc2fe886913a6265c4d989cf0836036426240ad89c6158c2da8553015a093409a80f90ae202dc19a412d89ca263c4d080bc823b01dc13440fb85ca03ec041800f05421d94330855d0faa154444440fb81f6111444640fb911a003c2ae85d7010603ec2b98109833204b207dc009025e020c007888d063205bc2ae80fb16be24fa07dc00f111a00240978319093e0474434835b1196150c2ea871b01f61a0c2cc8abf02121ec436a833118fe31ec0e0831d075a31b41028bcc825f22340cb8082825b15740c2864f00f20f4c118408b8aba3394091839f011607d208ec3d90aba206a088c72d0bba08ac016410b87b20312064c0c9171104264158033105d04160b2846908f2043445684f28107020c2fe80ff8012221a061c55d047102862da84e50aba18e42a9804f02020d0a041c00910f6030c041800f0aba175c272806301fe232c0508ab500a221a40808567121e17f430289cf02fe26cc292826c820311144a240ff8672088c40c89370b3e1d4a07dc71b0b3203ec3d18033117503ee46a86011145018e31c844509ca15741ec8063080e023412883610b11030e2fe80c281eb11742678cfc81db159c1bf40638aca137c1ec80630b360b6c2bb8361146629ea06dc3d911e60fe42d6832a810700240414033870a00ca041c6050f4e17f43578003037e2b4c15486df139d0176149804c8007000c4614007800e16c453a4035806a285a001c0ed0bfa000c06d80fb01ea17442e98a7901b2181409b82d710d226cc4e785250a120e5c37186eb042e091c2a0853d07720eec13a84310866017404183ee81f718142fe80030ba603de3b889cf0a4a19fa07ac5fd0006002410640df870e11c2003c981000e135a001c0ed0012000c2fe80a10b6a21dc302887b09c62064424870b01b30e0c43440a18bfa181405040038c0a036c06f887701b217f449e89d3055623bc424887b0ac603dc43480a700060e0c4e789b3093a1e740eb40d98c0a17f449e89a513a6036449440df8c0a175c06f855f01ea03de2fe887b0ae60a8402888690f3a26cc4e78383098a142207ac5fd0143269405080f1895e21a206fc5fd068603c407a88af0556037a07ac5d70c0624cc2ad857281e317f44578849134a0e1c38540eb93be2284181888481b700243d380eb01b503b62fe866481d717f40078a2f0012030a06fc9cf0e122122061c60515a621d44e780c31091036e2fe866510d2002443b83490c0a273c28480d98dda09cc1a840d7801221da06aca61026a286c08940d18bd60562065c45f0fd503261d48b7a813312bc04c40c383861a72060c3870a7101d603a807902a502ce00488b6815f05e419940ab8a0a0f7c2264035808600d2053ca790135028643a80990ee1027632a83090485026e4b5845b12f6044a04cc58b10c21752034c0d704c101562a5811c809f066c1b04035827a23f4057818c806712bc392402f869e055406d40298bae1fe2011c4150019006e0d983c88033006448b85c7124500662e485cb146d003621f8ce48013006415a80190b6e002419f84ed0036008c0068311055e) (q (ReplayFast.packedGroup 6 0x6842f6851d150502be51c8601135902862f585e1078e015a04ccadd094621a2049c3510ee90236003835a811718dc3584023955a0fc42b085111132067401183d901710226003874080d715840354075800e221a00dc5bb0035019e00380fe80a7065c02940658ac20d8a026c0990f71011e0038300808b045407d403789ca10ea012c89512b20f04487401b8b82171c51e40138a36024c2c4400d906a21f41a588468017004c2b080250016137c2ec887b02ca0cec045804480170094009800b015e0032005c4df0ac2004c01285d900ca002c15e887b0eba01343f6400b8bb2137c2b08013004a0194085800b006e1d1c02285e703f60ddc1e8801b011a01d2022c5ef0b3e056a01bc01300ce00942ec84df0ac2019408581fb03de00dc12d845d009210440508325008e15f41468a32806f158401b84d50809002e01280130bb2137c2b080650216002c35f8047006f158426a80450811009601b800d0049019e2b084df00cd00362b084df07b202ec3f08aa1073e049407585ad0aee0d84519814501120032033c0110c6a0b42023c561080e1f343374025804a004c2b084df05ca101c20280470f9a19bc31f859d0189009601b85d909be1584032807907a20f5400584d100ea019c00a8025016501d600580790ac2169c0738025813e041c012406789be158401b85d900ca002c26880670bce167c199406786f2176426f856100ca002c1bb83d507a201e41de85b3054e0adc45680670a0621ea033c06707161552033c00f0032064c2b08075088a027c2c48567112a14ac2a386fb059e0b5429e806708a202b203ac497106617cc38e84ff0f7100de01b83d100ea02361e883d90ac22dfc012407580ee027a032c5b70db500de26f80130ac200dc40185d90bde0ca40a98065073a19ba032c561006e137c2ec85ef0652104422e85a5064e11244dc403780ee158426f84bd07da16740a280750e3e1114220844914660a041cc81f504c6109423d803715e62d445a28b0f168206a40798064806f023458e8a9b16322bb420b8291006d023604680cf05ee2a9a067c1a9019e194c33380651af62ada067c3c519c6105c01b8aaa811b2c2457f8afb083e0b6203ac59d018a01d42228449034501d62ce80c50026137c2b080cf0cdd004e2b0833900ea248424482a10026098412c808d043607d451985888027004c2b084df067217642f78921091201d406d821b049e03d206dc2a10b3e0ce4244856104ba120c0468353004b0b942c4401380ea0ce42b084df0bb213441e880130bde0ce42cf82a10d860ccc2f8808d0892045a009c07507aa0f44268807909be0ce42b0802700260afc44583330be20a7410d808d04c2009400985d9021101d626f807501b6137c2ec83390ac229040a240db81b6248400541178672158412e826110ce087c4784115801202aa085c02b002e074a084c5bd09a9041e216800481ef0d0431540ef822e044c077813481eb28cc38f40f38796105a075c1670535024e0758869012503b646c8adb071903ae46c8adb071a236429084e70126000c1008114812f025c3a1409391b22b6c29084db01260e346778114812727ec4eb89e113de024c4ff40d9800e03ac468891705f626c2040c2910101034e2b1877881a3002443a40c384ee108435385f90425003638f800d19e102d61f7832d076e0eac5e040b3915a039a057c049014102ae0038182814b001c29440a1836200240e9408b867617642ae83d90216071c2ce85ad0a32022a04ec44509ca158407685888137070c155820f0bea259c37186ed0c1609c41208320812f11f4240408580261882039c711090d01666a58d1f04b90156564899c800f015400388c280ab001c27e40259466219a003c009000e1cc4012800700aa0024052820d00e60fac1c286010dd21f1c37584b10dc1015643d8007001200942da80550b9a02fc04e80850cf6028404d80590bb60adc04b82550a6206ec55c833b015d026e0038009041a00940528569017e0df404d87fb126219d43d2820f077a11143ea80c2813b21ec02a896b09c616d400380090bae154c028809b08ce0cec4c186b90271015602a80250012001c05a887b09c616d410685c3014a2064061809d010a15a443a81c301e60faa04ec00909c616d440c80b50ab6154c49f830b013a111407a81aa813b002405280c30a4a08343d280d900fa21d4147809c80ab21ec0038025001202d4052852500b208340558055014213e422a88750c020aac3e383eb094a09aa02ac009010a08342b485c700b2138c2da85d900aa083c48f887501a61bea055c009016a02942e3805909c616d405580a108aa154c1f580b30f4a11140d58445021102ce05986468157002410680a509c616d422e80ab0aa6027c06c80d10f49036600483eb0a120e0c30084c5094a1f1a059c2ab10e90156061872b0ac60fac02a879f088a02ca069c2ab0ffd034622283d900c606041a140c3908e1aa440e405980b224ea05ac8d10fb60c1c4d840a58fca273418388de8143234c3ef8307136d021635887e7060e2742039c7d713460c1c4664007800e00943124007800e21ec042800905f2028419c856305420294233819700e6257413040b386fe1bc2003c0a505f2001a052c025140a0094042877100120e140c98875015a029429282c309322292050c00910ea) (ReplayFast.packedGroup 6 0x15bc04180110e361b9429a85910cda0024020404d8012003c008871b0dca19b40744035807600d4007888d0017002c04140358ee2004438d86e5006a06fc06086050066048201ac0110e3616644b6803501ce243a01ac03b0066000c1a080ba806700ec06b82c112da00cc2ed8339006a02cc026403580760a8c019c5fd006600ec01a84df0bb2159411b860519ba019a01ac0fb00221c6c336835101ad00ce07d80110e3619b406b835100ae03ec01980110e361b94317837d006a2b1a02bc05700dd00d606b82c101f6004438d866d0076180c01a80eb198101be2fe8974806703ec008871b0b3225b4487803300dd015e07d80110e36035c02b81bf1575018e2b286390121015e01d85650542047402b80911119015e01d82a10eca2234222806300ae159414340eb8fda094404e40458e66243a01dc0eb0cb60024022803b000e2afc43b403b808a003c44681970bae156c08a803b10ee2afc32d40458e36004402240eb81d6035c0e1865a81d7002404180110e3619b437280070a6a1644162887481d3272c04540e780661dc2071c4e7010902ae160819701550386300807481b7131c05dc563017500de01b887a81ab070c16540af921e176405740cf943a26c2005c00b05b9032e00580f68193002c68240c7801618aa062c00b031d02ee00583f48173002c39540b380162a7a058c00b0aa502be0058622814b002c0c340a1801624fa042c00b103101b60058cd280cf002c2f7404d809a1da2022c605118625b4041800f008a019c0368103022a021400480b10bfa24f421788ae810b18d419d810514e101b6052896d11861dc4257806701f6065409040678b7216fc485404592da230c48780450ee212bc01982530e4617f4033890b0b7e1752022c8c3111a25b4041800f021e043407e8103022a011404280b1016622fc2ea871b0dca19b405085090d2616440058115117e175438c8677111a020c03680af0f86241441082e08167002c05f899b05261a44296806d0cd502c625d8a44810b002c4618083010a2232050c8f9113a084441c408585ba003a040c38312d901c61c2896c806f002c01b40558386205c57c40318a5e009c00a871302220d0a005ccef00e2002c4b68031075e0edc02a8445170901c600585970b6a167424b84910b6a05042544031801600c45318141017100c601880a10a3a002c4b6811f010229f42da8071070a1ee2040c0310016165c2da859d071a111424884968063002c4b68a8707562a02005ca8b12da16d4005803080ab25b42da8031871a0312005c96d018a2e242da808512da0eb41f680a100aa17942ce8b9d169611141fd8403018e2e545588031199a12f40058a67082e05c404040a18bca165c2da859d016202cc4b680bb091603141c683fb088a051405040c581920ed41d78b7281772e944b680b3075e2e32059c5970b6e167454780bb14c62a2c247847f0166053406c8a768177050454580b980aa29cc2f385b50bc616dc07488b901c6297c1308a69047e18b44b640b38b6a058a058c0b1151627cc4b640b18bca14842cb85b50b3a122c24b40998d02252a049c0dd0be101562bf81f3040a02c40498055013102c62c380b3016225b2059c96d075a0ebc2c38b9c81632e141db8b88814b17f403340a1911a12b204cc20314ee161c5ad896d076e2d7a049ca6d150214ec5494091809e0402047c07700f20e7a020c603008101be2fe8956802317f430286031386001c0088605019602642ea40118c0a17f4037801101e22692008c9c9000e004405f884906fa1c2c00488ae80df001c2fe86050baa16ec4e7404b809607a2034c2a90df9015600480a48097012c302804b0bfa1d9a025c7610c021e22016c46108ba117c00b810d0059011e0048603008d010e2b08cd0806b024c3c6402b817e014427185b5006a2b1446c8553143e00aa01ec5db089d00d603784770fe221ec015c01100a216d42378aea802f00ac2af852f002d00a603b805a802f088402d40118022073c00b85b500520144383401794f213ac00b4029800e004410081ff0145004653c856301c201440da801100521734003845b0b6a04ac037804b007a00d412a838f005a184404880178012005a01ac5d9006a0dc4503403581460b8c000401788ce044a008c2b9056e00a4021801100a215940478049142d004600b801100a2116c53085e909d625240ed803480870aec15c82af0b5616d4021802d00aa29e4395854a80ab158c02185ab00a22ad415b8029078e0fcc058859511320152021c0430b5601445754043901a186a014c5d70abe002401482bb008629e41e381128087010c02886fe80b7064402d815680c3157c2eb83c6807b00f4034806080830b143c640298b9a00242eb86990a5e14b423382a100a2116c2da8a91129200a4086855f1522175c2a584cb13ca044a011c5eb0bc20f1c0d080510082028431c83bf088a008c07640a18bd617841e383390082068402880a1008215f42f585e1078e02e42f68903024616b406a40a193d606aa020c0b90082154412480790bd617841e38aad07e2068438b80bc80830104050803d040a095a050c0b3008202ec05082568177045410180ba808304542f585e1078e068419c85ed120601040e781ff01761a3c66580ee8177142c4b640b98bd617841e38279034102ce2f585e1078e))) (q (q (ReplayFast.packedGroup 6 0x1c401b8af88073180401c403f803a20b401c403d832e026403d80390c0200a40528035171602e201cc01d006a01ec067802d008e21ec0558039032e024404c86c9014a1214057403990f602ac00e80470556062401981c3058a00de338822d005f01b40c44019808e00cc0e181188023001c01c8011008d000e03d800901b201d4003831b00c2000c01784f900b200f439d4003800e0c6c1ad806100ce01ec00480d910f6000c278804507d2025a001c067000604542b780f9006e01cc530869100f2001c030800900ea01ec00c803f0e5e17ec2b382930126027c021403f80ce000c08a856f01f200dc0398a610d220624372829300ce000c2b7837d011e18bc44a403580f600fc01a80ce807f01ec300803e80e31e5c0c481c300fd00d6051808a801f00240078757069600e2017c455001e00e4331803509f200ba01bc073006d01b62c1808a80cf019c036800910ea1dc4300807100ea1b140c4827306a220b400980d50105019e03680090ee200b43ab8067008e01ec03b84510b86062403886bb10ca1494045407180f602cc03b40678ee2004c03d80cf08a200cc004875700da06240e1896500ce11c2036c77100e2062202dc21d051900de054809480230bec0084013802621ec03680848027004c0a88189010e2254044803700f6016c3b8806f01be342465e40898672176c044401380020ce4072820b02be0a9c3668189010e225429385db10f6004c01b8aeb0032016c03783c10f1d021e00080b5084e15d45448361053a021c174408995d621ea043c22309060afc19c80e507f2021c512808d115901fe004800e80f7004c0c4405980160bec044401d803a21ea00fc3150131007600f84e70676028400e80b100b1007e00480a1003a062400780ab016e070c3aa833b09ce02c444a8081003d0166273805900f602ec03f85b10562027404a886d032e21ca03fc07b09ce0cec493815f06660a0c21b854500fe148202cc06f00b20624009807680b322541e08189016e2114368829500b202042fa40bb8006011404a856f00fe217a00ec0b50aba007205bc083016b038c43d40b388a211c2056c1c30c960352052c4a512d9028e1cb896c813b057448740958292243a049c3d1121d023e1ec890e811b0f84487407f8a0a243a03dc165121d01ce26e890e80db136c48740658bb2243a02ac08f0221014e0cb811480a322542b2808b020206242b3857f159a02743784017802e254402a8856807b0aac15480108057070c47280d4804b022c0c4896d0e5210c44a24013802621ec4b6807300da22542fa86eb049601ec487803d00de00941fb843100a21dc405f802b010633bc3ac80b5136a043c02e405180e6004c2fa86eb04a625ba01ec06d112a01ec4878073002617d437186cf10f625b42b084e5088a148403284f100fe1dc41d18901077a12c41df8ac30132119453a8053007a0144059407f8056299203dc06d10f6209443d83e5077a140c26d8073002622542fa86eb0496257c037406d80e621ec036850d00de0f941de850309b625b429084310e52022a039c87b12da0df41c2809480db004c03687710a7221ec2eb855b0ae600ac05f890f00261b8c37686cf04e209cc039844511b213c44148ce5077a130c2c982c901a101ce43d802b0106175c2ad857312d6138c05f806f0c2a266c50d80b702720cd419b80a1041621d451089b480db243c009800910ea25944b780678a6e1b142c889da802721ec4b680130bae156c02c808300a200ac06280b30ee2243c033896f0d82017e30f808a802722540df887b12da0164041856300a2031448782a104b20984105807b002601bc05980431b7a12e202cc1c301a100861de83c113d6243a009c527078218c41c1839480030a84009835b0002004c036831515c500060098073068208f403f808d00da053c0b880130ac6000448783411a9612fc02c8ccf0cc200841aa817b00be0292046c01300e603740d28abd0171004e009887a80db21ec036801300e7158c0fc40138bb6004a036c06d08861114049820104ae034c066406d8312158c05180b900260234056844308961114036809312da0cf4570857d00e60df41c6840d0d1e095c4878021037e22542fa86eb0dda08d41398d19059600e2056c563014607e4009c5630672021403680128147176c04680a2812319b41a84041805a17fc02040018002036a012c001004900660008018801b0004006408b8002064a01fc001007d020e00089f480ef0004056406f80022562033c0010275018600088e280b70004223405780021e2a026c0010f090126000895a808f000449d40418002270201dc001132900e60008896806b000444740338002211a016c00113a900a60008a3c802f00044a74011800223da007c00111cd002e0008804800711744874001918600ec0008007008e002c0074001807600cc01a80010b5a117c22e802900221c6c372802d000606fc29c837d0072157c00b805b00ee012444840398052004438d86e5006600b400181bf0a6a16443368009058a022a016c03b0ac600ec00085a9078e00d2014c0350002117422f85ad006600ec00780830abe00a401640178aaa005a000c0350066010400184eb00760d04063856305422b64538889f000212e401c4041837e013401d803500c206fc01a808300221c6c372853906fa) (ReplayFast.packedGroup 4 0x1cd429281190dd224440e081c50dc61bb422c84570c1609fc02583310cbe08541b440158016158c0c4800100de020403382ab112a149c4b381bf002a159c0108024802b0a842b185490416095c0e688fc802720b4001400b801221d400180e10016000400a806e8017004c04140038012000c0058189000200ec0098081008e1d5c15582c700be19c2001c00b0032004c00480028033002c02081970132000401d802d00f6033c01a80a50682019c27585c3017202c403286cb1129002e43d800b003a000401d818900a600243ab80810031002e0048001031200ec0198757001601f40408265038600d45fc805d181d00560c480810e150006000887a802301ec014834b0091000e00180108003000400a8063006a01ec045801b00a1000600a80010aca00dc03384e9006a00242a58027054201ac053860d00460322013c11500ce2d5c0118aea802b002431c81890106019c01c803713760054013802b00ea21d4018852f0006004402780548063001c03384e9112a00c409a860106fa01a439e403180ce13a42b0844511b2066c1bb866e805721d40418189006200ac44a403180ce00e44dd803709d200fc01880b0807f013c01c403d806a062403d808b0036160201cc08310ea062408a808b0a4a02b201bc0d110f602ac01e803f0072)) (q (ReplayFast.packedGroup 3 0x14030800705ae003c00180110012019c2718001006a062400681c30026150c0588343032e0264052808b005e00f400b8abf0dda0204364827302320b14061836e8027002c002800d00062254300800b000a003c001800103121d541a48081013500160048875002a004c0cb8115000600040c4806f0c02020400280710231001600a800100de019c00584e3006a158c0658ad9112a01945b383c1097e001401240138016004a00ac00b0012000c43a882d0012000c070800b0012019c2718003000206240378601010200541a187970162026c44a4015800618040268189000201bc040807b00ee0aac00a85430116) (ReplayFast.packedGroup 2 0x10f6000c000803500ce002c002834500c2001c0048563001e0a8411d8aeb06ca003400f8c6e801f019c00484e30162002c00280110ac601841a282a1014e003400780988023000c02b834b0c25003e0cd82a1009e02f40f1805a801b04dc01140098016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26576 : (runProg 6 (evenMask 217) (s26576,get4 s26576 0) p26576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4985 u96 96) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1957,(R Z6978 u108 108),Z1957,Z1957⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z269,(R Z5314 u96 96),Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z6002 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z7737 u108 108),Z2198,Z2198⟩,Z3589⟩,⟨⟨(R u74 Z478 74),(R Z5436 u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1400,Z6380,Z1400,Z1400⟩,Z2427,Z3809⟩,⟨⟨Z686,(R (R (R Z5592 u96 96) u100 100) u114 114),Z686,Z686⟩,⟨Z1723,Z6628,Z1723,Z1723⟩,(R u120 Z2914 120),(R (R Z4707 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1056,(R Z5773 u127 127),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z7258 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R Z5343 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6060,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2248,(R Z7777 u99 99),Z2248,Z2248⟩,Z3651⟩,⟨⟨Z503,(R (R Z5498 u114 114) u127 127),Z503,Z503⟩,⟨(R (R Z1469 u30 30) u61 61),Z6432,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2501 u108 108) u128 128),Z3862⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),(R Z5613 u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨Z1790,Z6680,Z1790,Z1790⟩,(R u121 Z2954 121),(R Z4786 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5240 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5831 u115 115) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),(R Z7518 u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5368 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z6188,Z1288,Z1288⟩,Z2310,Z3712⟩,⟨⟨(R u80 (R u74 Z573 74) 80),(R (R Z5527 u100 100) u115 115),(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨(R u126 Z1546 126),(R Z6506 u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2637 u52 52),(R Z4311 u127 127)⟩,⟨⟨Z873,(R (R Z5636 u96 96) u124 124),Z873,Z873⟩,⟨Z1879,(R Z6799 u99 99),Z1879,Z1879⟩,(R u57 Z3029 57),(R Z4831 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5280 u115 115),Z163,Z163⟩,⟨Z1128,Z5956,Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z7659,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3524⟩,⟨⟨Z387,(R (R Z5411 u115 115) u127 127),Z387,Z387⟩,⟨Z1364,(R Z6268 u99 99),Z1364,Z1364⟩,(R u126 Z2384 126),Z3763⟩,⟨⟨Z625,(R Z5561 u115 115),Z625,Z625⟩,⟨(R (R Z1605 u79 79) u127 127),Z6560,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u84 Z945 84),(R (R Z5670 u100 100) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1914,Z6857,Z1914,Z1914⟩,(R u126 Z3199 126),(R Z4887 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5020 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R Z5731 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,Z6995,Z1975,Z1975⟩,Z3317⟩,⟨⟨Z286,Z5320,Z286,Z286⟩,⟨(R u71 Z1174 71),Z6012,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2214,(R Z7744 u108 108),Z2214,Z2214⟩,Z3595⟩,⟨⟨(R u74 Z482 74),(R (R Z5441 u96 96) u124 124),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1407,Z6398,Z1407,Z1407⟩,Z2438,Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5599 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z6638 u99 99) u108 108),Z1743,Z1743⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5784 u124 124),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z7267,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373⟩,⟨⟨(R u7 Z315 7),(R (R Z5347 u96 96) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R Z6076 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R Z7791 u108 108),Z2253,Z2253⟩,Z3671⟩,⟨⟨Z529,(R Z5505 u127 127),Z529,Z529⟩,⟨Z1481,Z6452,Z1481,Z1481⟩,(R u57 Z2515 57),Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5618 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z6700 u108 108),Z1822,Z1822⟩,(R u121 Z2959 121),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5246 u96 96) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1104,(R (R Z5841 u114 114) u124 124),Z1104,Z1104⟩,⟨(R u120 Z2072 120),(R Z7547 u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3454⟩,⟨⟨(R u7 Z341 7),(R Z5376 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z6208 u99 99),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,(R (R Z2320 u46 46) u61 61),Z3718⟩,⟨⟨(R u80 Z578 80),Z5534,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1556,Z6516,Z1556,Z1556⟩,(R (R Z2741 u54 54) u61 61),Z4390⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5642 u96 96) u114 114) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z6824,Z1894,Z1894⟩,(R u57 Z3033 57),(R (R Z4837 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5290 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1137 7),Z5974,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z7663 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5418 u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1384,Z6284,Z1384,Z1384⟩,(R u126 Z2391 126),Z3780⟩,⟨⟨(R Z646 u79 79),(R (R Z5575 u114 114) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6580,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2836,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u84 Z997 84),(R (R Z5678 u100 100) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1922,(R Z6864 u99 99),Z1922,Z1922⟩,(R u126 Z3207 126),(R (R Z4903 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5056 u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R Z5748 u124 124),Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z7010,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3321⟩,⟨⟨Z293,(R Z5326 u127 127),Z293,Z293⟩,⟨Z1196,Z6020,Z1196,Z1196⟩,⟨(R (R Z2239 u99 99) u108 108),Z7754,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3612⟩,⟨⟨(R u74 Z486 74),(R Z5471 u124 124),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1422 84),Z6408,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2453 u79 79) u127 127),Z3835⟩,⟨⟨(R u7 Z723 7),(R (R Z5603 u96 96) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6652 u99 99),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2946 57),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5230 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R Z5795 u127 127),Z1073,Z1073⟩,⟨Z2030,(R Z7349 u108 108),Z2030,Z2030⟩,Z3385⟩,⟨⟨(R u71 Z322 71),(R Z5352 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z6086 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2257,(R (R Z7823 u99 99) u108 108),Z2257,Z2257⟩,Z3679⟩,⟨⟨Z543,(R Z5513 u96 96),Z543,Z543⟩,⟨Z1497,(R Z6468 u99 99),Z1497,Z1497⟩,(R (R Z2556 u114 114) u115 115),(R Z4044 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5623 u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z6720,Z1829,Z1829⟩,(R u121 Z2963 121),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5257 u100 100) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z7572,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498⟩,⟨⟨(R u71 Z363 71),(R Z5388 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u74 Z1326 74),Z6232,(R u74 Z1326 74),(R u74 Z1326 74)⟩,Z2336,Z3737⟩,⟨⟨Z599,(R Z5541 u127 127),Z599,Z599⟩,⟨Z1569,Z6530,Z1569,Z1569⟩,Z2761,Z4407⟩,⟨⟨(R u84 Z904 84),(R (R Z5648 u96 96) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,(R Z6841 u99 99),Z1899,Z1899⟩,(R u64 Z3078 64),(R (R Z4848 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5302 u114 114) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5984,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7697,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3568⟩,⟨⟨(R u65 Z424 65),(R Z5425 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z6356,Z1390,Z1390⟩,Z2401,Z3786⟩,⟨⟨Z652,(R (R Z5580 u115 115) u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6600,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2849 u56 56),(R Z4631 u115 115)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5686 u100 100) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,Z6909,Z1928,Z1928⟩,(R u64 Z3217 64),(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5202 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5759 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z7184 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327⟩,⟨⟨Z297,(R Z5339 u127 127),Z297,Z297⟩,⟨(R (R Z1207 u20 20) u56 56),Z6048,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2244,Z7770,Z2244,Z2244⟩,Z3642⟩,⟨⟨(R u74 Z490 74),(R Z5480 u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6422 u99 99),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2482,Z3858⟩,⟨⟨(R u80 Z799 80),(R Z5608 u96 96),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1779,Z6664,Z1779,Z1779⟩,(R u121 Z2950 121),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5236 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5810 u115 115) u127 127),Z1077,Z1077⟩,⟨(R Z2054 u56 56),Z7507,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3424⟩,⟨⟨(R u71 Z329 71),(R (R Z5361 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z6100,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2261,Z3696⟩,⟨⟨Z554,(R Z5517 u96 96),Z554,Z554⟩,⟨(R u126 Z1535 126),Z6484,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4246 u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z5631 u96 96) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u52 52),Z6755,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3019 57),(R (R Z4826 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5267 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5865 u115 115) u127 127),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z7652,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3505⟩,⟨⟨(R u71 Z367 71),(R Z5402 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1346,Z6252,Z1346,Z1346⟩,Z2346,Z3754⟩,⟨⟨Z618,Z5551,Z618,Z618⟩,⟨Z1590,Z6548,Z1590,Z1590⟩,Z2770,(R Z4420 u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z5662 u100 100) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,(R Z6849 u99 99),Z1905,Z1905⟩,(R u126 (R u121 Z3156 121) 126),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5308 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5992,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u108 108),Z7733,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3574⟩,⟨⟨(R u74 Z470 74),(R Z5432 u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1394,Z6372,Z1394,Z1394⟩,Z2413,Z3803⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z5587 u96 96) u100 100),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R u65 Z1704 65),Z6612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2877 u115 115) u127 127),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5694 u100 100) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6952 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3231,(R Z4953 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4987 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5715 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1963,Z6983,Z1963,Z1963⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z270,Z5317,Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z6004 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z7741 u99 99),Z2207,Z2207⟩,Z3591⟩,⟨⟨(R u74 Z479 74),(R (R Z5437 u96 96) u114 114),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1401,Z6384,Z1401,Z1401⟩,Z2428,Z3818⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1724,(R Z6632 u99 99),Z1724,Z1724⟩,(R u120 (R u116 Z2916 116) 120),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5209 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1058,(R (R Z5777 u114 114) u124 124),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R Z7261 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353⟩,⟨⟨(R u7 Z308 7),(R Z5344 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),Z6068,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,(R (R Z7778 u99 99) u108 108),Z2250,Z2250⟩,Z3658⟩,⟨⟨Z514,(R (R Z5501 u115 115) u124 124),Z514,Z514⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6436 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2507,Z3863⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R Z5615 u96 96) u124 124),(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨Z1791,Z6688,Z1791,Z1791⟩,(R u121 Z2955 121),(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5242 u96 96) u115 115),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5833 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2064 120),(R Z7527 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R Z5371 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1290,Z6192,Z1290,Z1290⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R u74 Z574 74),(R Z5528 u100 100),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1547 u96 96),(R Z6508 u99 99),(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2719,(R Z4312 u127 127)⟩,⟨⟨Z882,(R (R Z5637 u96 96) u127 127),Z882,Z882⟩,⟨Z1885,Z6801,Z1885,Z1885⟩,(R u57 Z3030 57),(R (R Z4833 u96 96) u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5281,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,Z5962,Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z7660 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R Z5413 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z6272,Z1373,Z1373⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨Z631,Z5562,Z631,Z631⟩,⟨Z1611,Z6568,Z1611,Z1611⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u84 Z948 84),(R (R Z5671 u100 100) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,Z6858,Z1919,Z1919⟩,(R u126 Z3204 126),(R (R Z4892 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5045 u114 114) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5736 u124 124),Z1023,Z1023⟩,⟨Z1976,Z6996,Z1976,Z1976⟩,Z3318⟩,⟨⟨Z288,(R Z5322 u115 115),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z6014 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z7747,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3608⟩,⟨⟨(R u74 Z483 74),(R (R Z5442 u96 96) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1410,Z6400,Z1410,Z1410⟩,(R (R Z2450 u79 79) u127 127),Z3825⟩,⟨⟨(R u7 Z719 7),(R Z5600 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z6640 u99 99) u108 108),Z1756,Z1756⟩,(R u57 Z2940 57),(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5225,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z5785 u127 127),Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R (R Z7274 u99 99) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375⟩,⟨⟨(R u7 Z317 7),(R Z5348 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z6078,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z7798 u99 99),Z2254,Z2254⟩,Z3674⟩,⟨⟨Z535,(R (R Z5508 u124 124) u127 127),Z535,Z535⟩,⟨Z1487,Z6456,Z1487,Z1487⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨(R u1 Z817 1),(R (R Z5619 u96 96) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6708,Z1823,Z1823⟩,(R u121 Z2960 121),Z4799⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5247 u100 100),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1105,(R (R Z5842 u114 114) u127 127),Z1105,Z1105⟩,⟨(R u120 Z2076 120),(R (R Z7548 u99 99) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3456⟩,⟨⟨(R u7 Z344 7),Z5378,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z6212,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,Z2325,Z3719⟩,⟨⟨(R u80 (R u74 Z583 74) 80),(R Z5537 u115 115),(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1557,(R Z6518 u108 108),Z1557,Z1557⟩,(R (R Z2744 u54 54) u61 61),Z4392⟩,⟨⟨(R u84 Z892 84),(R (R Z5643 u96 96) u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,Z6834,Z1895,Z1895⟩,(R u57 Z3034 57),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5291 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5976,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z7668 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3563⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5421,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1386,Z6292,Z1386,Z1386⟩,(R u126 Z2393 126),Z3782⟩,⟨⟨(R Z647 u79 79),(R (R Z5576 u114 114) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1659,Z6584,Z1659,Z1659⟩,Z2837,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u84 Z998 84),(R (R Z5679 u100 100) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,(R (R Z6865 u99 99) u108 108),Z1923,Z1923⟩,(R u126 Z3208 126),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5195 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5749 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z7012 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3322⟩,⟨⟨Z294,(R Z5327 u96 96),Z294,Z294⟩,⟨(R Z1203 u20 20),Z6026,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7755 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3613⟩,⟨⟨(R u74 Z487 74),(R Z5472 u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1423,Z6412,Z1423,Z1423⟩,Z2454,Z3837⟩,⟨⟨(R u7 Z725 7),(R Z5604 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1763 u114 114),Z6656,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2947 57),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R Z5800 u124 124),Z1074,Z1074⟩,⟨Z2043,(R Z7358 u108 108),Z2043,Z2043⟩,Z3386⟩,⟨⟨(R u71 Z325 71),(R Z5353 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z6088 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,(R (R Z7827 u99 99) u108 108),Z2258,Z2258⟩,Z3689⟩,⟨⟨(R Z544 u79 79),(R Z5514 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1498,Z6472,Z1498,Z1498⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4197⟩,⟨⟨(R u65 Z845 65),(R (R Z5624 u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6723,Z1831,Z1831⟩,(R u121 Z2964 121),(R Z4813 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5260,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5858 u114 114) u124 124),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z7597,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500⟩,⟨⟨(R u71 Z364 71),(R Z5395 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u74 Z1331 74),Z6240,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2342,Z3738⟩,⟨⟨Z606,(R Z5545 u114 114),Z606,Z606⟩,⟨Z1574,Z6532,Z1574,Z1574⟩,Z2766,Z4408⟩,⟨⟨(R Z915 u114 114),(R (R Z5649 u96 96) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1900,Z6843,Z1900,Z1900⟩,(R u64 Z3090 64),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5303 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5986,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z7705 u99 99),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R u65 Z428 65),(R Z5426 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z6358,Z1391,Z1391⟩,Z2402,Z3787⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z5582 u124 124),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z6602 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2850 u56 56),(R Z4645 u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5687 u100 100) u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1931,Z6911,Z1931,Z1931⟩,(R u64 Z3219 64),(R Z4947 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5203 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z5760 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z7211 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328⟩,⟨⟨Z298,(R (R Z5340 u96 96) u100 100),Z298,Z298⟩,⟨(R u84 Z1209 84),Z6050,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,Z7771,Z2245,Z2245⟩,Z3644⟩,⟨⟨(R u74 Z491 74),(R Z5486 u124 124),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1447,(R Z6424 u99 99),Z1447,Z1447⟩,(R u80 Z2484 80),Z3859⟩,⟨⟨(R u80 Z802 80),(R Z5609 u96 96),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1782,Z6672,Z1782,Z1782⟩,(R u121 Z2951 121),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5237 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5812 u124 124),Z1079,Z1079⟩,⟨(R Z2055 u56 56),(R Z7508 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425⟩,⟨⟨(R u71 Z332 71),(R (R Z5362 u100 100) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z6172,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2262,Z3707⟩,⟨⟨Z555,(R (R Z5519 u96 96) u124 124),Z555,Z555⟩,⟨(R u126 Z1536 126),Z6492,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2632,(R Z4306 u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5632 u96 96) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u52 52),(R Z6775 u108 108),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z3020 57),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2112 121),Z7654,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3517⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5403 u114 114) u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1347,Z6256,Z1347,Z1347⟩,(R u126 Z2377 126),Z3755⟩,⟨⟨Z620,(R Z5557 u124 124),Z620,Z620⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6550,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u126 (R u120 Z2800 120) 126),(R Z4455 u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z5663 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z6851,Z1908,Z1908⟩,(R u126 (R u121 Z3157 121) 126),(R Z4874 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5309 u127 127),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5996,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z7734 u99 99),Z2189,Z2189⟩,Z3575⟩,⟨⟨(R u74 Z472 74),(R Z5433 u96 96),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1395,(R Z6374 u99 99),Z1395,Z1395⟩,Z2415,Z3805⟩,⟨⟨(R u80 Z680 80),(R (R Z5588 u96 96) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1706 u99 99),(R Z6614 u108 108),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1951,Z6954,Z1951,Z1951⟩,(R Z3237 u61 61),(R Z4964 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4989 u96 96) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5716 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1971,(R Z6988 u108 108),Z1971,Z1971⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z271,Z5318,Z271,Z271⟩,⟨(R u71 Z1171 71),Z6008,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z7742,Z2210,Z2210⟩,Z3593⟩,⟨⟨(R u74 Z480 74),(R (R Z5438 u96 96) u115 115),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1404,(R Z6386 u108 108),Z1404,Z1404⟩,Z2429,Z3821⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1726,(R Z6634 u99 99),Z1726,Z1726⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4729 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5221 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1060,(R (R Z5778 u114 114) u127 127),Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z7262,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3357⟩,⟨⟨(R u7 Z311 7),(R Z5345 u96 96),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6072,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2251,(R Z7779 u99 99),Z2251,Z2251⟩,Z3661⟩,⟨⟨Z519,(R (R Z5502 u115 115) u127 127),Z519,Z519⟩,⟨Z1476,Z6440,Z1476,Z1476⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R Z5616 u96 96) u127 127),(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨Z1819,(R Z6690 u108 108),Z1819,Z1819⟩,(R u121 Z2956 121),Z4788⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5243 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5834 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 Z2070 120),Z7531,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3449⟩,⟨⟨(R u7 Z338 7),(R Z5372 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6200,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3715⟩,⟨⟨(R u74 Z575 74),(R (R Z5531 u100 100) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1553,Z6510,Z1553,Z1553⟩,Z2735,(R Z4369 u96 96)⟩,⟨⟨Z884,(R (R (R Z5638 u96 96) u114 114) u115 115),Z884,Z884⟩,⟨Z1888,(R Z6802 u108 108),Z1888,Z1888⟩,(R u57 Z3031 57),(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5287 u115 115),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1132 7),Z5964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z7661,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3545⟩,⟨⟨(R u1 Z404 1),(R Z5414 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,Z6276,Z1374,Z1374⟩,(R u126 Z2388 126),Z3776⟩,⟨⟨Z635,(R Z5565 u127 127),Z635,Z635⟩,⟨(R u64 Z1615 64),Z6572,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u126 Z2818 126),(R (R Z4466 u96 96) u127 127)⟩,⟨⟨Z954,(R Z5672 u100 100),Z954,Z954⟩,⟨Z1920,(R Z6859 u108 108),Z1920,Z1920⟩,(R u126 Z3205 126),(R (R Z4896 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5046 u114 114) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,(R Z5739 u114 114),Z1028,Z1028⟩,⟨Z1977,Z7001,Z1977,Z1977⟩,Z3319⟩,⟨⟨Z289,Z5323,Z289,Z289⟩,⟨Z1177,(R Z6016 u108 108),Z1177,Z1177⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7749 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3609⟩,⟨⟨(R u74 Z484 74),Z5454,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1413,Z6404,Z1413,Z1413⟩,(R (R Z2451 u79 79) u127 127),Z3830⟩,⟨⟨(R u7 Z720 7),(R Z5601 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6642 u99 99),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2941 57),Z4735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z5788 u124 124) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z7278,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R (R Z5350 u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z6080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R (R Z7799 u99 99) u108 108),Z2255,Z2255⟩,Z3675⟩,⟨⟨(R Z540 u79 79),(R Z5511 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1495,Z6460,Z1495,Z1495⟩,(R u121 Z2550 121),Z3881⟩,⟨⟨(R u1 Z823 1),(R (R Z5620 u96 96) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6717,Z1825,Z1825⟩,(R u121 Z2961 121),(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5248 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5849 u127 127),Z1107,Z1107⟩,⟨(R Z2078 u100 100),(R Z7553 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3458⟩,⟨⟨(R u71 Z361 71),(R Z5380 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u74 Z1320 74),Z6216,(R u74 Z1320 74),(R u74 Z1320 74)⟩,Z2332,Z3722⟩,⟨⟨(R u80 (R u74 Z584 74) 80),Z5538,(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1560,(R Z6520 u108 108),Z1560,Z1560⟩,Z2755,(R Z4402 u115 115)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5645 u96 96) u115 115) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,Z6839,Z1897,Z1897⟩,(R u121 Z3060 121),(R Z4842 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5293 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5978,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7688,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3564⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5422,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1388,Z6350,Z1388,Z1388⟩,(R u126 Z2394 126),Z3783⟩,⟨⟨(R Z649 u79 79),(R Z5577 u115 115),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1663 1),(R Z6588 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2839,(R Z4616 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z5680 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z6869,Z1924,Z1924⟩,(R u126 Z3209 126),(R Z4939 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5197,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5752 u124 124) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z7013,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3324⟩,⟨⟨Z295,Z5336,Z295,Z295⟩,⟨(R (R Z1204 u20 20) u56 56),Z6028,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2241 u99 99),(R Z7759 u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3619⟩,⟨⟨(R u74 Z488 74),(R Z5476 u115 115),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1428 84),Z6416,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2459,Z3840⟩,⟨⟨(R u80 Z795 80),(R (R Z5606 u96 96) u124 124),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6658 u108 108),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5233 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R (R Z5805 u114 114) u124 124),Z1075,Z1075⟩,⟨Z2052,(R Z7366 u108 108),Z2052,Z2052⟩,Z3388⟩,⟨⟨(R u71 Z326 71),(R Z5354 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z6092,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,(R Z7850 u108 108),Z2259,Z2259⟩,Z3690⟩,⟨⟨(R Z545 u79 79),(R (R Z5515 u96 96) u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1499,Z6476,Z1499,Z1499⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4200⟩,⟨⟨(R u65 Z847 65),(R (R Z5627 u96 96) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6725,Z1833,Z1833⟩,(R u126 (R u121 Z2997 121) 126),(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5263 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z7627 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3501⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5396 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1336,Z6244,Z1336,Z1336⟩,Z2344,Z3739⟩,⟨⟨Z609,(R Z5549 u124 124),Z609,Z609⟩,⟨Z1577,Z6536,Z1577,Z1577⟩,Z2767,(R Z4416 u124 124)⟩,⟨⟨Z917,(R (R (R Z5652 u96 96) u124 124) u127 127),Z917,Z917⟩,⟨Z1902,(R Z6844 u108 108),Z1902,Z1902⟩,(R (R Z3095 u52 52) u58 58),Z4861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5305 u115 115) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5988,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2171 74),Z7707,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3570⟩,⟨⟨(R u65 Z431 65),Z5427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z6360,Z1392,Z1392⟩,Z2404,Z3789⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5583 u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z6604 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2854 120),(R Z4646 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5691 u100 100) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,(R u64 Z3220 64),(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5206 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R Z5768 u114 114),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z7232,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333⟩,⟨⟨(R u7 Z302 7),(R Z5341 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1212 120),Z6052,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2246,(R Z7772 u108 108),Z2246,Z2246⟩,Z3645⟩,⟨⟨(R u74 Z492 74),(R Z5487 u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1461,Z6426,Z1461,Z1461⟩,(R u80 Z2489 80),Z3860⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),(R Z5610 u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨Z1787,(R Z6674 u108 108),Z1787,Z1787⟩,(R u121 Z2952 121),Z4784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5238 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5816 u124 124) u127 127),Z1082,Z1082⟩,⟨(R Z2056 u56 56),Z7513,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3427⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5363,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),Z6180,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2295,Z3708⟩,⟨⟨Z556,(R (R Z5520 u96 96) u127 127),Z556,Z556⟩,⟨(R u126 Z1544 126),Z6496,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2634 u52 52),(R Z4308 u124 124)⟩,⟨⟨Z859,(R (R Z5633 u96 96) u115 115),Z859,Z859⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,(R u57 Z3021 57),(R Z4829 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5275 u124 124),Z141,Z141⟩,⟨Z1126,(R (R Z5871 u124 124) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z7655,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5407 u114 114) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1349,Z6260,Z1349,Z1349⟩,(R u126 Z2380 126),Z3756⟩,⟨⟨Z621,(R Z5558 u127 127),Z621,Z621⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6552,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u126 Z2806 126),(R Z4456 u96 96)⟩,⟨⟨(R Z942 u20 20),(R Z5665 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1909,(R Z6852 u108 108),Z1909,Z1909⟩,(R u126 Z3197 126),(R Z4875 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5312 u124 124) u127 127),Z267,Z267⟩,⟨(R u71 Z1163 71),Z5998,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z7735,Z2194,Z2194⟩,Z3579⟩,⟨⟨(R u74 Z473 74),(R Z5434 u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1397,(R Z6376 u99 99),Z1397,Z1397⟩,Z2423,Z3806⟩,⟨⟨(R u74 Z683 74),(R (R Z5589 u96 96) u100 100),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1712,(R Z6616 u108 108),Z1712,Z1712⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u84 Z1010 84),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,(R Z6955 u108 108),Z1952,Z1952⟩,(R u64 (R u62 Z3265 62) 64),(R Z4965 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4990 u96 96) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5723 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1974,Z6993,Z1974,Z1974⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z285,Z5319,Z285,Z285⟩,⟨(R u71 Z1172 71),Z6010,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,Z7743,Z2213,Z2213⟩,Z3594⟩,⟨⟨(R u74 Z481 74),(R Z5439 u96 96),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1406,Z6392,Z1406,Z1406⟩,Z2432,Z3823⟩,⟨⟨(R u80 Z693 80),(R Z5598 u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,(R Z6636 u99 99),Z1729,Z1729⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5222 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1062,(R (R Z5781 u115 115) u124 124),Z1062,Z1062⟩,⟨(R u71 Z2013 71),Z7266,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨(R u7 Z314 7),(R (R Z5346 u96 96) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z6074 u99 99),Z1235,Z1235⟩,⟨Z2252,(R Z7787 u108 108),Z2252,Z2252⟩,Z3663⟩,⟨⟨Z522,(R Z5504 u124 124),Z522,Z522⟩,⟨Z1478,Z6448,Z1478,Z1478⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨Z811,(R Z5617 u96 96),Z811,Z811⟩,⟨Z1820,(R Z6692 u108 108),Z1820,Z1820⟩,(R u121 Z2957 121),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5245 u96 96) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5837 u124 124) u127 127),Z1103,Z1103⟩,⟨Z2071,(R Z7539 u99 99),Z2071,Z2071⟩,Z3451⟩,⟨⟨(R u7 Z340 7),Z5373,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z6204,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,(R (R Z2319 u46 46) u61 61),Z3716⟩,⟨⟨(R u80 Z577 80),Z5532,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1554,Z6512,Z1554,Z1554⟩,(R (R Z2740 u54 54) u61 61),(R Z4372 u96 96)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5641 u96 96) u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z6818,Z1893,Z1893⟩,(R u57 Z3032 57),(R (R Z4836 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5288,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1135 7),Z5968,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z7662,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3546⟩,⟨⟨(R u1 Z405 1),(R (R Z5417 u124 124) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,(R Z6280 u108 108),Z1375,Z1375⟩,(R u126 Z2390 126),Z3778⟩,⟨⟨Z644,(R Z5571 u127 127),Z644,Z644⟩,⟨(R u64 Z1624 64),(R Z6576 u99 99),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2825,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R Z969 u115 115),(R Z5673 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1921,Z6862,Z1921,Z1921⟩,(R u126 Z3206 126),(R Z4899 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5053 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5741 u114 114) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z7009 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3320⟩,⟨⟨Z292,(R Z5325 u124 124),Z292,Z292⟩,⟨Z1182,Z6018,Z1182,Z1182⟩,⟨(R Z2238 u108 108),(R (R Z7750 u99 99) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3610⟩,⟨⟨(R u74 Z485 74),Z5456,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1418 u20 20),Z6406,(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R (R Z2452 u79 79) u127 127),Z3833⟩,⟨⟨(R u7 Z722 7),(R (R Z5602 u96 96) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6644 u99 99),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2945 57),(R Z4738 u96 96)⟩⟩,⟨⟨⟨Z35,Z5227,Z35,Z35⟩,⟨Z1072,(R Z5794 u124 124),Z1072,Z1072⟩,⟨(R Z2024 u99 99),(R Z7316 u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R (R Z5351 u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z6084,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,(R Z7808 u108 108),Z2256,Z2256⟩,Z3677⟩,⟨⟨(R Z541 u79 79),(R Z5512 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1496,Z6464,Z1496,Z1496⟩,(R u121 Z2551 121),Z3882⟩,⟨⟨(R u65 Z840 65),(R Z5621 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z6719,Z1827,Z1827⟩,(R u121 Z2962 121),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5253 u100 100) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5852 u124 124) u127 127),Z1108,Z1108⟩,⟨Z2083,(R Z7557 u108 108),Z2083,Z2083⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5381 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u74 Z1322 74),Z6224,(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2334,Z3733⟩,⟨⟨(R u80 Z589 80),(R Z5540 u124 124),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1566,Z6524,Z1566,Z1566⟩,Z2757,Z4405⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5646 u96 96) u115 115) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,Z6840,Z1898,Z1898⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5301 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5980,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z7690 u99 99),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5423,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1389,Z6352,Z1389,Z1389⟩,Z2396,Z3784⟩,⟨⟨(R Z651 u79 79),(R (R Z5579 u115 115) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1672 1),Z6592,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2848 u56 56),(R Z4630 u115 115)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5685 u100 100) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1925,(R Z6874 u108 108),Z1925,Z1925⟩,(R (R u126 Z3210 126) u128 128),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z5754,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z7015,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨Z296,(R Z5338 u124 124),Z296,Z296⟩,⟨(R (R Z1205 u20 20) u56 56),Z6040,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2243,(R Z7769 u99 99),Z2243,Z2243⟩,Z3620⟩,⟨⟨(R u74 Z489 74),(R Z5479 u124 124),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1434 84),Z6420,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u64 Z2462 64),Z3854⟩,⟨⟨(R u80 Z797 80),(R (R Z5607 u96 96) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1773,(R Z6660 u108 108),Z1773,Z1773⟩,(R u121 Z2949 121),Z4776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5234 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5809 u115 115) u124 124),Z1076,Z1076⟩,⟨(R Z2053 u56 56),(R Z7388 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3390⟩,⟨⟨(R u71 Z328 71),(R (R Z5357 u100 100) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z6098,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2260,Z3691⟩,⟨⟨Z546,(R (R Z5516 u96 96) u115 115),Z546,Z546⟩,⟨(R u126 Z1533 126),(R Z6480 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2585 u54 54) u58 58),Z4240⟩,⟨⟨(R u65 Z849 65),(R (R Z5630 u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6726,Z1836,Z1836⟩,(R u126 (R u121 Z2998 121) 126),(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5266 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R Z5864 u115 115) u124 124),Z1123,Z1123⟩,⟨(R u57 Z2097 57),(R Z7639 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R Z5401 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,Z2345,Z3741⟩,⟨⟨Z615,(R Z5550 u127 127),Z615,Z615⟩,⟨Z1579,(R Z6544 u99 99),Z1579,Z1579⟩,Z2769,(R Z4418 u127 127)⟩,⟨⟨Z932,(R (R Z5661 u100 100) u124 124),Z932,Z932⟩,⟨Z1903,Z6848,Z1903,Z1903⟩,(R u126 (R u121 Z3155 121) 126),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5306 u115 115) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5990,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2180 74),(R Z7713 u99 99),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3572⟩,⟨⟨(R u74 Z469 74),(R Z5429 u124 124),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1393,Z6368,Z1393,Z1393⟩,Z2407,Z3801⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R Z5586 u124 124) u127 127),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6608,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2855 120),(R Z4648 u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5692 u100 100) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6950,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 Z3221 64),(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5207 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R Z5772 u124 124),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z7248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R Z5342 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6056,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2247,Z7775,Z2247,Z2247⟩,Z3649⟩,⟨⟨Z493,(R Z5492 u124 124),Z493,Z493⟩,⟨Z1464,Z6428,Z1464,Z1464⟩,(R u80 Z2495 80),Z3861⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z5611 u96 96) u114 114),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1788,(R Z6676 u108 108),Z1788,Z1788⟩,(R u121 Z2953 121),Z4785⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5239 u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,(R Z5821 u124 124),Z1088,Z1088⟩,⟨Z2058,Z7517,Z2058,Z2058⟩,Z3428⟩,⟨⟨Z334,(R Z5367 u114 114),Z334,Z334⟩,⟨(R u121 Z1280 121),Z6184,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2308,Z3710⟩,⟨⟨Z566,(R Z5524 u100 100),Z566,Z566⟩,⟨(R u126 Z1545 126),Z6500,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2635 u52 52),(R Z4310 u127 127)⟩,⟨⟨Z864,(R Z5634 u96 96),Z864,Z864⟩,⟨Z1876,Z6795,Z1876,Z1876⟩,(R u57 Z3022 57),(R Z4830 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5276 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,Z5954,Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z7656 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3521⟩,⟨⟨(R u71 Z370 71),(R (R Z5410 u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z6264,Z1358,Z1358⟩,(R u126 Z2382 126),Z3757⟩,⟨⟨Z623,Z5559,Z623,Z623⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6554 u108 108),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u126 Z2807 126),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z943,(R (R Z5666 u100 100) u114 114),Z943,Z943⟩,⟨Z1911,(R Z6856 u99 99),Z1911,Z1911⟩,(R u126 Z3198 126),(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z268,Z5313,Z268,Z268⟩,⟨(R u71 Z1165 71),Z6000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z7736,Z2196,Z2196⟩,Z3586⟩,⟨⟨(R u74 Z476 74),(R Z5435 u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1398,Z6378,Z1398,Z1398⟩,Z2425,Z3808⟩,⟨⟨(R u74 Z685 74),(R (R Z5591 u96 96) u100 100),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1715,Z6620,Z1715,Z1715⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1954,(R Z6975 u99 99),Z1954,Z1954⟩,(R u64 (R u62 Z3267 62) 64),(R Z4981 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26576 ok26576)
