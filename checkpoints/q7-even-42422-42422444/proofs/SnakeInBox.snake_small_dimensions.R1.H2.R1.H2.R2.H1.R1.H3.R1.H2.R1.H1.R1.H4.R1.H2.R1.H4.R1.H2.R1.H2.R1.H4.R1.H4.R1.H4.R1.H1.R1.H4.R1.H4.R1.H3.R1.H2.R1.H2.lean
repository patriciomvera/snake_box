import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s14033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8191020978444014092300) (lf 90117) (lf 90117)) (lf 98531217785703672605851654) (lf 3457325) (lf 117653516124204)) (node (node (lf 42334217805837) (lf 7305793441184017317910) (lf 42334217805837) (lf 42334217805837)) (lf 123159329751184) (lf 3424615) (lf 6711361590)) (node (node (lf 119857237680266) (lf 8781695121958818873412) (lf 119857237680266) (lf 119857237680266)) (lf 1843297) (lf 117657073008684) (lf 117654858416200)) (node (lf 11476942986) (lf 974899) (lf 119856096428122) (lf 8191020976244990836744))) (node (node (node (lf 1335431) (lf 7231889365801174908940) (lf 1335431) (lf 1335431)) (lf 57729259970569) (lf 3424567) (lf 126450683117612)) (node (node (lf 1695879) (lf 7453250302382673575962) (lf 1695879) (lf 1695879)) (lf 14295916693) (lf 3252619) (lf 117654455762998)) (node (lf 2214846491) (lf 1603338648727339044) (lf 9329115188) (lf 119854821228620)) (node (lf 3959857203) (lf 2023639) (lf 123151745122328) (lf 999873890375434248))) (node (node (node (lf 11074084997) (lf 6272586620770541846548) (lf 11074084997) (lf 11074084997)) (lf 1495239061920104516) (lf 3244363) (lf 6711361588)) (node (node (lf 12013756563) (lf 7674611236765148987428) (lf 12013756563) (lf 12013756563)) (lf 122609976533143) (lf 9060319243) (lf 119852807815226)) (node (lf 11208532131) (lf 131407277777063) (lf 6711361547) (lf 1008926170010091610)) (node (lf 4765294659) (lf 3383707) (lf 123152013983768) (lf 7453250292487068925960))) (node (node (node (lf 1630343) (lf 7674728321559367811092) (lf 1630343) (lf 1630343)) (lf 14966989007) (lf 3359067) (lf 117654858416180)) (node (node (lf 84023517546408279781031942) (lf 8191264189316566958122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 122060489244874) (lf 9329115160) (lf 119852807848008)) (node (lf 10847144912193109417990) (lf 1908967) (lf 123154362794060) (lf 6051162634893771505672)) (node (lf 55530505183301) (lf 3277079) (lf 85768618442780) (lf 8781541966586139164680)))) (node (node (node (node (lf 286731) (lf 6051207673089068548108) (lf 286731) (lf 286731)) (lf 963883583311200390) (lf 3211569) (lf 7114129452)) (node (node (lf 79174300680324) (lf 7674737329858134196246) (lf 79174300680324) (lf 79174300680324)) (lf 6107619411) (lf 3506539) (lf 116553870278710)) (node (lf 18143888236565) (lf 6510223393) (lf 7113900043) (lf 1035947767908483144)) (node (lf 26941055082509) (lf 2023651) (lf 123152013983755) (lf 7231799291609604079624))) (node (node (node (lf 1335443) (lf 8191120057635816423436) (lf 1335443) (lf 1335443)) (lf 1663051) (lf 3473723) (lf 8053932076)) (node (node (lf 14026940553) (lf 882796790993436704) (lf 14026940553) (lf 14026940553)) (lf 47834326425623) (lf 3449251) (lf 119853881704502)) (node (lf 6375596059) (lf 1892455) (lf 119855827861558) (lf 8053882956)) (node (lf 169328347856932) (lf 1958111) (lf 7113965592) (lf 738665108900970504))) (node (node (node (lf 13221601413) (lf 882786895388737556) (lf 13221601413) (lf 13221601413)) (lf 5436465227) (lf 3490125) (lf 117653516124212)) (node (node (lf 29139004497941) (lf 7305793448880598712356) (lf 29139004497941) (lf 29139004497941)) (lf 15034138836) (lf 9328492568) (lf 7114129466)) (node (lf 11476983971) (lf 131407143297191) (lf 116553870278663) (lf 1035951066443448416)) (node (lf 6644359235) (lf 3260681) (lf 8053882904) (lf 1044909887320358920))) (node (node (node (lf 1188989884648439812) (lf 8560181044298291658772) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 16040714443) (lf 3539291) (lf 1035951066443415604)) (node (node (lf 18143619768341) (lf 936856480001851440) (lf 18143619768341) (lf 18143619768341)) (lf 1826911) (lf 85771235967004) (lf 7114162248)) (node (lf 15637733541) (lf 1630361895557480490) (lf 7114162187) (lf 8559919828922833928200)) (node (lf 97926681079912863791333380) (lf 3490073) (lf 85769960849436) (lf 8560289124092278980616)))) (node (node (node (node (lf 548899) (lf 6051225687487578062860) (lf 548899) (lf 548899)) (lf 44535120453701) (lf 3375413) (lf 123151745384492)) (node (node (lf 385035) (lf 84665616826394) (lf 385035) (lf 385035)) (lf 14295916691) (lf 3285391) (lf 6711476278)) (node (lf 1279039888305635348) (lf 1859683) (lf 4832264203) (lf 123152416637000)) (node (lf 7449485359) (lf 2023543) (lf 126450683117579) (lf 693629111553441800))) (node (node (node (lf 1089541) (lf 5682272796012252938260) (lf 1089541) (lf 1089541)) (lf 981897982089117834) (lf 3547567) (lf 123151745204276)) (node (node (lf 1812127763) (lf 891820483057057824) (lf 1812127763) (lf 1812127763)) (lf 12618104422856248672278) (lf 3187075) (lf 126450683117622)) (node (lf 10625756950164884652056) (lf 57731273252903) (lf 9060679734) (lf 1035944469373681748)) (node (lf 65424633159703) (lf 3162371) (lf 123151745237016) (lf 8781388844198808289288))) (node (node (node (lf 1105927) (lf 6272631656766815633428) (lf 1105927) (lf 1105927)) (lf 5302214727) (lf 3375445) (lf 7114129460)) (node (node (lf 117108525670547) (lf 7674728331454972461094) (lf 117108525670547) (lf 117108525670547)) (lf 1794139) (lf 116557292929048) (lf 123152013983802)) (node (lf 29140078338083) (lf 8781695141208057757862) (lf 9060515912) (lf 123153356243040)) (node (lf 15235326147) (lf 3211535) (lf 85765531271196) (lf 7674728314962298044424))) (node (node (node (lf 221195) (lf 891795194289324054) (lf 221195) (lf 221195)) (lf 1712209) (lf 3440993) (lf 7114358836)) (node (node (lf 1261025489527685140) (lf 999910174259494960) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 123710025195735) (lf 9328574508) (lf 1008922871206674504)) (node (lf 1351817) (lf 1958119) (lf 116557561544788) (lf 6051198663690790535176)) (node (lf 116561454579844) (lf 3326241) (lf 8053489708) (lf 6051198665889813790732)))) (node (node (node (node (lf 1204357) (lf 891789696731185164) (lf 1204357) (lf 1204357)) (lf 44535120453641) (lf 3506485) (lf 117655797940268)) (node (node (lf 1187979) (lf 738675004505620506) (lf 1187979) (lf 1187979)) (lf 1744981) (lf 3391859) (lf 7114162230)) (node (lf 10537353364) (lf 15504007363) (lf 6711312395) (lf 126450951569480)) (node (lf 167129056133164) (lf 7986798679) (lf 126450951569419) (lf 765686706262507528))) (node (node (node (lf 2483134469) (lf 7453160227091591118868) (lf 2483134469) (lf 2483134469)) (lf 981897982089117834) (lf 3293511) (lf 8053506100)) (node (node (lf 10403094675) (lf 1071964470836232224) (lf 10403094675) (lf 10403094675)) (lf 16577716439) (lf 3342721) (lf 8053932086)) (node (lf 2617548835) (lf 108203214782563847118798918) (lf 117656804573242) (lf 1008923970986836054)) (node (lf 172627285393434) (lf 3285391) (lf 123151745351704) (lf 8560036922513145774088))) (node (node (node (lf 581639) (lf 765693303735009300) (lf 581639) (lf 581639)) (lf 7449731143) (lf 3490133) (lf 7114162228)) (node (node (lf 30238247673875) (lf 909820588183650346) (lf 30238247673875) (lf 30238247673875)) (lf 1558297154224209946) (lf 9060515864) (lf 126451891093562)) (node (lf 1368103) (lf 66527500755045) (lf 7114129419) (lf 126451891126374)) (node (lf 1613893) (lf 3326223) (lf 963856087936057372) (lf 7453376393276635529224))) (node (node (node (lf 1269899) (lf 738672805482364950) (lf 1269899) (lf 1269899)) (lf 1513254010252525640) (lf 3424613) (lf 8053932084)) (node (node (lf 50031738724379) (lf 8191291225207982391364) (lf 50031738724379) (lf 50031738724379)) (lf 15101321423) (lf 4832198667) (lf 116556286296136)) (node (lf 127554490237064) (lf 16040927441) (lf 117657073172566) (lf 7231790284410349322248)) (node (lf 47834058006599) (lf 3260711) (lf 4832313388) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 155653) (lf 8559955859918876213260) (lf 155653) (lf 155653)) (lf 98531217821735768159698950) (lf 3506477) (lf 119852807815212)) (node (node (lf 9887652997285959254020) (lf 7674728322658879438870) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1728595) (lf 3359083) (lf 7114014774)) (node (node (lf 981870491076804746) (lf 8191291226307494019142) (lf 981870491076804746) (lf 981870491076804746)) (lf 6510338129) (lf 119856096297004) (lf 117655797940296)) (node (lf 26941055131685) (lf 811091) (lf 119856096542810) (lf 8559955857719852957704))) (node (node (node (lf 1597575) (lf 7305676342096147333132) (lf 1597575) (lf 1597575)) (lf 57729796874249) (lf 3359035) (lf 8053882924)) (node (node (lf 113259362467974) (lf 7674611231267590848538) (lf 113259362467974) (lf 113259362467974)) (lf 14295802005) (lf 3375481) (lf 1035945568885194806)) (node (lf 2214846487) (lf 13134550210374361710628) (lf 9328607286) (lf 123152013983820)) (node (lf 3959873587) (lf 16577781975) (lf 8053424152) (lf 1044909887320227848))) (node (node (node (lf 13221568645) (lf 693635709696950292) (lf 13221568645) (lf 13221568645)) (lf 1495239061920104460) (lf 3342667) (lf 7114014772)) (node (node (lf 14161240211) (lf 8191120070829955956772) (lf 14161240211) (lf 14161240211)) (lf 9076798001593970114710) (lf 117656804573195) (lf 123151745351738)) (node (lf 11476967587) (lf 131407143526567) (lf 126450682773515) (lf 1035947767908565082)) (node (lf 5033730115) (lf 3178761) (lf 123152416636952) (lf 882780298319101960))) (node (node (node (lf 40133852209157) (lf 8191237155624174780436) (lf 40133852209157) (lf 40133852209157)) (lf 16040730831) (lf 3440987) (lf 117655797940276)) (node (node (lf 10134634630) (lf 8560199070791429079082) (lf 10134634630) (lf 10134634630)) (lf 122060489244826) (lf 85771235459100) (lf 123151745384520)) (node (lf 15503515811) (lf 61030076604459) (lf 9060515916) (lf 6272523563778688778248)) (node (lf 55531042054213) (lf 3326231) (lf 1008892085149630492) (lf 7674755336560062316552)))) (node (node (node (node (lf 548875) (lf 6272568601973985820684) (lf 548875) (lf 548875)) (lf 1035941177349128326) (lf 3244337) (lf 8053653548)) (node (node (lf 85771571798154) (lf 8191246163922941165590) (lf 85771571798154) (lf 85771571798154)) (lf 6107586579) (lf 3539307) (lf 117653516124214)) (node (lf 18143888236557) (lf 1585320401457250336) (lf 9329115180) (lf 119853881704520)) (node (lf 1351104630041640972) (lf 2023635) (lf 1035951068658057312) (lf 7305586267904576503816))) (node (node (node (lf 1597587) (lf 8560054939110678544396) (lf 1597587) (lf 1597587)) (lf 58829979623499) (lf 3506491) (lf 4832280628)) (node (node (lf 114358941221000) (lf 891803990382395424) (lf 114358941221000) (lf 114358941221000)) (lf 52232641372183) (lf 3473785) (lf 119854821228598)) (node (lf 6375596055) (lf 65428391796839) (lf 123154362794038) (lf 126451891093580)) (node (lf 169328347856916) (lf 16510730462) (lf 8053489688) (lf 7231862342004387381256))) (node (node (node (lf 11074183301) (lf 891794094777696276) (lf 11074183301) (lf 11074183301)) (lf 5436465223) (lf 3539277) (lf 119852807815220)) (node (node (lf 46731190542357) (lf 7674728330355460833316) (lf 46731190542357) (lf 46731190542357)) (lf 1753300) (lf 9328607256) (lf 8053653562)) (node (lf 12013887651) (lf 135805189808295) (lf 116553870278667) (lf 123152416669792)) (node (lf 13356277955) (lf 3293449) (lf 8053932056) (lf 1071931485487235080))) (node (node (node (lf 1188989885655097350) (lf 8781587009179482718228) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 14966972615) (lf 3277151) (lf 123152416636980)) (node (node (lf 13745439023113) (lf 999906875724562480) (lf 13745439023113) (lf 13745439023113)) (lf 105784551419033653416149022) (lf 85771236081692) (lf 8053686344)) (node (lf 1368201) (lf 1957999) (lf 1008922871206674443) (lf 5534689829625983565832)) (node (lf 14228693186) (lf 3440925) (lf 85769960898588) (lf 5534689831825006821388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6272586616372495335436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57729259987013) (lf 3391797) (lf 7114162220)) (node (node (lf 647179) (lf 891797393312579610) (lf 647179) (lf 647179)) (lf 14698602707) (lf 3309935) (lf 126450682888246)) (node (lf 1279038238836817932) (lf 6913040483) (lf 5100699659) (lf 126450683117640)) (node (lf 3154468903) (lf 8121147495) (lf 7114358795) (lf 6272586614173472079880))) (node (node (node (lf 1409359877) (lf 6272568606372032331796) (lf 1409359877) (lf 1409359877)) (lf 113263322349706) (lf 3195205) (lf 6711328820)) (node (node (lf 3422740499) (lf 936856480001851424) (lf 3422740499) (lf 3422740499)) (lf 14967038163) (lf 3219847) (lf 7114358838)) (node (lf 1297089471455674392) (lf 56631493189671) (lf 9329115190) (lf 116556286427220)) (node (lf 1396180759362289702) (lf 3187075) (lf 6711361560) (lf 7231871349203642138632))) (node (node (node (lf 73735) (lf 738671705970737172) (lf 73735) (lf 73735)) (lf 6375989323) (lf 3391829) (lf 8053653556)) (node (node (lf 117108525670533) (lf 8191237165519779430438) (lf 117108525670533) (lf 117108525670533)) (lf 52232909840411) (lf 117656804573208) (lf 123153356161082)) (node (lf 29140078338053) (lf 9076870068535266164902) (lf 6711476235) (lf 126450951569508)) (node (lf 13624729795) (lf 3244303) (lf 85769960456220) (lf 8191237149027105013768))) (node (node (node (lf 352267) (lf 1044917583901622294) (lf 352267) (lf 352267)) (lf 53331750412361) (lf 3514795) (lf 8053882932)) (node (node (lf 1261021641035644936) (lf 7674737355146901635140) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 123710025195727) (lf 3892674571) (lf 116554944118856)) (node (lf 1908901) (lf 1958095) (lf 116557561659476) (lf 6124985639985762959368)) (node (lf 14228693124) (lf 3162407) (lf 4832280620) (lf 6124985642184786214924)))) (node (node (node (node (lf 1335429) (lf 6272631652368769122316) (lf 1335429) (lf 1335429)) (lf 57729259986953) (lf 3522869) (lf 119854821228588)) (node (node (lf 1187975) (lf 765696602269892634) (lf 1187975) (lf 1187975)) (lf 186922681647172) (lf 3424627) (lf 116555346772022)) (node (lf 10537353356) (lf 126459072495778) (lf 9060565044) (lf 126451891093576)) (node (lf 20401496110) (lf 7986798647) (lf 126452897874022) (lf 882780298318970888))) (node (node (node (lf 4630618117) (lf 7674521155976508391444) (lf 4630618117) (lf 4630618117)) (lf 44535388921925) (lf 3342663) (lf 4832313396)) (node (node (lf 10403111059) (lf 936857579513495584) (lf 10403111059) (lf 10403111059)) (lf 14967038103) (lf 9059893259) (lf 5100863546)) (node (lf 2886000675) (lf 108203214782563847118798886) (lf 117657073008698) (lf 1035945568885309526)) (node (lf 172627285327898) (lf 3318163) (lf 6711476248) (lf 765686706665242632))) (node (node (node (lf 1122439) (lf 7453250299084138692628) (lf 1122439) (lf 1122439)) (lf 7449862223) (lf 3539285) (lf 8053686324)) (node (node (lf 30238650343447) (lf 1044928579018031146) (lf 30238650343447) (lf 30238650343447)) (lf 1558295504352788506) (lf 126452897726488) (lf 8053932090)) (node (lf 56628540137507) (lf 57731273498697) (lf 9329000520) (lf 5460866824533992112136)) (node (lf 46734143692867) (lf 3195157) (lf 1008892084880850972) (lf 7674737322161552801800))) (node (node (node (lf 1400971) (lf 7305658333195195957270) (lf 1400971) (lf 1400971)) (lf 1513262256791076936) (lf 3457381) (lf 4832313398)) (node (node (lf 120407060603027) (lf 8560226106682844512324) (lf 120407060603027) (lf 120407060603027)) (lf 14967070935) (lf 5100634123) (lf 981902372551442504)) (node (lf 58827831877675) (lf 1908945) (lf 117656804851798) (lf 7305577260705321746440)) (node (lf 56630151028807) (lf 3309863) (lf 123151745237036) (lf 7305577262904345001996))))) (node (node (node (node (node (lf 286725) (lf 8781316788803793485836) (lf 286725) (lf 286725)) (lf 127008023044291) (lf 3522861) (lf 123151745351724)) (node (node (lf 86321394720901) (lf 8191237156723686408214) (lf 86321394720901) (lf 86321394720901)) (lf 5839167571) (lf 3441003) (lf 8053538870)) (node (node (lf 119857170497674) (lf 8560226107782356140102) (lf 119857170497674) (lf 119857170497674)) (lf 53332689952801) (lf 123151745122315) (lf 1008926169741606984)) (node (lf 26941055131661) (lf 811059) (lf 123152013983751) (lf 8781316786604770230280))) (node (node (node (lf 1204363) (lf 7453250294686092181516) (lf 1204363) (lf 1204363)) (lf 12101532530700077023300) (lf 3391803) (lf 126450951569452)) (node (node (lf 9731940489) (lf 765702099425329184) (lf 9731940489) (lf 9731940489)) (lf 117112082825364) (lf 3408249) (lf 117654858416182)) (node (lf 6375612447) (lf 1603336999258325028) (lf 9060319286) (lf 1035951066443415628)) (node (lf 12013813906) (lf 206716307161192) (lf 5100699672) (lf 1071931485487104008))) (node (node (node (lf 10000375941) (lf 7305604288900155785236) (lf 10000375941) (lf 10000375941)) (lf 1495237412451287052) (lf 3375437) (lf 8053538868)) (node (node (lf 7748434236364146507923) (lf 8560054952304818077732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15101255893) (lf 123154362793995) (lf 6711476282)) (node (lf 12013838499) (lf 127008828350631) (lf 9329115194) (lf 119854821310554)) (node (lf 5033746499) (lf 3211529) (lf 123153356161048) (lf 891787497708060680))) (node (node (node (lf 1188963496369373188) (lf 7674737328758622568468) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 13893198023) (lf 3473755) (lf 119854821228596)) (node (node (lf 117657878806662) (lf 8781559999676346351658) (lf 117657878806662) (lf 117657878806662)) (lf 122060489179290) (lf 85771235573788) (lf 6711509064)) (node (lf 126455045701766) (lf 1630363545429098570) (lf 6711509003) (lf 630578717843881992)) (node (lf 55531042086981) (lf 3408153) (lf 1008892085552283676) (lf 8191291192222633558024)))) (node (node (node (node (lf 286739) (lf 675616913140924428) (lf 286739) (lf 286739)) (lf 1035945575395639430) (lf 3260721) (lf 117653516156972)) (node (node (lf 85771370446980) (lf 8560181045397803286550) (lf 85771370446980) (lf 85771370446980)) (lf 14430150867) (lf 3162479) (lf 119852807815222)) (node (lf 15944730714125) (lf 15101321425) (lf 9328607284) (lf 119854821228616)) (node (lf 3288719403) (lf 1859795) (lf 1035951066443415563) (lf 7674521149379438624776))) (node (node (node (lf 1597603) (lf 8781415867995595816972) (lf 1597603) (lf 1597603)) (lf 99739700883462732043010058) (lf 3522875) (lf 5100716084)) (node (node (lf 1204243) (lf 909820588183601184) (lf 1204243) (lf 1204243)) (lf 65426780905495) (lf 3506553) (lf 123152013983798)) (node (lf 53328528777241) (lf 61029942616135) (lf 9060565046) (lf 963886876543598676)) (node (lf 169328347742228) (lf 991329) (lf 123151745204248) (lf 7305649318299359805448))) (node (node (node (lf 13221666949) (lf 936830091722489876) (lf 13221666949) (lf 13221666949)) (lf 6376005711) (lf 3178833) (lf 123151745351732)) (node (node (lf 46732801155093) (lf 7674737337554715590692) (lf 46732801155093) (lf 46732801155093)) (lf 1835222) (lf 9060286488) (lf 8053686330)) (node (lf 15235113123) (lf 9076870068535266394310) (lf 116557561364552) (lf 123153356193888)) (node (lf 13624713411) (lf 3195149) (lf 1008892084880769052) (lf 7305793433487435923464))) (node (node (node (lf 79174032212100) (lf 8781343815899115896854) (lf 79174032212100) (lf 79174032212100)) (lf 16040714439) (lf 3318163) (lf 123153356161076)) (node (node (lf 18143619768329) (lf 1044942872669356080) (lf 18143619768329) (lf 18143619768329)) (lf 12913153249393756454942) (lf 3490021387) (lf 963886874261880904)) (node (lf 1908903) (lf 13503516619794991923246) (lf 116557293060180) (lf 5682263782215928414216)) (node (lf 116561454579844) (lf 3244321) (lf 4832264236) (lf 5682263784414951669772)))) (node (node (node (node (lf 1106053) (lf 7305604284502109274124) (lf 1106053) (lf 1106053)) (lf 40136939708425) (lf 3424565) (lf 8053686316)) (node (node (lf 647199) (lf 1071941381091754010) (lf 647199) (lf 647199)) (lf 14698569923) (lf 3482023) (lf 7114129462)) (node (lf 1279039888305586188) (lf 7181475939) (lf 117656804573236) (lf 7114358856)) (node (lf 7449468967) (lf 8121147479) (lf 9060679780) (lf 7231817306008113594376))) (node (node (node (lf 2483101701) (lf 7231799298206673846292) (lf 2483101701) (lf 2483101701)) (lf 119860593516682) (lf 3162439) (lf 126450682740788)) (node (node (lf 5570224147) (lf 999906875724562464) (lf 5570224147) (lf 5570224147)) (lf 14430134471) (lf 3416479) (lf 8053882934)) (node (lf 1297089471455658008) (lf 61029808136231) (lf 9060286522) (lf 116556286476372)) (node (lf 1396180759362289686) (lf 3195139) (lf 8053538840) (lf 7305658325498614562824))) (node (node (node (lf 188423) (lf 7231871355800711905300) (lf 188423) (lf 188423)) (lf 7449731147) (lf 3424597) (lf 117653516156980)) (node (node (lf 85771907383428) (lf 8560172046994641551398) (lf 85771907383428) (lf 85771907383428)) (lf 1558297154224275530) (lf 119855827861528) (lf 126450683117626)) (node (lf 55528894341157) (lf 9076870067985174806694) (lf 126450682888203) (lf 126451891093604)) (node (lf 14161633475) (lf 3260687) (lf 85765799723036) (lf 8560172030501967134728))) (node (node (node (lf 614411) (lf 1071939182068498454) (lf 614411) (lf 614411)) (lf 53331750395977) (lf 3375461) (lf 126450951569460)) (node (node (lf 1261025489527668744) (lf 8191246189211708604484) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 15101321435) (lf 9328607276) (lf 1035944469373550664)) (node (lf 15637717129) (lf 1958121) (lf 1035945571099918422) (lf 6272559592575707807752)) (node (lf 1630279) (lf 3211559) (lf 5100716076) (lf 6272559594774731063308)))) (node (node (node (node (lf 1597573) (lf 8560027917512914272268) (lf 1597573) (lf 1597573)) (lf 57729796874309) (lf 3359031) (lf 123152013983788)) (node (node (lf 1695889) (lf 7231889373497756303386) (lf 1695889) (lf 1695889)) (lf 186922681647124) (lf 3473779) (lf 116556286296118)) (node (lf 86321998758028) (lf 57731139018789) (lf 7113965579) (lf 8053932104)) (node (lf 1466419) (lf 7986667575) (lf 9329115242) (lf 891787497707929608))) (node (node (node (lf 4630814725) (lf 8191029990041315360788) (lf 4630814725) (lf 4630814725)) (lf 44535388921869) (lf 3457353) (lf 5100748852)) (node (node (lf 12013723795) (lf 1044943972181000224) (lf 12013723795) (lf 12013723795)) (lf 14430036119) (lf 85770966892555) (lf 116553870278714)) (node (lf 3422871587) (lf 131407277777123) (lf 119856096297018) (lf 117655798054998)) (node (lf 1414162721943142426) (lf 3326211) (lf 7114129432) (lf 7231889363602151653384))) (node (node (node (lf 1237127) (lf 882786895388868628) (lf 1237127) (lf 1237127)) (lf 14027448523) (lf 3359063) (lf 116556286296116)) (node (node (lf 47832447000599) (lf 7453367404769078444074) (lf 47832447000599) (lf 47832447000599)) (lf 12765570287405265141786) (lf 9329000472) (lf 116553870311496)) (node (lf 10846928735012479320070) (lf 66527500755017) (lf 116557292929100) (lf 5682227753418909384712)) (node (lf 55530505150531) (lf 3162391) (lf 85769020948508) (lf 8191246156226359771144))) (node (node (node (lf 1663115) (lf 765694403246637078) (lf 1663115) (lf 1663115)) (lf 15101206735) (lf 3506533) (lf 5100748854)) (node (node (lf 85772310036618) (lf 8781587035567761784900) (lf 85772310036618) (lf 85772310036618)) (lf 14967038159) (lf 116553870049291) (lf 1008923970718318664)) (node (lf 11476942986) (lf 15973810384) (lf 117657073287254) (lf 7453151213295266594824)) (node (lf 56630687899719) (lf 3326247) (lf 5100863532) (lf 7453151215494289850380))))) (node (node (node (node (node (lf 548869) (lf 5682272791614206427148) (lf 548869) (lf 548869)) (lf 127008023109831) (lf 3178801) (lf 6711476268)) (node (node (lf 702640716170477700) (lf 8560172038198548529174) (lf 702640716170477700) (lf 702640716170477700)) (lf 6107603027) (lf 3457387) (lf 5100863542)) (node (node (lf 1286173) (lf 8560289158177139441734) (lf 1286173) (lf 1286173)) (lf 6510338081) (lf 123154631229484) (lf 119853479051336)) (node (lf 24741897609229) (lf 1666396739890462770) (lf 123154362826848) (lf 6272568599774962565128))) (node (node (node (lf 1335435) (lf 7674611223571009454092) (lf 1335435) (lf 1335435)) (lf 12101532530700077006856) (lf 3440955) (lf 126451891093548)) (node (node (lf 14026940557) (lf 891802890870751264) (lf 14026940557) (lf 14026940557)) (lf 1761367) (lf 3424633) (lf 117655797940278)) (node (lf 2080595991) (lf 1603338648727093284) (lf 117656804573238) (lf 126450683117644)) (node (lf 29140480991253) (lf 2023647) (lf 6711312408) (lf 6272631650169745866760))) (node (node (node (lf 11074117765) (lf 765693303332274196) (lf 11074117765) (lf 11074117765)) (lf 1695823) (lf 3457357) (lf 5100863540)) (node (node (lf 1220629) (lf 1044925280483147812) (lf 1220629) (lf 1220629)) (lf 15034138836) (lf 85771235328024) (lf 126450682888250)) (node (lf 15235063971) (lf 135805726941351) (lf 9060319304) (lf 119854821359706)) (node (lf 5570617411) (lf 3227913) (lf 126450683117592) (lf 936823494652854280))) (node (node (node (lf 9740205143286557491204) (lf 8191246162823429537812) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 14966972619) (lf 3490139) (lf 123152013983796)) (node (node (lf 14362534022) (lf 891820483057057840) (lf 14362534022) (lf 14362534022)) (lf 120410617757850) (lf 85770967253020) (lf 126450682921032)) (node (lf 1368229) (lf 1630363545429098538) (lf 126450682920971) (lf 7674476113383164837896)) (node (lf 55530505150469) (lf 3424537) (lf 1035913683048103964) (lf 8560226073697495678984)))) (node (node (node (node (lf 548883) (lf 693631310576697356) (lf 548883) (lf 548883)) (lf 1035945575865442438) (lf 3309873) (lf 119852807847980)) (node (node (lf 253963) (lf 765696601867157530) (lf 253963) (lf 253963)) (lf 14698586323) (lf 3244399) (lf 123151745351734)) (node (lf 18143888187405) (lf 15101313232) (lf 9060286516) (lf 123152013983816)) (node (lf 3288719399) (lf 135255098540210) (lf 123154362990688) (lf 8559964864919107715080))) (node (node (node (lf 7158066364012550996100) (lf 1044912086343614476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 99740291233317385788735498) (lf 3350935) (lf 117653515976756)) (node (node (lf 1543675923) (lf 107756703318048) (lf 1543675923) (lf 1543675923)) (lf 12618104422856248672326) (lf 3539321) (lf 1035951066443415606)) (node (lf 1297054836638056472) (lf 61029942616103) (lf 9329000502) (lf 981901275053113428)) (node (lf 30239992635415) (lf 25770786912) (lf 7113981976) (lf 7674584199774221926408))) (node (node (node (lf 13221798021) (lf 1044916484389994516) (lf 13221798021) (lf 13221798021)) (lf 7449747535) (lf 3244369) (lf 6711476276)) (node (node (lf 83418980732527781374738436) (lf 7305793449980110340134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1835220) (lf 9060319256) (lf 117655797940282)) (node (lf 1351717) (lf 9076870068535266394278) (lf 119856096297032) (lf 1035951066711900256)) (node (lf 14161584323) (lf 3162383) (lf 85769960390684) (lf 7453367386077380771848))) (node (node (node (lf 106507) (lf 765694402843901974) (lf 106507) (lf 106507)) (lf 16040845519) (lf 3342687) (lf 126450683117620)) (node (node (lf 18143619751945) (lf 936857579513495600) (lf 18143619751945) (lf 18143619751945)) (lf 12913148743045081579550) (lf 9328558124) (lf 981901273039798344)) (node (lf 15637733513) (lf 1648378493358686254) (lf 116554944118795) (lf 666607513789169672)) (node (lf 13222035588) (lf 3277089) (lf 123151745187884) (lf 666609712812425228)))) (node (node (node (node (lf 1138821) (lf 765688905285763084) (lf 1138821) (lf 1138821)) (lf 57729796874311) (lf 3473717) (lf 116556286296108)) (node (node (lf 9961593105864873558022) (lf 6272631660065350516762) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 14698569875) (lf 3359091) (lf 8053653558)) (node (lf 86322065875085) (lf 7181492323) (lf 123154362794036) (lf 8053882952)) (node (lf 167129056133164) (lf 8121147447) (lf 9329115236) (lf 7674539163777948139528))) (node (node (node (lf 4630585349) (lf 7305586274501646270484) (lf 4630585349) (lf 4630585349)) (lf 119860392116362) (lf 3227975) (lf 7113982004)) (node (node (lf 10134659219) (lf 1044942872669356064) (lf 10134659219) (lf 10134659219)) (lf 14967038151) (lf 3383707) (lf 126451891093558)) (node (lf 1335331) (lf 65427854647335) (lf 116557561364538) (lf 981902374564741206)) (node (lf 172627285393450) (lf 3252619) (lf 119852807815192) (lf 7674593206973476683784))) (node (node (node (lf 319495) (lf 7674593213570546450452) (lf 319495) (lf 319495)) (lf 6375989319) (lf 3473749) (lf 123151745384500)) (node (node (lf 116558232961156) (lf 7674737338654227218470) (lf 116558232961156) (lf 116558232961156)) (lf 1558297154224275482) (lf 123154362794008) (lf 8053882938)) (node (lf 11074289796) (lf 1908841) (lf 9060565064) (lf 8053932132)) (node (lf 15235375299) (lf 3293455) (lf 954848888547098652) (lf 8781532959386884407304))) (node (node (node (lf 1155211) (lf 6272631657866327261206) (lf 1155211) (lf 1155211)) (lf 12396644407632502292552) (lf 3391845) (lf 126451891093556)) (node (node (lf 1269787) (lf 8560181070686570725444) (lf 1269787) (lf 1269787)) (lf 15101321431) (lf 9060286508) (lf 116555346772040)) (node (lf 1908873) (lf 1958097) (lf 1035945568885194763) (lf 666607514862911496)) (node (lf 56629748359235) (lf 3227943) (lf 123151745204268) (lf 666609713886167052)))) (node (node (node (node (lf 1204359) (lf 6272640659568023879692) (lf 1204359) (lf 1204359)) (lf 44535120437257) (lf 3408183) (lf 123153356161068)) (node (node (lf 1695883) (lf 7305676349792728727578) (lf 1695883) (lf 1695883)) (lf 1531270608053633044) (lf 3506547) (lf 1008923970718318646)) (node (lf 10537304204) (lf 1603338648727339076) (lf 9329000500) (lf 116556286296140)) (node (lf 3691421747) (lf 2023655) (lf 4832198680) (lf 936823494652723208))) (node (node (node (lf 9463472261) (lf 8559964871516177481748) (lf 9463472261) (lf 9463472261)) (lf 42336231399437) (lf 3490121) (lf 123151745237044)) (node (node (lf 14161207443) (lf 1071965570347876384) (lf 14161207443) (lf 14161207443)) (lf 122609976631495) (lf 9060286475) (lf 117653516124218)) (node (lf 6644097059) (lf 131407277777095) (lf 123154631229498) (lf 117655798104150)) (node (lf 1597507) (lf 3514795) (lf 123151745384472) (lf 7305676339897124077576))) (node (node (node (lf 1368199) (lf 7305793440084505690132) (lf 1368199) (lf 1368199)) (lf 14027448519) (lf 3408215) (lf 117654455762996)) (node (node (lf 84023517438318590189256710) (lf 7674755355251759988778) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 122610245001371) (lf 9060679704) (lf 117653516157000)) (node (lf 10847144907794593103878) (lf 66527500738633) (lf 117656804573260) (lf 630578716770140168)) (node (lf 46734412161093) (lf 3227927) (lf 85769960505372) (lf 8560181037701221892104))) (node (node (node (lf 1155085) (lf 7453250300183650320406) (lf 1155085) (lf 1155085)) (lf 15101206673) (lf 3539301) (lf 123151745237046)) (node (node (lf 981870491076804746) (lf 8560289157077627813956) (lf 981870491076804746) (lf 981870491076804746)) (lf 1008928926708973774) (lf 116557561364524) (lf 117654455763016)) (node (lf 1400970) (lf 974947) (lf 1035947767908483083) (lf 7674512142180183867400)) (node (lf 98530627489893313900199942) (lf 3375405) (lf 116553870278700) (lf 7674512144379207122956))))))
set_option maxRecDepth 524288 in
private def p14033 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x94c239497d862a0c922b1c97d0a8e078c2b1497d83ca077c2a8423d847a08ec3fc406780ce07fa4bdc34902c925e603d80a287a701541e9497784b20cb41004975817603924b9c2b704d6083a2b3c2650acd20f641e82b7106d07b616281ec8b230c4c190458d850a0a722bfc29305c515de05c80fc8acf074c10541f3863e11e424241eb83d600740f94469814e0222216c41b03510ffe14782a485bb10bc1ff41bb85ba11a421681ba8aab09fc18742dd8aaa163416e807500de16442b384890892090c138830e85bb01c403a82e905ea0bdc2bf857705120b722a1c405031506ee03880730376150a4b8c1a10379155603a806f0b2212242b38449048609d42aa496f80ea01cc4b5496d84c2166613f80a28b2301d403985910b3225ae18a836892d3015c21c8409125a259e4a1800902bd259603a825508e50c0e100830300d1019e181806692c702ec07e496185260bc4170495f88c2118c16a495d85f2256e1b983aa879b0174051436d86da0f324a3c05d128d255e0af8011040125164a2813092a7072c15b826b041125060d081b6926f0aec073492f843e24ae1e38068925305140ab44b9877a104225bc3a1075502de05b80e2896b24e4032419983320f2a0e8c92f00c9073e0e881cf071d12ce0c6819a89630e8417b83aa895310742084083831e00e40c4806f0105127e02b84b482c3015c0b0449d80ea250224ac18f12ad0eee02c83ba8923048c49b448d8246254a243c24b12b501a6029806880cb014c032406780a6019a0aec05702b9080602c820083ff01640ff420380b2080a06fc05501bd08b603a822c845f01d4117446189521182240c4a909011086254842087cf12a41f34479895211e2239c4b112550ec625883b0886312c4246442d886210b220dc43108351016218840488b311cc22c444988e6112221fc473087d120e24a8486888f1254223443d892a10f223dc49508f50ef625b83bc885f12dc24143af885e0eba237c42f08dd11ae248846a87df12441f743b589660ed2219c4b308650ebe25c83ae870f127c1c34497893a0e1a1dec497070d004e1de8012876b0ed400943b18762004a097c053025d243e030890e811b01dc046408980ee0222484c05f121108ce03e8232846f01f411b416580be05920c0c07b0301082e030820a81c7017407140e780ba039a043c077010d022e03b808a81cb017407240ff80f203fa07ec07901f9040e03c8102841b0184106420f80c2083a104c061041124560e98914894300fc052806c825f04bc0324401892a1002221c42f08850f560c1892882bf015c0af406d80b601b204bc3d5012d10de12f80a287bf098405143cf80a6249a181c435078509e604b8279079d05860b08096846b01f411a42ed86060bb21e9c09707be037a003c097079e0f4c25884a1078610dc033800703fd11b604b83cf07a612c425083c3086e11b40ff423980fa08e2249c05308db001c03443d7866a025c1eb846d09260dba4a0c251128125661248053038a25624adc05312b30864100495784ae0cc44a042798962113413c440f88da103c0cd43d987b2025a4aac097079e12c41e1806892a7014c07680de9283086c029894092570f3c04b43c7878e1284205819a896b24ac0af4499896a12641c34951831e066a1f9c05307e501ae029806a87e700d4032416187e60582206c013012e10341da494f80ba0aec072443b885e10ea1e8c3d1012d04be4a2812e884b12d421243bf877e1162253c4a9094d25361eb809688a712d4229494b834206aa0dcc1a1037125260d081a8928f098c05144238342108a1fbc4a107ed25161f6893989420f1a247c0571271038602a809707be0382211c1a9124606e21dbc4b708450db61fb83b7091e0db249ec191076524e60198064923b0e1c48e84748767025c1e783b307f7101c0cd43f3927a0fda1e6c05707990eee1f983fb07660eec1e184391271250e1e980969283025c1e783d307660edc1e18437127324e40344409894210da1e6c13b02bd020e0418197079a12cc204493f80fa097405143df87be24f625083d28333066449dc3bb081d24e6003820087bb12c41ee493780aa00d4076892780ca025c49383c2926b025c1e783b3080e24ce0c8819a926312c41f94435896210d2206c4b307a1040603c810087730fbc1dc840d033524be1ee84b107850f6e25983da923b12dc24b490b92162474242417f80f605fa496c3bb07f524ae1fd809707760f5a494c197012e101c493c4b1079d041603c81049247248c21143bf877e12b2088c0f90221104e25a8412924b0514017441d896e1072491c4b70821126e143829c88cf03740da446189360e1a22ac4a908a90fa61df83e887830f0423082d48857119c239842a92430a6c16a8451096e118248fc38708c62476254849a9237114422ec4b708b924660d58419077e116414e42c185820e3a20ac1ab07d70fac18dc4a908290b06014802b063505f6142829a828701ec0a1817c818b0b0415f80c4922f01f413281d304710f86030820b074608220a3c49107c1027e04f80a1005d05160a28147071d24560308265041108c603e81cd0461244e12f80610396082a488c05b015201b2118c25d0461243e12f8208921b129423bc4b508ed24261a4890892170c541c340ff818603fa484c14902c9089613a81fd0449) (q (ReplayFast.packedGroup 6 0x16c02f877300ba1dac050876f02460c343bf85710496085c10881c703fa0aa4156813f0646072403a80710efa1db416f85008647016c02f8773031e1dda09fc05b00be1dcc09c813f027a11d42518323074a16520e4c123093d04f609f813d0779071e02d805f0ee601743b58051098615ec0d7805b07521e12007c9430812080c00781c9038e03840d8810c835f0cd40ca89430812080c00781c9038e03840d881af021b0e941de84a28167028404d805b060208b408680b305021dfa059c301021a08b4059805b00c20c0429e87da816714f4116810d01660c2c02f805b0f6e0cd4199430b80b60c2c1eb853d0fce084c3e8430b80b60c2c02d837902e61ec2199c22d021a02cc199836b00c2017c087858c8667016c29e830b82e61eba059c10d045a02cc185847107ce03d42cb40b3829e017c02d80b302f102d602f805b07ae1eca059c10d06f6016c11687e507ae1f440e0803d042602cc049c7c700ba016c3c6812300be1edc09c8093016102ce02d806f00e212ec3b38797025a045c25e40b1831e01441e8894d0a160ed44968337066602cc05a815d077a036425183a509bd024e02f805b0f6e063c02e878d00a2007c04981fb04a2057c3f183f5076a02c43cb82df02090436116805f00ba04341a883d707120d4c10a875d06f62344441813901da0fcc25d83c3126223a40c7849103f6057a3aec3d706f622ca1a9c35300c20dec45d435386f6018402e835311110e261a8822d071208540b9806106f623321c4c10d07ae0d44116838902e60d421c4c37b11950d46139810d06a20e24110875d00c20f5c458475d8442018402e83d7110203b426f835d09b50e26030805d111a22f41a9c0ed0b2d0d4602f821504360d4446a88ff0b1a0cd41d4890086a30f5c086430987ae221a087c35307120d42086c22d0142026c030810d05022192086c22d0046005410a853d03de2182084c1091126043440c4109821e042440a422d859a0c2410f822d00c201742cb875d07ae1d7e44080ed11611d762cb8309045a01742cd80ef01da20f22cdc06100ba21c4075884a8b2f0eb426f430980c208b402d83090f3914de09c850a845b084410c821700b608b42c087d487af0a8c1674273873e14da116c211043209cc13a805b003e16043e982cf045a0f5c082879487af016c02e878900be1ecc0288071024e0ea43eb819507ad08b602d87d3051e0b34153822d05ce11060508023046508b6168805b00be1ecc16f87cf038a08b4220840913020dd43eb458d875a166a2c1c5830ede1d6c085876c8b07160c3af810d0f21160e08781090eb91606011801503dd15f6030805b0f06085c3bd4303802200141814579911a03b445e457180c215c410c821f10bd15c6030805b081b1dec108877881b3036c06c840c8a7f008c00a81f0897312e40d4442d885a164229ec0a101360a0229dc0ed01de20ea29bc06100be0dc41a94533819a143422dc45b1295148e26d84cd03fa134a286c0cd0b19142e0c7849e87770eec0af42bd857a0392283c19502bd140e136820a8a03073411c44ff80aa04ac4a641d783ae0e3a27ac33506db0d8c1b644f189061192277c42f082113a61b884e5873e0eaa271c315063d0b8614982e10ace0b0a270c1e106be0c7a26ec11b02320114044424186b60c4c18f82410997112423e41f3862a07cc1b244c9862a11d42178364898f012404644a9862a0c84216c42d08fd01de1c3802788b20a6a00bc985004e01dc25484f109de13240d1801709fe131c2cb40178a16138428184ef099201e42718017019203e441880dd0a020eb41628506898f01f403c8283050e0b9c28144b588f6105a254c07709e910660cf80c903550a760cf81aa802f009400b80d480ef009c4c280770a460e5c03e8025002e01ec265850d033e142c06a84e5019206ac208841908ba11641d6853f053a14dc270853d058a14ec06e8289056220cc41c82d30af90a7603e829d0b1a0a1c29d89610a7901de2858076819725941fd4077930a01dc065817b09d1032e2638025002e035404c807b0196211c41980ed00da1dd2065c4c70132005c03d80cb10de03ac0368798819703a4077806d0f0d01de012801701aa261403b80790a6605ec065857d0b02201c40780e909b9032e012801701aa14cc0bd84b500fa01e425482e705ca13842bc828305d215c429780cb09b912d6012801701aa14cc0bd84b48b03061408788908afb01dc03c87ed030a210a2b9c3150641151603e807905ea0b92299c07b0b0214cc085810d108d14ce2c0807700f61fd40848816896b12d427444eb84560b52270c07d00f2261a233c39d08cd009e2a280270a1613ac07c85830a6601f403c84a905ca0b9c2be82e905060a3c2b984e101970e7406e80cb0562246c14e4899862a05ec44bc22b06d120461438597819a2462290c1ab08b7106c22d450b80ee01e408d40278a42009c285881102aa165a408c07700f601e44088897030a2262013c017004e055a4c3c28f05cd261601280e2867b0cf41c7498382f606f41b3888f890610a2420c47b063d160603b807b00f2204c447810f108112d607c858087db12d41f644a980fa01e41c1c29305cd06d61cb81a3035612a40da437f809202220a6c37f07060aba0a5c14b029a0e3a1d8c05702720ec24c0c255038a0cd4101497f80ea) (ReplayFast.packedGroup 6 0xba4030805d03250536030805b01671e6c3cf82110f3900860318581001e018402d80210f3a016c01cc79b00b6084c0f687a2804306c40318581001e018402d80390f9a00840f687de8043016c030821d0fb6018402d802106ee11043e281810fc21f640c787bf04b60cbc1b640398b02018c00781b105d2018402f830f029a0b1401c81c706ae0cc4155857506ee043a01cc00f05d20c3c059815100c6016c01c876882a307b4007414d8b02018c02d8151029a1de2070c05d00b61e24058c2110f1900ee02d85710efd00e6037858100c606c40078125038e095c02d803b0faa05cc3d587c3027200e428581f7016100ee037800f0b02018c0d88125038e0aac12b805b00a2070401d817902e61f240c783d9016210ec070417980be016c0bc81ed85d207261bd830e838f017402d87890422084c3c6837b0f1d06c6031858100c2017c02d87b50f66084410987b706f61ee20cec0ed02b72514032406382b6088410f8063033a0184432837b10d106be1e18064833b056c01b8221043e018c007806100ba007c00a819d111a2414095853d060222f4076806507920fbc098810701a90676007837b05d2018402e830f03270b3c0c982cc82b7018c2c0800f02b60674174830e833b0184479805d110203cc18280ed09ad056e030858100c6017444088b101da056c26f819786be13620adc58100c601841bd88f6827b0bac23783e280c7056c09e806306c2148a031c581042a08640ad805d00c60dec4414063827a056c10d8219042a003c12b858100be04ac15580ed098615ec0b9819711a2232c474813900c5065e02f805106f222a40d788b8827b086410a8581001e0a9c09e825700be01740288861106a215409580b3109221743fc80ed00de03d209ec00f05d2018402e813d059e064e15083a1058504f600f80150279018e03181f70a15056e10d8215001e095c2c0805f00ba014444388d502560aac45b80ed097603d44764063831e086c02880f51286018c20480b101c3080c006815b01c1054e1df829a81eb063c23983d30786000c03240d98276127a05ac4b5064d02ce00a846881270fdc0af400f8126003c030805b0046005405980d9061a1f741bd87e9042602d206cc0b3001e016c011801501b203d43f28211016b02d43e940f5801e02cc06c80f5032e08440a9805f00b6008c00a80b50f65054e125805b02a61f540ce87bd03260dd422087d709ea1f3a0cec0210301065e04982f50166016c007809302a20a8c3e882c500ba1e340cb805b0142008c11c87e30136005411f80890ecd065e267855f01ba14920a6c5630aba07842b640f580b6008c00a8217042602d43e840d98166003c030805b004600543ed80d9043a02d43e640d981ea0364059805b00c201743c5814d09be0374298414d872a0e94251845d055e0a2426a80dd0a5103d6049800f003e005407a857b027b0b1406b40f58166016c03080930fba017c3da805d0f1603d40d883a5094a104c17b8515129614e207ac2f70a4d0366059805b00c2024c17a87dc8167024c007806100ba02cc10f8221042a054416280d91206222445d80ed09be134c1ca83a509461174157828905ea135206cc061061a0dec48340b3801e024c06c830d01ea02cc0a882c50546134c26f83950976018402f805d029a23cc44188d1043607f40fc82a911f60e94251813d039206541ba88fc829b0e5410c8223074a1294251847708ba053418f84d882a3007c00a80d681eb01840118015016a03ce458821911650366011801501b202d445a40d980c2007c00a80d911ea0a8c06b40d98166017c02e82190436036407982c50546134c25d84df110a234c0fe81f9072a0aa41d284a3027a07240c788ea81e714fc1bd88fe81b3054c47c40b38046005405980b5854607c2059c06100ba02cc10c875e816703cc186888501da22d2049c00f016603640a8858b0126086410a858f06ba01741eb84d7016a0dec079c88301da22ca05ac3d700ba0c2407688b6812702cc06c81510b16163c1ae800f00b6024c1eb87d5042214f43f340938166163c0a8858b06ba0e4c1d284ad07d20364262800f00be016c1eb84d701e603d405a821101260dec3db4093842207ec0fb805b066a0c2c01e819706f2024c3f241978272048c02d80b10f95024e02d8379012502d62c5805b016a1f4c19a83a90fad05461b0827281b302cc2c7815106ae03620a8c1510166161c26b806100ba15e42c783610b160e4c18983a5094a11dc270856082a30544059806100b61f342c381e10ac1054e151853e82a30f5c007c06100460054007815110ca07bc2b8415180c2003c433813f861a14f206cc35d04e6162a007c00f0166036429e821900ba20ec26b80ed1099036600782150436086402e80d9027e0c34426853b00be215c02e883b09a612ec26f81fd05520ab40fc83a5094604f40e48195075221aa09fc58110c50366011801501b207b443140d9858a0c3429f8860801f04fc02d878101660a9c02d8023002a0acc15c800f061a1dfc0f68570801f016c02e876b00a2131426b858f0a7a1dfc2be824b042e0c8c0ce894d1276003c0fb877702e61dc42628051032e14ac28b815102a60362007c4c5001e162a0cec05d00b61dac091876e801f016c191805f0ee601743b58051035e003c3c2819d067904fe02d8781059a))) (q (ReplayFast.packedGroup 6 0x12e2158c4b512f906c60f281b0843b0f0423a41ab835608741584309887e11f20ecc1d906490c1e18a83668607055425442f188260f92097c29f025e138a16ec15505930d6c2c842c382aa071a15cc12f064d0ace0f28026855f067c1cc828500ed0ab61338234823b012408e42a9801e155a0eac0cd03a90a6e133823285330dac1d54273801e1332120c00f0a1d08b61cb83950c5d089e1ca83970d3d0876209845e83f7073411b4113833e032420a811283f324341d241f7809e012e02582a4804f138c013847c83db0a1c0f4c2850e6d076e0cf839b0779075e1c9863483ab148428641d1848a132c2714047808e02320e3c19f035107060ea81d68363078c371419787160b8a0c9c35706f9062e00784e682a309d4033414d83ca05f209fc94b0356067c340413d885606f206bc02b003a035a098c923128104be22c847c822f25c44918948819f11842428368815f078c0be40a588c21212048c35d0e9101be02781ee80cf0784120401b8036019c037807500e605fc412408f846a08cc14781cd0549019e03380910036002c004800100de01cc0bf808f04ba09a41328827105a208c057881b014a1d8c10c8069078610d44988977004220ac0b4881e815f01bc03988271052205c18783050a0a05542c4408f803601cc0378067015e05fc03a8233005a00740e681d302ae2084411881b011e09c41bd82431056111418e83b703161502047c06f00e6023c41340a582ea0df2047c2110aa6055427c408b82ee0df201fc33500c5006e0338091003600fc053830f014a01d4037807302fe238446f88ad060a14140678588807f0224022803f0116041c000808f00ea01cc0a888e10f82216c45680ef00ca0f241f783070261006e0338091003602740538235046600b400e81cd03aa0b8c097808d022e0a9403381570279006e1bf808900360074023814d046609740c0813d815e01cc09e813f1186230418788a5060a16240f2856a827f04fc2a981df0add04fe0aa813e827b01d40378245088a112c1db8405031604f2052c0af00ea01bc03980a4831701c40398970829b007402283ff046d04be04e8181005a08ca052c5090b2605540c58403089209140f08558812305340bf807300ea01bc4128001012223640c980a7014a237c45687c1025e131c49788dc825f01d40398071114201bc4128001011e041c08b812f10b5064e037807300ea209403888a10002023c0458089020e045c01f88ad10b61f04097c0ef025d054e130897882a3022400d8180829b0004048807100de01cc1338233046a00b400e81cd03a60b7c0c08813113a227c0448469014a228c44d8793042224aa09fc1e509f904f603780730a8213cc070c155031502be0578564819f25bc0aa8543091502be037807309f605542b4818b05ba25ba033c51d0a3225bc244844900ea01bc289824509da01cc245840500ce0c740c540678a3214744b7848508f20c54289831f03c21442003c0070002002c03340a1814e022a031c3030775014617d857e80870a3c171403d8396243a01cc149030100ce01e821d063a07a2011c04300d9008619a8506801f003c01080230066085410d805d0b020dec4434033801e00842c081c68047003c0108023002a07bc02e80e1042a0864441400f804201842c08039042a00cc07980210072085410c85810066017c468800f01d601440a888e88067028404d8281001e00e407584bb004208540198581015e017c028830d027a048c03188d302a2054a031c301001e00e407580210436085405782570556018c06783e309a211bc26f82eb027e064a09ec05f00a222d4454812b04ae0aac07a88ae80731604007802100b604f40748197029a0c3401c87a0829b003c2c0813d01d2053209ec581001e04f40cbc2cd059e031c14682a4827b137c2c08021001e031c030805f027a148c16582a507160e341b88354827b16040cb800f015e008416284d10326129422981b10422092c0ad82a70602016c26a82f10fa604ac09e80628363065c0c984ab087a0b14268822703be133a0cec2f7061d064e2cb83a509ae0e4c1ca84db09a605e617b84e882b70a1c14d41538b02074403188ea82a3048c057848f031e0f0c49c83dd126212340fe81f912cd04fe1438152819f0b14269406382560aac06f4021801e018409f8021003e033c0838179001e008409f8063019f018402e8871015e031c2cd805f1156123c1e183c507b600cc06782990a7e22c411081df03b622f40b988a709820ec209fc00f0042018402f805d01de04fc0c9815b024621ec4448151091e0f241f7813482b7008400780ef0066018402f805d02b6235c44480af033a123a0adc021001e03bc019815b02a30c040a8419d833a0f0c1e2830107ba0f6c24680cf054e0a641644193801e041c00f80fd020e018404d8015010e042209fc193024601740308125027e222a0c9c0a101360a04010800f01de00cc1f683010042003c0778061003e04c4083806302f303f40844063820e018a0a8c3050459018e04d8015010d008602d8061001e01743c5802101d21e72010c05b00c200843ed84cf0b0211043e6823b0fb1008602d806100ba1e2c007879d01d20dec26f806100b61f7c1ae827309b5003e050809b00420a04007403b8662063c4b4820300160044285400f8b02018c01d8021001e) (q (ReplayFast.packedGroup 6 0xbac1a3806d0ffe025c3f5812700e200243fd805505d6007c012834104c6200c051833f078611cc05ec25708d101b63fb80970fd6049c03880090ff60154175824b0765002604b87eb00aa0bac05e806d00121fcc1a48805018a1fb40388127129a24ec49987f6818b030406183448013025c3f580090127048c3f740098fee0bac03680bd065204dc0cd80090126102a04ac16b0fe501b604a875b0fde02f419480970fd60064036816b02e202a412d87f70fe61fc43ff80331009025604b87eb091e025412380bd0652025c3f582eb015a00ac10482a701be051c1c587f3069202fe12d8804817b00ac10580970fd60bac0568019013a091c135826510021ff40958075017a0f4c036848f0eb502f601582a70419010619a85370fe205d402087fe81771fcc17580290179025e04b87fd030200ac11940978386201405f87f301761fb4175802904aa025c3fd83350fde048405ec0d90889025e0c0802b0412070c4028255017e1fcc02b80bb0fda01c405e82eb054e0314400812905a6025c23582ee8387060405f87f300ae02ec3f682eb00560ea4400812904661ff44bf8406830302fc3f981810fea091c02b80bb0fda01c4175822f0ff609ac132826d10021ff4402812905a60d8c1ec8443038508be1a587ff017e1fcc0c087f5048e015c05d87ed00e20bac117880504de09a440087fd02520b4c04b846b05d908be09d824701761fb4175801900420cd41fe80d9087604a41178801038a099c3fe434b83021fd4123809d017e1fcc05d87ed05d6009412f894704c21fec4028801066a04a406c422f813a121c036875a8387091c0158019045e070c0f787f8830300a40c040bf817e02f4014816507ea1fec1a2c34506960e3a1fac0bf017a00a40b280bb0fda0bac0df8347900a096402c80710fde1fdc0908934868724ec499433f8ffe02a43f7875b01da086c0354125843204943ad42eb8052060422f41bf86860d1a019c18f024604e40af83f507f224b4219846b0066200412684ff060a01d43fe8915122e0a9c16882ea806709b415b8973011a254c104833f0ffa1fe40df80331005124e0bb880287ab01cc1ea414b82960602248c9331009122e0b487f0841f1fec194820e880f101c245425b84b2096c12a87fb086310c4400448f81da1fba245c19b0fed11f60308471802e028a234c3a91001117e3fa818d0fed05be0b787f70856200a0c9c26d0325117607680e30fd506660c681830331113615382ab08a50036006815e8897063c3fb427787522012092c075042e200c3fb844b0fde092c02c812508e609da225c18f089509de10b88030fee101c0b789510fe5008e0c7824b00b20274137826910021ff403a87ef024a0c14239844d04ee084401187f884ef092c13b80230479114e07287ea80fb095c03e8800889705bc3f940d980e6036212ec1250246048440087eb0fda0aec4ba419580e601d43fa87fd04ba25e2020c041122105d62158803032a05d43ad4195832a086401f437986f2200a03ec25104961ff43ff807d077504de0c7849f026e04ec222c1810fe911063f681210fdd10fe400843d824a1fba218c08d0ff910ae499832d0322092c1b7c40708620dba207c7f7032208642158803081e10d621c83cb092625da215c191043200fc3f981690fe200d44954415882a061c0c1880c882b20240c28878880b18c42fb81550d59100e06080fc87df0c54185c39706150fb60c3818510a50fa618b810b8512076a084c109021506960d283e90ec2060c3b243e9830a061c3d441a58ec61e9c0c487ba805b00b401581a487cf0bec25b4385870a06a218fc91d063d0f9617e895a853308ac14c41bd834205ec0de408d856e2452022c04501190db62e285c10b860c542df85a106da109c23c84e10b710db62d685b103460db20ccc19907e50876143831503ca0c7c115821c87c70a2427542018662080201fc259007d0f7e0f0831e82171fec425810b10890f6e1cb83950d150f5e07e83d180320f121e4c36106f90f1601581ee839f00b401581a5039d08064b482010017002c008849e839b073414d43c185ea0b8a027c04f02ad0efe1d083ab05f6099c11c423b80a62552019c23b00650eee054805b07bd06e607b81b8876b03ac07487a2876306841de438b87f20f24032800502bd0d56020892485af0ec41c486a90d721a0c1da869b058a0c3c35282e90d2a0eec2318289072a0b5c07b80f90bba046406386371296106c1c5835487770e54253838b07490ed61d883b5033a1a921dac3b50b5e0eec286863687771ae41ca8459095a1ae41d883a903260e921dac30f076309f4297852d0b310e2e1af86b2822304441f5894a87130bd41874347868e0e3a1bfc28f052204121bbc41b06ab12bc1d2429780fa0d5207dc0fb052d0db60bd81b686cb02ec071411782f6045a1aac1cd005d0d4e1a985f0863b1f1c474821511dd07a618e81e90e5d0d4e322817b0cf10a06130828081eb015c07a400780b2001a14bc29705c502d605a81a886a3220c3c4821911010cf618a84e0866f003c27b4333862a0d92197c1e5065d009e1428026865f078c375432383ca0c8a013c1e306b6009a191c1e30dc10c7614382890e590ac615881a885b30eb433c429986ca13c416c41d985d20a620d6c479063606b40d480c7070a0764152430b833e) (ReplayFast.packedGroup 6 0x3c4178829c80130c64102834c800f00ac00e80d48007000c417881d030620aa002c35f064d000e00188db030e231a001c189030a2312000c0030fe600043fb818d0071000e2258001800200cc00287fd0fde001c3fd80230fd61d6c00487f300060f0c1ee8931122a159c1538329001a1232002c25504a60012001c7ef00121fcc01187eb00661d6c076800b0156000400387fb00ca004400187f9122600f419482a70716051c24640098002001c3fd80090fe205044bd80be8013008c3f580330eb603b43fb83f300120f2c49d87f70002001c3fd89090921001e12c8257000b11a4402400180461fac019875b091e008c3f5809300021fcc02080330eb6014c4938031006e00d43fc80070fe10006019875b00461fac24787f7078e00cc3ad8065004200043fb80230fd6002c04e80330eb6014c2398943124e03d41e183f7000a0a9c035815f03fa083a003c1410016026c04c80330eb6001c0b28329005e0a5c0e587fd02d21fec24e8802802300cc3ad803700661d6c003805700c9002e00587fb00220094135843e804b002c23e87fa802300943fa800b0ff601844bc80330eb6014c3fb80110fe6063c00587fb04ca1ff4135880112fe0fea012c0290ffe009400587fb0fee00443f9818f00661d6c029807301b2250c194893900761fe40e58503127a201201dc037043e01a2014c00b0ff60184014402580161fec03080251002093412987ff127e1ff2012c25b04ed002e005802184ba1fba005c007004a002c15380e48017009402e800b04a200ec3fe400b80421ffc3fb80110fe6063c005805506620de4402403b804224fc3ff402580421ffc3fb80110fe6063c019875b004a0ca401f880506f202f401d403f804a0ca4019875b0fee00443f987eb00421ffc0c7803f04b2015400780d905561fd40a98800804b1fac3fb80110fe6063c019875b00a60094402833504b201540dd849f02c211cc00280dd035d009601087ff0fee00443f980330eb60de419881bb092a11a2010c1f50fee00443f9818f00661d6c0108219049600943fa807b014601743f58093097e014c2398943047611b41e183f7000a01ac06e815c804b00443fb81f50042009404987eb079a01e4220402580221fcc09d8073049600cc3ad82190fee063c029800708e6250c23683c307ee0a9c035815d01ba114a008c05f00221ffc49f87fd00b200943fd405980221ffc02f802984be11c2012c0110ffe017c012880104c211c2012c0110ffe1fdc019875b004a086c1bc8805087a0644019875b00a6032a012c25100ea00443ff805f0fee00cc3ad802510060de44028191087a08ec01a848a804b1fdc019875b002e028c1318805068610d2008c05f0fee05b440180170146004401287fb085600a40b2401180661d6c40187f7000e016c3fd834904d60994103880510021ff40b180e500b2004202dc32900661d6c3fb842b100a09a43fe8959087224ec259803880b304ac3f5405788ba1fba01dc21b00c500ce3fb801700b600cc3ff80a9086e1fec01d87eb00661ffc05481771006005c4a38805065a064412c836f033500ee01987ff015205dc40187ef00b6048c0b8816b0fe21fcc09c8331032a01f42854033812a05dc401800700661fac01d8057057a1fea02bc18f0496085c198827b089e10241fb89568067063c0bb88030fde048c01987fb0496085c10040338fde048c0c7805700660ecc124824d086100ce03a87fd04ca074c3f7801700b6001c04689150ace0f8415a832906aa1fc401984e480771fbc0038305129e2002011c00701c500863fd87f300761fc409c8023100a00841fb840b126500ee0c78059048e001c0ba880504d209bc3fe880100ea0714092843d1286102422681fe8047063c13487fd04de20040928075048e008c3ad8035087a08ea014c80504de200402c8247028205243f887f5031a10f41ea402584e2064a008c22300a601d40c8824704f208ec11e80310396027a004c1990fe9001e01580090ff600443f68007048e095c1288801004a1ff2003c0970fd6024c00387f300121fec01d88010052001c05d4029866a09da003c0110fda030c060802900de001c036875b0012103c3fd406f900a06fc0b2406d801205bc3fd402585be08e2003c03b100200443f680970fd60bac015801f004a1ffc13087ef0146048c054875b01da001c153830d05fe0b7c3fe8075079e00dc01a87f900de1fc2003c03b100200443f680090ff6025c3f582eb015a0f4c0038075042a1ff43fc82df046100ee00887ed05d200a401d87f302ca030c06081bf09c90106039803980721fd201dc7f7012e1fac09580090ff60aac020875b0076124a02ac33500150106014804100e61112020c0970fd60bac09580090ff60aac056848f07a5002e4b4800b040500460088805012e1fac093807100121fec02a82eb00820f6421d806d04d209bc13187fd10021ffc0e282ab024a07fa036c0970fd6049c175807100aa01041ec846f002220141d4880100121fec04b87eb0556049c01582ef05a20b4c11c87fc808300444028009017a1fea008c0090ff6096403687f3066a025c3f5812700e20154175894d07b224b421d80c50fee0104010875b0022001410180dd124d031600487fb04b2025c3f5812705d601c403687f3066a0582036c06d00520592036c0090ff6)))) (q (q (ReplayFast.packedGroup 6 0x3e007807d075a0d7c1ab86670c3a0dc427486d100d60df44a08281084e029c18d811f018e04fa03ec00f00f900be147804305ce0bcc017400f802e0d5c1b884e9001e0df203ec3ad06be199c35685e30c3a067c03586d1036e109c2e0831b083101e617d82e080ef0d7c04840198032022203ac04304ce01ba038c3ff07ae010a037c28f007602e4173405d871a0afc1a640498346037423381b5083e031c043402f80ba0a6a009c0130c161b2c38b86eb0e3a194c03b817b128200ae18a8427085211e42008483064a038411f8368801b03fc081800d007d004e017802b0092004c03a83ad0c0a1c14326806f02aa0a3c07b81ad05ce1214114809b0e2101be302864d02aa108a017c049005600bc03783ad0c0a1c44371864d113213bc161402f80ea00ae00982c500920254038802f034200ac30185b70df61a341618411083a119a015c1a107b600ac0aa80790586105c2088483083a01f418a889906160a2436f407d8b7a119c38040798d161a1c34a828912162262015c1a107b6167c30086090be60a2418a802b083e119a017c6490bda191c325802f0c560a2444c831500fa1212038c6bf0bf21b0431d86c90cf60a240aa83ee809301e432786c50092178430385bb0192252c20883b700260b1437f81a10dca1c540bd81bd014603dc04f87068093004c16286ff072a1b1432781a1012a1b9438386070b760a2438a817b0456033c18b871309d20ba40248691018e01c2051c22b051203e409e82da813f0a3c1e0409b82f625aa04cc0ab0079024e00b803c811b041408d4083839e07ba038c39d00e101de03b8652809301241bf811880ef05543054049854a047c08c8049078a0412007c00f12d900f600780a28027004c01e86f90132003c2a6808c807b004c041807705f613a401e408d81260e22041c01300ee01ee1d082fb09d203ec07182e080ef004c04a808300f601dc381871d011a1a5c142831508b2068c1ce838680ef0eb40d886fd0e221a3c1138285062a068c03b407b80f6025600782f50a8a0c3c049c27f04fa028a046c6eb029a1c0a01ec3a10079021e21281b90231020e00986cb00ea0bd4274806480df0eb43474031819a0152009c0130dc21bac35d86dd0dca0a1c037808709d20ba43748687062a0e5c4af831508c2109c0418030810f01bc14386e50dd61b9c189835907260432041c363036d01be0d1868680631184242830702f617f2009c00f03d6023404a801306e213a415680310e16153c377870d06461a3418a81a3072e01bc1ab837d075a25b4382406f875a0c7c382828502f21bea018c4e905d200c437b86f90d1208ac18a81a3072e257c14486ed02f20262018c4e905d20a1c018871d04560b542328483012500c614381e509d20ba41b8803106ae005c0bf806f04560c5416a88dd08c605ec2f9807d83460e5c230406f801e0df41d6896d0e2100c6007837109d20e7c03e855b075a1c444b683c88027003c04a80130a9e1bbc38683230e1200c41d686fb0e0a00e405182f70aa9004e04a809f0dee1be437a83590726004c34481a301360c542308485113217fa009c6f7062a08ac2a4854b06d60dcc0478333046a07740f38485091211e424084490b220ce419d8139010e0a241458013087607fc037825704860a6407c8083075223c204fc287013e1c7438d8315015202b419586970c16068c0528898815b0c541158333090a1a5c0d1839b08c102a618a828703ca138c03e847507220ef40d18696813f0a1c0f2809f06b21c6418a869303460e5c03b409f850e0acc0f2871906260e4c18f81a30d29026e14486ed096202661d686f0812b1c1c3798717050e1c5411580950e260e7c1b884e905d21a4416a81a3072e118c253842108c20c4404b8357069e05640d94097872e0e9204ac22b050e1c5c18b83930d22068c24b848306d205ec30340939132182a047c22b03e5023636286bd0d821b2c0f282870d9208ac04686c709d20ba4490408d83ca00c41ac86bf074201f2043c46103461a2203ec22b03ca08740ec81f280f71c5c03cc3ad0e1d01d61d686c280e71be4197871680cb0b2c1d0857f06ca0b8200fc21511a1005610a88ba801f026c00f8015001e0904139807500ca035419b82a90aa213740aa80f7022e14d2032c00f00e6139c04d80150a8e021c032833680e7026c00a807280eb026c00a80c70192062c039c089023d01c606e819f035501be12581fe809b013408e406d83460684318406b8e9605ec3684069849e24f2032c0810001018e09685de80c3018443a812110d9018609381231129017e1f6800080bb001c047405b85ea13a202cc35b06260f7a02bc3771295015622d849a80a7213c1da88728083100c16080fc807f0f44152403d85c20aec4b1857e807703f417340098746002201cc3a107c900c61898359006100de1848224806700cc16c866a806300c40be40358346119a019c679005f19c432c8651005e13a433a831309c211ec255839306be0e92018c84108ad00be17b86610a36147c1d4896d0c6e190c1be81a3073a0d5c33c83a50946107423385a880430a8c010401d803a1054405400b825a0374005402b83461262014c15508ee104c1c28320804b068405a402386b210b2010c04d01ae07c200ec07f082a21dc0c4887c80230d9c44781b6801b02e4081400b8192) (q (ReplayFast.packedGroup 6 0x1704115806b10fe238c46c80db06ea0dec472801b11bd01160168236807b003c014800500b60e441d0839f075a0e9402f87410d5a1d2c39c874907d2128a014c003000a016c0468007010a029c187819d074e022400783a50596013425284a30106104c20e82a5018e04fc036863300d21902001c00300ca00a41d4800c8053000c00b830f04fa09fc01e40038006003c00280770089000e1b8800300ca0032001c39f00ca0b34274837100ba000c0a28029059d01961ba837b00ca000a02dc05b05f60254166405b80fa03dc0078005012a0eb402d86ad0c3a1d2c0278397015e06f203ec2e300fa0b9414a8269046501a601a865e8037006c0344079812a1d32026c2910542041408c404b809a168c2e485cb00ae012a03ac94909de2262037c0330cb6174c3328645010e17c2036c04b12960132021c04300f1005600a80b9043e02ea032c17306f901362d980050b6900c6018804c80330d6c00c405f8cda016e002866680af05540bd81311291013e36980050da1013645e88b7042a1e8a012c0810049012e2d380050b55012604d84b6804b032420c812d004900ae313872b0cee1d6436c86b7033e05ec0db802b0ea90076130803c8003007400080b2808f05ec01dc131129500de064812d022100c6018821304421e72018c8b104361e6a017c5e90dae1d1405f80c301f22282014c157009e012a012c3eb02290006000805f03122162011c61f0b4604b42e7401f81a60134152401983c200dc02c40159192232c10c80b8800b003c002400789ba00640824005802a001400380130046007c274836106e20df414080a70236047c0688104804701ec166401f803e0e5c1d284a508ee008c0148049067a0eb4017402380660cf4018401f875a1014318867f0bee01b40114015859e001e04a8013004a0b1400a800d06c2007c1d284a5094611dc20e803b008e067c0148049062a0cf400384988093189402c8612808f00cc19e863d0b4a00d432a403b85ae0cf42b985f502aa18b2012c01500b500160078025000a000c0a780650006053c34c84a9034219f2018c3ad0cad009600780050006053c01284a508ee15cc0194025812e18b2002c00f004a000c0a7801303c2001423f847b083612ac0514025804a000c01d83ad006219a41b080330286011c2f7809f0c7d00c61d68631072e00c201dc0130006053c0f0800508f612ac1d2804902f208b2018c14f03f21642012c00f00ae0094001814f007600c40cf84a9075a179201dc003029e00ec032c19f072e0ddc0d4403b829e0b142ec839500761772012c003029e00940e3841708f6035419340258bae079401285d480af003c2e883970006053c019803b83f215ca003c60f05121832001c003000e00ec007804580ea0e942528413075a0112001c00f075a01bc032800706da001c1b8836106fa05fc05080030b9a17ec2fb80c9072e015a037c3ad00ca001c03783a5094a104c01485cd0b4210642fb4065800e01941b8836106fa02840bf8003019d01961d680070cd20e4c32b83a5094a11dc030c059002501162e085e308321ab2017c61105ba1c9200fc2c5005d001e0038371000e0d840064007800e00561b983a90aaa024a003c007001b0df413f827d0125001e003805b001a12c40098301039225cc07382f9061a005c01e81770156131c0228015016202a40568123026606441dc400d8962004c18081c912e6039c17c830d001a018400b816d02ee02642638045018202b4058801f0266063c1dc405b89620b2a003c05b05ea001c0324079874201e2015c155005501f60cb83aa80470c0c011874e80770e5c03e4007851e001c01d809081ab0784009402d805a070200cc0190119024600383fe811b024404640af815e109a067c3ad0bdd01be1c983970d5d001e003806e81971cf43a2875707c61ca205fc7290e8a08ac3ab40ad863a02fc056407183da0a7a01dc07107a200ea039c0bd00e5019e13a822b00cd030e0618756807f0a3401f40c58212086c2c140b380be2142057c4a70749005605980f3043e005200ec01d01d60692029c053015e1e0a021c365126e010a061c6d702f6188a038c1fb039a01c2060c8b9117e08543d240bd817a1ccc0ef81e30e5102f60f081e30e3d02ee10a88cc80a7014c07780ed107d02c605480b1016603a405e40b181d602c405d40bf843e086447340bd881a1dfa05dc849042a212a058c0ef01da20d410a8836815f0ed43c740a986a202a4058878a803f007c05740b98f5a1ebc10887aa815f02bc3db40b5899215ca057c7b304221ed200fc01f043e0864467401f803e235a056c7c304221f12054c21f042a2222052c1e3057202ba051c1a907020e9204fc08102f620aa03ac3ad0ccd01761d1805c80df01bc119857700e9026e17e803c8123047c05c811a81130e541cb86a080ef0e5c1c986b080930e5c0eb402f872600ba018c3ad0bb500be1ca83970d45003e009800f06be0d74337802f00620224007835d06be171c35882c50e76012436a402f801e0d7c1ae85e70d621d4c31083ad00ee067c01882c50e761c9c04086d502f6028c3a1802f0b8e03dc0894031802600c41ae835f001e19ba018c09106ba0d7c0078731001e0d741af86d50b8e025401887428123004c044c00f075a01da007c00f0025021e115817b0102209203ec3ad0d59) (ReplayFast.packedGroup 5 0xa40058003062a0b1402c8475085e225c022803f02160a241d8801e807f00f401f801502aa01d2013c07f03a1001e0058013012a12c40bc82c500520dac015835b004e023c01c81550075000e0018006809b000c026404b800601ba024c003009500ae001802a808b000c1a940238006008a020c00303d100fe00186ce807b000c331403b8006185201cc0030cb500de00185ce806b000c3224033800618e2017c0030c2d00b6001861e804b000c366401f80061a1200ac0030c31002e0018033000e002c0aa86288017000c00f80950052002c2f586db01f2005200fc0030db6000c0058751006617ac00f8029000600dc025401f802a03dc02882cc80370d6c0094015884600ca005c00300161cd400180330db60684025881103aa00a403d873e8017000c36d80330c52167400381551292104420e800b0096006c35c83a7084600d407b873f051a0124022801f02361284053801301060adc00a401b80061ae436d84b7006a1cfa005c0030db600cc4a4841708f6001c1b8803d0055001e00387570036002c1b88361001a013c025400b8bd21d5c00d873d00560c5c339804b0d6a002c20c80790822042c014401b8dae001c2f48025005203e401682e905ee006a016c67303420e841d584e906d600ac18b89830c45009601c83a1000e0a4c17d84e900820e0c016823280370b4400d802b09d20ab40bf8024803719cc36b81a105a2006c017873d01960a241cc891e805f006c16880bf0ce61b5c0d083a1007208d435a839b12be0a0c0a58025804a04040174007804a025436b8007007609fc0ce873c8077009404a80bf06021d5c311810702f6001c04e817f046a22b401d8135075e0fc2012c025059900ee339803f01ee0464063803a807f19cc0d08971084e108423386b4804b030c36b874d0ce600ec06381190b9201ec012803f020900963998673019a009436b80550a6600a403d873c804b19cc31187290bd2009435a404f8ce61ad43a6873d001617a2026c063009d01160fb8928807b0b240094029800600a43a2861b02aa1aac0cf87470562004c0f087208053000c3324027800602f2007c00300e500160018013000a0e7c015801b001e02541d081e9004e0e44039803d00520d6c18f819f034e0294353403d8d6a0abc39e400580060e7c01583a1004e198c00286728053025400181e306b601c4097845103b60b5a013c39f000600ac00780950e5e1a741d0872d0cba1ccc189810b08ea185c0aa82c90df1006e18983170ead003e1d082c6800b00cc01386528007016c0028029000605fc007803d008a0eb400d8365016e046200dc7410d5a16143a587230c3a))) (q (ReplayFast.packedGroup 3 0xd84005817f06fa00741dd80a7059a00241f383bf011a040402582b70092004c08781670576000406380210062013402380228003000402980c5006d0016002803b0072002c001805700490016006800500060254014800b062a08ac0038041004e0eac17482d508c6119423c8455088e120c44b800f048a25f40c3815b005d009e04a8029001608ac001836b06e20ccc013802a800f002c00181790962004c003802b06d60d6c05a400d812a00a4001800d06d60dc4015800b04560ccc013c48508f20182006c0950052002c1158003007e2574049827f001a004c045835703c2009c055403f80260e7c0158391012a) (q (ReplayFast.packedGroup 2 0x40158317000600341d0800700260bec0148067007100360018009000a017c000802b007a004c00c80388013004c0048005005a003c0018001005600ec00c81510456005402180288013000c0068001001200aa007c005059d00360d0819f003d002600d8302800f0eac1b580108003005c1b884e9000a) (ReplayFast.packedGroup 0 0x2c00480350066068c022800500be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14033 : (runProg 6 (evenMask 217) (s14033,get4 s14033 0) p14033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h64 h80 h84 h96 h100 h108 h118 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s14033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6898,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1788,Z3531,(R (R Z5249 u86 86) u100 100)⟩,⟨⟨Z267,Z7265,Z267,Z267⟩,(R (R Z2078 u100 100) u102 102),Z3787,(R (R (R Z5425 u91 91) u93 93) u114 114)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z7817,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,Z2454,(R Z4220 u86 86),(R (R Z5676 u100 100) u117 117)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R u57 Z2941 57),(R Z4636 u117 117),Z6745⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1834,Z3575,(R (R Z5298 u86 86) u114 114)⟩,⟨⟨(R u71 Z329 71),Z7337,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u108 Z2166 108),Z3854,(R (R Z5475 u91 91) u114 114)⟩,⟨(R u7 Z707 7),(R (R Z2582 u54 54) u58 58),(R (R Z4308 u90 90) u124 124),(R (R Z5730 u102 102) u124 124)⟩,⟨(R u57 Z1242 57),(R u127 (R u121 Z3056 121) 127),(R (R Z4777 u76 76) u86 86),(R Z6790 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7056,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1945 u46 46) u54 54),Z3665,(R (R (R Z5334 u90 90) u93 93) u114 114)⟩,⟨⟨(R u65 Z430 65),Z7507,(R u65 Z430 65),(R u65 Z430 65)⟩,Z2233,(R Z3931 u102 102),(R (R Z5524 u93 93) u100 100)⟩,⟨(R u65 Z840 65),Z2646,(R (R Z4399 u93 93) u114 114),(R Z5817 u114 114)⟩,⟨(R u1 Z1663 1),Z3341,(R (R Z4883 u76 76) u114 114),Z6823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7147,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z2012 71),Z3733,(R (R Z5386 u90 90) u117 117)⟩,⟨⟨Z519,Z7675,Z519,Z519⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4044 u76 76) u124 124),(R (R Z5655 u100 100) u102 102)⟩,⟨(R Z942 u20 20),(R u120 (R u84 Z2699 84) 120),(R Z4526 u102 102),Z6717⟩,⟨Z1724,Z3427,(R (R Z4996 u100 100) u114 114),Z6868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6903,(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1813 u100 100),Z3546,(R (R (R Z5254 u86 86) u100 100) u117 117)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z7273,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u57 Z2095 57),Z3808,(R (R Z5444 u91 91) u100 100)⟩,⟨Z653,(R u64 Z2474 64),(R (R Z4239 u86 86) u117 117),(R Z5682 u100 100)⟩,⟨Z1088,(R u121 Z2955 121),(R Z4651 u114 114),Z6756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6979,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1871,Z3594,(R (R (R Z5308 u86 86) u117 117) u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z7415 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,Z2204,Z3861,(R (R Z5484 u91 91) u117 117)⟩,⟨(R u7 Z720 7),Z2613,(R Z4338 u91 91),(R (R (R Z5741 u102 102) u114 114) u124 124)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 (R u95 Z3257 95) 127),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z6795 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7074 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1981 7),Z3677,(R (R Z5354 u90 90) u100 100)⟩,⟨⟨Z452,Z7539,Z452,Z452⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z3984 u76 76) u86 86),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩,⟨(R u65 Z849 65),Z2658,(R Z4473 u100 100),(R Z5838 u114 114)⟩,⟨(R u1 Z1675 1),Z3355,(R (R (R Z4892 u76 76) u114 114) u124 124),(R Z6837 u88 88)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z7156,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u71 Z2019 71),Z3741,(R Z5398 u90 90)⟩,⟨⟨Z547,(R Z7707 u88 88),Z547,Z547⟩,Z2401,(R Z4108 u117 117),(R (R (R Z5659 u100 100) u102 102) u117 117)⟩,⟨(R u84 Z1000 84),(R (R Z2744 u54 54) u61 61),(R (R Z4539 u102 102) u117 117),Z6729⟩,⟨Z1735,Z3437,(R (R Z5045 u114 114) u124 124),Z6881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6918,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1819,Z3563,(R (R Z5261 u86 86) u102 102)⟩,⟨⟨(R u7 Z309 7),(R (R Z7296 u80 80) u88 88),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u121 Z2119 121),Z3823,(R (R (R Z5448 u91 91) u100 100) u114 114)⟩,⟨(R (R Z675 u30 30) u46 46),Z2507,(R (R Z4267 u90 90) u100 100),(R (R Z5689 u100 100) u117 117)⟩,⟨(R u7 Z1139 7),Z3018,(R Z4675 u114 114),(R Z6764 u80 80)⟩⟩,⟨⟨⟨Z35,Z7037,Z35,Z35⟩,(R Z1919 u102 102),Z3620,(R (R Z5320 u90 90) u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z7461 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2212 u44 44),Z3866,(R (R Z5494 u91 91) u114 114)⟩,⟨(R Z780 u8 8),Z2623,(R (R Z4362 u91 91) u124 124),(R Z5774 u114 114)⟩,⟨Z1361,Z3317,(R (R Z4819 u76 76) u93 93),Z6805⟩⟩,⟨⟨⟨Z88,Z7083,Z88,Z88⟩,(R u7 Z1990 7),Z3707,(R (R (R Z5359 u90 90) u100 100) u117 117)⟩,⟨⟨Z473,Z7607,Z473,Z473⟩,Z2295,(R Z4010 u76 76),(R (R Z5566 u93 93) u114 114)⟩,⟨Z869,Z2662,(R (R Z4490 u100 100) u114 114),(R (R Z5848 u117 117) u124 124)⟩,⟨(R u65 Z1695 65),Z3384,(R (R Z4937 u90 90) u91 91),Z6858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7195 u80 80),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2030,Z3760,(R (R (R Z5404 u90 90) u114 114) u117 117)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7720 u88 88),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z2428,(R (R Z4196 u86 86) u91 91),(R Z5665 u100 100)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R u127 (R u120 Z2856 120) 127),(R Z4576 u117 117),Z6734⟩,⟨(R (R Z1762 u100 100) u114 114),Z3475,(R (R (R Z5206 u86 86) u90 90) u124 124),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6939 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1825,Z3569,(R (R Z5283 u86 86) u124 124)⟩,⟨⟨(R u71 Z318 71),(R Z7309 u88 88),(R u71 Z318 71),(R u71 Z318 71)⟩,Z2136,Z3835,(R (R (R Z5460 u91 91) u102 102) u117 117)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u121 Z2547 121),(R (R Z4291 u90 90) u114 114),(R (R Z5698 u100 100) u117 117)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),(R u57 Z3032 57),(R Z4695 u117 117),(R Z6781 u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7047,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1923 u117 117),Z3649,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z7467 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u108 Z2221 108),Z3892,(R (R (R Z5504 u91 91) u117 117) u124 124)⟩,⟨(R u1 Z814 1),Z2634,(R Z4386 u93 93),(R Z5796 u114 114)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3324,(R (R Z4842 u76 76) u100 100),Z6816⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7107 u88 88),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1996 7),Z3713,(R (R (R Z5369 u90 90) u102 102) u117 117)⟩,⟨⟨Z496,(R Z7637 u88 88),Z496,Z496⟩,(R (R Z2319 u46 46) u61 61),(R (R Z4026 u76 76) u114 114),(R (R Z5579 u93 93) u124 124)⟩,⟨Z917,Z2668,(R (R Z4499 u100 100) u117 117),(R (R Z5864 u117 117) u124 124)⟩,⟨Z1712,Z3390,(R Z4957 u91 91),Z6863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7204 u88 88),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z2053 u8 8) u56 56),Z3778,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨Z609,Z7809,Z609,Z609⟩,(R u127 Z2435 127),(R (R Z4207 u86 86) u100 100),(R (R Z5670 u100 100) u124 124)⟩,⟨(R (R u84 Z1019 84) u88 88),(R u120 Z2910 120),(R Z4608 u117 117),Z6740⟩,⟨Z1770,Z3503,(R (R (R Z5223 u86 86) u93 93) u100 100),Z6893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6899,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1791,Z3533,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R Z268 u8 8),Z7267,(R Z268 u8 8),(R Z268 u8 8)⟩,Z2083,Z3801,(R (R (R Z5427 u91 91) u93 93) u117 117)⟩,⟨⟨(R Z650 u93 93),Z7824,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u64 Z2462 64),(R Z4224 u86 86),(R (R Z5678 u100 100) u124 124)⟩,⟨Z1077,(R u57 Z2945 57),(R Z4644 u124 124),Z6746⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6975,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1837,Z3589,(R (R (R Z5301 u86 86) u114 114) u124 124)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z7338,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,(R u108 Z2177 108),Z3858,(R Z5476 u91 91)⟩,⟨(R u7 Z710 7),(R Z2584 u58 58),(R (R Z4316 u91 91) u93 93),(R (R Z5732 u102 102) u114 114)⟩,⟨(R u57 Z1248 57),(R u121 Z3058 121),(R (R (R Z4782 u76 76) u86 86) u124 124),(R Z6791 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7057 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1948 u46 46) u54 54),Z3670,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨(R u65 Z431 65),Z7509,(R u65 Z431 65),(R u65 Z431 65)⟩,Z2241,Z3939,(R (R Z5525 u93 93) u100 100)⟩,⟨(R u65 Z843 65),Z2652,(R Z4403 u93 93),(R Z5823 u114 114)⟩,⟨(R u1 Z1666 1),Z3351,(R (R Z4885 u76 76) u117 117),(R Z6831 u88 88)⟩⟩,⟨⟨⟨Z156,Z7149,Z156,Z156⟩,(R u71 Z2013 71),Z3737,(R (R Z5388 u90 90) u124 124)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z7676,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,(R (R Z2344 u110 110) u125 125),(R Z4056 u86 86),(R (R Z5656 u100 100) u102 102)⟩,⟨(R u84 Z947 84),Z2735,(R (R Z4530 u102 102) u114 114),Z6719⟩,⟨Z1726,Z3430,(R Z5036 u114 114),Z6869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6905,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1814 u100 100),Z3547,(R (R (R Z5256 u86 86) u100 100) u124 124)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z7275,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u57 Z2102 57),Z3809,(R (R Z5445 u91 91) u100 100)⟩,⟨Z654,(R (R Z2476 u44 44) u46 46),(R (R Z4248 u86 86) u124 124),(R (R Z5683 u100 100) u117 117)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z2956 121),Z4654,Z6757⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6980,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1879,Z3595,(R (R (R Z5315 u90 90) u91 91) u100 100)⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z7416 u80 80),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,Z2207,Z3862,(R (R Z5486 u91 91) u124 124)⟩,⟨(R u7 Z723 7),Z2618,(R Z4342 u91 91),(R (R Z5745 u102 102) u124 124)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z4797 u76 76) u90 90) u124 124),Z6798⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7075 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1984 7),Z3679,(R (R Z5355 u90 90) u100 100)⟩,⟨⟨Z453,Z7541,Z453,Z453⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z3996 u76 76) u93 93),(R (R (R Z5530 u93 93) u100 100) u124 124)⟩,⟨(R u65 Z854 65),Z2659,(R Z4475 u100 100),(R (R Z5839 u114 114) u117 117)⟩,⟨(R u65 Z1689 65),Z3357,(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z6838 u88 88)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z7166,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u71 Z2021 71),Z3754,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨Z548,(R Z7709 u88 88),Z548,Z548⟩,Z2423,(R Z4116 u124 124),(R (R (R Z5661 u100 100) u102 102) u124 124)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2825,Z4563,Z6731⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z3454,(R (R Z5052 u117 117) u124 124),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6920,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1821,Z3564,(R (R (R Z5264 u86 86) u102 102) u117 117)⟩,⟨⟨(R u7 Z310 7),(R Z7300 u80 80),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u121 Z2121 121),Z3824,(R (R Z5449 u91 91) u100 100)⟩,⟨(R (R Z677 u30 30) u46 46),(R u57 Z2509 57),(R (R Z4271 u90 90) u102 102),(R (R Z5693 u100 100) u114 114)⟩,⟨(R u7 Z1141 7),(R u57 Z3020 57),(R (R Z4679 u114 114) u117 117),Z6767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1920 u102 102) u117 117),Z3633,(R (R (R Z5321 u90 90) u91 91) u114 114)⟩,⟨⟨(R u1 Z401 1),(R Z7463 u80 80),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u108 Z2216 108),Z3868,(R (R (R Z5495 u91 91) u114 114) u117 117)⟩,⟨(R (R Z783 u8 8) u32 32),Z2629,(R (R Z4364 u91 91) u124 124),(R (R Z5777 u114 114) u124 124)⟩,⟨(R (R Z1363 u28 28) u31 31),Z3318,(R (R (R Z4820 u76 76) u93 93) u114 114),Z6810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7084 u88 88),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1992 7),Z3708,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨Z484,Z7609,Z484,Z484⟩,Z2310,(R Z4014 u76 76),(R (R Z5570 u93 93) u124 124)⟩,⟨Z881,Z2664,(R (R Z4491 u100 100) u114 114),(R (R Z5853 u114 114) u117 117)⟩,⟨(R u65 Z1698 65),Z3385,(R (R Z4950 u90 90) u124 124),Z6860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7200 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2035,Z3763,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z7798,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z2429,(R (R Z4199 u86 86) u93 93),(R (R Z5666 u100 100) u114 114)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u127 (R u120 Z2859 120) 127),(R Z4584 u124 124),Z6735⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z3498,(R (R (R Z5210 u86 86) u91 91) u100 100),Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1828,Z3570,(R (R Z5290 u86 86) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z7332 u88 88),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3837,(R (R Z5469 u91 91) u117 117)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z2556 u114 114) u117 117),(R (R Z4298 u90 90) u117 117),(R (R Z5700 u100 100) u124 124)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),(R u57 Z3033 57),(R Z4702 u124 124),(R Z6785 u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7048,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1925,Z3651,(R (R (R Z5328 u90 90) u93 93) u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z7469 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u108 Z2222 108),(R Z3895 u76 76),(R (R (R Z5521 u93 93) u100 100) u102 102)⟩,⟨(R u1 Z823 1),Z2635,(R Z4388 u93 93),(R Z5802 u114 114)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3326,(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z6818 u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7112,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1997 7),Z3715,(R (R (R Z5371 u90 90) u102 102) u124 124)⟩,⟨⟨Z499,(R Z7641 u88 88),Z499,Z499⟩,(R (R Z2320 u46 46) u61 61),(R Z4030 u76 76),(R (R (R Z5582 u93 93) u117 117) u124 124)⟩,⟨Z932,Z2669,(R (R Z4500 u100 100) u117 117),Z6713⟩,⟨Z1714,Z3413,(R Z4959 u91 91),Z6864⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7220,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z2055 u8 8) u56 56),Z3780,(R (R (R Z5419 u91 91) u93 93) u100 100)⟩,⟨⟨Z632,Z7810,Z632,Z632⟩,(R u127 Z2439 127),(R (R Z4211 u86 86) u102 102),(R Z5672 u100 100)⟩,⟨Z1032,(R u120 (R u118 Z2916 118) 120),(R Z4614 u124 124),Z6741⟩,⟨Z1771,Z3505,(R (R Z5228 u86 86) u93 93),Z6894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6900,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1805,Z3534,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨Z284,Z7269,Z284,Z284⟩,(R u57 Z2086 57),Z3805,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z7825,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2463,(R Z4227 u86 86),(R Z5680 u100 100)⟩,⟨Z1079,(R u57 Z2946 57),(R Z4649 u114 114),Z6747⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6976,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1839 u44 44),Z3591,(R (R Z5303 u86 86) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z7399 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z2187 u110 110) u122 122),Z3859,(R (R Z5477 u91 91) u117 117)⟩,⟨(R u7 Z714 7),(R (R Z2585 u54 54) u58 58),(R (R Z4326 u91 91) u102 102),(R Z5733 u102 102)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z4788 u76 76) u90 90) u102 102),(R Z6792 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7061,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1949 u46 46) u54 54),Z3671,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨⟨Z436,Z7510,Z436,Z436⟩,(R u108 Z2269 108),Z3947,(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨(R u65 Z845 65),Z2655,(R (R Z4416 u93 93) u124 124),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u1 Z1672 1),Z3352,(R (R Z4887 u76 76) u124 124),(R Z6832 u88 88)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z7153,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u71 Z2016 71),Z3738,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z7677,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R (R Z2345 u110 110) u125 125),(R Z4068 u93 93),(R (R (R Z5657 u100 100) u102 102) u114 114)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z2740 u54 54) u61 61),(R (R Z4531 u102 102) u114 114),(R Z6720 u88 88)⟩,⟨Z1729,Z3433,(R Z5038 u117 117),Z6875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6906 u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1815 u100 100),Z3548,(R (R Z5259 u86 86) u102 102)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z7276,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u121 Z2112 121),Z3818,(R (R Z5446 u91 91) u100 100)⟩,⟨Z657,(R u108 Z2485 108),(R (R Z4260 u90 90) u93 93),(R (R Z5685 u100 100) u124 124)⟩,⟨(R u7 Z1132 7),(R u121 Z2961 121),Z4655,Z6759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6981,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1893,Z3596,(R (R (R Z5316 u90 90) u91 91) u102 102)⟩,⟨⟨Z387,(R Z7428 u80 80),Z387,Z387⟩,Z2209,Z3863,(R (R Z5488 u91 91) u114 114)⟩,⟨Z771,Z2619,(R (R Z4354 u91 91) u117 117),(R Z5759 u124 124)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u64 (R u62 Z3276 62) 64),(R (R Z4806 u76 76) u91 91),Z6799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7077 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1986 7),Z3689,(R (R Z5356 u90 90) u100 100)⟩,⟨⟨Z456,Z7547,Z456,Z456⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R Z4002 u76 76) u100 100),(R (R (R Z5540 u93 93) u102 102) u124 124)⟩,⟨(R u65 Z856 65),Z2660,(R Z4476 u100 100),(R (R Z5841 u114 114) u124 124)⟩,⟨(R u65 Z1692 65),Z3373,(R Z4930 u86 86),Z6856⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7187,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u71 Z2022 71),Z3756,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨Z551,(R Z7710 u88 88),Z551,Z551⟩,(R Z2425 u63 63),(R (R Z4191 u86 86) u90 90),(R Z5663 u100 100)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2848 u56 56),(R Z4566 u114 114),Z6732⟩,⟨(R (R Z1760 u100 100) u102 102),Z3471,(R (R (R Z5196 u86 86) u90 90) u100 100),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6925,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1822,Z3566,(R (R (R Z5266 u86 86) u102 102) u124 124)⟩,⟨⟨(R u7 Z315 7),(R Z7306 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z2126 121),Z3830,(R (R (R Z5450 u91 91) u100 100) u117 117)⟩,⟨(R (R Z678 u30 30) u46 46),(R u57 Z2512 57),(R Z4278 u90 90),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨(R u7 Z1148 7),(R u57 Z3021 57),(R (R Z4686 u114 114) u124 124),Z6771⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1921 u102 102) u117 117),Z3642,(R (R Z5322 u90 90) u91 91)⟩,⟨⟨(R u1 Z402 1),(R Z7465 u80 80),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u108 Z2217 108),Z3875,(R (R (R Z5497 u91 91) u114 114) u124 124)⟩,⟨(R (R Z784 u8 8) u32 32),Z2632,(R (R Z4374 u93 93) u100 100),(R (R Z5784 u117 117) u124 124)⟩,⟨(R (R Z1364 u28 28) u31 31),Z3319,(R (R (R Z4824 u76 76) u93 93) u124 124),Z6811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1993 7),Z3710,(R (R Z5364 u90 90) u102 102)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7610,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z2316 u46 46) u61 61),(R Z4018 u76 76),(R (R Z5572 u93 93) u114 114)⟩,⟨Z882,Z2665,(R Z4495 u100 100),(R (R Z5855 u114 114) u124 124)⟩,⟨(R u65 Z1703 65),Z3386,(R (R Z4952 u91 91) u93 93),Z6861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7201 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z2041,Z3775,(R (R Z5408 u90 90) u117 117)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z7800,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u127 Z2430 127),(R (R Z4200 u86 86) u93 93),(R Z5667 u100 100)⟩,⟨(R u84 Z1012 84),(R u120 (R u118 Z2905 118) 120),Z4602,Z6736⟩,⟨Z1765,Z3500,(R (R (R Z5211 u86 86) u91 91) u102 102),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1830,Z3572,(R (R Z5292 u86 86) u114 114)⟩,⟨⟨(R u71 Z322 71),Z7335,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3839,(R (R Z5471 u91 91) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),Z2576,(R (R Z4299 u90 90) u117 117),(R (R (R Z5703 u100 100) u117 117) u124 124)⟩,⟨Z1235,(R u57 Z3034 57),(R (R Z4716 u117 117) u124 124),(R Z6786 u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1928,Z3656,(R (R (R Z5329 u90 90) u93 93) u102 102)⟩,⟨⟨(R u65 Z427 65),(R Z7472 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u108 Z2224 108),Z3899,(R (R Z5522 u93 93) u100 100)⟩,⟨(R u1 Z825 1),Z2640,(R Z4392 u93 93),(R (R Z5805 u114 114) u124 124)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3327,(R (R (R Z4845 u76 76) u100 100) u117 117),Z6821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7120 u88 88),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z2007 71),Z3716,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨Z503,Z7661,Z503,Z503⟩,(R Z2321 u61 61),(R (R Z4036 u76 76) u117 117),(R (R Z5653 u100 100) u102 102)⟩,⟨(R Z938 u20 20),Z2674,(R Z4514 u102 102),Z6715⟩,⟨Z1718,Z3422,(R (R Z4962 u91 91) u117 117),Z6866⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7227 u88 88),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u120 Z2064 120),Z3782,(R (R (R Z5420 u91 91) u93 93) u102 102)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z7811,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u127 Z2444 127),(R Z4215 u86 86),(R Z5673 u100 100)⟩,⟨(R (R (R Z1072 u86 86) u87 87) u117 117),(R (R u120 (R Z2929 u88 88) 120) u128 128),(R Z4616 u124 124),Z6742⟩,⟨Z1773,Z3506,(R (R (R Z5247 u86 86) u100 100) u102 102),Z6895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6901,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1808,Z3545,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩,⟨⟨(R Z294 u86 86),Z7270,(R Z294 u86 86),(R Z294 u86 86)⟩,(R u57 Z2089 57),Z3806,(R (R (R Z5443 u91 91) u100 100) u102 102)⟩,⟨⟨Z652,Z7830,Z652,Z652⟩,(R u64 Z2464 64),(R Z4228 u86 86),(R (R Z5681 u100 100) u114 114)⟩,⟨Z1082,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4650 u114 114),Z6752⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6977,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1844 u44 44),Z3593,(R (R Z5305 u86 86) u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z7404 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z2189,Z3860,(R (R Z5479 u91 91) u124 124)⟩,⟨(R u7 Z716 7),(R (R Z2586 u54 54) u58 58),(R Z4334 u91 91),(R (R Z5738 u102 102) u114 114)⟩,⟨Z1296,(R u127 (R u95 Z3256 95) 127),(R (R (R Z4793 u76 76) u90 90) u114 114),Z6794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7070 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1977,Z3675,(R (R (R Z5352 u90 90) u100 100) u102 102)⟩,⟨⟨Z440,(R Z7520 u88 88),Z440,Z440⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z3976 u76 76),(R (R Z5527 u93 93) u100 100)⟩,⟨(R u65 Z847 65),Z2657,(R (R Z4470 u100 100) u102 102),(R (R Z5833 u117 117) u124 124)⟩,⟨(R u1 Z1674 1),Z3353,(R (R Z4889 u76 76) u114 114),(R Z6834 u88 88)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7155,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u71 Z2018 71),Z3739,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z7705 u88 88),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,(R (R Z2346 u110 110) u125 125),(R Z4074 u100 100),(R (R Z5658 u100 100) u102 102)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z2741 u54 54) u61 61),(R Z4535 u102 102),Z6726⟩,⟨Z1731,Z3434,(R Z5042 u114 114),Z6876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6917 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1816 u100 100),Z3550,(R (R Z5260 u86 86) u102 102)⟩,⟨⟨(R u7 Z308 7),(R Z7295 u80 80),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u121 Z2115 121),Z3821,(R (R Z5447 u91 91) u100 100)⟩,⟨Z663,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z4266 u90 90) u100 100),(R (R Z5687 u100 100) u114 114)⟩,⟨(R u7 Z1135 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4666 u124 124),Z6762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6990 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1897,Z3613,(R (R Z5318 u90 90) u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R Z7436 u80 80) u88 88),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2210 u44 44),Z3864,(R Z5489 u91 91)⟩,⟨(R (R Z779 u8 8) u32 32),Z2620,(R (R Z4356 u91 91) u117 117),(R Z5766 u124 124)⟩,⟨Z1355,(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R (R (R Z4809 u76 76) u91 91) u117 117),Z6801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7080 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1987 7),Z3691,(R (R (R Z5357 u90 90) u100 100) u114 114)⟩,⟨⟨Z462,Z7605,Z462,Z462⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R Z4006 u76 76) u102 102),(R (R Z5557 u93 93) u124 124)⟩,⟨Z864,Z2661,(R Z4484 u100 100),(R Z5843 u117 117)⟩,⟨(R u65 Z1694 65),Z3382,(R (R Z4935 u86 86) u124 124),Z6857⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7190 u80 80),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z2023 71),Z3757,(R (R Z5403 u90 90) u114 114)⟩,⟨⟨Z557,(R Z7713 u88 88),Z557,Z557⟩,(R Z2427 u63 63),(R (R Z4192 u86 86) u90 90),(R Z5664 u100 100)⟩,⟨(R u84 Z1006 84),(R (R Z2850 u56 56) u63 63),(R Z4567 u114 114),(R Z6733 u80 80)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z3472,(R (R Z5201 u86 86) u90 90),(R Z6886 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6934 u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1824,Z3568,(R (R Z5275 u86 86) u124 124)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z7308,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R u121 Z2128 121),Z3833,(R (R (R Z5452 u91 91) u100 100) u124 124)⟩,⟨Z683,(R u57 Z2518 57),(R Z4286 u90 90),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R u57 Z3022 57),(R (R Z4688 u114 114) u124 124),Z6774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7046,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1922 u102 102) u117 117),Z3645,(R (R (R Z5323 u90 90) u91 91) u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z7466 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u108 Z2220 108),Z3881,(R (R Z5501 u91 91) u124 124)⟩,⟨Z811,Z2633,(R Z4384 u93 93),(R Z5794 u124 124)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3322,(R (R Z4841 u76 76) u100 100),Z6813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1995 7),Z3712,(R (R Z5366 u90 90) u102 102)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7613,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z2318 u46 46) u61 61),(R Z4022 u76 76),(R (R (R Z5575 u93 93) u114 114) u124 124)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2666,(R (R Z4498 u100 100) u117 117),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨(R u65 Z1704 65),Z3388,(R Z4956 u91 91),Z6862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z2052 u8 8),Z3776,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨Z599,Z7801,Z599,Z599⟩,(R u127 Z2433 127),(R (R Z4206 u86 86) u100 100),(R (R Z5668 u100 100) u117 117)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u120 (R u118 Z2907 118) 120),Z4603,(R Z6737 u88 88)⟩,⟨Z1768,Z3501,(R (R Z5215 u86 86) u91 91),(R Z6890 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1831,Z3574,(R (R Z5296 u86 86) u124 124)⟩,⟨⟨(R u71 Z326 71),Z7336,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z2161 u46 46) u58 58),Z3840,(R Z5474 u91 91)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z2581 u54 54) u58 58),(R (R Z4300 u90 90) u117 117),(R (R Z5715 u102 102) u124 124)⟩,⟨(R u57 Z1239 57),(R u127 (R u121 Z3055 121) 127),(R (R (R Z4772 u76 76) u86 86) u100 100),(R Z6788 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7051,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1931,Z3658,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨(R u65 Z428 65),(R Z7473 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2226,(R Z3927 u100 100),(R (R Z5523 u93 93) u100 100)⟩,⟨(R u1 Z827 1),Z2645,(R Z4396 u93 93),(R (R Z5812 u117 117) u124 124)⟩,⟨Z1659,Z3337,(R (R Z4852 u76 76) u102 102),Z6822⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7145,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z2010 71),Z3718,(R (R Z5384 u90 90) u114 114)⟩,⟨⟨Z515,Z7673,Z515,Z515⟩,Z2336,(R (R Z4042 u76 76) u124 124),(R (R Z5654 u100 100) u102 102)⟩,⟨(R Z940 u20 20),Z2680,(R Z4518 u102 102),(R Z6716 u80 80)⟩,⟨Z1723,Z3425,(R (R Z4977 u93 93) u124 124),Z6867⟩⟩,⟨⟨⟨Z247,Z7232,Z247,Z247⟩,(R u120 Z2076 120),Z3783,(R (R Z5424 u91 91) u93 93)⟩,⟨⟨(R Z647 u79 79),Z7815,(R Z647 u79 79),(R Z647 u79 79)⟩,(R Z2449 u79 79),(R Z4216 u86 86),(R (R Z5674 u100 100) u114 114)⟩,⟨(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),(R u57 Z2939 57),Z4631,Z6743⟩,⟨Z1787,Z3527,(R (R Z5248 u86 86) u100 100),Z6896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14033 ok14033)
