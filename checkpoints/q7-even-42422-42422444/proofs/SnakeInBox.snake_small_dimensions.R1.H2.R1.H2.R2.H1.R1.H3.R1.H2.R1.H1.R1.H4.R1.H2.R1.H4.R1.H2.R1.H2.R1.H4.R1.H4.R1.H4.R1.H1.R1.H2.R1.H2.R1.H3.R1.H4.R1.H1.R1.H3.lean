import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s40594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 909818390502785062) (lf 90117)) (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 128656551526476) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338081) (lf 7969759128750899150860) (lf 6510338081) (lf 6510338081))) (node (node (lf 756683911430455428) (lf 3342687) (lf 7969930296323065118788) (lf 756683911430455428)) (node (lf 100617059377319) (lf 9150593952646429409308) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 8412697194487219961932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 7453277320681902964756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 1008892087766876188) (lf 10805715085) (lf 10805715085)) (node (lf 11879686315) (lf 126455380754476) (lf 11879686315) (lf 11879686315)) (node (lf 16040714439) (lf 6493884492663606050824) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 7969876227838769135638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14563942537) (lf 15033171975) (lf 14563942537) (lf 14563942537)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 891787499318853640) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204243271870) (lf 7305793446681575456800) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1204359) (lf 3522871) (lf 7969885246033140170794) (lf 1204359)) (node (lf 11476967587) (lf 7527082315773431414812) (lf 11476967587) (lf 11476967587)) (node (lf 860289795624386718) (lf 131956025983066) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3441003) (lf 972891875030270032) (lf 112710479126669)) (node (lf 3288670247) (lf 819747495990444072) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 9372026965513663807564) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549855912) (lf 7969930269934786052116) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10403094675) (lf 1035920282600914984) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8855446056262632734764) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 8781325793804024987656) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 8781623039076013375510) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 16644104312) (lf 87421711769747) (lf 87421711769747)) (node (lf 7986470967) (lf 8043744286519220420662) (lf 7986470967) (lf 7986470967)) (node (lf 12691900407449987498056) (lf 7231790286609372577804) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 936836689732173856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 7453376415266868084784) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 102265050841116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 8781623033578455236620) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385031) (lf 3424627) (lf 385031) (lf 385031)) (node (lf 11879653513) (lf 128654135607336) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 8634085152666482901082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857655943338) (lf 6125057705276382412822) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12147925139) (lf 1080962874132037643) (lf 12147925139) (lf 12147925139)) (node (lf 62125695688749) (lf 119858847760436) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 792718203121172506) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 139647037456456) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 9150620988537844842550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698561738) (lf 8781325796003048243212) (lf 14698561738) (lf 14698561738)) (node (lf 3195157) (lf 7453376408669798318116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3178833) (lf 7674737351848366751806) (lf 188423)) (node (lf 8412526040113757855906) (lf 8412634117704157593628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 1117012562409111624) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012120989734) (lf 7010483405318030360596) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 9150593959243499175976) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 9371972933313251541088) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 7305703369191469744150) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429642899) (lf 1053944576715079738) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 9371927873127721943092) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721043) (lf 7674638242969750470664) (lf 52232775721043) (lf 52232775721043)) (node (lf 9372063017957162926262) (lf 7453223284083444187168) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2214846487) (lf 1035947770391609434) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 9372062984415078187066) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 7305631306099873546252) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 8781442903887011250214) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 972868785286086694) (lf 548871)) (node (lf 1297089471455674384) (lf 7527028272577902870556) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 69823216672799) (lf 119861129461846) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288977) (lf 7305703363693911605260) (lf 6510288977) (lf 6510288977))) (node (node (lf 352267) (lf 3391845) (lf 909835982688829510) (lf 352267)) (node (lf 127005338427555) (lf 9150611967044938924060) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023721) (lf 7969849205141493235732) (lf 15504023721) (lf 15504023721))) (node (node (lf 11879456905) (lf 1080949681804935196) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 139649520484396) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192783) (lf 5682263782215928414216) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762097385646) (lf 7674737329858134196246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118757323341960) (lf 15301640203) (lf 118757323341960) (lf 118757323341960)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 8781559980984648679432) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3219847) (lf 882793494203629600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3359035) (lf 909820589526040618) (lf 1335435)) (node (lf 12013854883) (lf 8486313007608072929308) (lf 12013854883) (lf 12013854883)) (node (lf 1144019320927797406) (lf 126458870415456) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 7453376395475658784780) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 8633895973994342301736) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 8634058128869695373398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 5903651740395191353366) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 9150666019036560490540) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 7969687068957837836296) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 17046683659) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 9371909859828724056118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 7969660049559096819724) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 8781541988576371720240) (lf 9463472261)) (node (lf 99517413499043) (lf 117658213859356) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 136355548954736) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 7231799298206673846292) (lf 15369789637) (lf 15369789637))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 918826688061177896) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8855464095949909688410) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925125) (lf 12214919222) (lf 12147925125) (lf 12147925125)) (node (lf 11216124826914795126824) (lf 128654940913716) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134419) (lf 7453232278088559411208) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 855768597904474138) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 1117004867103031372) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120623145) (lf 117660227125306) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 6493947545257412608012) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 7969903257133114802212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3359063) (lf 7969903271426765963326) (lf 1237127)) (node (lf 8412526040113757855876) (lf 9150503880653881835548) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 1080990361923141704) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 7969714097152671875092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 9150666016837537234984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 9372063005305799114848) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 792716004097916950) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 100615985488019) (lf 1105992) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026295952) (lf 9150593965840568942644) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 7305766411889671651336) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122584) (lf 7453250305681208459296) (lf 16712122584) (lf 16712122584))) (node (node (lf 4228112411) (lf 1053965465221333003) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 15033172040) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938719) (lf 8781370831999322030092) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195173) (lf 855775194974240806) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7969786166841337839658) (lf 286739)) (node (lf 15100813469) (lf 8633832917002489233436) (lf 15100813469) (lf 15100813469)) (node (lf 11732696719070832476190) (lf 128657222615126) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709622460577) (lf 792710506539778060) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1400971) (lf 3539301) (lf 8781587036667273412678) (lf 1400971)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081637) (lf 7453376399873705295892) (lf 16712081637) (lf 16712081637))) (node (node (lf 14027202705) (lf 837761893560287243) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 8412679162496524402732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 6124994647185017716744) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713616) (lf 7674755344256643710998) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 32437673631771) (lf 15436177510) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170917) (lf 136351656640566) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 7969885240535582031904) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8781623050071129653290) (lf 1597603)) (node (lf 8338730055520019054755) (lf 7527091322972686172188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 139653010145376) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 8781541968785162420236) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980775231620) (lf 3342703) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 92919941079177) (lf 9150422822457658785832) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 693636812295585814) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 9150404814656219037748) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 6125057697579801018376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 7969714100451206758426) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 117656804573256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843417) (lf 5903633720499123699724) (lf 1843417) (lf 1843417)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 8781560002974881234992) (lf 10000375941)) (node (lf 125905692598437) (lf 128653330300956) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 1080976068271767624) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 6125012668180596998164) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 90068884532266470469812234) (lf 9150503887250951602216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082829) (lf 8855491117547673960538) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897103) (lf 7969741119849947774998) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147925125) (lf 963870384875814966) (lf 12147925125) (lf 12147925125)) (node (lf 11216124826914660876304) (lf 918833285130944564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14161584277) (lf 8781397851398063046664) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 891797394923503642) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361549) (lf 1008923970718318603) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (node (lf 794701) (lf 7453178237092054122508) (lf 794701) (lf 794701)) (node (lf 3162395) (lf 972867685774458916) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 936853182406590526) (lf 40134926016521)) (node (lf 56628540203047) (lf 8412697168098940895260) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1117024657037197384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 8781397857995132813332) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957261) (lf 819740903416971292) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 9150639029324633423974) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 7453340372176197894166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659209) (lf 13691347020) (lf 10134659209) (lf 10134659209)) (node (lf 3959857203) (lf 8855473082258443518004) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 855758702299824136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 7453277327278972731424) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 1080989262411497483) (lf 6375858207) (lf 6375858207)) (node (lf 1532077) (lf 16107044936) (lf 1532077) (lf 1532077)) (node (lf 69825364418591) (lf 7969732107153134878732) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 855777393997496362) (lf 1138821)) (node (lf 2617548835) (lf 8412490002516081475612) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101198496) (lf 7674701295563557027852) (lf 15101198496) (lf 15101198496))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 7969930299621600002122) (lf 80999653353768227677749252)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 9150621000632472748108) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549855972) (lf 7674755343157132083220) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1812111379) (lf 92368037019688) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 7305586267904576503816) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 7969930271034297679894) (lf 16175194289) (lf 16175194289))) (node (node (lf 85231410240267290920763402) (lf 16107233392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1008906378532159542) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 6124985642184786214924) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7969903254934091546656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 55528894308389) (lf 8412535038512355262492) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 8781559983183671934988) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 11342766217) (lf 119858042454056) (lf 11342766217) (lf 11342766217)) (node (lf 129207314768067) (lf 9371981935014948159574) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1243022085866012676) (lf 981883684142137396) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 7453223270889304653832) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 7674611231267590848538) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 128652189450312) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 8634085132875273601078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087627) (lf 7305586270103599759372) (lf 6376087627) (lf 6376087627)) (node (lf 3293455) (lf 7969786163542802956324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 7453367415764194721854) (lf 13221666949)) (node (lf 125906229502117) (lf 918820090991411228) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 1008926169741606984) (lf 15369543875) (lf 15369543875)) (node (lf 65427854647335) (lf 7305604288900155785236) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695883) (lf 3219847) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 9371909852132142661672) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 9372026973210245202010) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324303) (lf 7305676347593705472022) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044238822162438) (lf 12483354682) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97318390276241) (lf 8043744285419708792884) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761350267028) (lf 7010555456314998652936) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114783927) (lf 8781559990880253329434) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312397) (lf 1144031961552699403) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814629418) (lf 9150566947541339553850) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034767) (lf 6272613637970259607564) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 7010555472807673069606) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152082650513412) (lf 3342681) (lf 7674737355146901635140) (lf 9740205152082650513412)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 8265105227498765598796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 765693306822017044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 85771235688476) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458380) (lf 117659287601196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 5682227753418909384712) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485263) (lf 8781505945485701529622) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14563860617) (lf 14362435670) (lf 14563860617) (lf 14563860617)) (node (lf 12148170915) (lf 102266795671606) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 7969876220142187741192) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114775790) (lf 7453340377673756033056) (lf 17114775790) (lf 17114775790))) (node (node (lf 10671579287) (lf 1117024658312331376) (lf 10671579287) (lf 10671579287)) (node (lf 1417373) (lf 119860458373196) (lf 1417373) (lf 1417373)) (node (lf 105785658223678075989245982) (lf 6494019602851450667020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 7969885243834116915238) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 8781559997477323096102) (lf 155653)) (node (lf 53328528777233) (lf 6715371533333206204444) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705591) (lf 131955086458956) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 765688908775505932) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1138699) (lf 3490145) (lf 972885277960503364) (lf 1138699)) (node (lf 127005338443943) (lf 9371954881531346681884) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442438) (lf 8486484170782192386124) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 11879456909) (lf 11879456909)) (node (lf 11611234469) (lf 128654404042796) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 882787996645490710) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87970997764232) (lf 15033491552) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824099) (lf 117659958689846) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7674755336560062316552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 7453367399271520305184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3178809) (lf 8781541985277836836906) (lf 1335431)) (node (lf 12013838499) (lf 8043591149838238384156) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 136354072559706) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7181475939) (lf 7453367388276404027404) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 3457387) (lf 8781623070961850581072) (lf 112711552868493)) (node (lf 26940786663433) (lf 7896026211044618059816) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 9372062994310682837068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549839528) (lf 936830092662407188) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12013707411) (lf 1053934681110429736) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 5903651732698609958920) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1071939182069006358) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 16643981323) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691307031) (lf 8265105215404137693238) (lf 3691307031) (lf 3691307031)) (node (lf 15101272279) (lf 7305577262904345001996) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 8781623044573571514400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 7674737344151785357360) (lf 4630618117)) (node (lf 95119098552483) (lf 8412553052910864777244) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 139653412798566) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1071933684510867468) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 3473779) (lf 385055) (lf 385055)) (node (lf 792726454291169416) (lf 131952670539816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8634058124478159274122) (lf 8855446081551400173658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207784521898) (lf 7010501420816051503126) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10537312389) (lf 1116991672963498036) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672361) (lf 123157382692916) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 7010510420318724866056) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 7453340374375221149722) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946378261) (lf 139646433034251) (lf 1946378261) (lf 1946378261)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698561690) (lf 5903651734897633214476) (lf 14698561690) (lf 14698561690)) (node (lf 3227925) (lf 7969885242734605287460) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3211601) (lf 7969885257028256448574) (lf 319495)) (node (lf 8412490009117514285188) (lf 8486421093999130017820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 1144034160575987784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 7231844334202947633172) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 9150611973642008690728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9150621011627589025888) (lf 5436465227) (lf 5436465227)) (node (lf 110621361574202983892762670) (lf 7453277321781414592534) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12282224791) (lf 1080966172666970123) (lf 12282224791) (lf 12282224791)) (node (lf 1080961229026328744) (lf 8412724202890844700724) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587159) (lf 7969786148149640167432) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7453232291282698944544) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 12550824091) (lf 13690830920) (lf 12550824091) (lf 12550824091)) (node (lf 69825498701903) (lf 7453205258689818394636) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 7305766428382346068006) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7010555475006696325162) (lf 155659)) (node (lf 10805829789) (lf 8043537106642709839900) (lf 10805829789) (lf 10805829789)) (node (lf 11732412989545260630046) (lf 123159664394326) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510223393) (lf 7453277316283856453644) (lf 6510223393) (lf 6510223393))) (node (node (lf 614411) (lf 3424613) (lf 8781560015069509140550) (lf 614411)) (node (lf 127005875298467) (lf 9150620974244193681436) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 9371927886321861476428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 7305793440084505690132) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 1116987273641525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 5903624711100845686792) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 7969885235038023893014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118757994446984) (lf 15301959780) (lf 118757994446984) (lf 118757994446984)) (node (lf 3557187621) (lf 126456051843126) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 7969930263337716285448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 8781532972581023940640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8781559999676346351658) (lf 1597579)) (node (lf 15235080355) (lf 9150395794262824747036) (lf 15235080355) (lf 15235080355)) (node (lf 9371806279240076607646) (lf 128657893703776) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772459235) (lf 7674737324360576057356) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 3260783) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2751766537) (lf 102265856147496) (lf 2751766537) (lf 2751766537)) (node (lf 113813212455107) (lf 8855419057754612645974) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098570) (lf 7010456384819777716246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 11543863340) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9372062976718496792620) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 693629115714191368) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 17046790270) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 666609716973174796) (lf 15101272279) (lf 15101272279)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 7674755358550294872112) (lf 10000343173)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789605) (lf 7305586274501646270484) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187979) (lf 3375481) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 1008898681950765096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 7010510428015306260502) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220741) (lf 12214255627) (lf 1220741) (lf 1220741)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 7674593206973476683784) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7453367395972985421850) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 1144026463994478603) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606761) (lf 123157785346106) (lf 8120606761) (lf 8120606761)) (node (lf 794715) (lf 7010456379322219577356) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 909817290991157284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3408215) (lf 909831584642318398) (lf 1368199)) (node (lf 1368103) (lf 8412679153700431380508) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1144040757645852744) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 7453223277486374420500) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 9060286475) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 98967589650476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 8781442895090918227990) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 589835) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961228892078224) (lf 9371954894725486215220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641470535) (lf 7453340364479616499720) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 8781415878990712094752) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 1080987063388209163) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 15301640264) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 6125057699778824273932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 8781505954281794551846) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 7453340383171314171946) (lf 548883)) (node (lf 15100813457) (lf 9150341751067296202780) (lf 15100813457) (lf 15100813457)) (node (lf 11732696719070564040734) (lf 131955757547606) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101264080) (lf 8781442889593360089100) (lf 15101264080) (lf 15101264080))) (node (node (lf 1663115) (lf 3359079) (lf 972886377472131142) (lf 1663115)) (node (lf 8486322021408760414342) (lf 7895981175048344272936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852101) (lf 9371954907919625748556) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175112361) (lf 7674737328758622568468) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674638256168252833928) (lf 11275395112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8855401020266358947884) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 6272568599774962565128) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317723713584) (lf 7969903249436533407766) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 50031738724379) (lf 15704580202) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 5682263784414951669772) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 891800693458386976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7305766433879904206896) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7674755338759085572108) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 3375473) (lf 139275) (lf 139275)) (node (lf 11342766245) (lf 11274879016) (lf 11342766245) (lf 11342766245)) (node (lf 129206375243971) (lf 9150593984532266614870) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355938164155175485482) (lf 6493974572352735019030) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9371765743541136310324) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 6272631650169745866760) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 7453223280784909303834) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 119856096297032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040025) (lf 6493929530858903093260) (lf 2040025) (lf 2040025)) (node (lf 3211535) (lf 7969759141945038684196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 7969930285327948841008) (lf 11074117765)) (node (lf 99517145063557) (lf 131951865233436) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 1117004865827602504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6272586620770541846548) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 8486466136592473571368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 9150639022727563657306) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 747680007824130070) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 1008906381418037302) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 1008905279020531764) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564237461) (lf 6494019600652427411464) (lf 14564237461) (lf 14564237461)) (node (lf 16712130743) (lf 7674755346455666966554) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 1008923973604081750) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 131953878499386) (lf 34638576115755) (lf 34638576115755)) (node (lf 794653) (lf 7969687071156861091852) (lf 794653) (lf 794653)) (node (lf 3195163) (lf 6494019617145101828134) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740061023700435124228) (lf 3178841) (lf 972881979425620030) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 8486484144393913319452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1144046255204073544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 6494019607249497178132) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 7674701301061115166742) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14563860629) (lf 14362001415) (lf 14563860629) (lf 14563860629)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 7969786161343779700768) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 1532061) (lf 16643981384) (lf 1532061) (lf 1532061)) (node (lf 105784551419033653416149022) (lf 7010510422517748121612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 8781505956480817807402) (lf 1204357)) (node (lf 2885984291) (lf 8486276978811053899804) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 125358956118106) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709555343520) (lf 7969849200743446724620) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000833945388945089052676) (lf 3539303) (lf 936859779476357194) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 9150395800859894513704) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 8855491109851092566092) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664420122792) (lf 7969903248337021779988) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1812127763) (lf 963862688294420520) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 936831192174034966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590831888008332066826) (lf 16107044875) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691405351) (lf 8043699250522946633782) (lf 3691405351) (lf 3691405351)) (node (lf 1549291054346977352) (lf 6272559594774731063308) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3178761) (lf 909815091967901728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 7453367408067613327408) (lf 2483101701)) (node (lf 55528894341157) (lf 8633895967397272535068) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7969930265536739541004) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253963) (lf 3482023) (lf 253963) (lf 253963)) (node (lf 97318121808009) (lf 123156577386536) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 9150639020528540401750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 7453205264187376533526) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10537312403) (lf 1008905281637974068) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 12080185396) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 7969732104954111623176) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 765696605356900378) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 131948912115719) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161190) (lf 9150593966940080570422) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087579) (lf 7453160222693544607756) (lf 6376087579) (lf 6376087579)) (node (lf 3326223) (lf 7453340379872779288612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 7674728344649111994430) (lf 13221798021)) (node (lf 125905692565637) (lf 981870486714122268) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 1035947767908483144) (lf 15369609413) (lf 15369609413)) (node (lf 13208400242012121219142) (lf 7453178241490100633620) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 8265123222106065813544) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260748) (lf 9372063002007264231514) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438291535) (lf 7453250300183650320406) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044239291965446) (lf 12482723851) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030833321) (lf 8265105214304626065460) (lf 132503030833321) (lf 132503030833321)) (node (lf 14094467220) (lf 7231916385199915925512) (lf 14094467220) (lf 14094467220)) (node (lf 16577781975) (lf 936833391197290522) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 1144031962425442390) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629402) (lf 8412724206189379584058) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 6493974566855176880140) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 7305703377987562766374) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083120300038) (lf 3162463) (lf 7969885260326791331908) (lf 9740205152083120300038)) (node (lf 88859811120685952352403462) (lf 9371927859933582409756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 8855401037858544992332) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 8781415872393642328084) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436088337) (lf 918820095219302428) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 119858310889516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 5903588682303826657288) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 7305793441184017317910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805747849) (lf 14630838362) (lf 10805747849) (lf 10805747849)) (node (lf 12148170899) (lf 8633913996089433210934) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 7453376393276635529224) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204243271870) (lf 7674701306558673305632) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095707) (lf 1144046255204073483) (lf 12819095707) (lf 12819095707)) (node (lf 102266662387868) (lf 123158993305676) (lf 102266662387868) (lf 102266662387868)) (node (lf 1843297) (lf 7010528436916257636364) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 891803991993270310) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3391789) (lf 7969930279830390702118) (lf 286725)) (node (lf 1297054836638056464) (lf 6862945485923151052828) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 69823216705567) (lf 136353133035596) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018337) (lf 8781415867995595816972) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 106507) (lf 3514795) (lf 7674755370644922777670) (lf 106507)) (node (lf 127005875314855) (lf 8486529180390187106332) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 8634058123372137234508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128805) (lf 8781442893991406600212) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940557) (lf 1035913685531148316) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 131952938975276) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 7453115184498247565320) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 8781532967083465801750) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972865490509791368) (lf 15033171979) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824083) (lf 119858981978166) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 7969903241739952013320) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3187075) (lf 7674728328156437577760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3227961) (lf 7674755355251759988778) (lf 1597575)) (node (lf 15235063971) (lf 8264952078723155656732) (lf 15235063971) (lf 15235063971)) (node (lf 1144019321196298398) (lf 139652607492186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7181492323) (lf 7969876222341210996748) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3539307) (lf 1071971067906211920) (lf 112710479093893)) (node (lf 2751782921) (lf 8043600163634562908200) (lf 2751782921) (lf 2751782921)) (node (lf 99740291179273090748661770) (lf 8265123247394833252438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 972858889681436692) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 1116985075893731368) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 9371954890327439704108) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 7305604282303086018568) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 6125039693076896153626) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 16644137080) (lf 120407060603027) (lf 120407060603027)) (node (lf 7986405415) (lf 8486466144289054965814) (lf 7986405415) (lf 7986405415)) (node (lf 16711885015) (lf 7453151215494289850380) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 7969885249331675054128) (lf 2483200005)) (node (lf 99517145063587) (lf 10469572636) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 5682272796012252938260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 3506547) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 1071985919098699946) (lf 7453223278585886048278) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147990677) (lf 837769590141796363) (lf 12147990677) (lf 12147990677)) (node (lf 62125695672337) (lf 125356405981236) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 7231871349203642138632) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 7674701303260138422298) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378253) (lf 981896878281670732) (lf 1946378253) (lf 1946378253)) (node (lf 3691421737) (lf 12482838586) (lf 3691421737) (lf 3691421737)) (node (lf 14698496154) (lf 6125012663782550487052) (lf 14698496154) (lf 14698496154)) (node (lf 3162391) (lf 891802892481642532) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3244369) (lf 891817186132803646) (lf 581639)) (node (lf 8412526037914533249156) (lf 8633995046589074866204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 7305631310497920057364) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 9150620980841263448104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 9150639026026098540640) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 7674638250666331865110) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429708439) (lf 1116994971498381370) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 8486511179185817124916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 8781442887394336833544) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 6494019613846566944800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375612447) (lf 1144034160575987723) (lf 6375612447) (lf 6375612447)) (node (lf 12550758555) (lf 14362001480) (lf 12550758555) (lf 12550758555)) (node (lf 52232909938767) (lf 7969714092754625363980) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293473) (lf 7453340380972290916390) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 7305703380186586021930) (lf 286731)) (node (lf 15100813471) (lf 8264898035527627112476) (lf 15100813471) (lf 15100813471)) (node (lf 11732696719070832541742) (lf 125358687682646) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332287299617) (lf 7674638245168773726220) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155211) (lf 3457381) (lf 7969930297422576746566) (lf 1155211)) (node (lf 127005875364007) (lf 9150666010240467468316) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 8412724216084984234060) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128745) (lf 7453367392674450538516) (lf 16175128745) (lf 16175128745))) (node (node (lf 11879587985) (lf 1144000076588236828) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 8412634126500250615852) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418185) (lf 7453151213295266594824) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 891795195900248086) (lf 1974385) (lf 1974385))) (node (node (lf 118757994430600) (lf 15436144742) (lf 118757994430600) (lf 118757994430600)) (node (lf 3557072917) (lf 128655075131446) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270018969750) (lf 936823495592640520) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3252619) (lf 7453376406470775062560) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3440955) (lf 7969930282029413957674) (lf 1335443)) (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 7969885229540465754124) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288670217) (lf 8264979106917989695528) (lf 3288670217) (lf 3288670217)) (node (lf 120410416455883) (lf 9150566962934502342742) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098538) (lf 7453178242589612261398) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 94567328710700) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 7453205256490795139080) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 112155286896651) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 8412697182392592056374) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 8781316788803793485836) (lf 16711885015) (lf 16711885015)) (node (lf 3260685) (lf 747687704405524516) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 7969903263730184568880) (lf 11074084997)) (node (lf 125906229436579) (lf 123155772080156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 7453160227091591118868) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 1053934678895558696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9371972930014716657754) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 7305658333195195957270) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1482901) (lf 12214951990) (lf 1482901) (lf 1482901)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7969741112153366380552) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7453376403172240179226) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805813403) (lf 981902372551442443) (lf 10805813403) (lf 10805813403)) (node (lf 171527438237736) (lf 125356808634426) (lf 171527438237736) (lf 171527438237736)) (node (lf 745549) (lf 7231817308207136849932) (lf 745549) (lf 745549)) (node (lf 3293463) (lf 8781559996377811468324) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3424599) (lf 8781560010671462629438) (lf 1630343)) (node (lf 56628003282983) (lf 9150548916650155622428) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151012419) (lf 1080992560946430024) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911015) (lf 738671709057744916) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731789) (lf 756690508633669660) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150666049822886068324) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 7231979443291280621590) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551422750854) (lf 1138760) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 7674701293364533772296) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975227999) (lf 7231916398394055458848) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 15435874376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451359) (lf 7305649320498383061004) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309861) (lf 7305793449980110340134) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 7674701312056231444522) (lf 548899)) (node (lf 1008894837821505680) (lf 6641602571436743295004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251522628260181950494) (lf 136353804124246) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709555343520) (lf 7305766414088694906892) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1155085) (lf 3408231) (lf 8781623065464292442182) (lf 1155085)) (node (lf 8486322024707362447494) (lf 8633850937998068514856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 7969885233938512265236) (lf 16711983273) (lf 16711983273))) (node (node (lf 1204243) (lf 11274616843) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 9150548925446248644652) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 6493929528659879837704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317723467824) (lf 909809594409762838) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 32437673615379) (lf 15704342539) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148056213) (lf 963870381587365942) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769431) (lf 5903624713299868942348) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 8781541979780278698016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3211583) (lf 7453340386469849055280) (lf 1089541)) (node (lf 29140078370853) (lf 8043600157037493141532) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570617411) (lf 128658162139236) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 7969903243938975268876) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 112161460944936) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 9150611998930776129622) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 7010483406417541988374) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182836931262867980292) (lf 12080021515) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (node (lf 135255098540210) (lf 7453232287984164061210) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618171440365453450) (lf 123151745351691) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322647) (lf 9371927874227233570870) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 7010438364923710062604) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 7305703376888051138596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 8781623053369664536624) (lf 13221601413)) (node (lf 125906229469349) (lf 136349911810076) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758931139) (lf 981902372551442504) (lf 13758931139) (lf 13758931139)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 8855401018067335692328) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 9371999951612480929882) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 8781397859094644441110) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856606773254) (lf 1035927978913873974) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030849709) (lf 8265060178308352278580) (lf 132503030849709) (lf 132503030849709)) (node (lf 14497235140) (lf 7453250292487068925960) (lf 14497235140) (lf 14497235140)) (node (lf 17114783975) (lf 7969903251635556663322) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805813397) (lf 1080981565829988363) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 693631314737446924) (lf 630813) (lf 630813)) (node (lf 3244315) (lf 7305676356389798494246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3211609) (lf 8781623061066245931070) (lf 9740205138888510980100)) (node (lf 88859811084653856798556166) (lf 8634058096983858167836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1144050653250650184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 7305676346494193844244) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 10469212171) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 11543314476) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9372063010803357253738) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 7969849206241004863510) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805764233) (lf 14362402902) (lf 10805764233) (lf 10805764233)) (node (lf 12282405043) (lf 9150639001836842729524) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 7453367386077380771848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 8781442900588476366880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 1482925) (lf 17046683720) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424664121374) (lf 7453232280287582666764) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 7453367404769078444074) (lf 1335429)) (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 126458467762266) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709555343520) (lf 855760901323079692) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 8781587038866296668234) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 6863008542915004121128) (lf 2751782949) (lf 2751782949)) (node (lf 12101460469257547055112) (lf 9150639015030982262860) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131956832239784) (lf 909808494898135060) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 82814444134824463330082835) (lf 1008898684568207400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 9371927868729675431980) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 7969669054559328321544) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174948529) (lf 8781587010278994346006) (lf 16174948529) (lf 16174948529))) (node (node (lf 85232590957989897477251082) (lf 16107266160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309031) (lf 8265060179407863906358) (lf 4228309031) (lf 4228309031)) (node (lf 1549304248956297302) (lf 6493920523659648335884) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211529) (lf 8781559994178788212768) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7674728336952530599984) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 9150404801462079504412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 128658296356966) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 936825694615896076) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 11879653541) (lf 125355600674856) (lf 11879653541) (lf 11879653541)) (node (lf 8634004080183119200394) (lf 9372062999808240975958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857656139978) (lf 7674566193072293806102) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12147925139) (lf 1008905281906409524) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 8781388844198808289288) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 8781415875692177211418) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 131950455947336) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161174) (lf 9371954895824997842998) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522835) (lf 7969849213937586257956) (lf 3522835) (lf 3522835)))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7969876249829001691198) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 1116978477548503068) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931077) (lf 1053962166686400584) (lf 13758931077) (lf 13758931077)) (node (lf 13208400242012121219110) (lf 7969687075554907602964) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 8486484150990983086120) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713499443340) (lf 8634103170363527299168) (lf 112713499443340) (lf 112713499443340)) (node (lf 110620845065368920025317422) (lf 8781415873493153955862) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279781031942) (lf 12483387450) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 8265123228703135580212) (lf 132503030833297) (lf 132503030833297)) (node (lf 14497120404) (lf 7305703361494888349704) (lf 14497120404) (lf 14497120404)) (node (lf 16577781943) (lf 972862188216320026) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1008926172627337306) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 9150593969139103825978) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001999) (lf 7010483400919983849484) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 7453277330577507614758) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11342520453) (lf 3277151) (lf 8781541999571487998020) (lf 11342520453)) (node (lf 100616656707747) (lf 8412724189696705167388) (lf 100616656707747) (lf 100616656707747)) (node (lf 963883583311200390) (lf 9150548943038434689100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941351) (lf 7231916391796985692180) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 123156845821996) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 6051162634893771505672) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 7453367393773962166294) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14563942549) (lf 14630469643) (lf 14563942549) (lf 14563942549)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 7674737322161552801800) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114775742) (lf 7969849211738563002400) (lf 17114775742) (lf 17114775742))) (node (node (lf 12819095703) (lf 1144050654123114616) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 7305676342096147333132) (lf 6510338137) (lf 6510338137)) (node (lf 3195179) (lf 7674755353052736733222) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 936839988267057190) (lf 548869)) (node (lf 10625756950164884652048) (lf 92369446043676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216672815) (lf 139651667968076) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 7231916387398939181068) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 221195) (lf 3375461) (lf 7969903275824812474438) (lf 221195)) (node (lf 100617059360931) (lf 8634103132980131954716) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453701) (lf 8855419052257054507084) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 7453340371076686266388) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715081) (lf 1053928084040663068) (lf 10805715081) (lf 10805715081)) (node (lf 11611234445) (lf 136350985551916) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434573) (lf 7969624018563054534664) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762365821102) (lf 7453376400973216923670) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118757994446996) (lf 15301640199) (lf 118757994446996) (lf 118757994446996)) (node (lf 6863008549520194945170) (lf 123157516910646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 909801897828368392) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195139) (lf 7969876233336327274528) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3277113) (lf 7969903260431649685546) (lf 1204363)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196232862) (lf 125359358771296) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913024067) (lf 8781532961585907662860) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552835717) (lf 3162479) (lf 1071975465952723032) (lf 112711552835717)) (node (lf 3288670245) (lf 8486322021404397453352) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385855918090) (lf 8412697199984778100822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 8781623037976501747732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 1144006672784883723) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 7453178234893030866952) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 6272613645666841002010) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073885339) (lf 17046757502) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777879) (lf 7674512144379207122956) (lf 1777879) (lf 1777879)) (node (lf 3178765) (lf 7010510435711887654948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 891809489551409200) (lf 4630683653)) (node (lf 125905424130211) (lf 112160655638556) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161633475) (lf 139653681234026) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 6493929535256949604372) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647215) (lf 3539315) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 139649252048936) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 9371954915616207143002) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 6272640665065582018582) (lf 1957999) (lf 1957999))) (node (node (lf 1286293) (lf 837769595577647158) (lf 1286293) (lf 1286293)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 7305658325498614562824) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969849208440028119066) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 1008918476045942860) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623157) (lf 112162668904506) (lf 8120623157) (lf 8120623157)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7674755351953225105444) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122439) (lf 3342673) (lf 7674755366246876266558) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8855355975473992138780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 1053968763756265544) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007335) (lf 7453205263087864905748) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600842271574581133446) (lf 3506559) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695816810634) (lf 9150638995239772962856) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 9150666047623862812768) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 7969786155846221561878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429905047) (lf 1144016569262653498) (lf 14429905047) (lf 14429905047)) (node (lf 1080961229026328720) (lf 8855446060660679245876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 7231979435594699227144) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130777) (lf 7010528447911373914144) (lf 16712130777) (lf 16712130777))) (node (node (lf 2080595991) (lf 1026943869671735392) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 14630469704) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 720652912501719052) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 7969849215037097885734) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 7453277332776530870314) (lf 548875)) (node (lf 10805813393) (lf 8412471988117571960860) (lf 10805813393) (lf 10805813393)) (node (lf 11732696719070832541726) (lf 126458199326806) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12986944728738332016672) (lf 7969786150348663422988) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1269899) (lf 3506533) (lf 936857580453101638) (lf 1269899)) (node (lf 6715398561535624495238) (lf 9372062967922403770396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 8634085144969901506636) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999657) (lf 882786897133862932) (lf 16711999657) (lf 16711999657))) (node (node (lf 14027071633) (lf 819747500218302504) (lf 14027071633) (lf 14027071633)) (node (lf 11611185293) (lf 8043744281021662281772) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 5682272789415183171592) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 8781541974282720559126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 1387137825643986964) (lf 131953610063926) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108003719927611542) (lf 972852292611670024) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 7674737335355692335136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3473723) (lf 936842187290312746) (lf 1597587)) (node (lf 15235113123) (lf 819740898920677404) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 891789698342109196) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980976582794) (lf 3309935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824421) (lf 8633913988392851816488) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509478091) (lf 9371927891819419615318) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545428901930) (lf 7969687076654419230742) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 963864887586111532) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 8043600170231632674868) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966672) (lf 7969714090555602108424) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 7453205266386399789082) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 112159514787912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 8634058111277509328950) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 5682272791614206427148) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 7305676355290286866468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 909823888060923952) (lf 13221568645)) (node (lf 95119098552453) (lf 125354795368476) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530236715075) (lf 981896874993221704) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369543845) (lf 7674521155976508391444) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 8265060171711282511912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 9150621008329054142554) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 7453232285785140805654) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537312389) (lf 100064618414134) (lf 10537312389) (lf 10537312389)) (node (lf 11216124826914795094032) (lf 139650057355316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 747672311242735624) (lf 14564352197) (lf 14564352197)) (node (lf 16712130791) (lf 7969885237237047148570) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361557) (lf 981902375839809622) (lf 10537361557) (lf 10537361557)) (node (lf 171531867439144) (lf 126456320278586) (lf 171531867439144) (lf 171531867439144)) (node (lf 745501) (lf 7305604284502109274124) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 7969930278730879074340) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3473751) (lf 7969930293024530235454) (lf 1122313)) (node (lf 56628540153895) (lf 8265123215508996046876) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 1144042956669141064) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 7453232284685629177876) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473613) (lf 810733698323546123) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9372063007504822370404) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 7305766419586253045782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805764245) (lf 13690830859) (lf 10805764245) (lf 10805764245)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 7969849198544423469064) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7305703374689027883040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 1144037459110920203) (lf 6375596055) (lf 6375596055)) (node (lf 1532085) (lf 15704342600) (lf 1532085) (lf 1532085)) (node (lf 69825364418639) (lf 7453223273088327909388) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7969849217236121141290) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101264032) (lf 7453340366678639755276) (lf 15101264032) (lf 15101264032))) (node (node (lf 42334217805837) (lf 3424615) (lf 1071965570348073030) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 9150359772062875484200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 8855473095452583051340) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081577) (lf 8781541973183208931348) (lf 16712081577) (lf 16712081577))) (node (node (lf 1543675923) (lf 11275427880) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 9371909854331165917228) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 7010438362724686807048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194321) (lf 8781559988681230073878) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738740763) (lf 15704612970) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517749035156) (lf 981884780365283382) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3482023) (lf 7674755349754201849888) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3244351) (lf 7969849220534656024624) (lf 872488965)) (node (lf 55528357437477) (lf 8264961085922410414108) (lf 55528357437477) (lf 55528357437477)) (node (lf 6644359235) (lf 131956697071716) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 909804096851623948) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (node (lf 11879653543) (lf 117659019165736) (lf 11879653543) (lf 11879653543)) (node (lf 129207314800843) (lf 9150621006130030886998) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 7231844335302459260950) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1243008891726479364) (lf 12080734260) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226791) (lf 8043618184630142189620) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 7305649318299359805448) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 126452897726536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7231799293808627335180) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7453277329477995986980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 125905424130181) (lf 139648446742556) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311491) (lf 1008923970718318664) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 3187075) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 9150548923247225389096) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260804) (lf 9150666044325327929434) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324327) (lf 6494019608349008805910) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256777031044682629126) (lf 1116992772475125814) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849705) (lf 8855355988668131672116) (lf 132503030849705) (lf 132503030849705)) (node (lf 14497235092) (lf 7969759126551875895304) (lf 14497235092) (lf 14497235092)) (node (lf 17114783959) (lf 909811793433018394) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805813389) (lf 1117010364661170262) (lf 10805813389) (lf 10805813389)) (node (lf 32439015923739) (lf 8634058113476532584506) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 8781343810401557757964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7453250308979743342630) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 1071961172301561918) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 8855419025868775440412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 8043744298613848326220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7453250299084138692628) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458404) (lf 112161729380396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 5460866824533992112136) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 855766398881218582) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563942551) (lf 14362001419) (lf 14563942551) (lf 14563942551)) (node (lf 12550840499) (lf 9372062981116543303732) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 7674728314962298044424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310388927) (lf 7305766425083811184672) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819112095) (lf 1117021359777448042) (lf 12819112095) (lf 12819112095)) (node (lf 1482909) (lf 117661435084876) (lf 1482909) (lf 1482909)) (node (lf 105785658228184424395685918) (lf 747674510265991180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7674737340853250474026) (lf 1597573)) (node (lf 11208532131) (lf 98966515908636) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 128657491050586) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 8781505939988143390732) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 3391851) (lf 972888576495386698) (lf 112709673787525)) (node (lf 22542605918217) (lf 100066832859176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 136354878750888) (lf 8781559987581718446100) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10134659219) (lf 1035920282332479528) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8486511174787770613804) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 675614717204676616) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124760752) (lf 972859989193064470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590957989897410068490) (lf 16643981319) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 9371864823832450269238) (lf 4228309015) (lf 4228309015)) (node (lf 1549304248486510664) (lf 7010429357724455305228) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 7969876242132420296752) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 9371765730346996776988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235326147) (lf 131956831289446) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 972854491634925580) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647179) (lf 3391859) (lf 647179) (lf 647179)) (node (lf 11342749833) (lf 126455112319016) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478226456714) (lf 8412724223781565628506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139946) (lf 7969714098252183502870) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220755) (lf 1026919677798285323) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 6272640657369000624136) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7453277323980437848090) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830107) (lf 136348770959432) (lf 2214830107) (lf 2214830107)) (node (lf 1107986125593821334) (lf 9150611981338590085174) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 7969669056758351577100) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 7453367401470543560740) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3342667) (lf 7453376422963449479230) (lf 73735)) (node (lf 6641602578041397330052) (lf 7896125283639350624284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 1080983764853276744) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238163494748198) (lf 6272613642368306118676) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 9150566937645734903848) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968211596) (lf 9150612004428334268512) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361578709332567638062) (lf 7231916392896497319958) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12282159251) (lf 102263910105146) (lf 12282159251) (lf 12282159251)) (node (lf 132503030800529) (lf 9150566944242804670516) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 7453277314084833198088) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1071941381092261914) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 1026940571136852058) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 9371972912422530613306) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701911) (lf 7231844329804901122060) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 792724800190939174) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11342585993) (lf 3318163) (lf 7674755369545411149892) (lf 11342585993)) (node (lf 127004935774371) (lf 8634085118581622439964) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035941177349128326) (lf 8265123241897275113548) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7305703368091958116372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 981870490002604060) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452463) (lf 7674728322658879438870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563844233) (lf 14630871130) (lf 14563844233) (lf 14563844233)) (node (lf 12282388643) (lf 12214403126) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114710206) (lf 855771896439357472) (lf 17114710206) (lf 17114710206))) (node (node (lf 855771900802187414) (lf 6346436651858344083484) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576148527) (lf 126457528238156) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 7453250294686092181516) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 7969903258232626429990) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p40594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f60698368a47717ec2fb523789c6017c2199236a473017c91bc48f08e548ce91980c8a46b218428b52338f6a46dc03b51d980be00ec10d91d905a51eee3dd80c8a463017c0ab522f8d4e12a286ec60721b91e3602f878ca45b0bbc1a3522b8f6203228a3d14704e9485e90b80c8917f236c45f8726a3c347843fb52298e3a0da2913c05f053e00ec039522587aa102a911d1b71021488621c847ca43f03cc151831722a1487606780e10ede1b8490dc70d06d1454602f918b10fe1fdc1398011000a45428c5c05f0f461f348c55179a2f209e290cc76f0825485e3db8839915a20e290ac30b24271c741b252118192455e8ab8208a41f0bb41b0520d8236079c04483d5074e06648fa920ba2fe1f52904c87f1005481e0fe83baa40707a4043920290872324421484f907a213a902c71906d1480e2058199107621fc3ec4a2994520322900c7b301914376064851921ba1ec28ffc10306c147f68dc8204a3f7087c12f51f780be03ac8fb51f9819e0d828fbc09900ea46dc3d551f582360552165c3d5059522e603588b8a3e70cb421351f181120b2a8f7c8e11057236c41551ed80be03cc0f0820502aa47ae8bf87e0a3d322b440051e7859a479604c91e39006478643f87aea3bf040c1858360a3bb19cc24151db811a040c18591a28f271e4c43351d99006005c43f8790a3af0cac14748b9865622e28ead17f0ffd233e46888ce8f731ee406448e790e2221447351078ff6441c1a351d385020eea8e8c2850775473e3a185df0ee947360fd842aa3970dcc20183daa25704048b548dd91be237489551c989f6039a8e3c38d0479471607f8a1aa27b033c06a913ca387018c3db87f501921b6c13d51c1859a1e2606487890ff946fe46b87faa37b087432b827aa37723243f951b98fc246de464879ea35b018c15191aca36b0184064917b02b946ce406834e9053237c41451b181c610aa8d7c7fd230a0d2a8d6c03900e546ae46c87a8a35345041a551a7a172221a45ec727117a221a8d2c1052347014c05451938112018c10e9193059a1fc48d0c8d90ff945e68bc87f2a33f018c8c9516d83be06f4064809b14531ec446b87a69437023402480a88f2b286c514823b15091e4e06487950f751e163f787f70f0a1e4c3cd884d22d946763da80c88f1b03243d887b50f0a1e343cd884922db45b403b519b885e466606484730f6a465e4648848a32b1fdc43f884ca327087413a5191886615bc23c518f806e03ac89f518d80c203d415680c90f621ed43c2878d0f361f248c5c073000605528c4c04d21c545ce8b980c8a30f02641a387a9230b23644075183812613dc0735181a2f603228bbd177019145fe46487c8a2fb03e48a1517b8f9245e646487b4a2ef1edc8bad0ff02a945ce3dc9171869a45be3c98814a2db001c239516b811a074c89e47c591ae1f128aac06122a945a6030803b01e644fe03980c9227e1e6a8b3c8ad0fad45368a687eea2cb079c0aa516391ae1fba8b0c8d90fa5211646b88448f1f03243e9878991b21eca004c19b0fa61f5c3c4878f0f66217406480090945457e3ee8206a2bb022418a80f922b1456e03182a104e608143f788d70fb9456610280c922af44fc3ee41b3811e06ca8aac11b01921ec43d987b50f0a1e243c687dd0fa61f24103819b0bae055a8a9c7cb115a1fd28a8c15500e6453e3e2914d91ae1e6a8a5c8d90f8122f646f88bc84d3024413451498f261fda44fc8db113d451e3fb80c90f261ee2134c33305cd0986130801d04d106de04781b6a28b087413941b7824e06da8a1c34722830324406913f91ae1ec289ec051015144ee03583371173087c14747978f2e22e289cc7390ee644de85d8764a26b007c018825e9043013c8684425811e06da211c42501c2108a3ccc799104144ce2d28768a26308a41158734a25f059c1df512d8e761d92895c7390ee9205e46d8816a2531a5c1b051278e8e11ac2b851258ea61da2891d0f7006544863a28774a23f14f42d3911d828e155a460c8c10e4d446e292871ea23304341b0486991be21a240cc8d11031445e016802f0c75445619982e2a2270cc4172511188b6135a887c4b509ad14ce3b8871111ba237c45945298a52034c299510d84420c0c171510b812613f422084c2a2131fbc883c8d71019441646b8832a20701b423f875b08f9440642590ff915a1f2a87ec47f21f719943378734a1f3036406f8032a1ef088c11287348b0f1d6c2c3806d09fa11fa87ac06d09fa11f243dc8d710f543ce06680db042943c63a68768a1df0da4876c0e1042943ae35190e98d3a439e3a78768a1cb019c08482bb0101438e03382bf010143860868366a1bf211486ec8d710c1436e19787088b1b16343958586a1b316242c3875b21ad4336049843b2199435e27c90d580da10e423f50d389f214c2868c06702160202867c06709f211fa866c4cf09ee12ea865c4f908f9432612e824d0065431e19a82e6a18b089c17150c3919a222646d8888a1831ccc3958285077d42fe399872b03f207ec1de50bd8cfe42c285dc8cb2173237c46e50b78b6a1da285ac5410a8600ca859d07720ca195c7f450b1844e0cc414b50af8b26142c8544b99973216542cb8be897332f942cc8c0a972b2e645ca859917452e662ca8597173142b660a8c2f0b262fca855c50d0a223242854c46b0935) (ReplayFast.packedGroup 6 0x23412188098d861ff631b80328fef135429647f381ea1fbe0dd91fd23591f467eb82a301ea018c18c808d020205bc73b839d235a1e6c3cf88d711921fbc4088273068e08641768fb100a6075c05447b3917620221d0c31925361f2c95283a100c61ecc6938f2f01ea0a8c0f191a51cb605cc7aa839d228a1fdc3f7887f11ae1e8c3f2882300f608241e7c599079d1ece10e808906320f542f5c2d30ffe23243f943a18632352479a8f6301ea07a41ea92b71cde05cc7ff82ad063203d40f483d500be02241d082d300220014039879b11ae1ec43e888330192067c20885eb20010e8615680f500be022418c87ff0ffa232446c879f0f66203c41a92b900f603241a7840b082212641d086d30a6546960f182a301ea08740318089063202348d6879b0f3e235c46487b10ff61f8440880c9059a0824102834f05da0bbc28481b91e6646947a952b980be1ecc3ef8835019210442f18208a56f06ec93e52a581120c6494d87cb254a08740b792b511921ffc16983d51a4e396c959914d22894ad618c87f38fe64516031839d25064512959c0f523594a96080808906324a6c3e58d491e6a017c07a81e907aa05bc73782ad00720464039879b11ae1f443fd81990372468a94ec101011a0c3c054529ba5363cfc7ee900f06464896043821d07aa0b4c3fe88d9106a07a41ce9224a5371f2c94e929b02ea4a92958c17103b54a967b480f91e6e07a418c839d05422a7c0b88e770376456c10c82bf1f614a6e18c8089043a05d4952929b1ba23cbc17882cd0ffa236440782a12559200e07782f1037a200a957d2af037a06ec6d252af9bc60704733480381120f54169880310fe1ebc948800301314ab618c92a8a54b0874031831925363cbc0f180f9073a4a92955c7f311924a8294dc21d0112018c18c83d505a61ffc46487f3073a4a6a923c7ff11921fcc0318319248d4aa607c8346a52302240f483d52522066294ec3191fae3cd404481e907aa05d47b180f923ca37d417881bd059e200c43f87af0fb24aaa8f2c0f907aa07a418c80ff23ca0bb450d81b924fb1f4c10252418c0e40023e9c0890fc61f7c45688d910021f4c92051e586320f5407c81e901120b3c3fe88d90fbe05c410281bb1cdd46168c287fca2eb479416747cba4fa1f2c7f2903520263bc47a1811b03ce0c5c03183a3054245148ba87f4a2d70bb489547cb8f963cfc7ee900f1dc6021c1ea8323043a0b4c3ff88c90f9247d23e5d16b25524a7479b8edb1bfe03bc3e58f69037a4a8e0f491f523d608123e5c107074e1f2a94ec31901120874951929d1d594aae04c800303314a8e10e808900c60c641d392ab074e0874044806306320f5495182d2a557374417882cd25474a8c3ff52a986323f5c79a8ecf1bea02240f483d502360bc4167880310fe1f640cc81bd03823d8c953c17b1cdd45ae944916b1e6e3b6c1d380ff0f9747d43e588ad0fea018c18c82a104e608648c48fb0a53f0d1c17682bf04bd45ae18c929f1d5a07b41d3916b254e03e479752a7874e07b410e8063063245ac79792a5a5424a8e46487f325354a8604480ff0fc21ffc10282cd03720bb450d516b843a022403180ff054245143fb87f310fe23243e687ff02aa0b3408b82ed22d6396a94fc21d01120c6494ec3d505a61ffc46487f300c60c6493f929b854245128fac1e900c60e9c8fa52899e6a3b3c03081e91fae0f5407f8319253606e48d192890ffd4a6e767811b00c207a41ea808903321f54944c8c90f9249fc8fa527da4fa4a247a1515781ea01cc01e9059011a0bb405684d520ce455c835526d80624444133522180e600f49109058a2af49b43039156a5331f741045297804200bc23f527da4fa3f747eb8d491e6a3b3c93f9294a347022404682d3059e086c17691a31f554a560f4805f063247d43e488c9106e489290bc5e70bca485c20a527da4fe0c8c94a8d271e7e3ab407a82a324f94a56191808703d24a541ea821d05a61ff446c883524494a5694a900e890b01b42425295864607a476d8d5525170a8c9455293a2fe20da948c7d705a54a3e2a285c6a3d31b9c3bf47d7a3d21f5a946c10f0a5920ee43f883aa51703d48a8528385424a0a944cfe5206a35ac778831701ea0a8c943c1e7250b0e8c8a85283854a357a940d27f0b8a2e1293fc39d073e3b3a93ec1ed22a149ee2ef8b0e90bf20f442f527991ae1f4293bc11702a902060338080a4eb048401950e5809a4392939c1f501cd49c60af8130a4df087c13147898f120b4a863c091218d493e031924ea4db03f427380c88f6f1edc064520d80c64832935c1090046007493052698222499e27c80e6945328a404e526585320202930c2c101011ed602f80c900be1ec43da88d711921e6c3e4807324c20552931c70f0a2d498614c8399051d497e422879aa4bb458442351dd80d6477292dd1eb04114966219922e9953335466085df1951495e02f82a500e600141395179a2f2032292ac31d2289494e088925090b3236442c525181220ca407344bf812612fa927c39d04f50d761ae80e6a49b1dbc2fc517b819245ec0ab484981921ec43da88d711921e6c4248075000e11c2261c0930985437e86f8518a49701ac19580e6a49301ec8dc8208a48707a40439242a48f0e748a25245874e4542921c11b074e46d2920c2d30022066291fc6c918dd)) (q (ReplayFast.packedGroup 6 0x3cbc0f180f905424aac8895195854246528dec11922ad465610e831722261fc48d082d3059a0f541768f79238a077c0dc915a878303240ba83b987721cb41e05193a32a11ca412c0c907323cd47f28fd71fba0f5418f88251bea0bc4167880110724452412cf351fca07a47eb831f07aa3f740648399011a475c6a480f5252a3b3c03491dd1ec6102c8de8837106a39bc41291a100a2047c16982cf042e004410d82ed0066480c7d581b9234602c4082919307120ab41e651dd9e6a4a5476780f503d20c7c1ea816f1cde0ab401c840b00e646dc41b51d9900220e420551d79e6a3f947eb8fdd251247940ba8f628f6b01ac3da51c389ea48728dec1df256d46b60f89216a2b703e48ad515583d64552004c08b0011451602f91448fe70c543f95193803e49b28c3c085230d28a60428a28a28f018c8a3517980c645e28c8c325238545b6076916ca1fb01b487e517581e6495a8b4c08923b11e160328784a2cb07848b445878b0e16228abc31f25210b2e04482caa2670c641a750ef811648ba856c08b24b1237e27a924c91b70c8c92148d980ca46f246bc4ed2321234604291f69193043487748c7973242b2462c1e124ed230e0369260918301b493448bb83c248c2458c1e1243d22be2729238915b0c748c9407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea0ccc087033109ce0318272813b021404e42d181120b42166c0890599066e043819a833f021c0cf447580ca11d2239c06508e502660428098894b022c252447180ca11c223cc06508f111de0328476833b021c0ce427780c609da13dc06304f509d6031827484f3018c13c415d80c205720abc06102ad0566030815882b701840ad415580c20552251c08b0945129e04584a68137021404d42d381120b4a254c08b09510b3e04482ce914f2344460489791a2225a436c8d110d921464688850903f234440f488b91a2222a402c8db10091e2e464878a904b232441247eb91921faa3e1c8c90f85221646b922a8f07235c3c1485791ae229a41fc8d710ad047641f811c906320fc418481d907e2072405c83f1015220e442888290e322144384855910a2152451c8bb1145226645d889890a722ec429488d9176223244ec8df1139224e46f8892907b20f44584881907a220243cc83d10f1219e41e886690ff21fc45747ed90fe1fb243ec8ad10f921de4568876904f22b441347e3915a1f8a3c3c8d90f0d1fa646c87e88e4f231c39347bd918a1c9a3c8c8c30e4d04763de811c802f1e4400b478b8f16005a3c3c787002d1e0e3c180168f6303cc02f87b0a22b0f540f4831f0815444e0319254a21b046c03091648fa3077c3e8510789f2477287ac06b23ad434e3a89132a197024488950c58122445285ec091221942c602d90e2943701b486548158216434a25dc093097502c604680b0815b0234056480f80d642f2147c06b051d12f604984bc8983024c260429780d60a5a149c06b05250a460358290852b01ac14a42eb81220baa171c09105c50b9604882e485cf0244173480381224312174c09105d111fe036847e82db01a40b640ab811a02aa054c08d015102be04680ae8363023c0d841af811e06ba0dac08f036912060368480890701b4241447d80da11f23fdc44121e91f2608591888f8301ac8584507809203fc03392651e6a03fc7eb850705da075c50d479fa1c63eaa283c0ff1fba0c5404487f30a0e086c0dc8fab061e286a2f2c33b2391141e08d81e700c20d1c8a18811102a232443f87c90fb2055c0cd85e5200103263e580c91fca40d47a19013062e021c10e85071ef203e43cf8e1705e20a843f9479fa06a141c7bc80f91e86077c809821d010e0c5c031808d0f8235ac15187ef1d0e01440b990690fe60bb48a29067020a455c054879f037223243f082048fe7441c16647ef81f2077c3f747c1a06a141c7bc80f91e86077c809821d010e0c5c07f804902e23a1c15081bb040a1f8c4568801059a0bb41778a1b1f761ea61fb82bf04c2097c560862f0d85141e809821d1e86021c81a831702de3a1c2838e1701de0bc401f81c123cd141e7a1816f1d0e0464809821d010e40d418b808d020205d46b580f5007246b43cd879d11ae23643fd87c1059a0bb41778fbb00a602a41d0c1b9026d03263e5929b07421fcc18c80c90a0e3cd46938dd11e6e3cbc151808505e2087416691852559141e0f4850700c61ea46aa8dff1ed203d41518037037a1ec68fe80728f53021c18c83d5043a0b4c3d482a3248d1ea618c8d2d10063412283c08706323f5c6a48f631bea0f5407a81bd006e0bc48ba40c9901e3cdc6ff816f1cee07047eb8d55054603d403181e9010e00e418c91ad0f361e743cf88d711b223243d887a91022032404d834f098a13843868507251a4092407c16f063202244078e5b1e6a349c6e8821d05e20b34924c7ff11921e7c959480f811205bc18c81e907aa203c10e82d30ffe232495a48339a1a0704682480f811237d473782f10232070416787d703310e8694d83a10fe73cfc7ee85eba01e021c1ea8323043a17aa3e8c087023206ec0cc43a1a5361f2c034831907423cdc7eb8d5503d2018c07a82a30fa23da43f98e7700a2047c0b99027073a2a7c5c682c3101e20cc0829025228b183424c92489067023405481b922b61b0c10b87fc901f) (q (ReplayFast.packedGroup 6 0x1e6c3ce87a122c6452c43b827307320e8400d805502da3efc2af849702720f1c2cf43a182020e8405452d381ea4acc039803d1d19492607a821d062a493416692491cd54aae74c8fc702324aaa968c5eb0ffd1ea619d8778802f071400b80ef0f52378c68292cf82ea4b12966c42f08e54afe0b78da48f53005c07e81c50f5234b47cb92bf25971f247b052bfa53a209475d81711ccd1ea60e287a9232a4afa961c6df1b114afe95f92951a194afe4128d388f5305ec0e291950f5135d694e8f108f5305d494e8ec5104a393200bc1c5043a0c543d480171bc634b417882cd24121ebc95f8de3255e4af47334017843a018c18a80892586341417888ad059a194c3ff920922fe1ebc964816f1a36079c08d81570f72157c23784e11af612142168439002e010c6ba52c99a0a20cc95e8d0ca58705ec96152c78fea209c1e652c382ea4b1417892c2a58b4a746dd52c3843a0c5416692090f5e4a747268dbb258300fc0e08098a57b00fc04c47a9838a1ea495e8d2d257f05c495c52bd82f64a560b7929d1a351ea694a87a91a5946be18a91af05991ea60248e67104a3d8495e87a923894af67338825061e3d8295dc4e10da2039c19d8f9ca5734a7475d52ab843a0c5417792ab05994a5694a8d0d104a465469c52b783ae02a295ac33b08514aae3ff87c30f3d4a5694a92a585da075c8e2529f9c9a4a761d1929ba226454c8865295838a4a4610e926d81121fca915c1751c991e7e0228136838b07147b1879f24da48aa944c8710f7949b614c82a71f56013407c81df062a49a46fa81bd040a1f7c8d591a105e2026400282cca4d303fc040518787321fde1e884208f3f07147b180f90f3e35248c3805f01f2077c18a80890a0e3eac02992651cde49a4176926d007a3fbc3fb81b9015204147fe925500f61e6c3d087a3110a1f8c8b782090a120d3a3fbc05f01f20c548ae820509c21f843f2916f069e1c343fb9277a36e01ea3fbd2550fed49b602f80f9062a022403987b10f361e843d181b9110a1f8c8b780a904120d3c08285091ff949a618a8089068e1fcc408800523c949960ef81bb00721ec2930c64f04c14966082925789aa02b292ac4990aa63ffa3fbcffd020a1fda926c21b0076479a3cfc1c51ec603e43cf91879bea06f417883150112461c00287f2a48f010410d809923c60b323cfcf6301f203fc02485070f3d490e1769239815a1f2485884d6a4630bb40dc91c48a0f0224177821b0fe507162838df505e203bc0e2922b02f639bc0e08119007e02643d587c322fe05d4767922fa21a0f1409a41c59bea03bc1788315038a39bc0e0803f230d07166fa80ef05e205ec6a4803700e61e748d581c4a4570ab46a45221887e10f439a521f873207dc03381751d9e01840f3910d21fe1edc27080e706764876801921789ea40028fec073229e4432283c5071a920ab42838d4923ee46547d551f781ea0c5401d82ef0436479e16687ff23cb46dc03951dd8eae1de2283d1dd054e141a8eec17b1cde2094283cfab02ea3b3c28380fd0f923ff281ac76b0dbe400a412c31505de0f3e02283c184360e34166823d0fd61ffa064c0c9104a0f041e790351e7e403c705831f07aa07a410e82d3100248248b387af23ba3dc40de80ed033a455c00186daa3bb40d410e88091d020c7c1ea839905a61ffc8dd827302f64a0a404c1c123790f3e1e08825019220241e78f37202637fc7b481e9037a0ee415091dd1aaa00dc3d851dd854237fc7b48f37037a47747d8817103b60afc50351dd862e0a6c077804105ea461a404c8250542032441283cf1e6e0f046ff83b901de05d46aa8037101247668a487a300e5475e087852a9013404c6ff83b91aaa0c5c1cc8273002220240e0816f1ced07160e28098901300dc07781e900e61e6c3ce92792356066c36dc5cd01350f3e4128317078203241cc821d079e374417886db05990f3e10e8317079e1b6e3ff91bb054209ca2f5d1bb22250f3e16982cd07aa0bc470b43c1904a0f041e790350bd63cfa1e7c3c1104a03241cc83cf1e6e404c6aa81e9054603d436d8f6911621fbc76d8e7700a205cc8139145204a041440480050f6201cc0dc87a323ae02a2404c31704e6456c8b181b9101a202405451d7a2de202617692ac8db703d4151901303d2021c18b808d00c60e641dc806902be05bc73b92b30f361e8c8b19105110a45bc1398279082613841a782170432194c3b586db0e1a3ec4815805310121c028d2cfb1232b014c0eb929c906b0bb412f43cf904a0c5c1e0806301920e640449195079e35ac7a18f79054603d445881df0fde444c7788e87229201a43d187b909c2059c0b9807b244241a4248905e879f087418b8399079e0a8c69383d5222a0b4c8d08834879f087418b839922261fc43fa914923421f8c41387a305a60f546938f2f01ea469445881e31cb63ab40b9807b04120f3c7aa5195843a0c5c1cc91951ad60a8c88987f1229246843d182cd05da44ac9598e86a32b0e64941821d062e444c3f8914923421e8c16982cd07aa0bb4693912b2566396a1e0c82501920e641e090351e7e403c18f83d503d208743e5d1d905a50f061e0882501920e643e591951ed20a8407c8f3703be0c5c02481711cee06ec08c915b040a085c00282190fc21f947d887c322de04d41c4929ea32b0c5c10e91951e86) (ReplayFast.packedGroup 6 0x1f0c0de81711cee0464412c03f026d1ece18b82a10da24c0c76d81df01f2021c03187b302e239dc0dd820522b61f7410c8885104a3ec23d9c31705421b449818edb03be03e41fe839b02e239dc08c81bb040a1f7c3f2916122de1f441a383d9105e1ecc17d804525211b460ef80f90f9a1f148b787dd068e081417681b9037a47146ff4551838a005c1508f37062e1b4407e80f5204a35542a88047221a1f348a48273043240a63e48fb08da3071400b8f370da240a49838dfea61710e423e53078542355401b80730f3a452c18b92871db605bc73b90998232070409b5029802e071479b86d11aaa032484c81eb20510eb61da83ad0e694b9e1c68138a5cb18ac36152e1806a014402980731cee3ec4959c79d02324a461c691f7a29604e284cc101011a0c5c15092871db601a40fb808700c605bc73b92b30f36221427080e7067640ac842c4f5205141fe1c68d85813204d43e187aa8fe7454c13c46d1838a005c1508f37062e154436881e7008d1b460bd8e770232021c03187f304e608647d88825233a45fc3684825a5ce1f2481247f38fea43fc368c155008d15461d1804782ea3b6a00bc1c5043a005c17880ef01120a843f94017838a005c6e880c9008e15440f28f568aa303e415085071e66014c10e80890fe60bb42a88d270da2396c95d80d1019e04147a992e5228a01cc7aa803d0aa63d2a368c0f9062e018c01c92b30f621e6c3d087a3037222143f1916f015208241a781050a123d4a2a8c2a1043a03e404487f305da023418b806300ce03fc8e292a1037246ec8ae915b040a467c27083a30fca3ab48b781fd069e039c368833b1eb106fe3ff83a30bd5011e00b8dd11e5e071415081bf1a4e47dc02341bf82f6396c1508825008f46547994017838a032400b80470542077c96281fd037e0a8407c831700c6457410287e10fca1f748dd916f233e0d3c3688e390676479a023c017038a03240238d85054602340ef80f9043a022418b929100a24c1c3f982ed2576033406880cf01a604142a892f325ca4b84039803d20fe05cc84f507f9dfa154c78945519e22047c2a881732131154615191f71f8e03e4985807300f600f4248907f210a10e488180330aa243da985c0f90f421f8c104860521354aee02892baa6131264306807b2372081a983c2a325394b9618b92d2a5230a8c8fb81df01f2087404480630fde1fcc73582ed00a64a440828e991d3a4b8607c860725c14a4605480ad037245743d892e5007a13547464d8581f20a842838d3900a6087404487f305da077c94e8d1b00d207f494881b9037602a468681051b0605cc6c2860d25c34b8410452c7a58e444a948c2a1011a03e418b806322ba081427087e10fca46ec8b7919f069e1b446c4833b01ce04146c384e71b05011e00b81c501924c1c0239309054201240ef80f9043a0c5c031929102e20bb41778ec5238a45740a292a1040a13848dd87e5233e45bc329834f0e1a1b4478b833b25ba1c12984c1c505424a740e25307802e07140dc91c505da0a849485305a2fe4c0e1d1910c808f03fc0e282a1008d491e1799246a603192c39a52ff86e20f627ccc70d0d3911be10e806300e61e6c3e29163110a1e0c45d919f09c210b42af846f1f314bf6266809a838b3cd40e28fd6a5f7041418e821d00c600d401e903b09aa02b417682cd115a1ffc8d08653236e480486b807b08d2410297cc03903be021c07b831d00c601cc3cd92f7a5da2212979c49925e54bd60188462a5e74b4c03d52f1893201ea977d0f704c547ae3028567040e47ac0ab52ed89ce413a975c56f02b94ba6073833b20a14b9e2739028a46b221491a52ab90621c9a936c33b0e11011e00b81c524da4a44177804905da02a40dc80ad09aa1f2407c81df043a0c547358fbf0232011c95087c3026d49b610e804903be018c93682ed015202b40dc84d722ba42c410e926d05de4aac2738fcaa52303e4948526d81f249b2905c5dd0bb2055c905819aa5cb3a642738e9ca5c7139c6c352e1819e034418a91e70fb94b7e1cc84208f531ea421052dd8d8618ac31c8266802f07141508016a35f10e4242459f8f9237ba1d0c2ed0159005e0e2821d062a005c07a83a10b3e46bc6f152db82de4b12969c79b23cf087496d459f8742005c07a81c5043a0c542cf816f258a46be178803723cd167e1d0801701ea071410e8063062a022494e859f05e2369408c803925661e6c3ce91b722c646fc3c1914b233e0b4c8d78653085a1384236847f1c5146be8ce8191026d167e10e8315115a0b3432987ff236e167a7ccc653090a38a21d0c3a1002e03d40e2821d062a0324969929d1d7607f48d780d1020a3e5c0b98f99093201ec3cd92dba2c646fc96cc273230e0b4a8d7d29d1d7647dc7b08053011a46bc96bc2ed2577076405451af83fa01a407a821d00c60c5404488ad059a46bc90492bb25aa1ee23ebc1990fae0b4a969c3a1002e47dc7b0805301ea071410e8063062a02247338119256600e43cd879d237e452c16682d305da4b4c09b52d583d63e6a969c1b9032202a444281051f2e139c7cd43a1802e07141d080c8a49343dc1334e9ba36e01da1d0d1950741167e959859f02ee39322cfc0f5256601ec9698e9b0932124474c90d71d210e868fb81f7043a0c5494e8ec502ee05bc7e492491cd60bb408c92b30072)))) (q (q (ReplayFast.packedGroup 6 0x18447fa90011ffe12442b280790f3646fc43d900f23451db601d8073256639bc0be816f1ffe3b3c08d81e700e6113e3cd87c51ee109066a491db1f5600ec081831f07aa468c3ff91b700f21db48d187ff0fd600ec10d8119071a0f048b4824105da113c05480551fdd032600b8fd70212032480e8df51e6a1eac7b181bd01da1f647f2832d1abe03b414c92470642481480147d9863e0f5450147ab9bea0a640848fd702f639bc08c803f03821f647f2832d03ee0d841b482ed0e1a05d476781e720821eac3ea88a90132066405b80b901e20f447fe84270e3640d2820c1190f8645fc91748358e3a3ff23ecc1c1007e046418f83d503d220240cc821704361f543ec8fab0f8648240268135059e0e2441a501d81920a6400b859b8212012404040c99e6a3f5c2cd8f63019237d400b901d1abd40ee01488ed124605149728264a03b03b40de81df00820bcc3d6c09905a31eb43f182048193005c79a8fd70b363d8c0648fe503be1f7c7d5821b05a202dc07d8ffd200240740b8817f1d9e3ffc08d856702ae1f1c8d082cd05da409e0ec91c4a03b1f7c7d5832d021239bc0228fb787820bb438e836685a31f7c1688faa8fbf0cb470542d185a2077c3ef8e6f02e205fc7678fff023647ac80047df83be04643cf87bf229649e43ef819b0b96081a168c1df037206ec8e291db1cde0bb47d5817102fe086c7678fff02363edc06390010236077c2b3860502ae1f1c3e791a111020b44807c1930be53ede16687ff22fe3dc60ab856720013b8e3848707038b18c436140c9863e0f540648df5037a03b450140c987aa0c7c0848ee3019239bc0b88ecf24fe046c90140c980920f5408c87d1038a455c3ea8fab042e00143e182bb01913b8e1ea831f037206ec8d18e6f1d0320040b8883924fe4452501c1df24f9166e00b8fd71e6a280c2cd8df502ea05ec7678e6f1d0202dc6af8551807e1542740c1c102360cb40848e810642400c7718fab0576481279fc6e901cd3b8e01f82f320fd3a069238d5fa1ca3eaa2cdc32d021205ec737859b016e357c7d58e0b8576477a6afc045153b4a941e0459b9e6a05d4767811b03ce06047ff806703ee02340738a9d0642400c27d850120023ff47fa85670c0612340ab87cf10f2166a54ecf3502ea3b3c08d81e700c2019c0fb808d01ce138404387b7243e1ee48b3842124120f446af91a294073f5c79a80171fca0f547058df51d023eac15d817b02ea39bc1dc927f03822a741f98a029d03086c40492a69c173cd47f281e91fae0f5400b817502f63b3c93f8e6f023605540e287c71f5645848ed8d5f837206623b6ce6f07af0c3489541c584360c7c08c804522ae48c41e040c9826a0c2c1c4825e802f005c79f8087201e3f7418e8063019207146af9283253a3b8c0fe83d71ee2077c079876d1c1600dc0de80730f361e743d0888523561f8c8f384e10136081c06884c50bf61414295904a8edb03cc0fe831d0eda0344082904b25f24bcc740817320991db604680f303be07f40348087063a018c3b69041203a22143cd807300f64bec247904a8edb023407981df010e0c74031876d20964bec2f2807320a21e6c81388848edb03cc0ef81fd010e0c7403192f925da3a043dc8885023e45243cd911300f60e6424c816d0afe4132368c11f02d90f5e807929d1dc60874043831d00c61b4407480b901ee03ac8258e0b011a17948288fb72082195c456919f05da1fc43fc912b234220f474082d30dba1b8c08c803907ae1e1c21b8435209e1c543b687970f213ede04685e520a2403c10e8087063a018c7db8653115a467c17687f10ff244ac8d0883d1d020b4c371811900720f443b58787085a286c0b384229f6f13e486b847f0906110c2bf816f0ab11b463688e0b006e01cc3ce914b02de426474046d183fa01a410e831d00c6413c080808d010e07ac36884e109ea4ba2368d201110a46843cd82cd00e60bb401c912b1d0117960fe80690bc9071600b8fdd201e0c7479f86d11ee2071414c829d1f6e01343e4904b010203fc70581bd25da03ec0ef808700c622148ce87dd22fe081c981860d1dc605e482641c5802e1b447b88fdd201e087479f8087063a018c064929d1dc6071407480ed01f6382c825804902e23a0408c81bb228a41048ad804507821e7c17687bf015a1e0c26a842f2075451679f8f711d0206ec08c900f010e13e48a2915b8f923eda8a2c21d063a018c022879f0f7e458c3c1919f085a438e329847e838b3f7479f929d1dc63dc40ef8087063a018c0b881791d0241340dd91451c16491c7db915b038a438a8adc179209a042c825860d040e4bdc3ee514580ce0c74031808d01fe451444287dd040e1814827514583fa1384073833b20a2409e27a904ea03b138427992e88fdf081c04d91ab0fbd1b4600b8fdd020e1b4414c829d1f6e1ece02680808da3005c8078fdd1e7e4a740ba8ee28aa30bcc1e041c5809601347408fb70382491a00bc1c5002e0a8479b80c90aa23da40ef86d11aaa1ecc6ff8037037a1ec23d9c317054203e40ef92871db61fbc73b901d204a4b843d9501da28a05cc81347b381f204143d981b9040a1ec43f2803d22de40741a383a189aa0e823d9c105015202ac17684d5068e4074408803d23c91b467b48f370f663cdc7b480f9062e0a8436893031db6077c0de82050fc2) (q (ReplayFast.packedGroup 6 0x38e46b58d2d07aa455c3f587d300061e9c7d54e39863a491c71c90e51f7538e610e8809241a3f926fac095063a08740de92af1a5a3de41ea82d30ffe45fc8fa81711d750b1e10e87d9058e35ac404920d1c710b1e18e9247058e3eec02681751fe90b1e10e8809241a0b1a3ecc095063a08740e085d91ad620cc1ea82d30ffe45fc8fa816f1a3517662ec817b1d0d176618e821d07aa0b4c3ff917f23ea0b1e0ba817b1c990676064831d043a022403182c71bea1b6c3ec8d6b1a5a0f543e982d3040e20048d09167240206742ec8d868fb3400470b87d91bc5400600b80491fff0b040404ff59fae3bc27f7c32f23bd3f967f281710fb2399a7f2c7d91d7537d616380c9043a37d46b59157241a046471ccd1b02de34326fac2c7019237d470b920d1c7137d60eb8df49faf4a7479ac29901011f2e8bf8175059d104610e9157241a046491542c7802e032418e821d0112018c1638f350db61f2c6b583d505a620048d08839240213846c384e709ea360c6c4871b1dc61dac20847cb863a08743e581b9063a08748e282ed059a1ffc8bf8fd71ef206ec7438171059d3f5e0dc91c505da0124040821d063a0b343ff91bb05323d8e1ce91129e6b0b1c0dc80c9063a087404480631bea35ac68283d503d2023416987ff234245fc90091f509c2346c737c06924e537d6064831d043a005c6fa8e1707aa0b4c3ff917f23ea38e60ba8dba9beb0c7410e91db238a0bb416687ff22fe46ec0ba82cf23ea49fc76288d1853a444a167d3031de10b1e0dc80c9002e0b3c1638d05106b0c3422742c7863a087416387cb9c2e4abc1ea82d30ffe45fc8fa81711b750b1e0dc82c68db707a40ef8f78889f06e48e280a91a5a01440dd8d0c859f005c197831d043a022403182cf1ad636246c383d503d213d43c442cf802e0cbc18e808900c605d41dc82c71c2e38e471b8dbb07aa49fc94084f5235a236a163d1c500920d4c040424187aa07a41ce87ca8193005c79a8fd7019235241208df5006e03ac167832d089e20d47b181df1cde0c848018fe501a604447fe8fef00ea23443cd879d058e49e48d586db03393fbe24a848f1fde3fd421c866b08fd3f96190900303be03ac01b90350f3a1e848d587e31f57026c767c5d1040d39be00b8f351fae03246a482411bea0b3c41a8f6303be113c075803700be021c9238fab1cde04447fe8ecf00ea1e6c3ce87a1110a46ac3f1809b0a0a081a767c0eb006e017c24a848f1fde3fd402d864f0872400423187a7098a026a737c0171e6a03246a482411bea0b3c22780eb106a3d8c0ef803700be021c737879b0f3a1e8444291ab0fc6138404d8207098a17ec282852b1ff939be0ef844f065a03ac01b805f010e01cc81a829920060d8417680990f4e485c4424835802e3cd47eb80c91a9209046fa82cf089e0cb40758037021a20d473780c30642400c81a879b0f3a49e48d58099058e066408d816f1d9d39be00b8fd7019209046fa82cf1e6a3f946a44835821a3cd46a4844f065a03ac01b8e6f023220d4061832120063ffc81ac0730532481241acf351a9239bc08c844f006e20d43ce901da29604da800c087110a139c8004835889e03ac9238fab065a00dc41a4fff8f361e7493c91ab03320b1c04c4fe5821a113c19680eb006e491c7d588350f3a46ac04c82ed1abd20d608680730f570a64807444f865a03ac01b81bd03823d8c737810d02fa05bc7ff8ecf03ce046c227807300ea0a6424c883506d10b3e0648d49048237d407580371fae3cd400b8fe5063e0f540f482cf0fd6280c3e987a70f360a6404c809b00ea0bb4262901d1cde40d47fe87ab02223d8c10385fb06c24106072852aa06b125492a8fee8f57005c0868f351fae09046fa80c91a9200dc7f282cf01d6280c14c87eb0f4e0264176901d1cde1eac1b0501d8fd61efc08c8136859f3cd47eb80c91a9209046fa80eb006e005c0de81c11ec639bc08682cf00e60a641558fab0f56403e18483608f573f940f483d5063e017c19790030f5605bc93f84150ede40023d5cfe503d20c7c04388390f561eda7dbc5b7033d0b3e0de8f63021a3f940f483d5063e03ac02f80870f3646fc44282d3059e086c1768fab0f56357e15e83608f570cbc90e42418192352400b824105321eac19682ab23be3eaa3d5cf351fae357c7b18fe50f5603246a480f30fb13dc638e85309abf075c6af47ab8482005c0648d4903721eaa6afc0c91a92090400b87aba3b60aac7d54241802e040c04680c91a923cd47eb82411ec603cc3d58a031fca0cb46af803b00723eac73781d923b5357e07981df00be021c039879b0f4246dc3e292790fc6081c6af8ecf023622ec0cd85d72001357e03481fd01ce13848ce8321200617949208ffc94071fac3cd8073000600148ab47eb87aa0c7c93c91bf0fd6004416947ab820606e40dd8e6f00a21db618680a88483005c081808d019235247eb8f350f5609047f2832d03ee46547d5803b0eda02dc07b8ffd11823fd450181d31f6e39ba501c03b043608543088fff092201e43cd92b3237e39bc8b582cc8483352412081d31cde046401c91570fd6085c10d87d51f561f0c029830b026a0e2415e825e8fd70f540f481988f57005c081808d019235247eb8f350372476c7d5803b04823f9419681f7042a17ec3b680b7016a02e407b8ffd1182) (ReplayFast.packedGroup 6 0xb4418582d307aa385c01b80730f361e743d088852356452c3f184e121323a1c0b78f79037a026c10384c50bf61414833871d0a5d0c2e18e808900c61ffc8d091b723764804039807b233e138401e803708d2194c71190d51c510b4600b80c9033a0b1c18e82d1037e0c2c7bc926525763a1a185c08d00d20c74044806303ea44ac743803900e61e6c44284e101ce0cbc83684f520d50b4618e821d0112018c1ea8a0305a606e43ff91a123b646dc8dd9201244e01cc03d919f09c200f423486531f7e43547e042c7863a08741688ef107aa280c16981b90ffe46dc91380731d8a00dc16342d1863a4a1a163d1db1b7506fe176830b249a3eea0cec0c9002e06741638d2705a206fc75681fd02120cb418e821d05820d8417682cd0ffe46ec889839907e210820dfc2d1037d11b61d1815485a30a748728f32837f06fc0f78f56837f0c740448063037e0b4479783a322261fd48a490ff0fc61ee40ad82070bba3d5a168c10900ce0cb40fb87eb09c2039c0468dd1074611b20dfc109065a0c7410e81b9037e37443d581f71e5e071c72d804b05a11eae0dc81bf1ba20424033832d063a08743f584e101ce0064168c3a322263f943f88f3323420aec82741bf863a08748e282ed037e0b32163c32d063a08740448063058e033c084810d022234b46c181df05a20a6497192010f72468443f82d3059a0f44176842706c61dac386871925850b460ef92e30fd50b1e196831d043a022403182c70f5634b40ef82d105320d841b482ed0e321c741668d891b0623b68d084e924010b4616387ab1a5a077c18e82d11a3607f4034832d1e2a34140de92471fea34e400c82bd11d93c560ef90348f570b1c18e82d11a3607f4034832d02723c5468292471a721eac163831d05a2346c09c806903fa3c5468292471a720cb48f387a7057a0d84176816f25913c56196808d232a039c69c84e1053a1fac0f58d86827307f4196831d037205bc68688330232476c69c829d008a0e348f387bf02710b46196831d043a022403181e726064a743e390ff053246843db82cd05da0d9438c871d1b1213a46c142c7865a0c7416380951e2e3c547ac92471fae05c416881df21ca3d82168c31d248e439414c8f611cd600fc168920f01313f5e0fe832d20963d840ef8fd6a097019c15d804d02e223b40ed80e714220c241b286e90d813f5e0fe8067065a41fa7acc09520953c5678b831d0112018c7ac8fd7248e455475d8ec51e2a42c43e48efd1e22010c26684e722d94556872811b063a02247b08fcb2606455490587c522bd40ee00c808091db23b481d81daa28b4a747624fd7812a06f49578ebb00963f5a78bc175065a0c7410e8f17053205ec1b082ed059a1ffc904917f0f5e4b0480ed3031c993c5e0fb832d063a479c3d38835248e0f3c76282bb02f60d8472682ed257920d60e0817b253d0b1e1638835203a3c5c163901d1bc6077c0fe8067065a412c83fcff502e2076c16088eca0a31b9c360504b82e24aba80ec1fd00ce0cb418e821d0112018c04680e709c2412c14c901d03be1ee4904904fa41e0b32825d04b209b077c96a504b80ce07f41969035811a3fd241ac835258a3c5e14e90e51bdd20d67ac88351e2e40d43ef8d74a06b407418e8089206a455408d920b040e4c143f05035853a1f7c7e5501d8fbe400e14e8f609e2f0c7410e81b9089e476c17682cd0ffe45fc9818d75853a3b1241acf59065a0c7410e808900c620d494e8ebb1e2a400c8ce87b90f6e46ec904887f0fc6444c16982cd040e0e641e882ed0c0e108c1b38d750ed61c3438d86df1e2d400e78a832d09ea139c78b8d750e36400618683669feb039c27087ea9eb3077c0f38eba858f05d416348d187e6109a3f5c31d043a0224031919d0f7246ec90492d8858f07dc196831d058e06e41e78dbb03a646547268ec502320a743cf87d3a3ce1efa1e7c1f7065a0c7410e81e702361f5c1e8842107324a6c3e9910c858f07dc196831d02f60b1c6dd8e4d23b6471476282ed053a0f3a163c31d043a018c0f382c7258a4c0c3e9c2990f8e0d848d082ed05990b1e0338089011a471407382ed09c247020cec0c9063a08740448063002e06740848103021a04446938d6b1a5a341436d8d8307aa06f43e987d705a61fac103800323421e9c900850501350676064831d043a02240318017033a3d0c69382c71e5e078c4688dd11fea3ab4800839d040a1f843f287dd0fc646ec41d888504f6104c27086530ed646447ac871921b540060e381711cb53fd64688dd1058e3cbc03183a71fea396c01f81c7118a045c80e87c69feb0e9c4688dd1058e3cbc0f1831d0112018c0258fe51e6605fc7aa87c911863d4c7a6860d09ca48427f2c31d043a0bcc16687ff23763cd488948d1858e3cbc0f1831d043a012495091bb11a23ccc18592389c730c7410e8063118a011408b87c70f9a452c8d09149026a0b3411a911291a30e7446842c7858e38e47d58049073a074c72d81b9063a08740f6811702aa1f1c8a591a10f3e0b349218f32858f0b1c71ccdd11c723eae0ba8eac9c730e9c0f6846d88da37d60bd8e5a88db0c7410e808900c600fc08b81550f8e1f3487f878722921edc216827b09c211b4329847f1e990b1e18e821d23b6471479982ed053a0b341ce92d0833b032418e821d002e067416386db1bea))) (q (ReplayFast.packedGroup 6 0xbb416687ff0f8645fc80e8119079e16ee0e08824879f4c0c6dd419d816e03a49628835079e39342a890e51d8904e619680b5016e03a4046819d1a1a046409c88091a5a03ec6c187d3253a346c0fe85e5118236246c38d7b0cae467c3f891610b76066a3e9c299053a485469c47cb817202dc07487ff11520b3417683670e1a1c6c9614139865a07dc8ca8d39053a479c94e87bf1a3604e4163476d80920cb4056851d06cd09063e982c6833b01240748ffe832b06440648195033a09043e5876d1a0a03b46964241832a032410e8191016e1f641208d6a8fb30144074876d1e6a4a740b88ef08edb087405b83d51d020b4a0cec1950192064405b817b02de1db20cac0c9043a064405980b701d2005c0ce87d9032a28449128e871ef2046407d906721ca3eec14e8049043a018c02283c10f3e0bb43df80ad22c61e0c26a919f085a416432990cf085e417a508c4110232455c3e5ce1701da3de2208ce6701da36920cac0c9043a005c0c880b7033a1f6420881750329176610e8a02832b17640ca80f11de2419c94e829d0f923eea208c21d08221f2c3ff92a505991f666b591bd1a19065610e920d0329176670b920d1b7506760dc819d0bb24abc8ed87d90376400a3ecc29d1cd517660ce81b90fb2176450881751a0928468ed8175053a34e22ecc21d0eda176410e91db238a0bb416687ff22fe0b3c8fa8d748bb3385c2ec8dba8edb08746b58d1b0bb30f548fa91d505a506760dc8a110bb21f640ce91db259d176610e8a030ed9067650881b90fb206740ba85d8942308746b58a0387aa0e7496882d28bb345142ec92c5008a4714476c2ed0781202668681bb1a591db674381bb1ef117666b58d1b0a0b0e9c94d419d8bb234320c8c0c9002e064479b819d054a141473b88090eda37fc01b80730f361e743d087c523561f8c981809b1db605bc7b481df1d9d209e37787788edb141473b81d90ed920262828e77054a3cdc0dc876d1bfe00dc0de80731ed21e6c3e2816f11d91db61528f3702064b843b64505854a3cdc08c803900e61e748a58137054a00e4039879d0fd206e40e08dff02064b848ed80a91f620bb410c91c686170864913914d04e506760c880c9002e35540ce830b065a35540848f370a0a37fc160836106d2202441348eda6063b6a413c3f914221c643604809838206f473b817b1ed1166e280847e8a0b14142cd8d548a0b0b046aa419d802e06446aa80c9033a0c2e14e844e833b064480980171aaa042479b80c9061614140ce8fb10576403a282c1911bfe404c0648017073a3cdc197902b0a0a3ec415d86db1ed206f49518a0725623b6a36dc2bb02ea0ee43608aa88a0b07a4191808700c608641399149210a1ee2185cd5520263cdc185819d1c163ec2185cd550616113e8728fb086173554024839d0646042410c82730fe21fd48a590ff23ea3b6c040817502e20d4c73b844f058f04643cf419d873a0c8c10c82730fea43fc41391f5079a3b6c1c681711ced06460648017033a0644163830b1ba20a9428245dd822248a2282c037065a0c74039879b22c6444c1d186db1d590c2e15282c7061614143cd922700e63ccc01c91db03b2396a282c1dd065a11be18e91e68617040c046832d06161e6c9138f33057a477a185c31d0112018c8b18885222613841d1852f1d590b1e15282c703d6077c7cd8505058e07ac185904d232a3f2a234d1951f8d0c2e0ee832d063a4b4c91342c7854a0b1c196831d0bba0c2c067811108de11a401b80391c66369497981731c691eae273888488d30c74234446f863a4b1401b8469a5a601ca185c21d063a0c2c16682ed065a11a43cd846f0db707f48f3446f85da11bc6af914488d301cc234803d006e00e47118da5057a193c1ca82608bbb0b1c282c32d063a07dc8f3879b00e600dc01c92bf258911be18e808900760bcc6dd8de3023611ba234d22700e600dc6f742c7858e0a94196808d02060c74031808908d21e6c44284e10a5e08748df82cd05da0b4c1e891630f8a444c1cc85dd0a0a499480e4505865a141421045dda50e3aea297c06903fa039a282c1d9227911a6152922702060cb428291df011a11a2282c2bd020602341968469a28a01a40fe8ff4858f0cb418e81f708d21e6c8f3829f058d11a60fb8103011a0cb491382c70fd61384073806905a346548a242c782060c7410e808900c60a648ef836106d20bb438e8719059a3f1c4768fcc832306740c8801701920b1c7a182a51ba200dc039879b22c63d8a163cf43058e0a940f18f2f05a21e6c91380731e6600e48ed81d31cb50b4618e821d22c646fc889840105a50b1e7a182c71e5e0a94081831d043a0e7488987f10fea45248d087e30f460b34102807305da06e401a80a8858f3d0c18e821d054a0e7488987f1229246843d182cd00e60bb401c912b1cb506460ce80c9002e0644081810d02221b6c1638e171ef2419c0de82a5253a49949848ef11d0e05cc83442c78db60c7410e83d505a60a941854191833a03241528190837f1e944338518832b36ec4048e4c83230674064831d043a005c16382d103d21b6c0df8e17006e01cc3cd879d237e452c1698191032a05bc09b8e86837f07a436d831d043a06fc8958e87023200e4039879b0f3a46fc8a582d303221e7c8ca8fba85a3005c064819d058e0c7410e808900c6) (q (ReplayFast.packedGroup 6 0x20d61b883dc9067022c04486b0904b233c45046b18c461ac2404c33307d247323ffc063109a465c8a4919d001a09d23fec08b09de22123efc08d0202039a3ecc01b04bd1f5e32e87d191321e423e5c055015510561ea84148f8f12fc26187bf8876137a3d3c7a70f3f079c3cf47a78f4e3aac0f78f488f4f07b40f481f11d611e7e0f581e91ded1e268d588468f0f03dc07580f51c191db623986dba4be01da33dc0610ade235c880815c8ceb00fc03080ed0bca2314313c7c50f4d17960e380988bb30c64205459f8c621af22a8c3190f7220ec205453b807a122c2398505a4be01d2234c32f0e3613ec382444f83f2049c0d74411857a484a1ebc39f02a90f0638c8366874b04240278ffe8743078c3d842c78a8a17020e4c12103e607240d7409d81e2010c266809c848306bc0d9812f0b81067643c87ce83331e6c03b41958c721ff20c8c6750cf61cd209cc32d06cd04d63ac8778819311142218734808b022418f83d50f11005e00b80c9032203a405b8139008a355407980f701d63da48128dff07ae3cdc8d28135065a1c748004135853e086473b80390232404c1c6839d04e647dc3f84047874e47d48a98272808b04e40c880b3016a02dc0648017008e3da402280ed033a37fa022cf691e6e018c73b90e5023206ec7d88219008a0b1c3df927922c61e0c3e8819b0a760a7410c827304ea189c1b9839d074a4aac1ec404782f603240c88139032a37fc0789025026a3cdc05a80b7002e39dc0e08047065a07dc227811904320b1c3df927922c606648c38272826b0a74814404782723cdc0ca8dff1cee070401f8191016e032400b8047202604641d391f50f8e1f348a59149026a09cc1c4821704323ec415d804d0612097a0cac17b002e03240c88139032a3cdc05b8e7707421f7c7d88045071a075c10c8175238a3b6c17682412605065614e81951f610e86809839d1cee0e840dc83c11f620864163827322c61efa1e0c2bb1fde1b6a1d0c17523b6471476d8fb105da47d410c8045071a090611e87ed0f9906560eb91da8273064405a80b701d2032400b813901e603dc07581951e5e3d4c6e8824107ae396a120c2a5011a00e4120832d03ee23048f38f4d0f3601e424584911e963d5438e84d50c2214a2120cf43007208741208ead073a444c3f8914923421e8c166807905da075c054817700aa3d5424b8f4a84830e9c08b911322a605520cac191027203ac07b80f3016e03a40648017032a378c7198241054a4b6a168c87d0bed0b3e152911284830b3c70b832d048236941678e1703ee0cb401c91e70f3601e4962832d02ee38d424b84910e3a388c714836721ae0bb432988ac859f0a942ec4195832204e407b80f301d2032400b808d032a014415282cf065a0f5c7cb92b903fa17944608f9d0aa23e32167c195032204e407980c9043a02dc1678a031ef10b3e10e912b05da0b343ff917f2376444c0b7927f059d06560c881390192005c0ca82a5065a023407b80f3043a02cc05b80e900c60b447338f97023200e495c81fd0bca23047ce8f8d0cae467c45687f105da1e1c2178f8300aa495a168c32d011a03dc10e80b5016e03a40fb91e70f361efc1d08119007201e41e088c1082211a40dc88d10fae0b441e885e508420ed43bc4469a3b63f048a2817709223f22208c32d03ee02dc8f3803902321efc037841103721e7a208c1f7065a023405b80e9042a18440c4852f0a3623b405743c182324b9c23443a183ee0cb40468e99232a230494e8e6b1d22393401d85e500f23a7c24586571d1a22b402a83a0832b064409c80f701e6032410e80b3016a02dc0318017032a3de47338f9707aa046401c82d30fae1ffc0dc91b723761e2c8ed842d1ec20a7c03c919f08ce194c1e78f8c832b04e406482a5032204e407b80b3016e032400b81950782104401c85d90b3e0154282459f816e03a40eb91db015223b47dd450582ee1572208c21d14063a1a1e0c3c1023200e4208929d1de1104610e806307aa0b4c3ff91b722fe46ec3c5807923ea467c21684670ca63c1c1e7c4f908fd0f0674385051c99065610e8a0320cd04e60c880b50192005c09c8d27032a3d0c19683c11ba203c40768f531e5e09046fa83cf07463eaa1e0c19d032a3d0c02480b71cb6167c2088f2f01f63d4c0ca8f430fbe3ccc72d8045011a0cb405b80e907820bb48e2876d037214bc75683a31c71167e3ef8f33008a0a7454e4195832a167c6e880ed02f63cba2cfc19d03290f3e88987f521fe05d4756811702a9065672d90e51e660e741c6829d258d04e60c880c9002e065419681390f960f3c68280f11b06090409c87cb079e341407692951a590f3e1e7817b0b3d0f3e0bd8171079d1f4e29e85548f9704e419680e9033a1f2c3e9829d1b0634e407d91951a591f2e028808d065a03a494e8d1b03fa05bc69680fb1b0617944608d891af6154632b92d7115910460748f34833b0c348134139865a087405a80b70272067468688331a0a046407880ed0fae360c69683d103ee108421383990ed61f2c8dd911304830a642ee419d865a02dc074819d255e10442cf83cf03fa412c2a880ed048237ba2a8cde30aa23d822cfc7d9101203b414e859e90130a7496547d98fb203b407d8e328fb3378c0788f96879f4b1407692b8833b05d4196821d016e03a40ce829906c2) (ReplayFast.packedGroup 6 0x373a4d8c7c502a9255639c877092a312d435e494f874e0c8c78a491f83ce409a48ec91d1a1633dc0de8d08923b247467d81c11a4524760e381bb19f1246e11d8646921f16cc4874919802a00143b6490f9232243c036806b00d2019c6c78f1f2012424c1d1848f224a253a48cc06d00d2247c4a8891d0b1a246c2c9891892a3243c3b4806900da163406f80dd0e9e1d4c3a686970e1225446a78955093226f44db86cf138125464a889b1091a4a7248fc90f00da01ac034858d200e3dc47fd891f1da5401e034806d0b1a019c1528d811a9e12344d8453b885e14ea7efcfa905523f6a7b8c06d00d6019c24684991a8d353e036806900ce363c68f85691b01243e2d9806d00d601a4033858d121e363c68f8d4f1b020e8c2b4912512a1243e2d9890f0ed13c8e80485691da525560368069214e425c2b48f22923f15a44d8490f8b6601a4036858d01be03343a787530e9a3dc448786970a624a7c9408954921f246c48c890f123e11ac94e4f7181be033403582a5055a401c7b88fde82bb09ec8a9815ca53f194c06f80dd019a01b403585310e12401c847865721494a06035806925014a76036806b00d23c341d18ffaa52b01ac034841b06fa0f0a948c06b00d20dd41df528f84ca0fd413152898e8e4a248935281a00e0e8c78d527f803a0a3a93ec7a11096123c2389279800e01d22ecc1e30bb149ce150834ea4cb0c5c8a347858f0a09d292bc72f0e6608c292ac2eb07e20b92926c42f091211c2923c21924870c9413a4e9b9d362192920c01f004a00ac01890b50ab1210e421885aa47343e423f52318c621b12917c673209948ae2699229887612ea8acc1e322b1489608c81c10335487e3ac877aa43b44c414752178b7a067a90ac1e702360572909c06103de1ee2906c4490e69482e06680cb087601640195203863a09ea8fbc05908c547d60f6815ca3d7084c30c51698b46361c30b816f22d1479e3e384daa3bf01ac148802901cd476e37691d58eaa1de28e6c53d0ebe1cd28e3c6230c7d47060b3875f0a8a1704740858ea37b114431f51b38a7e18442e181c91c7146b60fb8f8ca34b12d426e51a38d9639ae3118e6b0d55464636486250d55461e2d88e38838b024c04881c4a30b222c45b51818b661da28bdc6a71fc13e9e1cf8fa6a2db3be41ce8ed49203172c480516b8a1a1c42264c4c91b7a131c6db44c98992132c77f4fe99dee0e8c7f445a98b5239328b4c53d0eae16228afd0b90ee537662ea85cf138936be6ec8ddd07aa36ba40dc88d1035361e2d18d869cbf1ff48d94daf811a023c6d78ddc9ca7024c046852109b5394631186409bb302447298dd9037a070472f4dd99ca602340488d9b03763762722c093011e14fc2e34daf9ca20e9c7228ea9038e36ba8adc90b0b9e278a8abc53d1e4b169c2ab46638cc61cd2728c08d011e3c9472881c71b894556451882e9ca70234048808f1b8e3c9c0e38e52a177253420189aaa13316ac30b4e89812602448284ddd811a023c6e5cddd1b95398674481c11c35377684c8e61038237726e5cdcb1e5142c601380d502da42ec4bf90b10b9e23da8a5c53109b545167a38f7d037a386a85dc093011e4a3a858d0b107ee25341e38936a163009c06a90b102da39344d250b1811a023c0b9817703b53956373871e9b9739540e38dcaa13306ec0de8d9ea10b07046f2507f8662089c148506da29e0552834c32b043e0abc148506780aa02b2391c7210e4615c282fc1670a7a162282cc22d045e1cd2827c089062a1ee2826c21f05660a42825ce5b07f202aa81ac1d1060e02c23c1c06304321e0a815c4ef0866195c23c50298cae11da813c11b1ec1407674f84c2a037022c2768884a0270a7c10c823ca01f180c2fb5003a006180c3068f88a007420c3038f86a00307ec1f481ae9fff1d043b94ff5821a3fbe0fb80e69fcb14042414fd78e3a13e42964fcd86520bfc7e5c22105c5237646e88ca9f6301a47d84d058a8a34127e4c6230c893f0626484c71b413efe3898fbb8f2e234a282c50508e13ec6036858c9f57043c0808da68db7139424786db08ed39c618b831b1ce13e7624784769f3719fc14b4f97865a10827c6c0910666039a7c1c6bf22153de608b811b1b253da609684249a3734843538d1a9ec301848bd4f5980b600ca7aac6331ea71d7439a4f4d862a0d1c8c291f09e970c5410d82ef05993d2607280d31e870a4479bc01d01013cce387834e9e2f07e4093816c9d0313f47404f1583c246040ad436b83f60fa4199842086c70dac06883629e0f0b24365901a9de342ec3ba4edb873e3b42767c6210c813b1632e8ebb9126221a756c5b50c2d3a7e2a285c29d2304840d74e8d8a7e1552743c5af1c713a06220847e9cef1cac3b44e6b8c7e222c4504e6789a214a272dc105015939363a887689c7314fc2ab4e35896a0b1a719c7630d3138a629f855a9c471c5c35e4e178a7e383622d855a9c1709541cb4df582ce37be3af858e9bc71d7c1de4d898a7a15626c3c53d0aad35d639c87649ad70dd41cb4d5f896a171a6aac5b10aa918560b786149a73116c3284d2d8a421872357c6cb0d5d349e31586bc9a1b12d42e04d05834e170a54ec333084d053e0a7855a942318bc3168032940714fc2e0435d8e5219421aac35506b923b637880e6915b16c430948a9889a135a43cc2db0d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x4e042aa845d0c2614fc2aa844d0c46170c9c58093093e24ec5a992750706471c443888d113a234c35586c707c22dac9d38d7525aa165c3ad8b5a9443009451053d98aaa38e48fbc43b23ed2d8e5b193d78a4222b2012d3d5097a00c4012801f0b6249d29eac4f711594f4e22681330ab54f465b485d314554f3e9e68a690ba22a029e6c5d50ba63242646cc8d0ba2174c53053cba7962fec2ea8a4ca79717442e98a46991b32342ea8a7c96ab1d7496a4a2194422d542ea8a24944317442e98a20a79314fc02d80570ab544a61f89128a78f0df41f653a187e24e829e2c23b04722a429dfc5cb14e912fe27b84be8f8f130c9df87c6a7871b5c3a08770897f148425f53c1820202a29dfc01f256d4ef62b78daaa777007487a53b98bbe1dc29dbc8d31132196a1f0c77f0ef21cac1f085c2a76b189436b9336a7670df49d8c75d077d4ebe3af81670b114eb62908618a757148430953a986be0d5c07353a796d61b5c5b253a58e9a1de29d1c5030d8e1c7a058c05301614836223920ca253034c89453a188924e8425e44498062007c22453a181ca034c99c869306c14e7e31286d70d554e760888360a73713fc073512981ca44a499c4449889210ec328869304bd4e6640d838ea65b4cb450f539787962aea9cac10501554e4e39e8c16a723112431d538f87922a629c6c3cb15694ce627b9338a71715340d685c2a71313dc25e538788361d643be5385a0de418c243905ca7070cec38f5381899e13dc2aa854126ff14fc261537d8eae1cd29bdc71f06b61a7a9bcc4f70c254ca69949190a6ef130c27b84dea6eb04fc9385373a64a30e29b8c0e3085149d604985550aae10ec93a536f8bbe329a9b6c43b26d1053e22e814ea6d7228444591c6a6d316cc2aa53678392185a9b2c9a1078e25229b1c02d005e0bac07284c2a69b0384071934ca6c30ccc9afc1fb084d4d761e58ab8a6b70f2c5635359805a10929abc3c717094d5610580e6a6a7106c90f45858ea216129a8c29d0cb94d3e3aa8682a69b0bac01884c2a6971b3c89c534983f2049c0d85347821e14c29a2c7410d9e1dc29a1cac3078a2e3a634c6cb0dae31a29a0c32325094cfe0198385267b152439a4def8a9205ac6f7533b81fa48d299cc4ff0e3d4ba6974818aa66f11ac32d46b38c4a1b5c3594c6d8d9644da633cc6718d94cd623e8682a667054c2b953318d9644e2997c05b09bd4cb61e38a2ca657096c3284fff8d9e3ffa78ac0611e294ca6412912ca64f0f2c5605325878e2e22991c22706620baa990c74d0ef9233e4678764a63f07cc10a51ef8806472c8f78772a63b0f1c5c6404583d20112943c2a5250d4bce24592f28fdf03b43f7529d8e824a7293ec0f724f949ce18c9272a50b0a949424f3381fa3cca807c4e7201d1b6e07b86daa0bf169c82f467b83de19ea20ac31f0829011e1918046a5170c5c94545bb823216ea90bc1eb242d4c6e1088eaca02700ec809502989e640a297ec0f125f93f5e0888fd69feb0cb47fa4411822210422f2c03f0bc90f5e0f683d685970c7c165513381f244ca877c4ef21dd42b627590ac91bf07c446f48d98642236246bc06511ad47ee15891faa5b7016c96d52a7807e4a9a7cdc3391f35412e082904a918b018446248c38212230a965c66725954b1619992c4a4d3012493448038662200a98cc05304cd4c5e346847ea62b12fc25e853f0876156a989c6570f0920d6043808910694c4611d82fa834f069c96b530f86fa0eea986c3fd243d4c2611b8ecea60f0cac14a4849909200040078504a5570cac08192aaa60b0a5419c832b0e3d4ade08092b6a5f7087c14952f98746480a97bc0f50f094bce217803d054a0e8c03c879b108a458c23980c704f147668ec8278a5db1ccc1df43a180720e828fdc04d23f522e615788b8a5d31b440c652bb85de4ab248cc4ff066a1ae4382478592321e12901c219053a09ca842c21d240539867308f469e634aec8428f30a5cf1d1c39e874319e548fe088810d0c3531ae633923f18d5319e36786cb18cd4b8e06380c504e6454c0ad52e184320c8c13952db857a0bfc32792d98442098a96bc53f0b854b5639a922125a718d401951378e7244dc3b852d18872286a967c66b0b35432e11390caa55f0c8c1ce91789fbf04bc2df8424944f3f7c15192ae942b03cc0394a0f884e04d42104a018c6e12cc35e49ff93fe280450a82391431280611a8237144d27fe4ff8a0f04762802381c21f052d1c0638080e50e053b163108ecf0d9e3b12965c7290e5e0adc898832b05214b2602a80a8a58f007c23e52438cae490a3f7c03f0fdd409e10c9026a58b0f7c85e52c383c203e47b052c1a3e2482482752bf87320daa3d6c0ed0f594af68808478a577071c0dd8dd2a57307bc959c56f02ad4ac639786bea55f0a7c7da52ab861a0d82953c1c701da026a952c7c30fa94a8e06d8021039a0f840d747ef838e1fba950c72f0ab54a7e06e80cd06020d9a94ec6cf0cb5342e685849aa52b03d41518317110a3d843cd800300e54a0610e9146a33f0c748cf430b853e0c2a82fc75f20bd49160098478a04f0a6c932500783c208227b8c7592529353e425919721fe467400581569a471cbc394858a9a17215446a4d098d461a84314865099f7188431f49c1864649124dec00f08f126de4db8f2d038237824dbc1c70376) (q (ReplayFast.packedGroup 6 0x511aa4cd3bf226d525e59f949587962adaa49d0371f7a0bbc80b54918eca232c85c93bf0ee9523e095873496eb0344067842696732ce41648b74a91b33d41648be0962f0fe402a8b172917040c22d80aca9131d7c99e54858d861bac1714b1787f22c5c915c4d320ce034ca42922aa90f16c430e54858a7e07442e1548386f20dec0194b178c9e192469c8b16a9034adc30c4ef18e7235d41fe8ef0a8fb0dfca3e547f80d60374a2e4b17962e0fe492c906724f740d438f525980aa496281ac0d101a61c2a58bc64f0c920fe469386c30d8e1bac69c82e3045a41fc02a926920ce033c080842707ee40d40ec935b280a0eec8e6872b031a171c2c885b1162e44dc5834b17962e49ec57e4b17964a2c742eb8b16a8fb0e04019547b88062aaaa3cc339052151de3b8874118814a560319294a8eb2f542018b90a8e30efca3883baa8e7177c6565471866607f4213546f971a1b5c5c55397a72e2d0a9adcb4f26b63132a36c20b03b5449e29b85e7224d51ae0b383b8a8d31ccc1dd546797861d92a32c50d215121260328848a8c7308c2ed8c2e903f207c47141238246049439a5355841e4d52a30c1f7084d517e1e58ac2a72f4e5c6174045843a0112a2ec06901b6109c1dc545b8a9a170a65cc73b197150169c79404a80f144462f8c4ea80b501c5a6538fa80a4e3aa2cc54b0979515e6ba93930ec9515673b8556a8a71d0465b545181a2033c214544f847608e454b544d88721202a25c6230d5551261968428a63b4c745a44fbf8d963efc6ba53378d924cdaa23c74311ce1dc2437c89910dd511645e8ecea887148c28d80e6a64b4c945a24fc984764e647e454418eb61cd4969c63325a550fe9f18032a87b11542ad543b80b6118c018826291cf239c2b9543982a60ee2a1bc24504a600caa1acb4f078e2e4a897c75f225d4d5e9ab8b40a6d74daca1152c1862a4b02a19c76521863942a18c86911951ef63a5836f0f79457e8af88b2a85f2154447542da3021caca14542b8bb6177c6554b0fa39e2c3a93dc5db24f550a60a394278b66155a9dfc5db277d508e31186ac85f708ec17d94231ca1509611d891b05f6508e4058890a843083c089541f84de1972a0ec23b1d9d506e0648484a833038c2955417868635d47dd8714a82b0d0c38954138a8e1cd2454c49f115150462ef9344a81f224c459536fa6de3eec896540d8d8e1de27a9c6291ea54e3e9c78b2ca81718bc1238650a1b305bc86c5409a80a501e5c883c5158950161e583c7153d452e0468093019603648a5540380ce01a40c554018a4a136a9ffc06900ce06225e1c7390e7e1cec5e153fd8a1e14445a853fb89fe4e929fcc6250d921ab29fbc1470ab54fd678b8182a6fb14f49be4f7b9ef641c43068f7e9ef718143018f7a9efb3df4837860720e50e161c1838500654fce3178230a6ef4ddc26e53f18e7a1cfc5d153ef887612f29f6d11f1959317e287850b18bd4fa63678532a77f177c60451d18eba47422d2c53d0b4a15529b7c6cf0e214db661783c7170d4da6280847ca60b177c2ca9136a1ef43dc12f4a7f8b6629fa3e3c03307064b52260c46b25390f8621d84c0804b00943e383e0991f17442e58c8487c30f8401283f31856174c9df4a7f828e15720d3cc2b0b96307a012c1a70a7e170c9eb80248b0b12fc64785d514fd069e1f081a7185612fe2e98a5087c70d5c16143e187c20f8c2d7861309ee4e0425f84bd0a7e10ec2aa43e387c616141f051298bb64dba2c2d1290986111c9b643e387c214fc9b683e3225212f21f1c3e10d160f840d3853f0b864da422e84cf27d20f941f183f103564e2c740858527da1ca43a9816d0d2e1d9c13093051c7208c4905931f0102062a9f6d18107c14fae3a991808b0b16942c253698a7e4da29f4c53f08b64da29f3d3e70b9a172c64853e7998a174464447258e4a0e3a9f2cb5f0b962da29f1c75d0c6a1cd29f0c051020602a29efc5e70bb632ca540d3d5198a173c54053d58b96174c53c4ccb9996172c66f53718e5e1cac9ea4a2581ca4dc2511ca23144a173c5ae4a238b96174c51153dba79a2fec2e68c18a79b172c2e88bf887c30f849e683f327b54f768618764a7b71f1c526ca4b0b9629329ecc37d23994f561458682a79b0f849e687c787e21f1a9e6c3e110314e862f38cb09033173c2e98c188f8f12fc30c93d50f8d191640c888b071e4f4c322493b889a156a463c53f27b10f8646393a107c2231c1f8853f08b6156c0d3893b275f30bc510c5d314a90f86463853f034e288422d855b07c20fc449d83cb275e174c3498a06a75f1a4c55d43e18a7e116c2aa85910d0a156c0d3849f07e224ec1f08b638ba6287a1f0cb6516c61894466889f273e1aac5b586c707c1288629f85c3034e28825b1d12d16c924ee29086192256137a463c8c71276069c52a493b918e14fc2e185d312764f5c6174a17829600ca49dc0252799231e1f8853f034e127c49d88c7149e285c522862304761904443888d113a234c35586c707c2295c6ba83c70b22165c51693af1491231e0d38b6327ae127c1f8893b034e14fc5b185d327b6188c57e83c704762e1c3208887111a227446986ab0d8e0f846188d750b224ebc46353dba7ae309a9d3c75b0e692d8e29f85c3144300949e5493b834e287c29f81a70b8628842e98b63127616c45a1493b8a7e) (ReplayFast.packedGroup 6 0x2f3e6218bcf08062e2aab1c2b1043e0ec4ab0c337051d4c4e27993129e570cd41754e6989f2120a6e6c613021e185a0ddcdcd038206ec6ef4dcd9b9a071c7954e599cb2368a72ecda91cba06f4734555f9cae06f47314e599cca06f472c555b89e6556aaaecda11b32368c27982192ab710bc244919293e727cc498823b1285556635389b8aa8b00ecaa25557807601d2aaac2a31175554e0158462aaa3046c0ab554fa0b20b8aaa6c66d0521552e2db81b0aa9345bc1a35547887e118a911d223068d3aae0f18eaaaa8b0aa40395543825605b2aa0c4f727dd54fe24f85c0aa7b06bca99c01b2a6554ee04480871b8d54e627484f31c5554de326951ea2830c6c8a08f329e9b086c1778f4caa6b36746cb85071b3554ce0178462aa6328d42e68a30a4b7078492d8154aa5f022418a82ef22853b061ce8ec09fc70e8c7f14f7d878a2d0a7bdcf7b1ef954b61138331051d54ae1958368aa5313f42208484aa4f003c00a91468ee313d437145e38da6178c3b8552586720a529bcd3790b81548e5c083c7167954862718516aa3f016c13351858e22461431f551da7ba191aa8dcec5073a469a3e8c7d10cb5546626f8531095e1372a8bd3390dd21af2a8ac3fd04d60eeaa89c89911c9342e6858764aa2312e42e0550f83e2101ca8651a79ffe469c767550d81fa139c8a1550b80b6192297bc31725ed54265638b4f078a2e4aa83c1f3035d498e07e9262a467017c9195505a2620a4aa81c67321a9540610f828e859f0e8c16754ff89e24932a7ec4e50ad24932a7cc0910662039a975c4eb086611c2117c2e705c608bc35e52a783de4baa313d2a70c4e2312778c62b0d7d16562ca945d13411656778893312ea243c4c1806b00d2165439e83c712923dc41dc83bf12b20ff43998765119a20ac1ed818f0b9653e2a7dc6e70d7d53e62e1897aa8bb3bc4a01c5b321e143ce07a80769de303ac487893301ba01ac03483c712923bc4a2e40eb81d62682778c37d077d03ae2d9806900ce3bc40c4403781d600dc8fe4ef181b603340348067028e08540c5490f9de243cc487859128053bc6487872b0b224472487cef113062684487874d0ea2269c2ef89749de324cc77889830ec653e44ba85df134e1d649b254f98ebe4d92778c06b00d224cc1e389490eb20ee477889a6a37313cc10c919287b70dc41ed4fe3873e3f8a77cc0f3040a46e403a4ecb80da01ac0348ef91d96195c7774ed3873e0e7476954f780d601a4a7ac7310e520efa3c1cebb0cbd066601d8783033153ce76790c3225953c61fb90f2a9df15bc28254eda5421942a3cc33520b24952945c67f28f13b163a08ec49e670c6c799441583d210522f2c3a3251503b607685e4a9d71d4c85b51c3864e470a4a7c063129d45de03091768aa3078c2a843c1865e0f026a7c0611a9d53a61ce92e0a327195c8c99242a4fb125401e807491771fd43d08073000a09d2282d27d091e43fc45d801300061412a73c087123d53963a6877906764c82a71c7550dfe1deaa70c74d216d537e08791c8a9bb16c42ab48ed8dde23b2a6dc4ad0b81237646e8d74a9b31afc4018682a9af023404984dca9ab023c04985c6a9a74d7c1de54d1a8fa5222a67c5cb26ad53360af83bea99730742e58c28a9931cac396813083b31a4c0ec40ad81fe02b2a63c2c925fd53169b68b42a7eb4fd40ed54c3a6be0ee2a60c7310e520ef2a5fc62f048e52f613e8230a8e7058c21354538e72514a3d6c03f03c61eb233ec67d0e6951c6a30818283b30fe40ec54138a7e150c21253dfa7be51cc66252e783ee076a65cc75f282504ee09d927088934b9c65c41d98d0a0fdc0ec9405297a116c26e844927ee116c26f872b0e5e1ccc29f93770e2e0fcc35f907f28e152f6a5c94b5272e52ee2e88c04a96b52d49cb94b9842252de2d88616a96b17449c654b396760f2c55954b1842218629c6d38d167952be12f821f225d4d769ae8b40a95b0dd47aa54ab8dd6528438f54a985920bdaa53c147230d52962358cbca947116c26f535988b215042ad533d8dca1afa7d9c75b267938069ac82e28c93024c3244df19be2404470782f31f7137c66f882ef05ea38026f8cdf105e23ecaa2dc1a528b552660729498a9430ca419786bea93f0ca4171549d85920f62a0cc0cf283147e607091f8a9370cb41b0549981a60d8297ec04325f9524611082e8a91b14ac38f548b83f610923ecc02d0fb1192621d8032859b1a9c1664573888e12ea0ecc3f707e619242b981d927db16c42ae486d8e5e19422b9c6490ae6194439793f68ae719240a3855b0e66014ca02947f26b64e5c3248685011a156c2ae85350e5614f429f90b50b22087c1df83bb02a60ff4a4593ed28a61dd4471886d0ae6172c656548b8e725242a40c53f27ed4fb69ef93ed0bbe3312a29d2e728a551ee19d870aa8c75234595503d8ade247a6b0cd61207a122c82152598a9a17042e184bd034a43e20d1c1a30b8519261f98648a457058c0ff46498d0a192258bc75d28fa1cd2324cb1705da0154a4583f7162e0bb492c864900aa5202324cb1705da48ac3249404a88f51ec54f51cd85d2521469346498c922c5c176925900aa023422d845920ce03340688b7528fa4734a2392e524f5511e9cb935b140641fc17394710772349c39581530d8e051c2ab85912932518c6118c150a6e))) (q (ReplayFast.packedGroup 6 0x824288834f069a0a8415382ed1b32365c32795b2ac0f07840bc8d90ac0303ec03284e3011658046ce96052c0e572c8ce5601ac0236aab04c3b11b3158061d28fc101f6138c303851510ca465cb005607a32e4bacaffd5ff1b55580e04584871b420e946ce96052bae365407d84e500ca07944429602ac0b0c4c18a83170636366c6cc8dad044e0ae4aa65603abae365430381e501f64a62af1c31709ca019407e84ff1b56369404595e31b2a07943039210ac034bacaffc56f0aca3644afec1791b51578e04584e500ca575caf19197233a07bcadd55f5abae01946ce80fd055200ec03b879b108a458cafa8d99062e0864adf82731b5a0e6427f8dab1b4a406c97581ef03d6157c6c88f171b2557d6aeb8d9d01fa0aa401d80770f4a219c3d1916f0f362114afa86532bee36b427f8dab1b4a4bac2b795fb8aca3644afcc1771b5157de6ce82a901fa0c6cad8870f20fe0d2c1778d9aabeb138407e92371b4a13fc6d6870f0bc3178428c55f382da364279bcf3701a600c4339847eabe3087c1588290abdb13c46d555eba49a53f66d082b910414b8e5498d99020e0604acc8da91b420c5c15083a325c6365c3e48da729fa212c42690ff229205640088272a5c70e8c10c920325c61fe4427924c95270cfc9228dad08ca0ce433682b920fe41340c08d9b1b2e0c446d4817505de364415385690b1a2a4a922d5d502ea3644af68d9d248a366415c95d502ea3644af68d9d248a36640c08da909e6041cacc8da1249a212c87f95eb07320e7c6cf833724fd57be1e8842aa48b0c6c27995c10cae0e8c13c87f50ff243fc427924502b157b6aea84f3074a36840c08da9249a212c42690ff229257b46cc83250cae0e8c13d801102b157b608395eb07324eeaaf5c15b2bd307bc6d555e78d4a3d2c6cd55e59b3256acaae55e3a5d65756add85692ba957860838e6f2bbf4ef46c855dd81ee01daaedc3191b3d576610f928eabaf123c2468cf72bab06046d455ad8d72573a2f0c48f09e622bc23b95ad0bc236aa93fd27f01014eee15a93bb0101574e0b183bcaba30c048fc55cfa1960fc499155cd886256646d0528181124a02ae5c1e51b55572645d87e3250a08146c881b92b860e746cf95c70112021c6cd8d93024e4002ae3c885228e1e6c0028a14ab8b02240458d9b1b4a13dc7c655c384f245e48b180012b0d570614d82a31b2e33dcad7d1090f92369a884c2a10e1e03f427991092b5e195c2799197237611cc00a9242a21356fc67b83250cae12346d481791b220e8c799910904f156fe07e8325054656f62479312aa83133caa055bb82ea3642adcc317228e409c10e8d97258a366aadbc1f11b5517962f28d90ab6b0fcc21255ad801e0c6c38780fd09ca01943dd923510ce56b2ad7c8652b5d56ce158926eab63367418d80fd0532123c9898d990e1e13941598d97007601dc3d288672b5f498cad6c5d10a3156ae87295a9853a365aad3c32709d211f423f855f0afe194c6d58da90ede07c4370900f10fa22aa98bc657085e13cc23c523b8abe4c5c6d5853109ea1dbc0f8923aab4b0f7c1fc90c48cd313a407b82ad0e1e06fc03d46638cd2198aa90c557223a3a42840c82701cd35e6a908d79091e4202a90c4870916362a640c5cf19012c265c4840317992bce2be85790e692bbe5778af308062c22a3ad47518993a6607982048997160c39a44c7898e3a642658da6898f13342638da49d3703dc74d9520a5171404945867f00621212ad1c56902b5568600f847eab3f045c8bb559d89ea2212acdc4c72a421a9c4318859094954862639520ab33013c040559789ea45927f4cf611a9e004c2384ed39da63fa29d3c12d035d376654c93c51579277629e93a691f716dc4ee85cd11f523de47b892a9b8f376447f49719aa21cbca6a48f791ee265c4bf897112ba025e1648093011a024404780971bfe371c250819312c139767988e5c93bb174c2e78dd91ca62772918ce89132d271e22d94d6938b48c44e385cb138948c62e685d113b9396639786c29a030fd41b04cff8126024491849b7936e396267eccff2b2e33f41778d00ab2f0bc41798d34ab2b035c06a842093cf279c2e589dea4bb032c81d4d1b8122023c20d93c69a27346c6894d51812602443614d3f9a7e1a9c6a84d3391ae497490b4cff99fe34cc17a8d52a7bb00c40178386a543116c9508d3894f71cf43044a4d8a9617024c1c9830ba623ca304d3dd238d17f653d85d3198d14ce2fe86090a65206640c8a4cab27115425884dcab23024404992e4a6571184995558f8c5e092c69c558d8d061fec35e558b8c0e07941045495a92a3052ac4c219053e09da45ec8bd0c7d561e3cd807290832114420558589aa1f2aac1c20d0c2d560629382130c39450607e914087871d741e1557f86e20f7616483dcaafb18c435f541f8e92507aabcc6832af20eac39a557b846e3942abcc337243955de0918032aaeb416417252f5803a4bd2ab9c45b0aa95346a68803296ab51f45aa55718a8a15caab7d5450552488a9bac53f06fa06b49ba48e78a7a1d7c0b3858a90871d0c4738774815b10c4252884308a5012602480ac80b301642aa556d88060dcc1ec533d8c624cf2ab5c7191231049609081250b8555a636787410a65559e372859eaacb0e74ab254df81220cd4a6f5565864609e2a34c72b28d1) (q (ReplayFast.packedGroup 6 0x365c1778f4b06920d1c352870d016a02e407e84132baa369c3b584fb0a621c0438885fb1b56194c45a85f308f2227c2dc84370d5524be08391891b2e0864135806703ee46b46cd831d1b120a641608d9d0622569c17782730fe21fd48d090ff23e20f44aae8da3248a36b419d80e72baa023caca892f1b26059cb1b555d80ce041c8d68d9b2312365c6c482c11b3a0c7410c829904d607dcad382730fe246847a586a52ca636b43538da50ff6442c2a2844102ea06042c34d8980ce041c0fb91891b2e09ac0c09599010236a400c801f01ce0a7419d8dad2aba362423e5633ac66366415c86731e9158ce27e8da509f2369c2708067020e07dcb298dad2caa367446183a5058258c4b195655864a041c8c48da5011636ac6d382a101fa365c10c826b02ea569c6c882732292484ab29c33b259e140401580e6ab4f36641d195baa09f36b438784e901fa194c18980e50abe569c6c8806103da593c6cc83311b36413c43f86e12ca31dbc6d5564f83da01841d3815d233a46d48dd801104f50576005800d02b959368848d98ab4f11ecad352658112087481392651b2e0a6415187b319ed485613d915324294cee387933aac9707840f196499b22591e1d88d9ea91f0ec40b68129291d591610d831d053e09d2b21c1112c82369a8a6d14d00ed58fe0888da72c8203a40848cf7021a3654b1f8d9903c200ec04480d301a259146d1964305220a5c14c839900e645943cd831f0f8a367c0ad83ab0766157ca0d5645821a36540848cf70222369c07493bd0a09590e01880d308fd59062738daaac7f078418e92848fef0c5417787f723e157ce2af856f2be558f60f781e51b2236540ba95f519ed37be19b802d025a37bc39a94890eb60a5a6f7c02f005a0cdc33b82970b3637bab1dc7c52c720e641d8815b1b2158e633687c0ac6f48546c850dd89ce4372b1ac6a505d558ce0c08da109b23f046d48ac989262b2297cc55f064a58cc3e492f91b2d58ce3fa90ff0746056aad4c29902161eccad45631809a56a2b16c299231202046cb801f2c560a746cc562b8ce63d2423f561f80ce0424073440f8ed60e641e8841b081e367a738cdab2c5a15946d4961f0b6239c2b0fcdab2c5a15946d481771b2a07948b196150732017c074961f1b3e0ec46cc82a500f61e843d287e310ce58ac442800d04e558ae0f280e901a6033c06692531b4e181c10385d50a29587e0f291052c2a057c1cc805f01d2033c77c961f110a36741918327022236646d68da7222a181c6d282092c461f84b1592769df3021c05e80011b26102c77c962f87a245d60dc81ae9ce336acb1685651b5205dc6ca91632c2a017c074848b091e11ac6d08da7022236748ba82ad1b4a39c42678d9f0a52587c48a868d131d58b66d5961500be03a4b18962d091e369c7d581111b2a58bc6ce81e51b4a022c80d961f062e58246cf56319b5621ec42285fb042636540f285f30bee16dc3b5963108e24bac2178da51b42433430c5631842636540f2805f01d2034c245848f1b42369c08890cd0a4e36746d2808b203645d4b0f831b0ca6367c9368dacac5f215c43d961501a658b4245848f1b42369c21d8111219a133c29487171b3a16dc25e870d1b5a1a9446f831b1b3e1b741d886571b3158b60b38be4ac570a641558d9700b65892b14c0e9019a01ecaab8075054a365c01a8d99043e1922b13c06f021a060cb0a81670222369c07480d32c464c2c6d19237091e213c3d2807b2aae01d414c82a51b2e00d46cc96258c9e5762b11c1111b4e04346ca80e91b423f0493e84950f4a219c28a86071b5545d6100806f031a03a406980cf1b3a044c8ba8da30afe39a423e802f088605b47aa91d9075e0c5c6cc5175840201bc0898d9d055a063402f808b01d213ac219853b1b4256b43cd87a1108a458c3f184790abe587c6cf8e711e2e364c0ef8dab0c020822738c399076245d46cc8e7104f1587e0f18319110956b66ce82ad01d22854aa28035000a365cae5864f24ca366410f82b3251d497e92f807aa22b0ec46cf8339075e0edcb0a815f02c601a41cc809309fe039c074961f1b5205dc6ca91152b5a366a88ac1e301120c7c3db9159107206e488a840b1b260f440d7562181120c7c8ce561f81d213fc049806f067216440c6810d1b3a0c6415696070f4645bc1a7870d0cda2464382904d2c3b1a94a9a561b9b5a586627a8daaac2b583c67b80b9018e13840b383992c2a369c27284e309d2368c6d28dad261654a46d086530cfe49f46cc879b054a458c13c5615ac1e33dc05c80c709c2059cb0691d987324c2c734847d1b42194c3ae80c9007a0ebc6cc82a523b1583e0bc960ea2eb0ec46cc816702c601a40bb81791b2a33dc6d5917509e213b4b0c51759b56079415280f309f6494c1cc91752c2a3692929c317063a36749298d9aa2eb022c0f280f300c6406c3dc879b229245d2b0ac4fb06760e6404980e70222367418b95c30ca61c5c48c87051b361a943f5560fac2a583c6d3561582ce5852b0ccda32c2f1fec6d2561589ca138c2748da31b4a36b43359528ac27042c0c6561184e6453403d560f82ce582cb06d5ed1b45582e50d92d124813d669108f58ac0f01acaa280731b2e00d410f803d006648846d0560180ca138c04580fb2c02121c2468da11b52013c1d28d9d2c0a581c44287dd101a) (ReplayFast.packedGroup 6 0x2814b2d8d90940b36540fb8d9f1b5607cc6c980e1140a0a44147954d0ca60e646d6910d09ea0c9c3e6965710fe03d48e14a059b2a07dc6cf81f31b2601c407180e101b6035411482271b360fb41ea820d26aa2ab42e98a04a58f00ec6cb527f81c6033c9638080a2fb033c070927e80e3077406780e1053245f46c881fd03ea367c6d58d9500e2562c14a81791b5259a43028dad09ea1dbcacc86731b4253fc6d1558ba2fa058c6c8517d8532562c8be8070ab170a64070828f003a033c0408070a2fb562c32982990cda19cc6d68da3125f13cc06795991b420e641a48d952cce369c3e48d9722fa24bc6cf566789e610bc07d84872cce11cc6cf884b03f643fc7bc95d1a54e36aaac5c299019e03847a1407181c233dc038904d2b1501c667b805f03ba033c07086530cda19cc3388dad1b4613cc0388d9103fa07e40fa8d9f1b2636ac6ca83270ede021c079853b24021ee46d091a110fe1b8438695d1051e54b410b8d9b05960bb41a183651b39574606d80d505160aac1d781691eb2365a038c66d1b5a19cc6d184f319ee57440388daaaba333dc070828f043e562a038cda30ade36b432981dd0732056c3e7884f0f6a11e4038800f002645dc18d83211b3a57446cd554d81c25532b36d10102b559aeb2d8d94acd303840b1866d052953fe2b294ff0bee597e43e884aa387470c6ce47b58ade11da157c299055e07dc3da8d94855f0ae46cf829919ee0abc000800b016601cc1ebc79b0f8a0f5a157ccf71b3e0c9cb2d8d9503e6364c6d584f52cbe00ec6cb82af2cae03d46ce565f9b5613d4193829900c2077489f959781ea56ea3dac1fb1b26021c15c8cf72caa1ed4acb965e8f6b36ac27a81fb1b26021c7bc81dd01c6038467b80f32caa40f43da8da2accf077419384f3277a59966a78f150112003c6cd84790ca641fab31d10d1b25598617f8364acbf087c6cb565da91211f2b2dc2012cb3054c0c156578236021c0ee839f22ed595607180cf01b60c841938d9b1b3e46b40fe81828f6b021ca7387b50abe00f4b29d30b1b4158de8a39587910a0014ac3559783ee3654acb8daaac67020467b526b8cda157c0188a93277a368a549c5010909104e2098a931b4d104e1d28da1069236541d88d9f2c960e6493586730826121c6d1526b856a0cac93582908827194c339866d1b4636b4272842f064e11cc42588392ca2104aaf0d0692b170aac6cb4e6f821a39baa7ec5bd0947066c2ea84a28f0f03dcac5440d8532140c15c82b7056619b467b8d9d0f0e365c01d94fd1b46123caee879b0f421e8c8df9105108a1f8c8b7840d2bea3654ac58daaabab181c104440d99ee1e1c6ce83390e121c143b586a51e96366c3e089190732369497593bd1b220ec46cf8319081a0d1c1e882ed100553f601d866d0a06140486a94fd1b421a9424a95dd0f3646fc41f8f4b1b3624646d284c709c610c425255bb856e3672a7ec3390a021c1295ec2b92c554a6e3058d9f09ca247c6cc83370ca64a6c15c8f42a537194c48f8d990692365407d81e100ca04246ce952f1b360ae483f491f8692365407d806729fa194c32b8dad2c02369448f81091b3a0c5c95e9202923f13fc049833b01ce36ac0fd856f1b26021c94d891f1b360c5cab58d9ca9fb086413b92bda9fa1fd2922c60b1b3e0d246ca81e1257a3664922920306260c5c6ce95a78582177295ec2b922fb0cdc08583491b2a0784410808122fa3682956c60b1b3e0d246ca81e105320a741538d991b3a0e9419b8109277602046d095ed073245f600e842f0522194c6d5856f257a056a6c4c3a51b4210bc1cc95ed069236540f0848708e645f4425460ba55a369c1a48d9503c203ec1cf8d8922fe1f843054d89869236540f08d88a9fb0d246ca80fb03c21f8c305c60b0411537e1cf8219053a0c8c13992e38fea46ec87f919d00160552956c39f069236540f0892f1b32086414e832304e649163fa917da1fe36269de815a925f24bca7e481381f2078417692ad10261f8c550c2090ba60812497c10b073e0d246ca83fd046607840a9844d125e35aca6082b91526367418c86511b3a0a9c54c8915046601946ec8abd04760c448be907f09e619b46d64a9385720cac2ee492fa776367415382b9153d10de1cf8d908693041c21b8da3248a24bc6d68d9f0692367416086d3865e481221bc107086e366415c962b003e020221bc1072312365c54982990da6367ca7487f521fe0b046ce839d02ea364421b8da91b3e07b40ad85671b552a4e3698d9f04d6041c0c09599010236a46d08175003e58c46c883b9259e0e9c0f68dad1542124c6d392f914350d265498d9906925754971492fa48a36b46c48d9929be0b046ce892f09f6578c6d354dfa48a36b4aea810729be3674971d2e32b7555769018d96a9bf0cec9024d89820e36248f8c2b90101362615c801d066e0a44339866d1b4649146d647f38fe6056a369d633125d1aae7408da4886f07b418c818119ee03d494282ad1b32462c41d916f0826102c1a3834f0ed60f44176870d1006366c044918d09c21b4c6d683390cfe1c221a4c1072312365c14c94e9237620443fc884f0fea21f441c90ff0fe246841608d9d073a0c8c9228dad0692366c0488335086e038c0f981f52bc258dc6c94437866a0244083806729be369caf180e6869349146d681072312)))) (q (q (ReplayFast.packedGroup 6 0xe8c981829d0f9a1f3c8a4888104ee194c2418e810abe36942de85f284e3364c0438f7902d2369c27380f700e236640ee83a322ed05960b281691b4e03dc20c8da300e236640718499092a36a46d090d52616194c335855f0afe36ac6d68d911f6e0c94b2794e71b3e07ec6c9416582d2369cb2081691b4e03dc1388d9502ca367c0fe8d911b56181c0fd8f7900e236641d1925a82cb05a46d380f702ca11b41388d9500e2366403181dd06461edc3f18787abaa36aa305c0711b3205a46d380f708da077419184191b460e9cb2791790abe0a6493f446d82d2369c07b84191b4601c46cc80e30116021c05e8da51b2611040fc81fb1b22367cb27855f08f90d462bf8d9084e305a46d380f700e236640ee834903ea07dc67b8d912682367a07bc0f701f60d42136c3491b290596329826d19ee0d246ca84191b4605a46d380711b32038c23f84831d0210e4221855f1b4a13640458fc102ca36444a78d9f03f6364c2e48dab0b7a313a136c6530832368c0388d9903ba038c136847f1d0210e46d28da1011600f4152923284db01c46cc832304e209b46cf8787102510660388d99083236440fe8d9f064605a46d381f51b2a03ec2368cf7091e139446d86570c1636b246dc2a50f09182e0b48da7083236440fa8d9501f613940fc8d93010e07740388d9900c607f46cf8323110a21846d5860708da33dc2478515098a437438687b710fa038c07086530e121dac99085f50d4216dc2de82991b4a48cc914803d1b4111b620c8d9102f205a46d384191b2207d46ca8dab0c0e36a430d848d0aca059462b4419a77a05a46d384191b2a03ec272846d1b3e07ec6c994e700e2366418b8d9d08da367c0b48da70832365427280fb0a0a33dc0388d9921ca365c14e83a3123d11b60b48da70832365427280fb0a0a33dc06791890c16365a20cc1691b4e13940388d99069207cc0fb8cf71b2636ac6cf80f70ade236a0b4c16919ee0d246ca80711b3211b46ce831701f21062236c0e12b4d10660388d991b563edc23680870016364c0fc81fb1b22367c20c83a722a62ab27dbc4f11f6e368a556c0711b3205a467b87c92ab911b60b48cf70f92365c0388d9900c607743db87b921fe4524556846d1b212ab60388d9903fa367c1ce920288db05a467b87c91b2e01c46cc806303ba10647bc81fb29be367a20cc0711b320774236416980e236640b48d9f03fa07ec6c88d93083243fc981441982d2367c6d581fb03ee365407984191b463edc6c9808700e2366403181dd0f42489c6cb8aad0f6d3ede27a84ed1e6f36b479b8da4955b01c46cc80e1063a0c5c556441982d2367c0fd8d93010e07dc6ca80f31b5607f46c88f7900e236640ee80e109e215bc95c9295207a43fc6ce831d0f42366c91384111b2d05a60388d9903ba038c0678323083236440fc81f51b2636ac6ca808701e605a46ce871d1f6e1f7410485fb0a613ede0388d9900c6077480d88851b4a13d42788dad1b463cde22092ce82d310646c881f51b2a03cc0fc8d93010e36ac0388d9903ba038c06782a302d208242fd853100e23664191806303ba1c3438b91331b5a56744064169883236440fa8d9501e607e46c980871b5601c46cc832300c607743ee87e3110a22ec278865302d2368a20cc0711b320e9c19181dd1e6e10646ca80f325093cde0388d990f9a452415280711b320e9c0ee80e113824b8488980f51b2e2ab66cd8d9d08230bfc2084787a29e01ea38dd05905d51aae3cd807a855f0bac26183d11f6d05a627686aa80e305a40ee917d0f8a01c46ce82b519ee0abc02f8aad1b3e36ac3d091b70fc63cdc6ca80f30412596c3c385fb1b22369c0fc8d93010e48b438d8dad2caa13d48ce522d81c6033c2984f3783ea10dc20c407180e2215e07c80f506a336541a48cf6855f45f43e2835102d207740fe81fb255236447bc8da3055e055c6d6926b1f3501c60388811236e3cda038c35102d201c442b8da30566365c33987c11b360c549164857a2fa1f140b480712552367c18c834705660bb418c917d10ae0d440708d9705de366c11387c105ca194c33686a51b5636b43b78770a55307740fe81fb1b223de49598daaa2fb1e6c79bcaad1e6e33da7a1c31505de4aa279bc2b902d12ab60b482b7056636746cb8a0581ea55121a8c169056605a46cb83512b7524be6d090d71b4510660fa81f308310d461a88cf700760e6403881dd01ea01cc3cd91050f8a204c2058d9e902707f40fd8419acc63642205c0f5063255bc20582ed05de10621a8c169050a0e640ee8349056a0ac40b18d951b2e36441578dad06a21f34886815b1b26157c0fd8fe51b3e182c6d1435182d20abc6d68d9d01f2365c142827d073201c441d916f06a2367c40985d9257610666cd83d110050d466ce80e3083e1064936947b0e1a1a941a8953505da43121b2c4831b4505a6497816919ee058c8be416982d224bc0fa8d9501e6017c6d581f91b2607f46cf807103ba033c07080730f361e8c8db91bf22de2814147952d042e087c6cd8d97257658841658d9d09ea139c17683651b5a1c6c6d34a0582c624ba0b4c92f01c2036c06a803b007a365c6d0821f05220a3c3ae83af02d23d62497ca0522fa2ab46d68d91019e038479b8da3125e194c7a14f3781c23cdc8e1c67305212ab6aa680cf003a0204502cd9119ee) (q (ReplayFast.packedGroup 6 0x21c89f803b03bb0acc6cb40bd83d636aa05bc31303ba36b401680bd016e19b414b40b783ba36b405e866d07020e640ee8dad04da02f405b8313005a0a4414c82b71b3a0c5418c8d9b1b3e1adc1d883b30e6a36440978d9315e60ae467b4af3a3fa1f6e01d82e5a09a365a0eec26d017a0c4c01686c7063636740ee859f056b0adc14841dd8636367405e8313005a077415b828e83bb09b41908d9b0d760c6c6ce83271b3e07746d180bd018e030c05b8313022a00b41cc838107620ecc39a8d910a9a04bc6c982b50ca60b9467b82d11b12369a172c53b02aa368487f90cd25b61e846d38d97091e555a15ac29120d20a6415a8d9719ee00ec8fe41dd84da02f41728da50fb636b419381dd1b3d1f6e017802d1f3619fc35a83810fb507760138313004201c41728da509fa039c13680bd005e006c0168321063607746cd8d9d0d763fd45798297051e1a041ac82e3267e523c0c14af385ca369427e826d0642366c35d802f07025972172c26d017a127c172838115e6367c1d88c5d1b5a0c6c6ce92cb0d793176017867f152615246f7813095e70e0413680bd005e0c9c18f8dad1b3619fc35b87dba9122a4a33ec021004e042c93342e5893e09b405e8313005a0a5c7cd859e84db02f41728dad0642366c991832704d90b9605e8313022a00b417284fb0a0213fc6d38da31b56369433e829707321f543ed8d910ade4a9c88092ea8fb700b405e83130cfa0a5c09583b70762367ca3c928a8fab123cb018cf68cfb19b405e42e5817a0c4c0108027005a01c407382e505d6366c18a8d9d0cda1c141af829085cb009c189802100e2039c05e802f003600b41c282e50cee0a5c38282910e160d7c20d95db1b3919de33b867c85cb00bc1e880bd06260454016812b0a9a04bc6c884c31b26369417286530cfe368c6998daa8f170fc486583ec85cb0a5c385841b24aa4f1a05ecd9906460c746cf8d9b07be366418b8d9d00e2009c18980bd2c3e33dc1918d9f00423fd46ca8c5d1b4e0c746cd83251b5a031c05b802f005a0bac35b8421153a0e04a448af30de636ac0958a931b2253bc6d140bd9b320c8c6cf831300e202f4213831d1b360c8c136c3df1b3d02f61928dad09fe36942808da3086636ac0108c5d1b4e0c746cd83171b3a0c8c6cf80c70186030405e8313022a00b43b586f905ca0bac17f83d107d2365c6c982190b7a485c3ea87db0f16220401d85f519ee181c1364c5d864a36b403884fb24a52bce3bb86b70e691e4e27f86b5203908ae95d8dab045208ac5798da9044e00c400e847f1b5a366c190808901ee034c27e8da50d8a1a9c2f691f119ed17b630184e900be12648ee82c718d631bc62e85190bda1e4a95dc031090143760f290dca5730dfc9b893e2a42b0c942b7865724294ace03080632c123642954c4e909e613bc6d38da31b4a024c4604f799b2a03a46ce81e107320ce403882ad231620ec2078f7902aa43fc3d095451b2e19b48264f7983c204540018f7922ea1ec2945c31f1b3549fe2e98208a4d707b403080f724d649e43cd91b7108a1f140ad81550abe002c00992451b5a4a2c6d184e5115e5884329907f1b3549e607b927d1b42488403a848f0932368c6d492cb0ce62bcc240526b83da018407b8001000e000c01d81551b2e1f3c8bf9069109e194c4578da30cfe36b4922c4e9064e4672908c06301ee0a941ce9113237658840f181ed1b2a36440bb91c9a5e236a2208c329082143ce15190f2a33703dc2818da5098e138c28a517d8a0201c4197961f0032230a40acd990432368c92187f92376213caff84f3064a195c031931708f23684007804f1b560d246ca81e5233a03a407c808105823672168c3491b2a04441608dab03ca01c4033925d226636b427a8081003e0e946d087c91b2e1c74329917d1b320864192919b1b46230427c881508fa58c419685fb0abe09d46cf87f50ede0b428cdcdab2b52556c9218da90ff205e44278d910ade4c5a8bec07100ce0444160925d226636b46d584f50102007c3e48d97277658ac1cc84131b4649146c85133865e472286fd6211b352ab60798074929f0d2467b8d99054a3664329834919ee1244279891f2aca491c8cf8d9f1b2e366c1968410923f1fe48b1884f0f3611cc00380789027123c07b84f30642204c0f881ef03ca367c6c88d95065a247c329894e923f0cb424780f709e6247c4a7c94f05324c4c15b8d98929f043407b836902ee1c346d485650c06437c23b491f8cae366415b83b1260d204e24780f709e601941908089110a1e6c48f88130cae36648348d970076578403b481381120c84279806501ee1eec42788850f36123c409491f80ca03dc3dd884f110a1e6c2478653102749e4457460b81ee01941a483a51b2a36840f2848723350b3619082cc88331064236c2a71b2d10668c480d1209a0a846cc42779a9e11c2138c6731b31077603883130636587c6ce4169a59e36b20b2c3491b2a36440f092f880e336ac0b48da702ca33dc1a48d950c0e139c07b80711b32018c0ee82711b2207f40fc8d9f1b260c8c043921084e305a46d384e702ca33dc1a48d9501ee10646d180711b32038c13881fb1b3e0c8c1d3860b0ca6120c740855f1b4a022c78a427180e236640b28cf704e20c5c6ce90e51b2e08646c981691b4e0d246ca860709ce10646d181dd01c6) (ReplayFast.packedGroup 6 0x39c074826d1b32018c0938d93010e02dc08a802d09de05ac3b5819b1b46195c15d8d9503be1edc3dc928122ce21fc6d58d9b242e2bcc37142bb81d20d247d595d7262633da0cdc0b9005e11f40b5876b032236b42778027004201c405c80e701d209b46cc8063024e364c04380b70abe36ac0f585bd0f6e21f42fc416b832236b42778027004201c405c80e701d201146cf826d1b32018c0938d93010e02dc08a819b02d610ac6d583d103d61e3c90b419b8336368c0c88dad09de03e4013802100e202e407380e9008a367c1368d99024e364c05b8115005e12143298414833706446d6826d1b32195c3bb419181f2009c01080710172039c07480451b3e09b46cc8063024e364c043812b025202dc01782bb0f261a943f58da50322066c34087350d6e10a46cd839902d6087488987f12376468442c919d05a6065c1da419b80e201140cd8d9e832301c4094812b008a367c3c987eb1b4a0aec32981910eee368a3f5c6b503361cd23c9c2bb017201146cf812b0252198ca3d477781f2009c01080710172039c07480451b3e09b46cc81271b2602dc08a84eb082b36ac031808703d645e43db839922ce10ac1e89216857703e4013802100e202e407380e9008a367c1368d9900c6049c6c98087025604a405b8115005e00b43b587770e6a36ac0f582bb1b4a13b42de87b70f721eec8b3887d2292217c90b85f907a2157c1da82eb1b364b7c88943b58d4a18c42548a930866368a07cc0b9025604a401780f921fa368a07cc02700e202e41368d9901f236b4ae08d9d2c3e128a07cc02f024e04a409580b9004e008403880e704da3664331868101d201146cf80631b26021c05b811503361cd46d581eb0f6e1eec8b3885f01f2369415dc6b50ee1066e3bb83b5085103e60f5843329f902e61368d9900c6049c6c98087016e045427080f9057602e46d1819b082902e615d829904da366407c80b91b3613840698063024e364c04380b709fa14046d58da51b5a07ac2de87bb10be43bcae684a3854a33da15dc26d1b3203e405c8d9b09c201146cf81271b2601c415d8da309fa14046d58da51b5a07ac35387ea857709b46cc80f90172366c2708063024e364c04380b7022a0aec20acdad09fe36ac6d281eb0b7a10cc3db87bb22ce217c25142bb89c2049c6c980b71b56195c0f5928081f309b46cc81271b2604ac07b82031b4e36b427c84f71b4636ac2e48da50cae16f40cd80f919ee03d40798d9d1b2a05dc6d48491129e316a07ccd9301ee369c27b8da51b5616f46d683491b2a03e46ce82d10692365407c8d9d1b3203dc6d384f91b46195c56e82bb102a365a0cdd5c11b3a0a94ad58cf68173049c6c980bd09c2034c0228d9f04da366403181271b26021c05b87b70f7246743dd9167229221fc8cb885f017236b40cd84fd09ee368c6d38657082a005492182992b8236743c986a524361b723c9c02d07be0baa20ac4e108e622bc24695fd19ed066e0938d93010e02dc270826d1b32018c3db91670f76217c05c8115005a36940cd82eb07a2485c6d5419b9b4a138404380b700c61eec42f86a51a4e066c2de8daa83371384017801b0952129c21884c508c6368205cc4e1022a00b428084ff1b4636ac6d285bd242e10cc62e404584da366403181271b26021c05b8115005a07a405c8203082a459c02284e10a0213fc3dd8da31b56369442f85bd242e10cc1ea819b0951011605c812b0252198c05c8203024e364c04380b703d209b46cc8063005e04a409586810f76217c20a9167022a00b46d580451b4a16f490b83d51b36495435b86a50e6a12a42198da30b062a4a022cd93008a1dc62e184c2808b018c35286b9008a366a340cdab09e213b46d18da509972a4c3c984ca882b02e410181271b2607a41368d9900c6021c0958129016e00bc3db8dab09e2368c0c8859a84070084013807101d203dc07384fb1b4d02e60938d9303d209b46cc80b7022a0084013802d00e236b420a80e901ee039c6d384f909ee368c6d58da50cae1dbc2de86810aca36a405c88ab10ba1dc4856819b8d4a49546cd40b981ee369c6d584f71b4a16f405c916710fa066c2fa820302ee3652340d02b2cbe237a20acdad024e364c0f4826d1b32018c04380b70d0258643dc87b7233a452443e9197082a157c4008da30cae11e400a924e9003157c0938d9303d200bc2bf8dab1b521dbc80783cf1b4d10560938d93010e02dc0f4826d1b32018cb0c87b910fe45240178dab082a195c2408da2882b1dbc1368d99016e00b43b886a524aa366c842839908291a066d6826d1b32018c093802f0ca61a043ad875d082a200427484f31b4e286c6d148018d4a194c6d68d9303d2021c05b87b910fe59443714415824e364c1368d99025202dc01692551b360e7420a46818ca636b40938d9303d20ff41368d9900c604ac09480b7003600b439a86310c5249546cd83ed043a0f5434082cb05da5864940829904c6365c11b8dab0f021dbc5ef4681810e02dc08a88012342459c900819f09e613bc2db8da32216369220ac1e907fa018c04382c507aa42141f68b7b0fea46ec41c919d0db21052136c15f025604a4016829704da368c33cc6790d021cd2136c12b025200b414b828f024e364c05b82b919ee565c05e826c98bb12a4579c3d12c6909b633b82b919ee36b427980650532))) (q (ReplayFast.packedGroup 6 0x5748da419182b2368c0228d91022a0ca41968d9b1b3e0e9c0c892a684070aec6ce80451b2207bc0ac8da30ade02dc08a832f04063d841dac1611b2600bc01680890116366c1da8da4857701146c881ef02b2368c2b780b7022a215c15d8cf7069236542658dad1ec200b4044808b1b36369420a86b91e55132e42b80451b2207bc0ac8da30ade02dc21bc6572b8209b220ac1611b2605646d180451b2204541e883e91b3e0e9c95392930bb10aee42b82ba876b13fc35c82eb035a130a15dc0451b2202dc157c1ef250909b63ff952708f105860ac8da3008a364405b808702c2367442b8dab09e240f20b0c1611b5a0abc6cc80451b22079c05b802700e20cbc101826d2c3e4a1467b426d82c236b40228d9103ce021c0ac8da300c202dc27084ff09f61eec6d28dab1b4e213c219856f0faa11c20b0c2af1b3201146c881e7010e05646d180b70cae13cc15d84151b3a215c0b083b519ee0e9c1368d9e882b0aec0ac8da3055e36640228d9106520cb46cd8d9f043a0e9c90a8daa857705646d182af1b32195c0228d9105760e8c01042bb808a36441578d9907460ed2010c1591b4601146c881150042009c03880e901ee039c6d384f71b5619ec6d242af805a0aec15788571b3a0cac15a42af882a01146c88437066e0abc6cf4437810e01146c881e7016e018415d84150f6e43fc0ac8da3022a00b414b83992ba110560ac960c857705646d1802d082a0cdc21b84cb051e0e64af682ba8997132c6ce8415066e10dc0228d9103ce021c0ac8da300c202dc3368dad057213cc1598cf7110a365c3cd9544899700b426582b721e9132e04380451b22079c05b8415066e10dc0ac8da30996369c2728115073245da265c415066e0adc2ee44378ca605646d180451b2204540108027005a01c407480f710ae039c6d38d9d09ee0adc87a8dab1b4a0e6433d4415808a063ca64802d082a215c6ce82b721ea0e041de44159b3e19b46d680f9076b05646d184f3057701146c8808703ce045405b9176855f079c0438061016e04543db90ff01f20552138c4f91b4d077602283a31b2105660ac80451b2207740b5426d865a0ccc6ce8d9b10ae0a8c94041dd8ce600bc23f8159073201146c8802d01ca0a5c0b5c3a31b3105660ac8dab008a364427081ef09f2369c07b8115016e13f46d2808b22ed05660228d91016e00bc00d807108fa11fc2af865303ba369c0ac8cf7069219f40858d950102078414c82830fe636620acc16b1b3a215c017847f0ca611f405b815921fe5554138416b83ba369c010802700e205ac08891332c3507766d580f7005e11fc329847d0a92157c0228d91016e04540f784e7236a021c0ae8d931b3204b433c419b80ee00141394159808a364408a855f02b105ae0228d91022a00bc0b5832b065a0ca46cc8d9f1b3611f423f855f0ca647d40c8d153210905ae0228d91016e04540178021004e01c407380e9021a36540f09177010e364c096812f21f903e60228436817b13f46d585bd1b49011605b8115005e049c094812b1b26021c02280bd01f236b4197833b066a0ce46ce8d9f1b36366442b83d500c606440b58da31b56132c6d2921709da1e3a0b5c04501f236b41978d9d06723664150833b1b3e0cd46cd8f63008a03e46d683391b32018c0938d930676367c19a8d9b07aa08741978d9d10ae02f40728087016e045401787f1237646848b0919d05a6067c27586a502d5064607c8dad025604a433140f9808a03e46ce832d06520cac6cf8d9b1b3206443f8819b0ca60e74842419b83221fc402280f91b3a0cac6cc832d1b3e0ca46cd819b1b460e7446c419b808a039494b4191824e364c02280f91b3a0cb46cf83291b360f541958d99043a02f407280b7022a00bc8d0916105a6067c35286a702d716dc2618da481f303e46cc816b19ee0ab40938d93008a0cdc6cf83311b360f540c888571e9a07720c8c1271b26011407c8d99066e367c1988d9b07aa05ac67b8129055a0fb4555416b824e364c02280f91b320cdc6cf83311b360f5409483ed01a2006c79a88571e9a365c1588aaa81f30114068801b01f20a64151963281f3215c05e804501ca049c6c98087016e00bc6d584f501f233dc0b08da321c6215c9408d9b06664abc6cf416190ae195c81395af1b2d03e605e8063024e364c04380b70f72452407c8da32b0e490a07cc04501ca00bc0b0847c817b049c05cc0bd1b2501160938d93017a009c01080710172039c0b58d951f5606446d68e6f1b3a13a407c80e9008a367c1368d99024e364c043819b2b7105ae0c88dad2c32049c6c981df033605ac6d281911b5a03e4013802100e202e407380e904da36640318087016e0454017802d0f6e1ee48b3887f05764a043718d9b0d4a0aba0cdc19b1b4602e401790e28577049c6c981df0172066c6d1802f0ed6438c1368d9900c6049c6c98087016e009c01080710172039c07487b722ce066c6d1816b1b4a03e40228d9f025604a408a802f22f24a041cc8d9b08560f440cf85b709861aec39a85830cde12120cdc16b1b4a06446d680f9004e008403880b901ce03a40228d9f04da366403181271b26021c09580b7022a00bc32b84f3057636540ef87b70f7245e43ff914722ce21fc6d587710732005435284790dc6179c3b595ef033d05ae0c88dad01f2009c01080710172) (q (ReplayFast.packedGroup 6 0x7842b4827685770d246ca96011b4a11940bc8d910bb2465c2f58d9d08da36842fc865308320aea236c0670042013c324821f08da0aea2fcc4e5090e4b322f5c4e5074a042487293bb1b42365c1cc8487085e4ab494d84728bb31f841a48d9502f236440f080f70f0d0aee6d1964d0692365418d84e500ca03dc15c8f3322de05e46c881e1122a1ee20cdcda31b32066c6cb82190bb236b492191bb10223cca0cdc31700ca03dc27080d3004201c48848dad09fe36946d5808b08661f5415d87b9110a46748a4879b232e11c4af983990336462467b42bb83ca07bc6ca8d9106920aec67b925f25d5176618b833f09fe36946d587d5011603dc27095e319ee00ecafa92330adb07946ca43d3867e36b427f8da51b561f54219808b042e019407b84e1004201c4135821f044e365c6cd831505de58f43dc919d258248248cb8f4b08e211cc35495f30ada15ac2b787d71b220f4cb23454983de07c4b2442e585ca140415b822b23850b962f280710a9108061e885d880df3674048827d05020a14156885700de367c18c820105c60bb4ab782e48403592c1cc885700420f441be85d9106e20ec8db918b2c0e0edc6c8406f840201bc1d881828bcb179415b93068bcb41a46cb803b021a36540888da700be03a4b2582ab00e60adc8db907f2c82366cb10963f2c91132e10b87f71b3511a66cb80d301a2367423487051232579a234c0e90e1a1464207c6031b55102e01d80e9155a01dc6ca82a9021a36721dac2a310ae49da0b4c43910ae14643878168868f3a041e784450d790c7e2488497125d05960b28d9881f318ac32840b7867219b48ef4063816e367438b84fb0a06018c06580cd01a23eac0858d9519ee03e46cc831f076a366c1a395cb055a215c2058da1007a28543d887a10fc649fa205c31710ae0e641858d9704420ab402f802100b619240198da50872022c6d184eb2b86450c3dc865305da20ec384840f05c50d1e6ce8d9519ee36641a38d91062e0ab402f8857004201c40b68dab0abe15fc2d68fb703ca368cae488490ca6122c35086991b42193c16143b5816e367428180631f5636540858cf709f61c5c07c8d99068e364418f8317055a017c42b802100e202241da839902da36ac2d68fb703ca54bc89f95c91b2e00f43298da10c9e1a621dac0b71b3a0ab442b91130fea1f8cae58aa0868f0e8c458431f8a06018c7d5961281f336741568d9501a2215c336904d0e121c146cb86a52a8a54d43cd87c1220a0e64b258f7908165922031cd9d0e2e13ec03880631b520d1c9ff80e70122366c07c8d990cda1c2438290f1063d03e61508da9068e1c5c27d80f9233e444c329839d07461c243828d9f1b2243c418f852e81f30a8418b885701f10d1e42b831306760cd419c8d9f1b3636641ce82a1222603e68dd916310221e6c1a382ef1b2e1f2467b807b092e12446d08da308724b3a031c71709f614c46ce885700e218446d58d951f6e07941da8d9900c60a8407c865308d2132c19d83351b3e366c1ce85eb2c41132e38285f901cd11a60338069082b179467b43b59b3a215c038806b067219b48ef94f905661c1414c961c81f3215c0388063062e0a8493295c91b3633dc048833500ce039a05bc71709f601c408883b50ca60b44336866b19ee36646d1805f0a5a14c415280b71b5218446d58d951f6e0794079853b1b42133c6d2841501163644ae3806924a502de1528491016e36842678da509d610cc239891f109e467c3d28d9b00f2104496340b7807a10bc03882a525e601e46c8879b00d2211407c80b708e50ed603884fb02220cbc2a48d9908d21c5c1da85310c2236ac6ca81e5099633dc20a8d9100d203e42fcd5910b5e1a622a4c2b723bd132eb0f82c12075105603880f3250a494c18e929f1b350ed69ff84fb0e2e436c878846900e203e418fd5910d310aee2b295f8856b017c3e087031b36365c044831f007644fa0eec32b03ba368c148865300e219b46d692a90a7603dc101c5dd1b4d077619591c282bb0cb488c4159a37e1b1c038833702ba366c35381591b4619cc9178d971e96367415b8291005208ac4608da682bb13bc363849f02ba367415b907f0b3e573a0aec2270116008442b815d0f820ec49598d91110a079c6c98161ab4a40020aec84500e2194c33986670ce2368c21984790abe523c6c888d71b550566219883f09de42b435385cd094904be2128d9281f3044489940b7804200a400c802b012636942758da30cd648e2010c1591b4657b40108daa808b0a6403d4021805a05746cc80f9066e00841cc828f008a215cadd404582c2364c07c8021073200b40ae8d99066e0a5c097812d0cee07746cd8089008a36440f781591b4615bc05b81151ec107768ea8808804305746cc80f9066e01146c881ef02b2368c2b781611b2604bc09680b7022a00b495387cf109e00848da80890116003c6cd8da508f20fa43299323052e1aec1d98734804300b442b80210406367207cc15d1b3200b46cf80f903ba215c6ce832b0042080e32982b483bb367c0ac8da3022a01146c880f9254e1f3c427917f02ba36640f7856f02c2364c0968061016e00b48da9621001e366c23c83310ca60ed414b8dad077a378c3ac876f13b1064632989bc82bb077415d8d9d02b2368c1018dad0cae06440228d9103de15bc05b81150042) (ReplayFast.packedGroup 6 0x36540f2917904da0e64af940b78332368c08e801319ee01c46d380f7091e13941578da5246e465c43280b71b3602449258d9905a21c3438c85171b5a3f04192823f25b60a7c6cb40b7858a0abc6d28da3002633dc6d3848f033201c41a78d99056e4b2c05b924b0d8a55646d6434f823a004c67b9237109a452417fc2a5233d0abe6d18da709ca004c67b848f01ee066408e80710126492c6cc82af05a20d3c6cd42d1823a004c67b8071065249441b3836900d20bfc14c8d911b2e0e8c168434f863a236a1a4d62123764212180c3292cc10abe0cc80710126492c6cc8da71b46004c67b87191b5a0c94152823f802633dc07b95bc8433004c2514199823a368c0cc9499023a0664072801319ee1b4c2ee8dad1b4e0c041a78d9a8333004c67b8299057a0adc6cb8d99007606646d692470ff2458c427879b142a36541018da709ee36ac6d288d72bf640aa101c48f2bb906660098cf70076008403880631b4e36ac07b86db091e57cc1cc82d0823b004c67b802100e2080c6cc823f05320af46cb803b055e368c32b86590caa36b403187190782369c17680f7091e139410c95dd1b561e6c3ce884522c620fc3f494e92026367c1c5835109fe3694045843325d606642b5856f2be61e44393839911460474889834886a3195c6d6832f0ca601c438286a508de0c046cd42af8ca60abc6d38fd721ae3a0426e42af802633dc11f82bd1b2e00ec14c82031b32194c07b835109c213f42808dab1b4a36b419284131b4210e42408419093236a42bf82af1b21106604580f7002633dc91981ef1b2216042bf85568827140c24a84c71d3610c4aee86c90f3620fc2524351802633dc11f82bd1b2e00ec1018d990532194c03890d51b421254aee879b22c653a46cf832d04e10d26a1185bd095108fe1018d990ca61b4c6d686571b463a0411f8da71fae435c26e423f847e0ca41808360837f126430181bf2bb908fe07b86d31b5a080c6cc86571b46194c7408da509de022c192801319ee366c10e86a7015a368421c90d5090252646d582ed0d820b342f692091b52484c1a840ad8d4e140c277803d092a131c21880ad2b3618f47cc4219853e086401d95dd047e1fb43d1427180da039c015847e84070adc19582030ca60adc83f8d9b00e20d246d6832b23be09c46d1801319ee0d3e4098daa86930adc195920484e30cac0098cf705ca09c2168d5890076453215dd13105210806a478d9e82d70bbc1a5416581023d24ad04157840206ba009c3491b2a104c6c8806103c205946d380f700260a6416082b9057e36746cc8d972c0a0e8c90187f52376452487f87e310220554305834f001614243dc401382ca369c07b83491b2a104c6c881e100c20aec6ce960505a236b40098da30cd63a046d28dab2036181c94c4013882636449de83491b2a104c6c881651b4e03dc15d8d9d2c0a13940f08d4f02ae3fa49618f15090e004c1cc8da108f2566432980d1052a05aa0abc4131b2205946d383491b2a078407b800b02ae45fc3f0878684ef13940f0848d0ad209dc0078fe884ef123413b42d182ca369c27482bb1b3a581407b83491b2a104c6c881e100c236ac303860b0fca1f748b788851e66022400582a11b36496c6cc83992a590aee1a48d9524ba05946d380f7082636440f0806102120b446d684e921ca02046cb801f030e0aec6d1962b1b320e8c19292e324050aee0b28da70826364423282bb255a2052168c1651b4e0d246ca807122fa17ac6d196011b4905962098349030e104c6c88dab02ca36743318da30ade0b0403182d10e3a1a849d28dad0f92365c2d692ad15b22b4c3678ad482cb018c6d684131b220d246ca810b1b5613d43e48d9703c20184033807110ae581420c8165057236641d1920329be46ec6cf95c5233905960318dad0826042c040801f143658ac0b24419ac0a215c0318dad082636441a48d951b5613d40f08da30bb215bc00e804f1a9e368498b842f1b3211e415c86532cca0e641494413abfa10646d380631b5a104c0858dab09ea11b43e48d970abe0d246ca806700e218142d084f90cc63674153860b0fca1f748b7887b1e8617dc6cd876f1f1a367a331c4f905a2568446145a18692365420984191b4e36ac30280631b5a13d4236855f1b4617640278da1249a122442587e310ee182c2d08d9d0ec60b04168871d0d41182e42b82088bb3018c6d687c91b2e042c040829905722052236c3492b96365220cc3491b2a572c23684191b5511b620983491b2a3694b008da30afe17646d4441988da36741d28da106920b0492e84190a06104c03885eb1b5a182c2bf88c3088236a430d962b09262b2cb188d988c17139c2368d9d074a368420c80f70a06104c2af83491b46121c21784711096465c43e88650bee146436786d50c1605e430d89b48bd713fc197961e88270d240bc8da90bd6104c6d18da7083212346d5861b0aca315a209c5eb1b460084038816d2c1e05e46d483491b2a1f240318d971b5a36ac0f286050aca104c6ce8857054e082440a87e1232e57aa209c0631b5a1f246cb83a5082657922f5c1791b520d246ca87fb1b5607942ec960b1b4d17666d2850308da367416083a50212368426c8fc12c5a2b22236c419069203dc28181791b56186c27383491b2a08243ee9605130a260444244198692365430695fc84ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc6d380b500f20c5c0098cf70546215c0108071015a02dc2af816d0732570a05ac657016902deaf680771b4e01e40378d99062e215c21b80b580c636b2056c07900de3664009841480ef119403c806f1b320c5c0098cf70546215c03895bf0336123c2728dad00ee366c048833501ce01a46c880b511d602b205ac1ed016e367a03bc06f1b32004c67b8079054656fc6d68465033601dc6cf833b016a02dc6c8852f011e02e205bc33b00e2079c0f08d931b2a023c95180e6816b01bc6cc808909ca004c67b848f00f20c5c1518857015b017c056407780de366410e8076815b22143554077802633dc247807900de366418b82a310ae5844037839d1b3101be03c801319ee01bc18983391b5a02d46d380ad1b4601dc32982ad016d01de0098cf700f2215c0378313067236b41988d9b016a369c0568da3091e01dc6cb833f2b62035c01081991b4200f4156801301ee33da056c0b51b4e01bc1988d9b067236b418980e500f2215c0098cf72a0619cc6d08e81007a12546d2816b015903de10180f38f4645bc79940b7867e004c67b95b10e1e02dc079407780760aa4177922300ed02d603783311b36022419b8d9f067236b41898079002633dc05a8da30ce6441c1e78e81088a369427786a701ee0acc97d839919720ebc6c881ed231903de6cd8857002633dc6cb82a90a0d02d603783311b36022419b8d9f067236b4189807910ae004c67b805f09e6056405a8da52a8210ec26786a51de2118cadb805b0f72365c9048f4a816b01bc1988d9b067236b403c8857067e1a9c05a8299056654d205ac06f0662366c19c8dad0d4e056407b80d700f2215c19f8021016a54d40ccc06b043e016c32792fb00661a7c132843f087a1d4c1ba873482b301bc1988d9b062601e40098cf71b4200f4245815902d7215c0098cf705320acc03b8d970f460bbcaa44159802633dc6d0848b00f20ab455940f780de0ce46d684f306620cdc6cf831301ca035c035807910ae004c67b86530ce2199c141828d051203dc6d2811d1b4200f4217848b016a1db208ec23f267a550207bcdad09e6366c044833f002633dc24f86a70d8a02d45548acd0916368407b8d9706220bbc54a40f790ae004c67b805f0042016c3278f5904ca098c1bb82ed155e10048a140b580260ab467b406f80d601e40098cf700e201bc6d391831b4a03dc6d182ad016903de0378da700d601c427c80e7005619cc1e740b59b5601bc6d38079002633dc05a849100c636a46d680f703ca07bc6ca81771b2103de18d843309d6022c42b801319ee017c0108071233a1ee48cb883b01ee235c23c8d912be60ec41cc92191b3d03de18d8857002633dc02f87fd0f36194c82695451b2d02d6275808b00de369c03c8857002633dc0318dad063602d43c692330ca61f6a05ac01319ee07c46cf81590d5501be03c833f002633dc05a8da300de194c3368dad2b620c6c38780b7055a03ce42b801319ee080c01a8007007a00ec4578da11b2e2134327821f22de098c176834a816f1c3c272801319ee123c42b879b0f4a211443385e080df02d46d18079067e004c67b8071209a365c01d82a904061e8c8b795f700de0a441e991de80df02d46d18079067e41346cb801319ee0aa401d82030f4645bcafb8dad10ae103438680b71b3601bc3e040b7862a05aa037c06b00f20cfc0098cf700e253e403795f51b2902d603c8857002633dc02f8673245e365c6d5803b0552139c05a8dad04560c6c14b85491d023694045913e816b19cc038850104e101e60098cf71b3a02dc03c8da7016a3664195867305c902d60098cf7054a01e46d38d9d016e01b408e801319ee01c405a8d9701ee366c8cf87f122c646843cd819901e6369404980e7065e0cb46d68d9f09d24842079c0b51b2e03dc6cd8d9d023a467c3f891a122c61e6c0cc80f300f2369c05b806d002633dc038849f09c648446cf832d01ce2484332866b0d8a36b43538922833308740798d9d016e039427e85011b4a36b490782cc81ef03cc03c8da71b3a02dc036801319ee01c4928830125b613f43868da11b4a00f424a8e9a816b01e46d38d9d016e01b408e801319ee01c405a40f380f2369c6ce80b700da04740098cf700e20a6415e82b71b2e366405ac0b50f36458cb2292471b3636b42809250816b004c67b80f7244d01e66ce80b700da04740098cf700e2018c38e84f91fae36b492885311b3617ec19080f31b3208740cc8299057a09d46cb87f522c600ec43e879b142a36543088dab1b523edc03c9227092e02d46d092d1099e157c6d285b90be5066603880b709f203cc6cc806d24a2366c10e871d00c636b408e836906c60cb41768d9f03321fc43fa91a110fa0b346d287fb0abe3a046d686651f0616dc46f8daa8333004c17f8cf681e70adc195867323bd02de05b871d01e6366415b952a81e702dc38e81991b46004c67b80f31b4a08fc6d0848b1b46066405b871d01e6369411f8da1085e018c6d68219055d08fe267852c81e7368c05b80631b5a13cc38e8199023a004c67b8433047e03cc6ca826d08e6211c15791a105320da41b1832905da366c10e82cc855f13cc8c991b9043a365c2088d9a84db004c67b84910a6218446d4423f811602dc0318dad064a368c279871d033204740098cf7004201c410c8785092214c46d486111b56) (q (ReplayFast.packedGroup 6 0x44a03cc0770f36367401e8d99062e00d42af801319ee123c6d380b5001e36aa03bc01319ee367401e8d99054600d400680e900f612442d38da8807b00d400680d102ce00f46d185810b0644c43398296807b00d40b38d9d001a03a4068801319ee00f43cd95451b2e087c037c2b3051d00f601a81671b3a157c6d5803d06360c546d696391b3500f60098cf71b3a0ab48df800d01a201c401e8d9f001e194c82687c1052e132c6cb400f89e2211400680e9002633dc02f847708f2123c0078fab0ada221201ec4f1108a003407480d1002633dc02f81f1110a064415a4035801a03a4065801319ee0084038816d006a368c01e8d9d00ee36641db83af055a01bcb034077807a367401a8da3004201c40b6800d01d2004c67b82a300f202d46d3848f00ed01e601e8d9d062e004c67b82a3006a368c010807102da58541cc800d01d214ec3c282792b863684247916301763eac3cd95ad1b2900f601a8da3004201c40b6800d01d2004c67b81111b4e123c01e8d9f07623664152807780f601be738879a807b00340868d950222369c01a8da3004201c40b69615073203a40098cf700be078c01e8d9906460c2c6cb806f0ca6195c6d68719057a01dc6d0962324fa36948db891921bd01de327869c80df0034074801319ee0c8c1858d97021a36540f1805f0a76368496d83491b3500f6006810d1b2a078c01a8da3002633dc0888da7091e0084038816d2c2a0e64074805f0bca194c29d96271b423694b1491150f3646dc6d691051df2491201ac02100e205b4b0a800d01a6004c67b803502ee4c2c01e81132c46585a01ec02100e205b400680e901a603340098cf7022247646ce8a1b1cd2494c18c86330eba08046cc4035801a004c01a8fab031900d60068013006a00f46ce4035806a36b40098cf71b521264010807102da585400680e9055a01ec3d28867081e05a46d0866b2a52466a01acda900de00d46ce406f8026003401ec10d031900d60098cf70932003407482ad01e601ea006c01319ee01e403b8da3006a369c006803d0a0236ac6d681e503de36546c881771b5212643018668807b01dc6d1801319ee01bc6cc800d007a36440f68d9f00e201b47c68d9b016e1e6c8b182ce807b00f401a8da7015a01dc6d1806d00f201bc6cc8317002633dc151802100e205b41cc80b70f36458c889827304f2366c0028653012254a48d780e71b4a368419a84131b5902de01e80351b4e01dc6d1801319ee01e40378d990546018cb29403d806a369c03b8da300da004c67b807900de3664151885700e200f46cf8f8d1b3602dc329919f22c61e6c05c857f239102e607b800c816f003407b80351b4e02b403b8da300de366403c8857002633dc2bf8da91b5612643018e81076a3694432851502d23f0201ed5b7001b00d46d380ad00ee368c036807900de366418b801319ee0a8c42b8071016e366c05c8da1007a125403192330f36022c00691631b4a09cc27e8f8d073a367a05cc0b71b36024401a8da7015a01dc6d1806d00f201bc6cc8317002633dc42b805f00e210e405c919d0116369427e8f8d01ce367c19a80bd209e1fea05ec0771b46022c6d284fd21a902e605b8d9b012200d46d380771b4601b403c8071017211fc7c680e708fa367c19a904e817346ec03b8da309fa369404580bd0902194c05c40bd802633dc02f807910ae02b40378d99062e01dc6d184fd1b4a022c90091610546039405b8d9b00e203146cf811d0ed610a454e839907a20fa41398d93002202f40cf411d8abe01e40378d99062e215c0098cf700be02b403b8da309fa369404587bb107a220415180351b4e14046d6870f23520bb46d580e5016e366c80786df1b521a942bc857d2ae9031603c806f1b320c5c42b801319ee017c03b8da309fa36946d5901b101a00d46d385011b5a1c3c93940b7806a369c05680771b4601e40378d99062e004c67b82a310ae017c0449281233a194c8db80631b4210e42cd91411b59018e01e84952bb900d603180771b46004c67b807900de36641518857023a194c86b8da1007a00d48f2885a806b01dc6d184f9023a194c23f842d006a36946d6807100da031405b8f8d1b36008487785b71b5607940f58d951b2607340d8411d806a36946d680771b4613e4038806d018a02dc7c68d9b0d4e01bc6cc821d015a01e418b801319ee0a8c010919f0fe21fe48d08859107a0b4c36e83d10e1a14b426284a70b6e065c09740c5806a369404580b900f201bc6cc831710ae00d46d2808b002633dc02f80ad00ee368c151865321ae368401e913e817302b403c806f1b320c5c0098cf70546215c02f9636816f56dc6cf403580ee368c740865300de01c403b8da300da460c03c833f1b5a02dc19e8d9f0882024c27c80ad1b320c5c42b80210ff6440c2af964f1b22160482c8781006600d405b8d9f00ee368c3fd80ad00f2215c0378d99062e36ac3b781f1088213e40098cf70546017c89f88bb124e21f491d40b780ee368c22084f9015a01b40098cf700f201bc6cc82a310ae01c47c68d9b14363a04329811d233e49946d09163007a1e6c87984971b5215fc07b40ad9f6e36aa03bc02100e201dc06280ad016e157cb0a816c80ef01bc6cc80771b4e02d40098cf700f20a8c18b80b910ae1e142488da92b9636540bb80f7abd2364205cc06f1b32) (ReplayFast.packedGroup 6 0xfbc21340cd8b56184a062c09300d60ce49cd40bd998650ac66c40b98e561ccc1de40b79af212546bf40b58c424612057cd272a8e1af2056c8272b02039a01ac06b006901ee226860880f314f4ab940778d921c4203ac2c92ad901ce1e38b6a80e30b6c361406f806618e41708063896a1b0a022c033216a50f201ec4d709ba041405440218e621ca41dd401586763fba009c1fb25cd00462688e5b003e4e22007c0fb0f550036380870909fe1b0a003c4d1015d001626990668007001c6c880132cb2000c063800d002633dc0868d9d062e0c646cc8d9f001e004415480051b2d003e001800d021a367418c8d9f062a366c18d8dad062e366406180071b22003c6d180150f364ef4b1d4015801a3eac0098cf7021a36740078da3091e03a403d400f80060c646cf83151b360c6c6d683171b32030c00680e901a6032c0098cf7004219fc40783ab0766506c2af96072c761e6a001c00d0006003cb208faa801f001c6c880132cd5001600680d1043e0a64148875d019a032c0098cf700420eac7ac82ad1b4207746ce4003801a0334065801319ee008400780051b32000c14c801107560ecc15682ab1b3a365c10f803503ba3682008c299000e364400680e901a2004c67b82952276365c1548d9d022204343398da71b2a368caef85048007004400780051b3200540038d91001a03a40098cf700be44fc001803b22ee365c1cc803c802b008404480871b36364c1138160800b086400780071b220054af480048023001c07b40058022367410c80071b22003407480d3002633dc02f8885233a44fc94a879b237600142af807b04ea11ac3298364802b001c6c8800d01d2004c67b8089010e02ec6cd8d93257e4542008c0071b220034074801319ee04346ca81e12509003e0038d91001a03a4069801319ee017c6cf81ed002a36740888da7001e36641d3830b0022365a007c0071b22004c67b800d002a36740868d95001e367c07488b91b2e00ec022916500e6002c1eb4045802633dc45c8d97007600342f280071b2204446d381ed01d2017c14c90f52a5a08a46cd86712c4246dc93c4015801e004c67b801505520a8c0228d97043e366200ac00d01d2004c67b80071b22367c0f680151382366200ac00f002633dc00a803b1b2e00f610f800d01a201ba00ac0071b22367c0f6801319ee017c00680e9227e003c6cf80071b220224000800b1b3600546cb8221008a0f5c01e4045801a03440098cf705320a8c1478d98807b0034074801300e633da00acd9f002633dc00580071b2207b400680e9073e018a007cd9f001e366400a803d1b4200840448d9b044e022c6d2800d019a542c6cb800b0732001c6c881ed01d2004c67b80451b3a018e0aa914f2a890116003800d002604340c1403d802a002c0008399000e36440f6800d01d2004c67b803d1b3a04446d3849520da01d201ec015010e364c0058399000e36440f6800d002633dc0108071007a3eac6ca815523da1f340dc883b02ad00f61cc80071b2226c40098cf70f360ab403140158732001c6c881ed001a03a40098cf700be22148ce87dd22fe00540038d9103da0034074801319ee017c01080711b4e3eac0888d951b3a44342a88d932c5e3a6200ac0071b2207b40098cf7073200548c68d9c806b087c7ac4015801a03a40098cf700be001c6c881ed233a45fc1cc802100e204342f28d950eba0a14886926b1b260df48ba915880230054442919d22ee1e6c8dd8003002249f403a827b1b42123c32990d51b45005600681111b4e001c6c880e9002633dc044800b1b36055496d90ff1b421e8493e400f800e09ac1dc4007806a059c0038035001a004c67b800f1b3217943ad803c801f0034003810d006a004c00a800f108a0034003810d1b2a04446d380350abe03a40098cf7091e139481492eb08ee36b46d286532ad6366c18e95cb109100f60078845001a001c0888da7006a157c068801319ee179445c86531b2e00ec01e921d0b02368cb218f9c807b00340098cf7000e179432981111b4e043401a855f05321b6c00ac18d0afe368a007c00d000e04446d3803501d2004c67b879b001e36642f2875b002a36a42bf857b1b4644c4247803d008a43d201ec00d000e04446d3810d1b2a36ac303800f1b321f74074964b0411005601a800d002633dc003800f1b3217943ad879b0222369c07480cd0196008424c840b24fa365c6d088b9043e0ebc7ac400f8f36004c67b82a5001a001c0888da7006a03a40098cf725e236a42bf8da3091e01ea003c035000e368c2bf8da91b3a00f46cc8317002633dc151800d01d2005424c8da7001e0c7c3f186531175005601a80071b4636ac2bf8da9002633dc6ce803d1b32003407483b50fc221940078da709ce180c28a851902d23f043878f36801f00d40038da31b5615fc6d48d9d001a043c6ca81e50c0a182a003cd9d007a366418b801319ee0a8c01a855f00ee1e6c422916300f2001c05a8275002a11d2003c00f1b5200d42af80770f36211403c92eb1b4a367401e8d99062e004c67b800d01d20a8c9898dad0f4a219c8b191bf01a2033401080711b4e139492692f708e2368432986590caa001c00a843504e611a4a8582211b360e6c1ce87911b3e228c2378dab232206fa007c0770f36367401e8d99062e004c01a855f001a36ac00780b502ee))) (q (ReplayFast.packedGroup 6 0x7411186c5033e172c2d987310d8a280c2d88bb319a631845af83c515be1a3466b851127ce177484d90a50d4e40ba0cfc5b30b4e16c46628ce5196631945dd85370e96067c66f91110d0a1a246488ce715c2020425090ab1ffa3f1c14f8d82833f16c42d98c6506da1ccc3118791111a18fc8de844d1922154c2ad41378e7e1ce45d4411597460f1c5ad4039807216c42d385b300da11f406c85e10bca11f406c873300da0454097947d290604da0cdc5cb196504de2e594c4822b172c08a85cd19210456605859108ca1cf429b85cd1926179c05ec57110e223543b240398bca169c3fd8a0317ce02f403685a708fa03642f087fb140612049b485b30b6216442838039194a33142cf8a030e66330408a868518da330a08accbf127629ea01cc5b10b4e16cc3fd8a1b26d2120423e80d9140601b42f080bd0a0e16440cd95670b7644dc2d387fb08fa280c03685910b6216cc50d936901b2178405e84810a0e066cab385bb0cb2138407180e50e661194215855b025e11341c280330bd60bac7b4811502521e9c46e8765064e234c429849b093a144c01c8f3b1eae3ac404486a722ee100c5eb403980be021c8ce92010f8645840cf803907aa39e201cc039038604da215ca032ace17842c887330bb20bac2f68f690c2a10aca3e86650caa138c0f488dc8857280cab385ed0bb23da430a87330856198c271865526ae520c332c0550ab5198e0f481df0f3e05dc7bf45ed9d4639e42f68e9c8cab38dc71e85ed1c05185679d8f571eb617b6353850b190917661bb837d26ad16ee50187330b76176409793e68bb3334c07280d9070a51f42f582eb17b22ecc201906b0d4e40622ddc0d90e6642942858c89025e0e14a3e85eb17b22ecc201907683371fec5019369143618540cd8cd319ae144436590a483371fec501936914361ccc2328659033644442ad844d0b7633446558a7b199116ee2888d0a8337280c0cd90a5191e1b2c2e88c868a0f1ccc2328caf19b6331c39e850719b2144432a45078b221cccab38cd50ab6113453d8685199902f603685a708fa03642f087fb140612049b48a1b0b6616c439684650bba17643c086150c16196428385910e66198c05e86650b76322c2858cc68b77141c3348c7f0bda16ec0ec85d514dd17b634285ec8cd3177c2858c768ccb196432a46638be6195232cc73d0e7232ba32ac5911276342a30ac7310d79182e9ef8cda8be714442868c7e8bb301b42d3847d01b217849b487fb0e621af403685a70ff611f450185b30b62164439985e50bd617642ad45ed997e114463f45d9889a11842ec45eb81c6039406c838528fa10aa2eccca90b7617646578cad194e1ce430445e58b4e12049b491d48bc304fc50b45dd940616cc2d385b10b221cb439991110b3e154c2ad812f089a51f43bc8ca90b7617646578ba1195a329c3a286088bb3177c6668a7b19b516ee65f8199194a29ec66045a182be2d522a9c55309ad103e087840e86cb1d041b2458389e21ed213bc0fb04ed15fe3a193b88afb12c4526457b89d2498a2a4c02d0a9115e602695b2844b0894a9b456d8b4e239a224c76b28a5074e3b184488157074c05541f9810a54ea0dbc1f9036d15ae08295848aa32554a3b454980364962224c739089114ee1bf93e28a1310e4221855a8a0f315463185df18b114163fd92d109b513f608087ca89d74d5c61144e3a44a4a942dd44cb80ae448a263c1e72aa108fe27b823e89531cac97640b7816e35e4248848d091235da05bc0b70952125c2498d7c895341e424c8d72816f02dc83d44a78b5e184a251c337052911d60a6915688e750bc85744718e9611ac310826f0cbd11be367831c88db063c2e344698a6a4ccc05c4445909e17e221fc28b046110f610885b50c3910de2d79125086b550c3688556886316c488e441987760ef49a4878a882b1fec26b43138b620c4a209ce8d2a82280a208c621283d103e27d80148627361c29e83130aa9103602a92b68817188432d40b7816e42321ecc53f27924bba1ebcdcd0a5a184a1e9c61d104206121e8cb250b962c721e7c64110360c021dacc45264e2d221d9cb4b171e0f1c62443a7a86a31321cdc08500be463a1b2c6250dae19721a8c5c50b8207ec3958780869f039c37c85c50b820904395872f26a61e041b586c486971bcc2cf43498ea255c439a43318c424d14a89929c863f1b0c35e83350e110c768af8710816b1b3c05a43198a7e361c2d182c70876550430a85868627184c86c861686170b84118430186e20e3a17fc337052d0b960b3913501ee51f4a5742d386e622fa168c5b31ced0b3e11d8889102e1c9432042cd80c61cbc6af40098232002215ac44d14f50abe0ed83f328250a8e0ca86c2851314fc68642838cda549213dc7550dfa1de213cc7470e46197a13ac4c91df909c6064847c84db1d543be422b8f521df2113c40317e9087627b84ba8433032c06a821484130b249fc42038b2e11ac9db912c840305342ab87330a82150ca1b839683cb1ab48aa83d883bb0dd4a56943e837f169c473853d0cf244ba0d8c1210361014602893948157040402880aa8337501c62f8c8683334f7c674419180620b8c1748335140105ae25a905082d318e40314161805a006c13141598dce1dea0abc6eb1e7d04be22e855a823b0dd40a4839681ef015c026818881e7) (q (ReplayFast.packedGroup 6 0x4a3c32786850232019407485dd24d21c3c0ad8bf1090e36dc0428eb71b6e3bb43918e4882b7019c02682b101020344af880cb043e1aa4333875d0641031e08c80650562013404080d12be2199c10f86a90eba042c07480cb0bba49a46df8f211e323afc04284f30e1e061c352815b0756031c91084d904ea3c042438be282b71ddc77a825f03c60bb48b9411980ca0ac4026808101a257c410f810b01d243942ee92692ac605c40bc928f0c9e1a1430d8119088e139c2228e3b02b63902273c61b1d4e056c75044478c363e7c0ad8fa2888b021403281c7088a429c83a90a309ce4562222c61b00ca13cc0ad915920dd056e3878bf1185a121c8014119a0aa3dcc7079053206e3a0c27480850e4503b687280ed1dc205e482240ed8562013404080d12be2019c065821f0d52199c3ae926901da0bb48fd842d07120dd41fb854d02b605c40bc93491d2a38b481081191e9d056e6dc82f11db103b606082b1009a020408580e90bba49a40ad8f0b1e1e3ae46dc8f0902fe1c3c72580ed22e21eba0adc2b10bba49a4ab1817102f23a5471690631f22071c3d640c1a1ca03043d383030859031e10f804d05621aa404080d12be21d742ee95630756111c0c340c1818215e4222842d1de2056c063442da3f60fbc40140c7a1ca10b43d48179018d1116033804d043e0ac404080d12be2032c35486670eba03048fd81530eee0c8685a9578818f415418a903081830c0c06040c3888a1f3a060c2ed018e030c06082b1009a020406895f1043e1aa41cc80cf21ca1774934957d02b60c8421687a902e205e40af83f11d4e0fe47d19055206206bc798915c86431eac190831b1eca37e4808867502fe39ca3d5c7ab062a40c47028f6b02fe19d473d47aba0aa384c7ba817f0cea3a123d4d0e5085a1ea20adc2b1009a020406895f10cce087c354875d0ca6042c06980cb21ca019c0ad842d08f21ea676e83151dd511e6158804d01020344af88667043e1aa43ae80cb00ce10ce1d790b50e6910b6872832706420c6c76b95632015056e06380c3073215a40ad87cf109e11e423b842d08661234a3e854d0986427419090248f4f1e94824832120191e9618a831b2045160e0f7856f2cda160a3d1c08501163742223c0930e6a111c35241e7a0fa133471841b19f1613346f4411b811e42fc2a681b081f713a4030808703ce046c0e0917701f63dba3c8c90712121b2c486475f951e29e42f38a6c81e7035407946e189d20c6c38786e08b171d7c2c58d230e661e423d0d08d0e1e411209bc73d026d03c607880fb1bc91e6e85a855a8f27100c5e94785885e1e123c8ccb929a11e3e2b48567208d1e363c6856f0ace418a3c6d0650ad241ca3c3cb83182a0f2455b478580ca13cc8cc47778eba1dda2acc5e10ab11dde1ba83bc8a9b1cd42a5c54d0a9600ca3b6cb8918720f2455e44c9940e28b41e48a5484eb132413a8dbb099a3c42393c1e102a91c9640f83a88a3313a438785188e47071c8ac47038c561b8e283831e881f1df430b840f0c25044e03f8213022507a631c82d90d7d077e0ef81e703c207b479441df8dc6077c0f48eb48dc73aac75446df8a9a04c20b2c2b9257a19cc018816501a20a421f3c1fb07ce4e9a36ec6210472190a36dd3a119c11b5631b86390bc11b16896882527f11ab60128a028d570e8c7d346a98102034414746a580ce012cabb41c189d24cea08cc03f01de0bc408c81c11b091a0604480851bf919fe2b285671ddd19f626d92c909ad19de33b8a688cf718848de467985b218e4a5e46778b9a29e2337c2d9046109c613886828cd355cc3978d388ccb0fe452a46638b2614dc2eb92888cb311ac3a38887111e224c42a840b274642a232ac38124e118561fc93ce8bdb0b6431c82308bd71b9c3bc44398a7a455c2d3856d0bc210e42aa45e5a0b20c422eec1070f6508f63f4823c8bb30064aa9419f87f20c4c0cf88188b7707dc115459f884e0cb49c145898676109a27cc4f90c25161e6ee890a8ae3173c51645538b9e287a289cb9307922b1a283c6f70b3d08a61148a408883090c12780328453295c2018a2c833f08a42d583f104520fe474f844f058e15142c4819f0c2616343ad8441219e0622114c5070ebe434c2a283f5298a170411483f50ba210aa283c5450b8615141fc83f1089e169c2c444a199c633949e18ce8893b1df40fd822a84530fe41f8857d0b4e08a2232c2b726460c42215d52318090f563e583108453151474f844f0b0d088e3e0829706723bc20e1cb091875067e9b38e9e822b1b9c8ee40bdaa0e186a039c12d036900e639884650b2216c42d387fb26d2280c01c8379045a0dfc1c186c5033e070c05e93f1022a01cc5d58bbd044650c46ba40738b62169c3fd803906f20dfc1c1873126d208b4362819f038602f403985910b62169c3fd8a0300720de41bf83830e624da411686c5033e070c05e811527e211946ba88cb10d2088c1e38b5c844714dc2f38570817b16443fd8a0309021194111873d017a1d9446590b904520f545da8b2f0796177c5528c6d0d1a2ec21eac3d5078e2cda1ead0b9053e0f1c5b0429f8806473a114cca919aa2ebc5eb84032241088e3fd8a030b962e841e38b5883871cb43bc40bd8e7a14dc2eb80bc833f01b42d387fb14364da4240847d01b2034c01c8379045a0dfc39882291406) (ReplayFast.packedGroup 6 0x25d424885a71fcd008e0ad894901d605544c6876326ca24cc1f7895906e6036c06e8421023201ac03480230ef60564363899305d618941fa8929059207941cf839d1d8d056e08c80dd01b601ac03483bf07720df4213877900d601a408c83bf06fa256406e83b901b6109c948893307fa0db425480eb02aa263439d896900da1b1c37389930b1e18944ba846b0cb61f4444a8537105625ec1ed818f0b85055608c80dd01b601b4035806902aa25241dc93b329ee109c376868282ab0554075411981d604644c6875d129205561e4868d1225046608c890f07ee260a08cc11912ea16ac7d8411992d203ac394806b00d2165c08c87590772269ca3f83fd22721b1c36b899307be1afa08cc96908d603ac2cb806d00d6252408c85b11ff10466075896908d6165c0368069074616c478540eb81ba036c036806b00d226844b480eb0b5225d408c874d0e9e1d4c214898d129211ac08dcfe31dde0e747664119934242dc075411792a21cbc68640fb8f1a3bd2076c73507d6553a063c6bd0d860cd4aa740c388a25472060c107030256642ae409da77e4d6a030d5b503b5010e67385cb19ad002e0b2804d0562020406895f10cda002a007cb3b15660f2c5f9400b843e013415886a901020344af88653021603a487285dd24d2019c0609625018611e40058065001e12340218061013a3b7c75b8db70e1e021486e8f02813b12342fc809d232e36cc6d888650c1a1462030cdc1013a3c12021c4e5091a0e6413b85690b0611dc8cb886500c2145402181b080c316446f3809d2005010e28c85151eda13346ed400f8ca60e640078ebd1f0a12242c18fa0801f032c2c8858b073203a402185910c36003c2b284f118ae27442448f151dfd010e1cc8605001f3c6c8528e3d0ad213cc0428f148017013415880810186042c2ee800b1f1e003c302908e801f0ac402680810216002c848800f09ea423a007c04d0562020423c810b00163c242ee8f8f03c249a4715808500c2030407480c6801701341588081043e1aa4061847924d24394b1280c10732042c07485dd001e36e46f08e311c12388403081e10c1a54e4249851910ca21848bf888500161c9a007c04d05620204061847921ca5894060810b0bba003c77d8493099a3ae47878043010a1834076870f03821c7c4dd40ed9dc240e40b884cd0fde39fa021c00f009a0ac410f90e501020344af8928f0d0a03b40f180430e1e3b84ab1903281db0ac4026808101a257c403380cb043e1aa4333875d0bba10cc75c4043801e030c02682b124d20204b12810b03c6010c77d956320ad010e24984cd09be3142007c0850186164402682b1043e1aa4872808101a257c43ae80670cce5894060839901d217740308153001e3e547b78f8109d21c3c24984cd0086145c91a80fb10c607b479691ab1eee026c1d595790372046c0c3400f80c20214061804d0562020406080e903c2183407690070fba003c84b40ed8562013404080e90182030c30681e100c2021427480c7910a1f7480340c381820ac40268081021603a487285dd24d2031c03080c301da045c0bf8e2d208a3e4484a808503c21e84274917305da0bc42169020822f03b406180c7009a0ac4934821f0d52439404080c10732042c07485dd023237847188e0900060784a9c870f022e23148bb87cd0d0245bc21682ed0699046607680c3018e0304158804d0102087c354839901d2177404281191cca3e5408b84e922ee07bc7c9411981da030c0638061009a0ac4934821f0d524394040962501820e6407481e102323a5c7458e7f09d213340218a2905da0bc42168e748233078404281170c4e45dc27481e681db030c06382b1009a020410f86a90732042c87285dd24d2410c715908d1f1e05fc749867505da0bc4216901e81870ac40268081043e1aa493485dd01d2042c1cc80c12c4a031c06180ed0562087c02680810196019c3cd40ed82fe428c7cf8e3b09e6021478a856f2141030e06380c1009a0ac404080d12be2087c3548653073203a487285dd24d2030c08c80ed090e17e42c1884b109a465c87f87e310fe21940aa817f1c8237942bd81e10baa08120aac65307324a3c00186870d0a045c46281551bd207b438786e111ba31c2076c119043e0ac4934804d0d521774872808101d20344af886530182031c06183991c4a389c6ef80ed02fe1c3c342899b02b5046610f82b1009a1aa42ee808101d20344af886530182031c2728399010a027408c817f02b6398c08b917703de3e220adc4e503c23c548bb856f022e3a3a08cc4e507323e1c78a856f210503b6158804d2bb102762fc815b108e18f48d5926f05da0272061c04d018605fc82a8f731c1e40fc0f08085090e1e12061c399251e18f407680031bb6381c06188c481db1394042815b1eda39f40f0959e818f030402682b101020344af8821f0ca6042c87285dd24d203b408c80c71d6636cc7728ee702fe4a3c723864f038e3b7c97e87890bf1031e02682b101020344af8821f018203b408c8653021649a4947863d0c9e031c78e8dc11e0a056e2668043090e10bc2fc884108a5031e033804d0562020406895f10196087c35480c101da031c0bf811900ca199c3ae810b01d2177493484f302b63af46de8e4f010a071c8ac83211de5056e07684f30562013404080d12be2087c06080c702fe)))) (q (q (ReplayFast.packedGroup 6 0x2e9241fc543064120f641e8a670b9a29da41ec5d50b9e321a1f3c3e70ef920ee2d3853d013215148ab48398baa173c5cd48378baa2e72415cb9f0baa28fa412caff186a0b245e6481f94e21734530481b9472174c5db4815878e2d12409c3ef084520465a185d116791f8e10f8290815b1bc43ac87db0b6202b2326c64d0fc5203e20f95d2901b3bc497286f9097520265038aab03262ae2378c41d0de2487a3f8c4590fe120062a187fc8fff152c2e047fd84ae091c01947f9aa7e4e7a3fbc18d10421872316c62d0c5e05423fac3f701511fce3d083208fe318a423087c68fdf0bcc3f6c54529b91fae2e785d5190500de71f8d8f1e3e00dc7ae46e98dd248a23f4d46107711f962e98c288fc7153c39a47e1809e06223efc51d09bd01e62d380788a3b149428e80e68fbb034c07182148fb71d6420f877c8fab38e496b8125089e541c0c547d38062007c13146db8db632fa117c22f0d811f3e0c195990ab51f36714953d25ad1f2e29f87348f8f0bcc26647c382ee0efa3d3c16307710fae02c83ea82a305443d347bb8f6e1ee62ab855508aa15123dbc54105e6151422e855c8c6718d439786330a8a155a0a1c4530286060a3dac20d0315016602c85568f5f446430e47ad8a5e062a3d5c53b0c37051c30d479b8a7e1e6a3d4cc270ba6293a3d3c141006507763ae82850f4204740ee47a18702533236fc1a50dbd1bf637f86fd01cd1e6e9e49248823b094c08e478d885e1cd2376cb7f07922aca2a3ca450baa2f8a274c54709d107960f286ed14b51b5636a8bf28f0b4ac42e146d58f0a1b543138b7f079225b455982018b6208022d1c5a30fa51e2625c86bc8f0b0fdc31347819c6a0c6237ac14d230d1b8637a86f701cd089e5bf82271789179682c82e88997132c2f2446d893e11b2102c6e70eaa18c410295668d5713941cb434b8de618c41a587550409199e443889d284517862f08667148a174c2e78be917ce06c68c3814b0361199e2f08a450dc21aac38286668e4f35ac12982450e470bcc2ab440f881e1de2382c53f1c724d9c2e146ed8b9a2962370c5e10b621b563558a448d6305346b546ab8ba62fa2354c2c90d611a9609780328ceb28bc2e78b9686a70d4c1ac80e68ccf29142e78be68c93034487646278c4e2fca306c5b104291786a1685e08b071d349d294e50b0608aa2fcc41d29c517864b683f729722fac2f0853f297218322f0d11f028e44742c88bf30ab611342f0814f287a189c3ac842f0e6a187c31f888d11a617e2313cb7f078e2cea30dc14f008918365f485cb17cd17e63b2873d17c917865f185d117d116864638a028b2b2d4c2e88b508b17162ca62458fa18e09a43c0458b8b9613aa138c72f0e6609c22c1c0e30e09008e011879a8af7008c2c5454d804615322a5c0230a95103e011840e8ab3008c2ac457980461b5221cc0230871132e01184ca8883008c22045458046178228cc0230b410b9601182e48a2f008c9d442a380460a8a100c0230401145601192d289d3008ca2041dd80460772056c0230159055e011815689cf008c8c144e580463d6200ac02300290116011804489b3008c84044cd80462c5a23cc023142111de01188ec88a7008c9aa444780461922222c023290510ce0119442885f008ca3e442d804650da1c2c0230709104e01187c687d7008c93a43df80464b521d5c02323590d56011925086a3008c7c6434f80460d521a6c0230fbd0c8601190c881cf008c0734033804600ca179c02321690bb615e871e85ab065443c416b8b8651642e2415b80461b9c74484b502d6056c175835105aa0d5488d834e85d71b9c25a816b12a208bc394833302b1056e01180e501a6038c0ad41c78dce1de40e391e90e561d64a7d836b0b850b2e31087472889090612085c4856315140d1416582ca0f5c395937884ef0fd457a42758e5a1cc41bc8159218a53ea12fc63129b108163fd94d883db22a4a2541e784660e5a0f2c5d50b9e313a04fc09f09b5078ea5081e182060d9a0e3c72f0e52170435a877880df008c2318d5f035a01ba0e0c735032b008c0ca41b1804614fc2d88dcd0b8605949bc85551406184c93a87290826133c29682e129f505960118e45081e1de20adc4b7069d026622a855480830104179821b0132478c16541558eca3eec8b540df89163fc206ec625266d036e3558ec11d8501b6399855a80d71e3477b40698c4211ac31f8ebb2539019e77590490ad24152011c067126625a4035806901b626849b283b909520ff406e806d12ea1cf42cb8765119a20ac0118f7112b20f6c0c785c312f6064c21888f2804726844b4806712664d9403689750b2e01a403583b907fa008c4cc89a728fe4d2c9d9898c80db01a403584a900da37d206ec06712664d94036856d0b29036e0ad80670d1e0554a2e8949131a25a4011899901be037406d806d00d601a4a7085a9134e10a438489750d9e11ac7f1916c82ab019c0aa415b80ce24cc48983cb078a26844a48155a9d6517208cc2a11a69019e0348067029a060c9ff85b129e103ae1cf916c804703ac3b180dd01b601b4034806712d205544c6815b12924d9449983ef12b2108401189a70806046468b8eef1d961c5c2478ef2823303ac4b48155131a1d8c0ad9365126625241f789590046269c20180db01ba1084036806b00ce3f8c1d1846b1a86) (q (ReplayFast.packedGroup 6 0x4dc98e41e7826e0fdc98e4137826e079c03d94b90e0a1cfc37a88388e0b01ec09b81e729721c1403c88eb0b451c160f38137297216c403d8763100228b42ea842a8ceb16c40d88704826f01ec0f381370b621bd442b814d0aba11341fb88670cea22ec5d085cf146504de99281e700f604dc88f85a3145a17542e795230f024d5a09bc1e700f62e0c3b185b1026e236c516462786721dea09bc7630b62447c0a38b830aba04dc31341e780f61d8c42481e70e7e116c4e38237298a501412b82470ba60bcc9fb8a2c897f28dc2e78baa846f271c9508d39027e052c23c41e780f6248425f8921109201ec23a814d046e230c1fb881b109e50cc43281e6924301ec3b194c5264a174c2e58a2d26ae447c0a38627170604dc7144815902a53b2424c07b106e0fdc41fc763298a1744a9144bf88ea2e5211bc73d0ec61e1c064884080db01b41cb407b846e212439f84bf00f630042e685d5183e529c528473f938e053441f423780f630d4490884916061cfc11b84be9253100c7ff490f9d9e30f211bc997029a11d42d88201182215745608bef089a08dc2cb951c897f01ec615890f097d249e6c387f692430fd4424490f87ee212603d931c902b096c011407b80f611d4424807b121e20541e38a1f0b9e4d5c489c7810b45205603c881485631d5c15848158e7e1d8c2d3853d0aaa1134a6288150c4e1664304484980f6244c42b88491226248403d492387922ad2490c2112131247e2ea85cd1495244e9e5890fa23e01ea486c36b0efd23fe72289c4919f32fc2e78a7c900323f43349573120e52e422d91350a7e157440093769163145c38f484b889a38a203dc07b119e212c47f88b09213032c06b836691ff16c437a814d07ea155c9ac855d0e66150c22d88ff06420e5a458c8b1271d241e4e3958f0f6e55ca480c6cb22d522c603d88cf109616c447e8849878e2124a9142ef862a0bbc45848fd938e236622d957328161eda45ec62504051fde2d8855d11b203043fb484b91fa233c39f87630b6205342ab855d0a6a11344258373117a262c100876c90970fbc425895d040123fe1f788f691fb20541e38b3f00f6287c46785b10ec6236e31388bb089a3a342e7935691b316c42ab818d0312150c106816c917b188c45e48cf919e01ec0a688fd119e01ec3b186d5029a1ea446d88bb089a236247ec8191c2e4f2a41fc45b0c5a230c41f855a919f01ec3b183c716c65312400d13d22564714974407b87ee0f1c400873f0ec6501459f8b3b0b2e01ec40a86930eca234c44c8689119d01ee2cb81470b6201ec2ae480197321d8c40083f7298920061e3873f028e1d8c3b288cd11fa4d641fb9405126e204422d92a110024fda47ec889028e23f41fb94ce91fb38a422691c707ee2052479c50b16ad23c622c844491db4f146ec823715d523ae18c883891cf174c51640778a2201da46fca490baa2fda41cc8392a61236e52485d318152366714881891af0bcc16b9256919f2cfc5a380dd169518b669c89c70c5a4a82463c48108861552432c73310c90f9e39683e6918b148426f432d865a43822a4c02f0a911e8e04387a291871504a1e405f80be44fa460d4132a4122ee2cb8a7a916303d4ab740dd8e8e037243bc72b04e11d6e3ad873110ee1112430c86114c922ae50184bd01c63a4496b40c987ea03221f3c73307ce170a3e6c0e30f990326344868d01912216231855c90ff240447f42b58e66150c2a0842d072d0776052805c826f165c15a40c9819204dc4ce8200826f04dc1fb8a52826f174c61640c983ba04dc1ba875d050a0eec1df81fd01920fbc6b591f310f305c416140c9823a1d7414287a106ea0eec0798515077e07f421680c907de21e2079c0d701e521e62c4868290ef11ec341413783ba1d8c36a847507de21dc14c887f10f204dc211814d040216c4047808d07ee258485d8e61120d04de09b8765119642e44428b8c90ff165c43f8b9890ef0fbc09b88ab187621dc211814d040216c4047808d07ee24344b390bb1cc121de0a688771c5211343048c469157165c5cc89db040122166158c11053e2f4243ccd75119a227c39c93310d963efc0e18aef28460d14a1982c91e9917f62fe85cb0b9e2a0a0eec5e10eaa21e445581dd04f60a1437a814d040216c4a6e808d0126157413885d90d8e136c2818711110a22dc39e8597119d077643c81dd1c8a22be8a589c483bb05346b58245023a0bcc0ee48ab90f20dd4142912e90f30fbc43c48a98b96174c53848798eaa21e4100888f81aa08aa442c201297223f42e789ce90ff25e4100487988ea21e45cc814d10ee38a422683f71036218c53d8ba30ba628ca43ec733287a219243ccb990eaa1cfc3b288cd1112053443b8e29089a0fdc29f8e45279615f443287cb0c3e18fc3d4485d90ba337243bc3f71031219e51c85cf1759127629f849d0b8521961bc8151025e1112431cbb90ba628ea2ddc5bb0ef921862e785d51909213e47885d312a509fe13f884e90bf32c42e98a6a90bb174c543485b9486174c5ed4857829a361a42ad2e903fa062a40fc81f0baa3202427c2d704611b6e89486da8b8f06ac2e342b1856208aa420c73b1081211e5c583c7168d16360fe858c906f211c2e98836909b174c2e88a0890970f2455548498baa287a423ca310ba228da422cbfd0baa293a420c73d0e7e) (ReplayFast.packedGroup 6 0x53404880931cb25372274c3f700f60fbc03693cb09d21bcc67f834b12ba280443244e9a796053423a80af1186452c4208b99089a21943d483970466547212fc7fb04bd126e7408a02891706543e5440d8c5608c44aa4223834a0652098cf031a3e122c786407584461702036c07500da1a5c09883c19ca60802098c06d029a0fbc1fb813107820afc1cb43c188461cc443e8d5100f651d42c3413187de01d40a686930daa01b4057844d1186455c21183f507ee0f04a2687610bb20ad443e8557072e1cd42c88233048a10b430f863b09d2343435a849b02ee10340989401263d126e0c1844f0466113415985070a0615ac38b8dcb0936519c54581992165126e46688d31112214c321849b14d611ac542450785da141c3638199227217f235ac4cf0d6a0bb22ecd0b10432060a1e0c68d00e902bea6b81c280db01d40a6869322ae0fd41fb83ef00da176497a9533056a08042ab85b312ea1a343b086ab0e620e4405780c711e2013c1e0818291e31f74a8392d724510f061e0816c80db05340e1806d0aba032c06a90b10c1a1e7615f8182847b08f43ce485f83ea10d227cc06d0ab60914129898083df438416141b589f2120a058c85f036a247a03ac1ef04aa0e5405880750d3216bca2a485fa0ae359c248905c90b71184478483b88c211642228707829a0e5a058c3ef07ea01d434780b1040201ec06b80d90e0d1b6e9f084de83df01d40a683970e6653720e1c2b50ab506d624b84891ad102c603a81c5040101d60f78395048a094c058914b00ea0bcca13407587ea07bc12a81b507de091403d80b12296094c1ca823307ee008c226883b00ea20b4418888b11d2191c42d885f177e33bc14f8cde80eb01ec52a85d316462f746748bbb00ea33920dac1ef048a02c40e1825304aa0e544c081b489d316442d989a683870e44129824507de0fd434784e90c62253c25a87fb07de095436a914b0722094c12283950466108c1fb802305e6113426785570e6a164439b81c30a0e06642fe951d0db5141e15f898c8387070ca8e947481630fbc1fb83f503de09542838395048a094c4e080b10bb20bcc0dac5570b661a62058c0b10a52156c71480230a82150c29e81b501b2086447c8485057e24724e0c07b07ee1a3c9e7450787ea07bc12a8253048a0e541f78507136b1bdc3e6c9810ab51bde2319533088e18dc4da450784aa094c122839507de071431880232a66111c3618507217907be0f7914b029a21f41cb43e181a254620f7c1ef029a0e5c396918086f74e141bd905b091a415a1bdc489092641820f7c3f703de25d2111c3e10f9a4c520f7c14d072e0dec1bc87310e5a1ccc1f783f5018e270411186990ff6097c37b855b088e013c0f790e112be260e0b6818284471a2407c82231306182c02794a1058527060a683970e663c92383c7070122108c4fb893112ca27f44fc94751e0d196e310865b1d7619024ded5131ffd236e39988da9377095407c49b98c6e06460c884a4936b0c7c072860a936703440698708936318dc4b449af865e0d9a4d3c1c328ea191c8619466934301fc0c649999332305a4cec6b905d126665c184031791264e109818a90ab07dc42a498d9ae241942479070929f1b0c4a786bc924342ac490498381f2111c06345878432161a4c0c72f1aa20bca4bdccf319c6177c65b497580f64f3a2cdc5cf191111fe23f859b1d0203941174969a90a1af2057c447290a02ba4afc0e1019e0d9a48ec423123a08a424a491f9ade122c83143c181c2033c171933d0d7e0a5c1e082c2917b33942ef8cba8d4f15f472280328c170b8c006446f8e8211ba252c4b30d8506669ef81990c16175c65e4017894a005a307c5110c1d13a60e284e88a5f452c0ca41bd8d4e247a078c33b0a5d01066948d6f1b16341c6ab8d3b1a5e03c40de8040892b257c45e848b092a41824afd05b1ace123c82b44e98c6213a248ec9b7123a122c0dd800312be06f472b44e99f6613a40194967a4520c7a4b0c495091e40e24afce63091639924aec63113b90cf619e80e6924331c4629850f18c91b96372825e917b35a42438d6c83df19b416141eb83d607bc68740df81be0a844908d5d1ac2121c6ad4863917a218a4accd47091235124aac0f9088e4b9201bc3a3006d254e96c892c801b003435f494f866a0b8a496c6bf0d82024c0ca48f9937226bc4af892d11f2025c4d946a785420a94353491f91f60ab448f493b927635324a4c94907460e7477a49499db63f9a497cfe50895037e06f892e92773fcc2458ff892670ab415582a51f4924be6a58d45090e351a353d2831aca1a9c6a94921854a037e06f8495091e3fb206fc0df1fed247e7e9917b1fb9240e6ad84871ab922f663588bc91f734fc6a4431d8d960c72475c50d0a2231e246dc731089522f66348c728a17142c64f486781ca46c2431cc6718dd215e63b85cf14bd1fae3f58a62909f02b447d8dc686330c642d14849923e2fe42e78a4682d71f6c3ac93870ef2090427f84bd02d600bc0d741ed9112227c0f691c690731f6c13d85f9086647ac073481b9c8a240c2e789de90032b3c2ea8a0c8f0328342e78ada8ef715f421747059eaa0aa628a84cc83cf1cec39e8c0e826f1cf445e405f8552017a03dc77b00f604dc0f38a3b0e0a173c37a8bae8ef701ec09b81e710c50ac668282b08e0b))) (q (ReplayFast.packedGroup 6 0x25c2228a80812f01b435180ab23aa02ac3aa849d04f6097c222806d0dfe16c439f814d2b06157421a83d30426025c073444580f6097e055875504be1c9c99e425f81561bcc3aa825f085b01b4351425f84be349a1c8c84d100102ae1fa80aa84eb09d45d38747178109d63a4874b196d02ae216827500f614bc0a6872d0b7602aa13ac42d072201b413a869a872310b429783910e621cb4328845f08ae223c222452f885a0f9c424442d829a10b2283c5cb141510b6216824482d701b40b544f9a4d24adc0c6442d872e1cfc424864f1c510f062e88c9e85d71b9c82886bd0e521c9a129cae10ba6284a122c06d0d3d08060b0895282d750ec71440c981923bc209ec8a9119d03ce9ac87d2811f1a84036c06d0d1e0fdc04780f3275d0476722813510721bcc0b540f3811e269410040af81a214c2036c3ef029a04f4057806d0ea61a5c08e80f322961aaa09ec0af29d601b608e80af00da1a5c2c1411d87820914079825307ea26e405787530d2e0bac08e813d072a14bc27c86b485d702bc3a9869701e635ac8a582ea8783094ca7580ae85d70acc3d0842c84ab35844b0890284a701b4122d403015f0fbc05741418866136a057c3f7015e0954175806d01e60f042c28e450ef102be0a680f302820bac0368d6b015e0914129854b011e141c5404379a94a31d212ac14d05d601b46b582550d310bae1fa82ea85ff1b9c744851d11610bb63ac880e85d711d417540ab86f202ac43e42eb85fe03cc3e6808f0e7e05342f088c3015e113441282eb1c7239142c8887d072e10b417684cf14050bb672282ed0d8e1bbc96b8a030352127c28b881b1cd61b12412c08f15020bfe07983c10f9902ae05582fe90372a242e98cde8f9b1f3434c47db829a0e5c399887d29ba452a3e6c73f01e51de60478a808e4f17ac2c740f387ee0fbc07944bd8b8212f40718e910b850646235865a81e703cc393806d06ea05340c88e0b00e91bde62985d514b91aae1ba8d6b048a095412986aa81e7053437b872700da0dd46b5824504aa094c3bc875305660eec07986aa8ef31bdc04783f50f991bde393814d032113e613e82810c15064603683f5032235ac122825309f2209437b4727829a1c9c3ed877900eb14fc03a8e288ef3095470587330e5a1cc432885c1087612f427f87788fb71c9c1fa808f28061f3604b8201279d1c9e28394030e4d1e7636186bd0df63f2a04bc9f71216259449889c9012e278a393c08f279d189e406843b25c90bfe8589595121625946d78956837706ecaaf800281570a5c17f862680a302ac028861c8d8b33c465d865919f5190ea45877e89d31afc36086370975032648685c2811f0fd404780c903230954358414184aa18b2064c08f04aa01ec4dd95911075023e064868d08ea03242748141011e0f042c883f706ea05346b585570e4e1cac10c818d00160eec07985e10b2e16644e9408f819213a41e0814107ee13a40c880c9029a35ac119808f03a616147228765119a22243624585829a35ac12288c3023a0fdc1ba82f3085a057c93886430a4a1612321c2ed206a161698f879c811f05344618191028235ac122863b015e04741fb83750eb21aac39a8643011e023410c854f1cba21fa23bc7db08ed13a623a84e90282164408e814d0aae150444244e989d2074c0a0814d1ad608cc0c883f70eca233444485850dea1b141004585991a50cc2c244e982820fdc0c88375029a35ac3ac82450c860324427814103220dd40a68d6b0eb2091408e88ff0d55064640d8253048a13a406481410f9a0fbc0a680af0a960acc43286eb10f206444318d5090f3057c3d094c32991219617690cd12d21b04862802090c703cc010485d82ae1afa3e6c81b04a6091406483ef029a1f34412c4632a66111c4d846b586ea0efc90386b490371ac40a04191832a06440194791a6be170a3c4c03309720a8a32ec92d012206543c4803289d303240a0848b8eb217aa0a0c0c900da01ec1f7814d04ea0e5c1228140856b43148f441418dce17ac39494fb218a1dfa064c4e906ea032427483f7028216441ba811d029a0e5c119824508ea15742ab844d0e561cbc2a182b5088e0244361882501e60eec135881b03a6164471c8647110e122c44986210cba1e442e788630b2e273a412c5e10b2e25e235ac375077635ac1f791f30d691b868d395151d8910763ac841d23a51ad643c83be8bfb0654019920d0d7a1b0c37d82e2828313a41ba814101931d7406486310e6a05340e282b482830fbc0a085fd0d6a08cc1fb847503a61d9446688890d8a080440c46c590363b3c24546b58bfa091411984e907ee0dd437086b50e6e1d944668889029a1bd4714844d0c8e217461b8c33104a1b12370c53f1c8a17f41298245028254440a88d0d1369152e722853f2a2200cc686953282830fbc27481410bfa0914129854a8d570ad40118735222e1aaa35ac53f0f964e442e0454b84660fdc3ac8375029a190c2a581c28c8739143e58e29222e13922a5c81b29e6122e48285cf13c105060a085fd04a6091427483f706ea053428388af03871d64179802309ca057c93883bd083e06ca0a0c5fd09d21d64722837504a6122c0a081c30a7e54442a584628bfb1ac4274448b9c8a122a2ecc6e10d7d161e310865c8ad718c4ac6454b848a04742a58d0c89d301ec27485078402) (q (ReplayFast.packedGroup 6 0x2122104c37d08360fcc3e584188363025c06480510d124e340f2868529661d8c0d88209076a0b742cc8597272e525c1c385a285bb1d8c9ad94b31aea234c2e685d10f2e4e5c48085b102ca3082104c62901f2118422c87f1085e0e9426641b18192014434480970ec64d6c342938d03ca52cc3ae862906fa4f643e594970b2e35d4469879704120ed448081b084130df431480f907a61fc20b2ce450a7e3a3429d87f082ab391429f84cc80a301441fc8051028e055471494b927b50556028911f02aa52e45cc415585ba014488f80c902ca52e41f981550eb20f549ed415583ce1d944698899119a227c0aa820882cb113422382dd00a2447c0f380c907e652e43b288d31196214c85c830b02aa2fec5fb8bff180650440b2415583ce17446188c2d185205545f4440d8ba216545b28b6728ca2d6a185c14726b21184ac8842f0c561d6420e8735061609f4206444780a2025c3b194b485bb025c028814701921d8ca5c81d929da1d6424583d50d261d8c9e693968413079c10482dc87d3111c3ff43d588b21184722842f0a9211e43e5430b8a9e1d641dd82ed141e1be412f8453134108266008bc715ee08245ff42dd98f6328464d8c51276a325a0aac6cf02a906c660185cd184104d625b8a0280a34f2c2d881b100a20f52091cabf07962d1a028c0c920be01442a3859711bd014602880c906fa06c482f81e70b6204d40918e450a7e461c74692d700b211643f7827d27e60b5c16e83e9077205c4161923f06cd06c6ac880f908b211843f780c9085e1d8c02886a1012e18ac18582d907f501469e580970b6206c402883d587aa21220f2c9370796245a028c05107f506c604b80c90ab2212423084590a9639140d881e4850f21b42aa41e588c211649c587ef004a11e434981e5050d1566328872f1aa914f62a28e28850f0df42d8853f25ae1f2c9bc85c707ca08c414383b71326477a21fc53d0b4e15620b2c16518950c2e13e866e85b309f4185405181f2116423095910fde16c416c843f0b0201448c345818c561b0c3748ef08a9756443f785b105c23bc438b85330c3913f6a2f8b4a887f3bc438c8310887705cca60440d8c565644171854d0c4d0f9e1e58aea8537289c14d8d3687ab280c71c8e8d087622aa1e1c4590aa90e1e31487f1048209c61bf843e84831d7413490cb05d20b9c86385e5045a039495c83c30b0209c2091c1231079086606880e5291907964108218819318b4a5c80c882cb310c6038bf528ca305a096c6e71de1048e0f2812310c21fac42b86c9026d048e2ea85cd02aa29cc3648a7480e312d4038831f01c60902064c07b01f2116c0b2819f012e1d8ca02807b01f211643158165265604b42c880c92b22025c3b186930d121d841ea89671c721f2c091838687ab1644072800d05b20bcc87c81230aad0e464cc822708d62f3a1c3c53f07e20e1c2e082d903d212dc4d990db07a904b63b18097280a025c06486930d1217f2064c16500f616ec064853f0c564cac34485850de60e442c1854b05b219740968e9e8193025c3b19405012e01ec0b285bb107e1a4c29f862b265603e4ac883e70b86280c06484b7123213f418882b706a606a420644fda09613f430c45bb812e1d8c2dd952282cb025c3b181650d125012299c20d0426055a0b2c1650d26025c9c744458e3a52843d74385831a06240fa816c82cb059404b807b01f2564422c8461070a0fea0b2c76302ca2f0c222809700f618ac69c884707660e9c3678677062614cca6246778ec6548c3b087cb0b7717342754165888a164404b807b01f218ac69c845908c24df45cc959102ca16ec1fd4667896a254418f89b309f619f2316c097107d111604b807b0c5634e422285fd8ec6519c4698797108e0ecca9183a70d9e45ac2a3444580f618ac69c8097107e111403d80f908c211643158d392b2216c40b285bb901a0b843f74445812e0fea1e9c28b0615025e1fb8096874b0a2c21f93b128d209160b18a9c84330e9493d95988387526438f41358ec61a8204bc6b1012d03ce38b90cd1a4d025e3b1862d012e02ac37a93ce812f1c1c399806d029a537404b40cb8ff61b92047c445158901d61fb83ef011e476c1fa824500ea023c378875900da199c3f187a1019601d41ba875904ba09342fe809305da0902065c0f300ea023c333806d0de21f8c09a824d04ba01b40a6855705e6032c10c87b3031904d603a875906ea09743d0824d0b760efc0b98375049a097439f88f7038503ce33383950cce16c4327855c811f0fd403a8759011e199c079806d029a0f641e98e2881e70fd40798075011e19b409a40f381e60e5433340f380da199c04780f3005200640e2928f0e7e23da079c06d00ea199c07987590fe61a8a333c6b100e917f623c854c8b7756442fe459b80da4bba1a6c0a309b105062198141069a18722c2c6f31de10a6e5138d470536357203ac3ef00e911162228c488b0718c437990fb269d152e31587550de656321eec6671ca1097e37d86f901cd08ae1b983dc80eb0fdc03a875704be1df411581fb1d3d14be3a4826f0f064c2224eca550baa3012222c343160d0e46379952d2af9097e40c916900eb0fd403a40ab8cee17542cd4097906e0f241c8407580ea476c055407584be02ac3aa806d012e053471483d307b21f6c03a43d39c8a18a442d87ca812f) (ReplayFast.packedGroup 6 0x222446988b528ae1c5447585e0803f01cc9e580c3028e07a40f082850586044c2a7863d25ea0cfc226875d0f422e643b288cd11a6232c44493db0f2e42e431f861f0f960fa400f80390d061b1c4d7832f0e26034c6098143075a09b461685d10afe32820f0c2850eba051c9fb855d0e5e1ccc2a090c128d21f0c0b18179076e0abc0f082c283d32e640f38765119a234c444885327b638a42268cfb17fe10342e8891b15f9030e5cc80730c7a08cc061875d0f364f6a061c1e70185044e0a3911d031a0cb4a3440c38eca233444480c30225077e3b1807501d107062bb826b287106fe93487b30216137a089cecf17d9028e29180a306b2044a098c5d10615030e3b288cd11123b3c0618bfe814f0e040e082810f41017603e805c80e7067c1fa80a7292e1cf4039863d0b62136409894b92966165c0df93ab0a9106fe3b1823328660ed4181933c82631d8c351407387ea01ca074c739272501ce05381e50ec618f403981670b4e15b434f81bf08f60dfc217843f0a8a1f82039c0a707a607943b184d90eba14ec8ed94b3292e4e5c5cc935b0e7a1d942ef9137119a232c46e86c7113e21a41fe832708d207a41da8623117620cc36c844d0ab615540a5817302fa05fc21d83bd07720db41bf842f051a470c45f844b0a7212ac1fc837d07321dec03981df026207fc8bb80e901cd07a631881e914021f1c2a2812e8a771d8c064c0c90615136631e8763014e1a7a1e9c0a706a71d8c187c63d0d4509fe37e842684f71d749d883bb0d06058c2c440a7833e0fe405341b39732515c2e388ca81af0a1420f827b0bf210cc07383530146044a06ac52106b6035408e83f10b3e0ee40af80d7058605e40ba8d2c823b0384071870a81af110418787bf09b5035629993ac814f029c3ae868d050a151c08e81b30b62026412780910126035406b80d907e23b8c213847d00421a0a127c5b101320a143ae87a10c6611040a083b7049e0df413f87b70e69093e213946102c6093a1dbc0e506764cd2127c2852762062c03e842e82830a148e8946906fe1fb208ec2850c7a178420f84cd049e16c408e827b0bf20264261814129ae11344cb88bb12f1093e14281b38eba1e848a5815b9032048629f857d0a76151435240a78ec618f434c854727ae151c31e87630d3201b40f38b99014e0484127815b05660ae4140827d00ba06cc1db8a2282b701b41ad815b058601fc03e85ed169218242268a231d1a05fc714415b80da08cc15f943316920c141f883d2824301b43ac86f107e2093c0ad85eb05660ae4090805d01461364176877b1445093e722893d0b9624e20adc35b0de21d642f5841f0b461e8426c851d0486093c187803301a6564c8f340a78a8e18f43b186991032391405385bb02b60ae4140827d00ba06cc1dbc3f104fa0ae429f8e450afa048435385450146057c32a931f0305056e29f8e4503ce2e643b288cb06b60b0c03f807d0bda171c304844d1d1a05fc2ad40a7903214fc72285470c7a1d8c34c835b0eb21bc41f8859b02b61c6c2be85a3062209f4053863b0ef61cd20d9c05d07e206ca02ec0a70296117402e41b385e60e0439483b70bfa00cc2a28655030607cc68681b28bfb115450084b3125d0e0617981c10702057c09f94d30ca9070617980330382115450084b31fca236a2f6c3f108f20dfc2f6447985e61ee40bf817911860ee4a7a803308f24d7c32a45bb9732079c3b288cb10d217f446688170a8e08cca1985ba8bfb39144b68979132225fc89389aa8b770afc15983f10b75171e43490b91732079c5f78c471856304461e91cf0bbe11ac1fe94390aed16ee11983d311860c14099830117a10f4e12184410a8a057c0c183b90c925182182c3d308aa12cc18284dc8b471bc43ac82c3083e01fc26c441f883e1e9a2cdc63d0ec61a642a3875903ce2e6411982b3061e0c0ca1987a1246211041e98c2b0b96564c60f45478c7a151c9e544bf88364c3a111c72b0e5e12fa063c3f312e212d429f80c70446170a052c0a5265d1656133822125b916163978195034a357a2c1c2210585160629f94da845f0394257822f095e13ec26b456b85920bea289c4f7268d12fe39394fa861b1d8c289806d074d0a8e3b182a3061a01b426484bf0792173c55c44bf854612fc186855380da11d40a687f6861b0a8c9ab830d078e154a186c2a30ae24d5a183c2a11d890a8e2b5828900f501be461853f1c5204bc03741a98a424dea02ace530a4212d488784db00aa028c18683070e3e0b3415181a902ad07b636381ec897f12fc2e985808a0f1e042e985068b03172c51a456b8b0215ac0368923170116063b1856b00da1754264456baa4617549964559a5ea547a2a5c27d225d15269e580510a8f1194424452f97da2ceca0e8af4899b1d6437982850ad5130631884cc896f2cfc1e38b82894b1884445889726a23b3a23cc0e106662172232c5b10b41111e31084c0883316c4ac143d58c4214ba13fc63504fd09c631a827087a718dc25240998a82026204ec09d272d050e00c81428707166c924427f870609fa1c3c0e50e050c2e9c68c04818305ec06041218566119205ec1210179080e39e820285bb1b3c8b54155a7ba4832064c5d1272d014602881b1019205541fc884882ab18a4328932b08b205520d8c051012e1d8c344938d036217449cb94b90cea))))) (q (q (q (ReplayFast.packedGroup 6 0xff485c83d102722c843708b1e8273172c5874047808e2c8a053c1471c7216cc5834039803e50b45918039008f172c58d4039a23e50b458a8b231656177c0a388c300fa10bc585863d0a7e0fcc0d180c70e0a2ca40be8b2680270fcca16801f011a011c01c809b0a8614d403681471186447c31e8013014e15742c8811304fa51a425483fd02a6066401f8843033632b2089d31926ed03c6399872f0e560a1486091d1076e51ca053c1990e661cbc3958233089a00d43239469095200fc44383fd02c642e43ba8427076e1122009c72f00da03c41178113002609f41109469014e12a2009c22f028e15742a1872f00da4c6426f81390a4a004c212885d06a202e415740138416004c85f922a82730f8430541138e5e051c461911f022503c62a187330e5e1cac22e951f006a16541109469095212bc053c6bf16ea03c204dc06d0466447c0a388c30c7a156ca14812f089a0894a8f81990c8e00b41108887217200fc05382a90135029e26086bf0d8e154201fcce90b96336a01cc3f300fa00e402282f28073447c01c868d285a066403681470ab600fc22681390206238404dc4a10b96308a03ec14700fa11740ee404584fa495ca348245095100fe88f80390d1a50b40cc806d028e230c26281b905320e642ad812f089a10bc0538729008a085c13e8231058a4f9411d891b284a3eb47368891007e202c17b80ef062e026c8f08272808b447c3468147025e230c21780a70e52156c022894f0276068425790cd09a6145c0c080e7050211e41f1418180fe5082053c0a70e6900e6a16803882fb1444ab44047828e0234461911f00da0a6400f863d1c7238a429f83f30b2216cc226845d085e05f4346849b0346011410b827d018e08840b482330f3604e432387370206221c4358829113a060462280470ff23102023cbe1197a33cca3183792afe4bfc7ea80470aed060629f897b25ae063c0c087f92afe2f820c0c8bd19e9031e0a38e2908ba230c217868d0a7e031c3948d0d0301068e0af86de8303051c4618e2908ba10bc29f8e3928b6280c0d18045095a09f428b8231058609a40bc83b882732ddc5a48b73167204e2063c1471c52117429f8e391186031c39a863b04fa0eec1df879102f20f8a0bec1471c7216cc046806d0c7a05f43cd875d0d3105f60a38e390b6600e688f863d00721a62053c639014d05ae0d187590de21a3441380e708a6145c03f818305860ebc1d892210e6a056431d408d803e50b49f381471c7216cca5d8c2e80e733a42e88ca2803f007c00c802900e618f404682630d620792046c63d00e6007c00c802900da099c0b5905f011a16c449580912972152472989091be225e42cb896c82d7007c7228819223e2e6488f89790e7a39143b288ff119a535c444844d0c7e471c30f8d51034d056e14293b08283141c1e58a2282731b5c9b540b982fa05dc46183b901720a0413e812f0caa43e4073410391120b3c9e9891a81870f9c548401fa0be007a024c37f0a95007e02483750ec601d4036801f00e618f435883ef029a030c2d894dd0f761574397801d043e13e4282827b0d3d030e00f8049029a1ac411981df07ee030c08187652866233440c88890512243a081c5911c722062061c049003e0fdc039806d0c7a1ac40b0815a80430b0c08181e302720082024c01f01864f5c0a094970e7a52cc2cb8765009201cc0b581230ec64e5c46688890c7a3b3c2e989fe82d701cc024801f103204849ba83fa8283030c00f93d70282079c5cc876500e601240b5844d10322e640a081e70186012400f80730c7a3a34714814b02e61dec0f48181077e08cc1338759286608840b481b283d309f40f0c57d0a7905ae466888902d6191a0c0ce8d1c5205fc161871d0db505ae46688890c7a33ec3f2879482831a34061c353003e1d8c31e80c301931a6404cc5b10f7609f41bf80990eba050431993b1076e058c21986128187030c024801f0eba0a143d0815a809301cc3b1863d009252e45cc80c9292e1cf40a19433076a032e34f875d07e6032cab340c9809252e45cc814700e60e6414c868d03ce1d94466888901923b3c3238c29089a38a42e58c1c81932e640f3876511a6226446688890a5e03245a38b3f079a188423582031046197c19291632405032611d8b010c4233ec42580c8809301241a941438c7a23b2024d4b9173252e402440c984760e2c5808af915fa198c57d4049803e051c46180490192191c72886411d9e113430f93f71c52069ca6581138e661cac14290c123a213340b183b711a1032600f8073046600e4061c63d1c65012600f80730c7a223446994570eca1d6439e81e700721e6c60585cb181100e60a388c30eba0784142845d0f42011428a842f04e247441df816300660fcc120403384e20ccc16c84cd084d007e039863d003e16c4019806d0d620534a1d855c8067007ca5c85b10c7a01cc2a485591d1a212200fc0730c7a007c1fb86b1029a05ac40c401f803e4f2c0f38b9900e6051c3b2803310964f6a019c8cd111233ec3238bff0ba22c7c11d8b64803f14ec3468763019201cc9e5814707e607a43ae80c30c7a0a143d081e125ea007c03f804900fa145401982f30a124474341818102f2076c1dc81fb067609fa00fc0732796030c0a381e903c211341428b990c7a0b0c19f801f0e421cf431f8c13111a) (q (ReplayFast.packedGroup 6 0x2b9456b848308d63ebc1c68e75028e0fea01cc6930a7e1d649f5879b011a051c9fb803925ea05aa0ccd0c70d6e26748e640778a7e116ca058e2927ee14f40a580768273120c849408d802602342e88c9480474fac0118299272e008c09c83cb0532004c2e5935d03321d645a28811007e08da0ccc5d30b3214441e58013033214fc40881df143d06665b7941715d904e6011829927d604e49cb413b853208dc03e875d007d04e69f580230ba203a429f8139275e077c602413985321c3435140e98b964fac611403f8a7e00fa03ec2990d41008e9f58023272e004c011807d184e01e603c81b12796095c0a393590ffa10bc0af86df27b501f601193eb185d011e7788b4880474fac00980230b96174c2e8830b157a116c55c9481140d00fe9e490f68047417c01f804700fa1d6407481b12796091c12b814705e64d640118557085e1932074c047007e16642e985cb08b6502c11b825705e6008c9fb8545007a127c25984b10d1229d49948a7280fb011c01f85990ba21444344807917fe4dbc603407988b6502c11b825705e6008c9fb8545103201de258803c808f00fc2e885d30b961c34009807718362ff403e804680ef004c2cc851128ae234c46588d50f2e42e444187110e2a0c6c03b875d050a1e840ee8599068a30ec4c38989181a03a42f185df239e456430740778b321444619936f187500fe9f580130ba600fc03b8079223e4f3a03bd11f151100fe2e885d327d600fc0cc86890ba617449f5803f0332068c0f08139027601dc63e41e183ca116ca0581e083474fac2e585d1034507969ea845b046e051ca0582570045068e6118289180906663ac93eb0026332c5448033192900fe2e981a3007e1a240cc403f80e600fc0f28a8e834717442e985110026332c6778a89192a32d429f85df0e864fdc0a793e9028e11542178ceb03461c120ccc5d10ba6172c288844903324fa46678a8b03ca04e20ccc1990bbe31f453681e58a7e077e22d93f683bb2c6450c8b0d0a7e1eaa0d3c2a1055a3ea469b907f24d23ebc1788dec8337004c5f540cb88ae117c217401f8ea611842a784590f19004e06583f5003e032c9f5801303360c3c31e839503434f5ca1d93ec83371ac4065401fa7d6007c065819587ee4eba0c8c28d076251c2065c1912972032a0c8c191003e004c9f58a5501964f5c08ac5d50615032e0cd93eb003e2d340ca83f30322032c00993eb003e2c1ca27863d034e0ed408a81a0834f4fac009801f158a069c5ea40cb832a0fcc00993eb26b64e5c0ca801f160e513c06583b50b96077488f949483bb394444388292172188c8e78bd505920f3cabf840509c60bea065c19100264fac0ca863d223e032a0d3d57b0592221c1ee88290d8e4c3497f41a1840a1a7a0cdc3f9032b004c9f59397003e4fac5104191a7d618f400986a2831f17845fa41818e821b3c25288b70e260a9c183417d8ba629220b9c5d314a504660b98933023234c20b9c2a7053a0aac6a0415b937a0d920acd3991d9d01761bf805c827733942e88c9c8273338c2e88c9881b30f0467340a184760642015c45108e619ea009c02b0026007ca758e452972456a015d3eb003e004c09c813b0026007c4fa80d9005601b424289bf13ae27b44a18019005218f423580a107e2346c4f9826713fa177c7e240a18c4225941b88663014104ee0158027003200a491c856c82731a3c4f685cb014339144f14077814201da097c5d30cc90286a0780dc81331d6425f4013802602649eb80a08227147c45640f182c61ed204cc013014218f404c80a7a9d61a6204cc5b10f76012404c40a1803e004ca7594b90c7a16c42d080aa81372484673850b18e10116121827d11ae011202ec2430cf100863ae82850f4211041f8805d00420aa2046c75900da1a341fd837d0836056498783bd041209f43dd863b02e6230a03ec13f2806048434c40479186500c29f8e29025e1dec34c851902b5004e0238697003e004c9d74047808e007c00993eb0c7a1a643ae82850f4204843478a80808f4fac009801f279d00862a080f080270fe4036801f0c7a023400987592806008459185cb163600ce3cd803880430fcc009863d028e02343ac801f004200cc399841d05da01b43cd94031186011c03e855d022609f43e182af012a026c2e58c2e81372f645af856b19a501f600f863d00da1e6c2a187330466113401a864728d2221c1fe882900fa172c5ee8b69298e30aa03ecbd916be531c66940479f961cbc0a3879d0d7e12bc12f845301420aba019c12f070500861f98147118601f4217841d05da1d6401993f70aba008c13e925709521f0c2c78179055e08bc17f80208067500c31e8039028e230c03e842f05da01b43ac911f089a011c29a872f05e609f492b94690b1e00cc04d85cb17ba2da4659806119c5026e5ec8b5f195a333c030c37104760b2a023c147118601f4217806d223a1cd430f863f110e2244414880b008e186c0ca827d29ea1f0c0bc80610586025419f82f905fa08ec59c404782be04ec1de818f07fa011c2e58bdd07b62da2023cbd907b62d7a01cc147118601f4217841d05da500c3ac8e290a7e160414487cb03460f7c073863b00fe09f4161835f0d31004e046801f002600e41f98233014e051c461911f01361cac399854301e2011c53f8697089a00d43239469110e) (ReplayFast.packedGroup 6 0x97406240239cd2120c7f281c28043003c00f93eb00ea0dd41cb825d049a0fbc03682f326b2155c022815f0641007e00f800f00da1ac40a683f50342004c3d4401f801e01b49f5869a801f008c1fc800f0026007ca7580210066008c2d88165120e02342e6830a801f417c00f94eb0042008c2d886a1015a0fc430b86a10b62029c0da85b1041a2304060800f00a211ac01c85b10fa900e69ad8051011a179c089834f208e36047a882ad101100ce0968c38803f008c1fc8023033e00cc00f8685004200cc00f8691272e00e43ac80490c5e0dfc3e585cb01190126010801f004600e4378875900661a449cb8291083e04c422d804880730084019801f0d224e5c01180392b1e04c2028d497182901261a687de808b025402e40398066008400f8691272e029c011813126b60114007823708b6096c40a813f0a8a0c141da80390d4e027201cc6d7013244dc60a401f804600cc01c801f0d0e092cac78051279d007e01086a10ea61da401180330072008435080490c5e007a046d35d1845011600793971732164c60a4039811a00849f59397026200cc011804527d6008422d855b027e048401c40a782463102051c1bb1cba12244db408d8042023204ac64902ee0a443f4408da7d61a8202ec1830f9e002c5ba83b8809318bc1258650808b1cbc99582f28073050454040338042004c09681a28043008c0cf80210d26008401c8033002630340228049015a30ea024cbeb0b2e35d446588690b62168460d91270d1a30ca022c0330026008434b8c0d004600e45f585970e7a1a3405181a918661b1c23b846b187635d446988990cc209ac06a403980421a4c0118013184e174c1fc8a4e80670084349803300421a5c00993d7192a1754a5c8a888067008434980210d2e008c009812f19bd0086011802104a200cc11b80508067008c01994eb004209442d8807900720a1c2308459018a10bca5f82d70092011421894dd097a02aa024c5b10eb2103a01cc05d0c564cac06240338066008c0108251046e014430a40338d2a0086011802107f2031a010c023004200cc06b824e8067029c010c02307f2004c613802118761d6401982850f42048407440218026008c3b58033004215f409e4033a7d61a62011c013004600cc01c85ab009204b4172866900a101260248039804652e401c8033011a008c009812d036221242d8864f1d19023601180950a4252c401c80950046148404693ac812b00cc01c80c309fa525c39e87630046003c2cb876511a61e5c04a938d0a1a1c541a194b90baa281a04ac023297200cc01c8763002604b401185b108b608dc3dd95730d4206fc14580f128d20fec4568417086500e601c869300460254a5c80c78026211204ac03927ae008a01cc023297200e40198023012a152412b8247018b16c43f782f30785025601c802300f316c446c4039804652e40098a4f007217545fe403980661d8c06480228067008ca5c80330072008ca758a55018a01e42d582e5022a1a140b38d0908be032c897828b0ce615ea03cc0c500661a1401c802329d6295408a8039004600cca758b071892023c1b180c50c52003c22d8d09046644d40df80c70a06146c2918715116a201417e82f7012a0b142d8816509ba03c403c40c7882a0952062c039004653ac06286a114aa4eb408a40c58072008ca758a550d4203142908114818b008c01c94eb0d42023418594eb0baa2952046c213041a0314a4c949b24960232062c2130cfa083438f9339002a0314046c3b902ee184a03cc5d909850126024843880ef54a424084430b8100fea948e69011900e601194eb006616c446c94b9093900ce0b594eb004700cc9f58023001d00ce01c8079006500e6011819a8067008c9f58c650346008c9f585d10b96314c03b8c6080474fac01993970066008c0098c270d2630b2019c03900464fac0638033007e13f4342812320be1d64a4b848b076a503409b403f806600e4009812c806700fc3498013018e1d642e585d30ba2306c527803317f90036315800c818f417c01c859927d6039c063813b0d0a074c3b288d31196226485c886926b6525c09191cf08d6177c1fe81c104f104ee00980c7007204b655e83cb1689031e073869301ce1a3400980c70ba22ff2063c0130072039c2cc81d30eca23340968c3b186614fc44f82890ba6293c1f9814f0ff2031c133827d036504b600980e98b96306a073c023007213f401fc023007201e401f408da89a135a01fc013186d00e601c93eb0046339c9cb93eb00261a4c66f403980724fac5a640398046023407493eb007231248ed91c0807300e4011808d03461d64074829927d6312437888270d0a120c5839495188208d42358759053214fc01f82bb034e3ea420f8fb5054a039c0848d3681331d0c04c408da7d602340d181d9275d02669e1951327690236074803900464fac0098ced02760362021c053278100e69f585cb013200e454d808d15bd00e69f580990026008c02180390026332c0f293e680872ba409680428133008c9f5801301322ba457181d904a5026600993eb0046026409693eb0346076403b93ce83474fac0b5c013187104b6676807701b1026602193d503b2332a046c02327d62ba40098ae30d0a1bc43ac88270a7e00fc15d80992a9e417c9f58a971562008c574801315c604b457382c90d0a))) (q (ReplayFast.packedGroup 6 0x1a5c065409d813a03ca090c6210d9e238447188e51112225c3cb8cfb253a121c388411d801e531207dcabb001e3df45c340f399f6222445a888721721b3c7ff80b5268a543c38940e78b66039a06fc689017103363678447281e1c4204ec4111d7633ea04bc49f1405017602e84ed09ea422a02ed08909de425a009c5b10c2e025c3278013232a2312009c693012e1774342869101e6017428f85270c221c7438b800f280a027497d807b041a09641f780132922108c19e405d8d261a4405286930d2202e4348812f019a1a1438f80f3023a0fbc2cf8693012e04842ee864f00ba125406f800f007103360ec80fa80bb033402e412f8d26025c348810d0e320c248fc815d0c261dfc0ec860c812f1a44097806d012e003c108815f0991058e3a087471979055e007842a81e75644079852102ca055c0b14165a75a03ca07dc69301f61bda079c5b10c2e373430987171a4e03cc10684e681e7055c30987171a4e185c315951702ca03cc2b9855482cb3bc416f91b282c714cc38f415782ae01b431583f50b6211120abc691025f1a4c05c409fa932545a012c02502c612d44b882cd02d21b0409781ab0dd6055c28e809e82c70fbc356402582c612d41f7802482c70f942e2415f8baa1cfc6024151801e2cc40a8800f0aa505460078bbb0ba60fdc51e413d801e0eca054c58512a1017e536846b14b9014e1fa836280830b54100403b813a00eca2884a32ac20cdc2148673003a16340408150807704f40298165008254b40549017206e3ef4a498089062a2a4418883f10ed239343a7828305260a5483a802d00620384072816d090a418c1fc84f324d206bc6b78f47007603d43cf805e8153010404e803902be04f40298165008254b41f983f1152200746f880a90ed203443a7829482bf014c8738292827b057c029d40507ea0274020952d280a204c1f78039027a22e481b950101a2405c54882f11c36014c3fa413d813a0104a96940510260fbc01c940907ee060c26481631ade059c87a832b005a0fd495591f9223204f48a241678076405c10d9037292608f45024163a80a0274020952d10260fbc01c816329260fd45484163865604246804041aa5a02740b1940510260fbc0b388b921ea0cac0c1802d05560fd495591f906c24e7488c813d021201020b3c09d02c6501440983ef02ce4bec0c182a702ed059e04e8163280a204c1f7816b02ee0a9c0b38183a80a02740c14167aa5a02740b1940510260fbca80800b0672059c6b7418387ee3ef4151947482ef0274a02881307de40dca3a83f7054505aea96809d02c6501440983ef055a40dc1418167a8ea55f403d416382ca058c15682ab02be3ee20b2d0e7260d058e0b190e705260a5400e80d10101058e6b182a71a76057e87392fa813b43c404e4151801e21520a1c3431531050635c90c6827b0fdc1f781ae827722043f38206826f11ac089413185b60032097c1ad0f1104b6007876c8247133c866823f0a524bd4a99920b1d0d048633683390fc503ee00786ec8093012407d4115801e4c92089c00f01d312dc60a40cb97e2032c59d80e9001e2dfc1e38bf281d32cec0078b7f06de0f1455986950d1e2fac0c78bed0c42044c078888701d233ea078c6cf0e8a42e444980f11ffd044e3678745114e1f5c471839d1ffd03a62d980e881e30e742c340e98a6a11342aa40cb801e032c5bf40e7829a5152065c00f00da1bb45f88ab317e6032c5f5818f03022fb406bc74f230103567ec82a51ab1032e5f88277001e01b43768bf30b66003c03686ed17e643c45fa87450d0e2fb43678bf500da2acc0079415116642e43b983ef044d03263a7869c818f07541fd40c5820e5662061c00f271d02e60079404815b35fc2b38d18814f1a4c34880a5801e027603a940480b7050c6ec8b45046a2bfa02bc3f305cd013602683350139013602680c304420fcc1718fcd0431013606180ad014e088406280950036016c026805700a602941fb826105664b1429291a501220fcc17180e1017251ac2c540b9884a076c06380b90b15031e0078384818b02b405381d90dce4b143bf40c3814e088406181d907e64b140cc877e81870254026805700a608440c685ab001e4fd2056c3f32921029e34883f70d2e098204ec3f31f950256110826700da4b62038c0710ccd024e29081ed0e3d0236322882c80d70344067842080bb19ac7f240518f1e3ba42b28ee0808b038402240498cfe01aa022c0cf06d100e6a238ac6806b039491e403381a24102010c4fb0e11007e35c870a8027024c0488925037a27da007c01f001e004c4c58e45138e52e4424401f801e007c4e388ff001d007e0078e450026279a007c01f08ea003a00fc01f00661a140104033801e0534010801f001e01b434580750eba0dd41f7839707ea05843e9803327620eec0b1859f084e286c38b80e5257221dc272855a8067004c007806d003e008434583f506ea0e5c0b0875d07de01d41fb828d2bb2002c01a805303221ddc0b187df07b2207a010c01f001e0084019868700e900ce00f800f06ea00847a980330c520dd412683ef074900ce007801f0eba008401983750d0e0544910839500da3422019c01f0eba00840078375072e18a439a825d049a0bca010d3eb085a003a00fc00f07ee007c00783950d62003a00fc00f06ea007c0108397049a) (q (ReplayFast.packedGroup 6 0x1ae7e8838d1d4901a62e58063801e2e141e48c23078a039c5a0405b8e8e028202bc70124da0cec0988866809b0ccc04883ab0f59010e03a9403017100563a291ee8023000404e40038c62018a000c001001e000c4a58935079201b448a40038002003c1e3894a8003268c00089150006500c4d44001800224d402683c51295000e00a801113461a5c4cd868f131e16cc00a8e8d0a7e11342ea896f0ba623f4686898512d60c644c4806912ed000602d8985029a01b448a804d1296268c85b874f131e09bc39680751352000c000808507de0e5c211805725f637cc0218eac80b701d44d489a3009a252c04483ef12b6015cab6883111d2473c8698976809b00544d194eb0ba62612008c5cf12f9000e001897d0b9e0052001c0030b6e000405485d311e9000e001800111ea0a242ea896e80072654001804d07e2004400a89a3106a258c2e98bcb0d2e53ac48883c512890136008808b011220bc45188330d66263c1fa804d000225040b4893f00262d0a026c9a3009a1a2c4f8404d93461a24345812e80230fc40088994802b000447a40118116022435788a51062256c41a800387ea24d2000c9a326360fcc0078001002a021c4ad89a9130a252c8e5883111d2172c14f897d058e25da000c0890022000c000808503a2380a008c985002a000c008898f009a00040428089001e1a2c2118dfb0396399c7b386072029013602d804c8023434c008405b80ae003c4a540578806256a026c01513510046329800300020054a948985002227640e8868108d6270a008c5df12ed000e000801507f20214401814126c2000c02b814f01c206942df85e50ea21d4c3a7816d2a52263c0e88183002206fc6f986571c29004670f8e311b8215bc4cc4003800207441fc81410d76000c008804d130a00040428e431c7a266c288850f0e1e3844194895f1fbe380468689ac809b200c042868b295602cc4c782e3030600c423f401180061aec1fc81411006000404284f701060044345898f1d02060a008c3f9017d000e1fc8001002a02ec0828011000648b427b8fdf009a1d3c057954e809b3f7c35d9361028214a44a881b71ed21cd43a881bb2a5206f2001c4f70d7600549b083f90282200c042804d0d221a2c4c7871d068e000c7ef805b006614ac8eb82e301da042c01687510ea61d9c0e7816d0309016e34b83f90d16263c3488015010a25441fb8f6900b61cd432b875103763852001c697009a200c0dc80e103e60b8c1fb801d039e4344001805b0cae38546f0829b0742340a02dc05b1bd5004635d800107f2050400894ab0e3e0b8c34b802d045a027c8fc9119084a3f7c08b81cf20b20d243a9876702da061a008c10501761aec1fc8141000200544c2806b293e0ca44af822d1c023f7c39a81170ea21d3c008898f0d9e17444e5406b802a26149b08085022201ac303813b0e1e07346ed413b930a16b4008406b810a0444301806b1c1d044604281bf1c3104160e88000817702ec00040bf8a6214a491680d112a2380205dc08507f226140a081d1039a18046f4401193f6177c4ea400187f200440a083f90022000402b82e901ca00c49bf8770800300441fc8087010a1aec0008dd51ebe020c7ad80b303c63d04035c70f1335000600883f9100601ac000832902224e7434b8366800306e40438085017e020c6e28dc91b86076c0008dd30c0a2612000c0010176021c042817f19f20a843d8408389ee020a05fc087010a144c34581d7131e3a046e28dd70cae373a035c01500d6021c00784231296256c4d484031e8902ce38f94ab0d2e47fa035c5ff13090046043808903f23cec0598011017e3ce40358984817f134427b878509d101ae0fc8087011201aa008c089010e3cf400a801113de27a436586d713d61a2c4c74011810e02240fc83f9002201ac79c40b3810e022479d84ff03f2021c04481d71e4e26143038f3901071344082852a80d7181c0eb8f26802b0fe40dc80b3017e02ec041808701121dac03a874d03824fec0e19321274a074c0fc8f3b001e01ac0aa80151e4e077400884c31e7216dc303813b0be907760fc808701121b9c7338f390c0e26120e9c6b90b1d070e99094e503f6003c21041c183820744045808703823d5c0eb8f2f0c0226120e0d321010a022c0448dff0f46003c1b541bf8ede26a20dec0851c3a38546da856f13a227642ed89cc83771dbc4bb89ef0bae27920c1cdf71c86195c717414fa69a4d8c21240a992fa26a433a898480f702a403a8763023a003c03d85cb0ba2057414481828153003c15183f7001e0a8c3b1911f02ce01ec08e8113260a1b1c0dd85d10306053c2e5815d1c8a02a20ddc7630a7e172c0ae41698ba623ba08ac11502d22db2027c55d009e1c8a0dac7470e962a9a0d9c481289a49020d8d0931cd24282013c0272a6506be49d8959092e12447f641ad9a3a363c2b78d7e831f01b40c7407581ce01d20d5c1ab05420a9468a41ab9a220ab476441a79daa0a94690405380da014c08c40c9819242da013c02d004e1eea0d1d0870ade3c4a0d0c1211ffd066e28184a6833311ac8464191801e0a8a03cc9c700f1063e0078786831b003c1d34183801e548a0bbc00f2a1105ae007936c82d3003c9b94007820a001a0b1c73b02c5059e007830c82cb210413a415f801e50220aec00f09d504be007934281e7) (ReplayFast.packedGroup 6 0x1ec51540b180f629b2057c07b147902a62678e22814714fc04040a1814e076203dc00f00f5027e2e08080813b4b5c040408b825a01b408a4089816e0052022c9730116003c0058b83156e01b459f808f18260224a708695182e00543478c0d181e03c4a8d86cf03420244459823b0812101c38880450e25022660580891816022c2d9853f223a05f2047c08b00161a5c55b408b831e044a03dc07b29720a8a044c5cb0101020e005803881030224040869118420054041911f0b6629fca5c81471812116c60c86870366164c29485f303323072040c0150112020c0458503087a30642888c210d2e0202045c08f1842022c040408f9836023c60e80810d1e0222047c0892806309400a80cd016a023c604409182424d12047c44d0b49022e34b808981060fdc0ae40858a1a0052041c085010605742d490b729c21d3c61280810d2a1a5c60d801518423074604819b0199021660c85d31495020e036808180162ae203ec493002901de248801480d3125c00a406789320052031c48f002b005400580f31565006e00d8b4280a7225432f404da176251a023c1f72891007e19a9339003d0006000959e808b0004a8640438d3e004c350404193661c0401084fb047e1b8a00ac00f0da9002e14c800f002a54b4022804310260fbc034804107920fd400587330e5a541490e83392afa039c029400b808a0fd40268299002a003c023829300820f24034952d0086204c1f7828f067255f4029868702c2002c1ca80e107ee434c06486491305014e6248c4d28ea2f545838f07188901363838044808f011400a821f0e0d01160458077008a2d0c00a8299001e16cc01d8e4d167e164c59d404580ee010c00a80690532003c2d8808b0b5242dc7568b4b169e2cfc14189270e5619c410686d102f6155498392fb168e51343678067054e0ab469e40438532010a00dc0cb27fa23ca00ac015001e024402083c900ee2d3406b801b00ee01a40208b4b07922d3400a83fd0532003c5a3826f008a43c4a288b4f2b3206040ad8b4516921ecc07c4045808201dc040401b80ee01041e48b4d0b66010403b801b168e09bc0348b4b07922d3400a83fd001e43c45129451169e0134936818102b6011c5a2401b80ee01041e480d7169900560348041079201dc14c805300fa2d34041806302f6006c00a8b470e9e42dc0a388c8802b014c14c808300c605ec00d810d0da6010c020807700fa2d3c0348b4b002a0112041c07700fa0104040c3c90b662d32031c2990086010403b807d169e01a45a583c9169a014c00a8189020e020436990e700c62d1a040c041079201dc03e8b4d21ce014c14c80c50086010403b807d169e01a45a58015168e09bc0c086cf168a177406d80f9054e1c047f0407d81ce0272029c0530532027405c405380d2005414c8043008201dc2d980e7030e062c5a58b4f029602040298687168e26cc031c26f0d9e03ac7f540538b6643a2022c26f0d9e069c1cf8fea8037005402081ab07460e7c00d402f8f26312a00dcd43055a3f6200ac01501ce00ba00ac01500d201f200ac04107920a64021802f189a01a44d28085003602240b88149028a145400a8053008a0fbc047404580820f2452a89a504921534041401580820f240a28a5502920a640078171134a01a41bb839317aa113c08c804502da1d6c74f86c700c6064c00a40898532010c02083c9001e00bc1f7947507ee0fd42278a55011e05d48e28dca810b01041e4802f0e560fdc0a694dd275d00be017801b02a60a640218069008201dc00780cb01161d443a7808502da2cfc5a383f106c62bac5a580e308d609bc0a184831fb500be02083c900ee46045a6401b80820f2403b81290256047c00d8397284e2d3200dc12b0252006c0168153053200bc1f883f504ca4c0402080770532010c03480b9010b1cdc3a78b4b168e2d3c59a826f12520dcc2018724805f0a640958129005e01a402087d902c20fbc325864f0e6a021404786870ece1d4424080890195023e14c806906c6010c02083c9001e51d404780d4810b0a643ec81610c9e0fdc1f7804300d21f240ba91c52312034c08f8127025604a4017800f02f2032c87e80a304520dea034c08500d2027614c814d013a01041e48194813b003c493409180ea204a044c1af073a02c2042c0e700d301041e4807700d2500c5a64069808201dc03483c9001e2d145a68b3b169e1a2c8698745168e2cfc137862108d611c41ea889511362bac44487990cf62cf42d983f1007e108c59a837308060b4c1d4856320c501a602083c900ee01a43488b4c80d3010434883c900260652020c00f00d217ec042876b011202440208b2c81230224045c299017102261c480e702a20fdc0c840878e3a0d8a042c08500ea059c0738c4c810b003c04280771665021603482990186003c03b94e1166101a614c806902be01ec0a8406980d2003c0738b2c80ef0214034d403008201a402083c5001e16cc29f911d11cd01061e283890532003c07d8b930b6a42dc2d4872b0e6e1d3c5c1808726f23ab403b80410d2255cc1eb4041801e0f145c58b7f08d6003c1e28b8b1712188411c894d0532461c2aa8059018204cc09f844d0dba221c4488893103a197c2058301054a1b1ca378b79008234da043c00f078a0e2414c80fb00c652e42b840858532057a041c5cf00c5)))) (q (q (ReplayFast.packedGroup 6 0x2ae0218176814b02a4a2688c6804b000c2d785e70c26024c01293808143000c2d786130246024a04dc00301823ab2045c0c90005020e73b800280231b3c008407ba16e000a03ac7410e86303a039cd811af616f4692406189ce024a02fc04b010a2b3a02acd19073e35a2027c00b015a34646a383a31545010e0738002807b000c3458e4d0905004e21180828013423c85080771b19000e02780a10006004c058800900aa0fcca5c809b007a04ec03d80b3016211bc039403d81be0022009c0130146002422d93f70012004c0518e0d138e116c05c8237027e052c3fe805f0079004e00185cb29720472004c00300860fcca5c801307f20e2400480a9001e044c06a811d02520182009c3890025018604591cf0b962384051810280870fdc0704013831a002602780af022e001403a813d019a002409d808b00ea02d406a83710e8e02c4040823b00c2056432d853502661b24a6e80db008605aa004c00307f2000c0dc80af011602a41a580cd01b6029406a80750162131400280ab1ca2221c44888891052227440e88b5001e04440b580c30096172c1c787150e22028c08b80d706820d143668013293a1aa42008008816b02a408940b3801e04a2058c0b30ba202c2059c07502860472058c07502ad02be1f98002815708ec07040a9a1a6447c001408381063dec07d40a782ee176c07d40a5a972000a050c3f700050266a288a250a61025e05185568127028c04f401588ce0052048c4870029023e2468014811b122400a408188d6005203cc593002901c62e1808080df1724040406d896a020202fc4b10101016e19b84288077003c01d40558d220282027c3f90005012e28880148087172c012c2890101004e311823b2afe0dc40464003800602ec2ea8157000602ec2ea80708007000c09685b100b602048c38e8d1406133c05e92d68007004c0968043038a0094170800300dd010e09693d707de010c025808a808704f406d812d0176173c0408675008602fc027844d0b623a32027c0972345010e1f8812d0176173c040800f01b616c48c38e8d0266113406a8fc906de035a012c5b10f75004e0968313004a04b4027801300861a84036815680870094096804f002601e40558015027601542ea80b105ba22dc428889700be037430f80db026a010c22694650b220f5a021ca03097239147148651024a1ff4021405f8276017c94e407180da02d2027c025015611940964025825a009402783fb00da010a012c04b025a0094489806f8102016e2e780ba804b022c00a804f027604b401280750cea02042e780eb016202cc29b823b00b60b2c363836f26a602ba012c015027601bc06d8071004a1a62038c0810b9e02dc0a08099016101be045813b00e201bc04085cf016202042e78015025a179c04893d701d901be722806e80e3047c05b85cf010201be012806f0af201c203cc0ed0baa03e202ac12d015619d405b85d50195013e02783f5017617540ab404f809e0514040404f827604b433a891302c6005403c8055009e11ac047407980961a62027c0db0276004c0d4808b0d8e1c6420580931129012e096804b00f2010a025c45b025a1a2400580f30b62173c019ce8d010100ae791856f0aca3b4200cd0d1003a006402585b3009d0016007802b07e60012015c00b001e0014015802501b200cc34b8abb0ba22ad2019c00f000a00ac01280d9022a1744082402ba80603640934005a80600ac06d81c7006600ac06d86e7000a17ac39494fb0d7a0ad4018821d09761c7c8f480e31f2d0016019802b01b602943738e8900ea0bac25780a90e3e0d7c1ab85170bd61ca4a7d82e307f600b40538643000a051ca3640a9806600ac06d82eb00ea43341fd80a7806600ac06d822327ed00ce01580db01d202941ad8e55006617ac395872929f602a4181814880670364a0c8033084247a2015c0d7022e0334053802b23b604ec05282990e1a0354090808b04761894095808101de222c76740ef84760b241b88807105a228498894a904565274a1186a901de065c1ff8e5e825708ec1b8853f0c8a20b4450822b08da1aa2066c07501c100ae00a819f00ea476c09d813723b60594052869300ea03a406c812b0226045c01585d3019900ae1fc807501b204c48ed813b0c4a01d406c802b0f7a0b4c43888950cbe04741d185930ae900ae04591db0276189403a835b01b214d429b8081023a164c01581050afa0534a6a8149048614f20a6c44d0cb218fa0a4c5550ab605fc16140e981b203a40a4812a81870dc41b780c2829301d42e9811c81d301d406c811d00ea172c04083fb056214fc05286930116476c09d801502ca1884135807527ee113467d88871126197c23580e8828b173c09540d9a9c2036403a93d702ad050e08280d98cea173404040b5801602d203dc07b01b1017e03d805e828301ec3af413b80f63102039c07b00e504c603d93d0815701ec055409b80f6026a096c07b275d04ae03d8664825301eca3a412780f62a02090c07b133d047e03d89fc823301ec2ce411780f62f5208ac07b185d044603d8c48820b01ec60240f980f6327a079c07b142503b603d8a8c81d701ec50e40e180f62d3206dc07b1889035e03d8b9081ab01ec58340cd80f62eea065c07b1945030e03d8b7c817f01ec5bb40bb80f6295205bc07b151d02d603d8ad08167) (q (ReplayFast.packedGroup 6 0x197c43785768037289409c40158a06000405d80bd0c3a00540168017987e012c6144015819a02f405d80b9001e113428180010c3a51340218005002a3e4484986071852309c6168b8719f603c44434015811e00460588044800b30c40258c4a8003001405d80cd01520294000800f144a0104008807b0e56155c2aa817b002a01141c880488023003c02080cd000a289400880010152005c0c482b9008a25242b28ed2802f051c3ee4015800a01040c480e3017201ec3968027028e0054309954b00c100560668005144a039405c80bb017a0fb41f887c1003a07ba008c00f000202ec054802d1715000605d80a9017202f4066804300020044281800f008a184c0584011800202ec05280a9000a039405c80bd019a010c029801107322894020811b05720a5c02a8069008a0124058839f0a364bd477d4011801e02f45c7800500a6000405480cd0022003c002805300c202a405d8b8b008a179cab44011801e2ea403c8c310422146c415400181760294002800100a613dc03090930b72421a000c0cd0176029400780050082289483184e10022051c0c482c105720002008c5030c261f72002c0b9017602f40668043001e00440028211041a01ec395872d0e5253742aa813f014202a4022817b0082029414c954b115a0f5c28180d909aa0c7c00d8017002a00ac02380371e3d011e2b785bd1d5d00560d885bd1e9d001605d80a50152004400780bd019a010c9a38053002a424c00280d700890016051809d012644741f58005263d005602080a50152018c0168045002a06b40bd82bf012e035c03540418152217a018cf0b073e0e8c831805b1ff100b60408044803f02042ef9092802b2d0c0258b708023003c05c80bb017a0334021801103ea005402993470626035200ac08f016a157c06a80b08023003c05c80bb017a0334021801100a6023c05a88ad0161004605e93470626011400880bd268e01ec394872d0e5602ec1898483041a0844087928d001e02e4066804329ba04fc2aa845500b202840bd80d909aa552c020805d063e01cc00b8015008e0af41aa83ed0092046c118804d0fdd005e15987c1056e016c188878b018d005605c82990586014400e80f50f4a00542f48567073636e200acf511e1a4a1c7fd4011817a4d1c03d872b002205eca6e4011817a4d1c03d872b0aaa01dc05e934700f61ca494684c5041a084418985fb021e003c05c80bb019a009c06c84d50082024caa580111a56347c2b484c7033a0462008c077011a019405c80bb017a159427881eb181e046400a887510e621643e2887b0bee004400b801d06aa0b0a00ec3030039005e00b88fb1a260e8cad14011981e0acc3e082b719fa0c445888af100222c4a00ec0f7012900064a490931ff23c2c8228e9503e20c8c07e8000801b002c006401b8346427a009c107016e02e4062918906b90026009800900ce023c6b440139ada418403b906e801335bc0319062800b006c061801d0212034408580bd01960a5400280db01fe010c00480b70e561cb439494870aaa4bd4a00871f003e08c413083f1002500a6014906320de024482e402980524184046905a805301f404790568037007407f810b0052528c004861d008601fc029801b0016017c0974029803a01fc875401d801e033c064800925d1006605f80b6801300c40698009019211f2006cac3009603ea004c029021e041c044801d0c9e19a410980db021e041c04480cd0032034c0688009005a025c04e809303924fbc170800c801300240368d81011e363a036c06700c6424a016c043014d0076014810f020e022406680190202043406980d1006200b400e869d08c6500438f870b0d7201b406080830aad035e2eb85e71861030606780a901a205bc0ea80b72a961cb4060842907da002c01c80de8053043c083808902020434018802d0052007405f80d70086155c20984cb018d006606e810f020e00c406980a908fa022400e80bb0172118c0658019041e084c083810f017202f44d98089089a040405b80530e521afc26d849f01c2012c0b940e1986230a4070888719f6309a070c89d273e30aa06fc0490089006605d8107021a1f042c140038032000a06ed4030005036e348800281b3048c00140d785a2000a06ac4370005033687880028197449400140c99c9a000a061c68b000503063a98002817f1d3c00140bd8d2e000a05dc68f000502e634a8002816f1da400140b3a85a000a029c0030b66000c87380b3001e02a40528045211a02045c580b700a6401205bc0a9001e0e741d1906f1e3207f421a405380a602cc00787c105720acc15b902d1b163f3c177905280a7000c05990f100a6002c0078043157e2a7c0bb8ac300761b3c80290a307460e7478c906f03fa4ad2059c003008602cc3a7868f216e03ec03c80b581520112059c00321a6000c021804500f202d405988ad0d2a03ea05ac04500f202043098c288167000c02290f100a6003c02184a7016301e45a18c2d184e30c45c38c2906621d14367836f0c4215843e840af8006010c06480fa80a7000c005800f00861a4434580a9008a02b434b8abf15322af454f81b50c4202041b780af00f203eca438927014a05bc7848563074622fc02940af808a2afc04080a5211902b62d9800280c3038c06980e500c1008600186870d22349c1c380210c25) (ReplayFast.packedGroup 4 0xa2001c0cd0016000401c8a2501c603240228005000613ec28084ff00a6012478b954300de179c839808f20c9000e00080e30192004c38f80030a3e00549744013819a002c0008039144a0014064801900ea2b0c00b808b003a014c0428ab50192187401f80130011007607180d301ca140c273831d00422b0200bc04301920004022800501f601e42ef9072802b038c06980b3042900460058abc800b000406680aa8003003c064800500a6000405d80bd019a011400b8099245a00446148c43171601e42ef9073073a402415c92e88023001402980bd002e48b402280bb1cd2005405c80cd0086020400f86cf003a042c29884fb0022425200fc0cd002e001402980bd245a011405d8e6918622e4c03c81b10062035c78b954300e1007600092e8802b033405e80bb000a014c00a8017015230b404c8c4b187e39a402280810bbe419200bc0010c2d005602180bd019a312c05d8c3f017230dc3108b8f0e8a2d2c017839d002a0c4c03d80450e56020432f889502060fc45824015817a033462580bb187e00140298c2d019239a40228079003d0016064800f0a06000405c80bb017a033400a861d000a005c00e8c2d005a009c02285e70065009e1988c26803b005c00280750a06012c022808100f2177c00d8f7b171e30dc1ce839f0c42))) (q (ReplayFast.packedGroup 3 0x4c040800b1cd203ec03c85df0076006c8318ff9073a2a7a004c01900a6000c06480010086002c0228a9100260204309800d01f6036c03c82610022008c7e1823b1531000e007800900860334000800501920064001803d002a0114005892707e252dc0b784230072012200ac013008a020400580fb00f2177c00d80148013000400c801300060324022800b000a033456180090d9e120c04090950d3a015c00ad06307e200e2009c00b157d0026001804301920004022800b003203341f884230072120c03c80fb015e241c04d94b7251a0022001c3f1019a289406980010016006401c8003006a1c7405280092b32) (q (ReplayFast.packedGroup 2 0x640648e69001e000c0028001019a010c02280130102003403d872b010e52e40058a91008a001c2ab8555083210d4a5b8dcd225601440088e2f05ea49847e240118bce009404f80610a5a036c8fb4007801600ec7fc9045062e424c2f785e70be2027c03880071e2e38b41cd82f5009e1f247e1400d808a) (ReplayFast.packedGroup 0 0xad0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40594 : (runProg 6 (evenMask 217) (s40594,get4 s40594 0) p40594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h94 h96 h100 h106 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s40594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7620 u111 111),(R u1 Z4 1)⟩,⟨Z758,Z4905,Z758,Z758⟩,⟨Z1565,(R (R Z5604 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u46 Z2458 46),Z6978,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R Z190 u100 100),Z3757,Z7808,(R Z190 u100 100)⟩,⟨Z948,Z5040,Z948,Z948⟩,⟨(R Z1815 u100 100),Z5726,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2659,Z7122,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1104 94),(R (R Z5242 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2022 71),Z6720,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2872,Z7268,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4441 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1277 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z6866 u111 111),Z2230,Z2230⟩,⟨(R (R Z3263 u111 111) u125 125),Z7461,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7669,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4941,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1600 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3805,(R Z7843 u111 111),Z288⟩,⟨(R u28 Z975 28),(R Z5090 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1879,Z5751,Z1879,Z1879⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7163,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4172,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5295,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z6763,Z2070,Z2070⟩,⟨(R u57 Z2939 57),Z7289,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,(R (R Z4462 u32 32) u96 96),Z626,Z626⟩,⟨(R u28 Z1348 28),Z5473,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R Z2267 u12 12),Z6893,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z7480 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7712,(R u1 Z41 1)⟩,⟨Z888,(R (R Z4966 u32 32) u96 96),Z888,Z888⟩,⟨(R u65 Z1698 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7033,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3837,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 Z1015 116),(R (R Z5123 u32 32) u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1922,Z5819,Z1922,Z1922⟩,⟨(R (R Z2769 u118 118) u125 125),Z7202,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u106 Z476 106),Z4303,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1186,(R (R Z5344 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6807,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3029 57),(R Z7350 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,(R Z4510 u100 100),Z657,Z657⟩,⟨(R Z1392 u92 92),Z5501,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6916,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3413,Z7546,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,Z7777,(R u7 (R u1 Z99 1) 7)⟩,⟨Z912,Z5006,Z912,Z912⟩,⟨(R u106 Z1758 106),(R Z5685 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2638 u52 52),Z7073,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,Z5176,Z1067,Z1067⟩,⟨Z1977,Z5842,Z1977,Z1977⟩,⟨Z2850,Z7241,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z523 76),Z4408,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1229 u96 96),Z5396,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2190,Z6834,Z2190,Z2190⟩,⟨Z3069,Z7405,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z710 7),Z4632,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),Z5586,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2408,Z6939,Z2408,Z2408⟩,⟨Z3471,Z7587,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R Z7627 u111 111),(R u1 Z11 1)⟩,⟨(R (R Z783 u12 12) u32 32),Z4910,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1572,(R (R Z5617 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u46 Z2465 46),Z6985,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R Z7820 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,Z5045,Z956,Z956⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨(R u116 Z2696 116),Z7141,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1113 94),(R (R Z5246 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2038,Z6732,Z2038,Z2038⟩,⟨Z2876,Z7273,Z2876,Z2876⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4447 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1288,(R (R Z5437 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2238 u111 111),Z6873,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3320,(R Z7465 u111 111),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7675 u111 111),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4947,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1604 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2535 121),Z7016,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3821,Z294,Z294⟩,⟨Z982,Z5098,Z982,Z982⟩,⟨Z1897,Z5792,Z1897,Z1897⟩,⟨Z2738,Z7173,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4202 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5310,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),Z6775,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,(R (R Z4467 u32 32) u96 96),Z638,Z638⟩,⟨Z1367,Z5480,Z1367,Z1367⟩,⟨Z2274,Z6897,Z2274,Z2274⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7717,(R u65 Z62 65)⟩,⟨Z895,(R (R Z4982 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1704 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z7045,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,(R Z5127 u100 100),Z1032,Z1032⟩,⟨Z1928,Z5825,Z1928,Z1928⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4318 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1204 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2125 121),Z6812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z7367 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨(R u28 Z1403 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6921,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3425,Z7553,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,Z7783,(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z5010,Z916,Z916⟩,⟨Z1771,(R Z5699 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2644 116),Z7078,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1074,Z5190,Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z5852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,(R Z7245 u111 111),Z2854,Z2854⟩⟩,⟨⟨Z531,(R (R (R Z4422 u32 32) u96 96) u100 100),Z531,Z531⟩,⟨(R Z1233 u96 96),Z5401,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z6849,Z2198,Z2198⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7428,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4659,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1487,Z1487⟩,⟨Z2414,Z6945,Z2414,Z2414⟩,⟨Z3489,(R Z7602 u111 111),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7639,(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z4917,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1577 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2498,(R Z6989 u111 111),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,Z7826,(R u71 (R u65 Z232 65) 71)⟩,⟨Z966,(R (R Z5060 u32 32) u96 96),Z966,Z966⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨(R u116 Z2703 116),Z7152,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),Z5279,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2047,Z6751,Z2047,Z2047⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7278,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4452 u32 32) u96 96),Z602,Z602⟩,⟨(R u94 Z1319 94),(R (R Z5441 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,⟨Z3325,Z7470,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7684,(R u65 Z33 65)⟩,⟨Z859,Z4955,Z859,Z859⟩,⟨(R u1 Z1666 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7021,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z298,Z3825,Z298,Z298⟩,⟨Z999,Z5113,Z999,Z999⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7185 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5325,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z6793,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z7303,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R Z4478 u100 100),Z647,Z647⟩,⟨Z1384,Z5485,Z1384,Z1384⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6902,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7722,(R u65 Z66 65)⟩,⟨Z903,(R (R Z4987 u32 32) u96 96),Z903,Z903⟩,⟨Z1724,(R Z5660 u100 100),Z1724,Z1724⟩,⟨(R (R Z2611 u118 118) u122 122),Z7055,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1048,Z5146,Z1048,Z1048⟩,⟨Z1954,Z5832,Z1954,Z1954⟩,⟨Z2831,Z7223,Z2831,Z2831⟩⟩,⟨⟨(R u106 Z486 106),Z4334,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1208 u32 32),(R Z5352 u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2171 106),Z6817,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3047 121),(R Z7380 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u94 Z686 94),Z4595,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1447,(R (R Z5517 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6926,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3441,(R Z7561 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z160,Z3722,(R Z7788 u111 111),Z160⟩,⟨Z935,Z5030,Z935,Z935⟩,⟨Z1787,(R Z5705 u100 100),Z1787,Z1787⟩,⟨(R u116 Z2648 116),Z7106,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4064,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5864,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z7259,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4428 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1242 57),Z5409,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z6853 u111 111),Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z7438,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4683,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2420,Z6955,Z2420,Z2420⟩,⟨Z3500,Z7607,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7657 u111 111),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4931,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,(R (R Z5625 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7004,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z268,Z3789,Z7833,Z268⟩,⟨Z970,(R (R Z5075 u32 32) u96 96),Z970,Z970⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7158,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4142 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z6757,Z2055,Z2055⟩,⟨(R u116 Z2911 116),Z7283,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z620,(R (R Z4458 u32 32) u96 96),Z620,Z620⟩,⟨Z1341,(R Z5447 u100 100),Z1341,Z1341⟩,⟨Z2259,Z6888,Z2259,Z2259⟩,⟨Z3339,Z7475,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,Z7705,(R u1 Z37 1)⟩,⟨Z879,Z4960,Z879,Z879⟩,⟨(R u65 Z1689 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z7026,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 Z1006 116),(R (R Z5119 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1914,Z5810,Z1914,Z1914⟩,⟨Z2761,Z7195,Z2761,Z2761⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4284,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),Z6800,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),Z7338,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R Z4500 u100 100),Z652,Z652⟩,⟨(R Z1388 u92 92),Z5490,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2297 46),Z6910,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3388,Z7518,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7770,(R u65 Z70 65)⟩,⟨Z908,(R Z4991 u100 100),Z908,Z908⟩,⟨(R u106 Z1746 106),(R Z5680 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2633,Z7061,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z326 71),Z3868,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,Z5164,Z1056,Z1056⟩,⟨(R Z1973 u118 118),Z5836,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2839,Z7231,Z2839,Z2839⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4370 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1220,Z5382,Z1220,Z1220⟩,⟨(R (R u106 Z2186 106) u122 122),Z6830,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3057 121),Z7387,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u94 Z695 94),Z4619,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5564,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2403,Z6934,Z2403,Z2403⟩,⟨Z3447,Z7579,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3732,Z7798,(R Z165 u12 12)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1791,Z5718,Z1791,Z1791⟩,⟨Z2655,(R Z7115 u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),(R Z4076 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5238 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2865,Z7264,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4436 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),(R (R Z5418 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6859,Z2217,Z2217⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7455,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4724,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5600 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2427,Z6971,Z2427,Z2427⟩,⟨Z3506,Z7614,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7622,(R u1 Z5 1)⟩,⟨Z773,Z4906,Z773,Z773⟩,⟨Z1566,(R (R Z5605 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2459,(R Z6979 u111 111),Z2459,Z2459⟩⟩,⟨⟨Z194,Z3762,(R Z7812 u111 111),Z194⟩,⟨Z950,Z5041,Z950,Z950⟩,⟨(R Z1816 u100 100),Z5727,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1107 94),(R (R Z5243 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2030,Z6724,Z2030,Z2030⟩,⟨Z2873,(R Z7269 u111 111),Z2873,Z2873⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4442 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1279 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,⟨Z3317,Z7462,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,Z7672,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4944,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1601 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2512 57),Z7010,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,Z3806,Z7845,Z289⟩,⟨Z976,Z5093,Z976,Z976⟩,⟨Z1893,Z5752,Z1893,Z1893⟩,⟨(R u116 (R Z2718 u100 100) 116),(R Z7164 u111 111),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4176,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6764,Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7291 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,(R (R Z4463 u32 32) u96 96),Z629,Z629⟩,⟨(R u28 Z1349 28),Z5474,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u106 Z2269 106),Z6894,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3357,Z7485,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7713,(R u1 Z42 1)⟩,⟨Z891,Z4973,Z891,Z891⟩,⟨(R u65 Z1700 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7035 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3839,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1017 u92 92),(R (R Z5124 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R (R Z2770 u118 118) u125 125),Z7206,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4308,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1195,(R (R Z5345 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6809,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3030 57),Z7364,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4511 u100 100),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6917,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3415,Z7548,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,Z7778,(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z5007,Z913,Z913⟩,⟨(R Z1761 u100 100),(R Z5686 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2640 116),Z7074,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,Z5181,Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2851,Z7242,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z525 76),Z4411,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1230 u96 96),Z5397,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2193,Z6835,Z2193,Z2193⟩,⟨Z3071,Z7417,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1479 94),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2409,Z6940,Z2409,Z2409⟩,⟨Z3472,Z7598,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7634,(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z4913,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1574 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u46 Z2469 46),Z6986,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,Z7822,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z5049,Z958,Z958⟩,⟨Z1822,Z5731,Z1822,Z1822⟩,⟨(R u116 Z2697 116),Z7145,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R Z5256 u100 100),Z1114,Z1114⟩,⟨Z2041,Z6733,Z2041,Z2041⟩,⟨Z2877,Z7274,Z2877,Z2877⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4448 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1290 28),(R (R Z5438 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,Z6874,Z2239,Z2239⟩,⟨Z3321,Z7467,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7677,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4950,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1605,(R (R Z5634 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u121 Z2538 121),Z7017,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z3822,Z295,Z295⟩,⟨(R u28 Z984 28),(R (R Z5102 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1898,Z5793,Z1898,Z1898⟩,⟨(R (R Z2740 u54 54) u61 61),Z7179,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4204 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5312,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z6776 u111 111),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z7299,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R (R Z4468 u32 32) u96 96),Z641,Z641⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨(R u76 Z2275 76),(R Z6898 u111 111),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7718,(R u65 Z63 65)⟩,⟨Z897,(R (R Z4983 u32 32) u96 96),Z897,Z897⟩,⟨Z1706,(R (R Z5651 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u116 Z2590 116),Z7046,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,(R Z5131 u100 100),Z1044,Z1044⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨Z2827,Z7218,Z2827,Z2827⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4319 u32 32) u96 96),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1205,(R (R Z5349 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z6813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7371,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,Z4551,Z680,Z680⟩,⟨(R u28 Z1409 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6923,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,(R Z7554 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R Z7784 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z5023,Z917,Z917⟩,⟨Z1773,(R Z5701 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2645 116),Z7089,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3927 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,(R (R Z5195 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z7247,Z2855,Z2855⟩⟩,⟨⟨Z535,(R (R (R Z4423 u32 32) u96 96) u100 100),Z535,Z535⟩,⟨(R Z1234 u96 96),Z5402,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2200,Z6850,Z2200,Z2200⟩,⟨Z3211,Z7433,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),Z4663,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1490,Z1490⟩,⟨Z2415,Z6946,Z2415,Z2415⟩,⟨Z3491,Z7604,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,Z7654,(R u1 Z16 1)⟩,⟨(R u76 Z802 76),Z4919,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1578 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6991,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R Z7827 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z967,Z5064,Z967,Z967⟩,⟨Z1829,Z5737,Z1829,Z1829⟩,⟨(R u116 Z2705 116),Z7153,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z386,(R (R Z4138 u32 32) u96 96),Z386,Z386⟩,⟨Z1129,Z5282,Z1129,Z1129⟩,⟨Z2048,Z6752,Z2048,Z2048⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7279,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4454 u32 32) u96 96),Z609,Z609⟩,⟨Z1322,(R (R Z5442 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2247,Z6885,Z2247,Z2247⟩,⟨Z3326,(R Z7471 u111 111),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,Z7698,(R u65 Z34 65)⟩,⟨Z864,Z4957,Z864,Z864⟩,⟨(R u1 Z1672 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7022,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3826,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 Z1000 116),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1903,Z5800,Z1903,Z1903⟩,⟨(R Z2745 u61 61),Z7191,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z440,(R (R Z4262 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5326,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z6794,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2963 121),Z7314,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,(R Z4484 u100 100),Z649,Z649⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6906,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3384,Z7508,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7723,(R u65 Z67 65)⟩,⟨Z904,(R (R Z4988 u32 32) u96 96),Z904,Z904⟩,⟨Z1735,(R Z5661 u100 100),Z1735,Z1735⟩,⟨Z2613,Z7056,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5160,Z1049,Z1049⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨Z2833,(R Z7224 u111 111),Z2833,Z2833⟩⟩,⟨⟨Z493,Z4344,Z493,Z493⟩,⟨Z1209,(R Z5356 u100 100),Z1209,Z1209⟩,⟨(R u106 Z2177 106),Z6818,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3048 121),Z7383,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨Z1458,(R (R Z5518 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6928,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3443,Z7567,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3725,(R Z7791 u111 111),(R Z162 u12 12)⟩,⟨Z938,Z5031,Z938,Z938⟩,⟨Z1788,(R Z5706 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2649 116),Z7107,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4070 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R Z5222 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z7260,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4433 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),Z7440,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2423,Z6962,Z2423,Z2423⟩,⟨Z3501,Z7608,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,Z7659,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4932,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1592,(R (R Z5626 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2505 u111 111) u128 128),Z7005,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z269,Z3792,(R Z7834 u111 111),Z269⟩,⟨Z971,Z5086,Z971,Z971⟩,⟨(R Z1839 u52 52),Z5747,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2714 116),Z7159,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4154,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,⟨Z2914,(R Z7284 u111 111),Z2914,Z2914⟩⟩,⟨⟨Z621,(R (R Z4459 u32 32) u96 96),Z621,Z621⟩,⟨(R u28 Z1343 28),Z5456,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6889,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3351,(R Z7476 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,Z7706,(R u1 Z38 1)⟩,⟨Z882,Z4962,Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7027,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1008,(R (R Z5120 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1919,Z5812,Z1919,Z1919⟩,⟨Z2764,Z7196,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z467 76),Z4286,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6802,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),(R Z7340 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4501 u100 100),Z653,Z653⟩,⟨(R Z1389 u92 92),Z5492,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2299 46),Z6911,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3390,Z7533,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7771,(R u65 Z71 65)⟩,⟨Z909,(R Z4994 u100 100),Z909,Z909⟩,⟨(R u106 Z1755 106),(R Z5682 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2634 u52 52),Z7062,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,Z5165,Z1058,Z1058⟩,⟨(R (R Z1974 u110 110) u118 118),Z5837,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2842,Z7232,Z2842,Z2842⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4371 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1221,Z5383,Z1221,Z1221⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6831,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7389 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4620,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5566,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,⟨Z3449,Z7581,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3750,Z7799,(R Z166 u12 12)⟩,⟨Z943,Z5035,Z943,Z943⟩,⟨Z1805,Z5722,Z1805,Z1805⟩,⟨Z2656,Z7117,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z343 7),Z4080,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5239 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6716,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z7265,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4438 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1271 121),Z5427,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6863,Z2219,Z2219⟩,⟨(R (R Z3259 u125 125) u128 128),Z7456,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4727,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5601 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2454,Z6973,Z2454,Z2454⟩,⟨Z3517,(R Z7615 u111 111),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,Z7623,(R u1 Z6 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z4907,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1569,(R (R Z5606 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2461,Z6981,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,Z7818,(R u7 (R u1 Z195 1) 7)⟩,⟨Z952,Z5042,Z952,Z952⟩,⟨Z1817,Z5728,Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z7127,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4104,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R (R Z5244 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,⟨Z2874,Z7271,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4443 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1280 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z6870,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3318,Z7463,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3583,Z7673,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4945,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1602 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2518 57),Z7012,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3809,(R Z7847 u111 111),Z291⟩,⟨(R u28 Z978 28),Z5094,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1894,Z5789,Z1894,Z1894⟩,⟨Z2719,(R Z7167 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),Z4184,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5297,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z6772,Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z7294,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R (R Z4464 u32 32) u96 96),Z632,Z632⟩,⟨(R u28 Z1350 28),Z5476,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u106 Z2271 106),Z6895,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7714,(R u1 Z43 1)⟩,⟨Z892,(R (R (R Z4979 u32 32) u96 96) u100 100),Z892,Z892⟩,⟨(R u65 Z1701 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7037,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3840,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R (R Z5125 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R Z2771 u125 125),Z7209,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4315,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1198,(R (R Z5346 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z6810,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z7365,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4524,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1396 28),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6919,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3422,(R Z7549 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R Z7779 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z914,Z5008,Z914,Z914⟩,⟨Z1765,(R Z5691 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2642 116),Z7075,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,Z5185,Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z5848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,Z7243,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z526 76),Z4416,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1231,Z5398,Z1231,Z1231⟩,⟨Z2194,Z6838,Z2194,Z2194⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7423,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4647,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1481 94),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2412,Z6942,Z2412,Z2412⟩,⟨Z3473,Z7599,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7636,(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z4914,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1575 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2472,Z6987,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7823,(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨Z1823,Z5732,Z1823,Z1823⟩,⟨(R u116 Z2699 116),Z7146,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1116 94),Z5262,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2042,Z6742,Z2042,Z2042⟩,⟨Z2878,(R Z7275 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4450 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1302 28),(R (R Z5439 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2240 u111 111),(R Z6875 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3322,Z7468,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7678,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4953 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R (R Z5635 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7018,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z3823,Z296,Z296⟩,⟨(R u28 Z987 28),Z5108,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1899,Z5794,Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u61 61),Z7182,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4208 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5314 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z6787,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),Z7300,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4471 u100 100),Z644,Z644⟩,⟨Z1379,Z5482,Z1379,Z1379⟩,⟨(R u76 Z2278 76),Z6900,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3376,(R Z7498 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7719,(R u65 Z64 65)⟩,⟨Z899,(R (R Z4984 u32 32) u96 96),Z899,Z899⟩,⟨Z1712,(R (R Z5652 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2596,Z7047,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R Z5134 u100 100),Z1046,Z1046⟩,⟨Z1937,Z5827,Z1937,Z1937⟩,⟨Z2828,Z7220,Z2828,Z2828⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R (R Z4320 u32 32) u96 96),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R Z1206 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z6814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7377,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u94 Z681 94),Z4591,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5515 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6924,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3428,Z7556,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,Z7786,(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z5027,Z924,Z924⟩,⟨Z1777,(R Z5702 u100 100),Z1777,Z1777⟩,⟨(R u116 Z2646 116),(R Z7092 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4052,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z7257,Z2856,Z2856⟩⟩,⟨⟨Z545,(R (R (R Z4424 u32 32) u96 96) u100 100),Z545,Z545⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨Z2206,Z6851,Z2206,Z2206⟩,⟨Z3228,Z7436,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2417,Z6952,Z2417,Z2417⟩,⟨Z3495,Z7605,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7655,(R u1 Z17 1)⟩,⟨(R Z808 u96 96),Z4921,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1579,(R (R Z5623 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R Z2502 u110 110) u111 111),Z7002,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z247,Z3786,Z7829,Z247⟩,⟨Z968,Z5069,Z968,Z968⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨(R u116 Z2707 116),Z7154,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z387,(R (R Z4139 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1132 7),Z5283,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7280 u111 111),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4455 u32 32) u96 96),Z611,Z611⟩,⟨(R u94 Z1331 94),(R Z5445 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2248,Z6886,Z2248,Z2248⟩,⟨Z3328,Z7473,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3608,Z7699,Z35⟩,⟨Z875,Z4958,Z875,Z875⟩,⟨(R u1 Z1674 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z7023,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1002,(R (R Z5116 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1905,Z5805,Z1905,Z1905⟩,⟨Z2757,Z7193,Z2757,Z2757⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4263 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5327 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7326,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z650,(R Z4487 u100 100),Z650,Z650⟩,⟨Z1386,Z5487,Z1386,Z1386⟩,⟨(R u76 Z2287 76),Z6908,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3385,Z7515,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7729,(R u65 Z68 65)⟩,⟨Z905,(R (R Z4989 u32 32) u96 96),Z905,Z905⟩,⟨(R u106 Z1743 106),(R Z5672 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2629,Z7059,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,Z5162,Z1053,Z1053⟩,⟨Z1963,Z5834,Z1963,Z1963⟩,⟨Z2834,Z7226,Z2834,Z2834⟩⟩,⟨⟨(R Z514 u12 12),Z4350,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1212,Z5366,Z1212,Z1212⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6823,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u121 Z3055 121),Z7384,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u94 Z690 94),Z4611,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1461,(R (R Z5519 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6929 u111 111),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3445,Z7571,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3726,Z7793,(R Z163 u12 12)⟩,⟨Z940,Z5032,Z940,Z940⟩,⟨Z1789,(R Z5707 u100 100),Z1789,Z1789⟩,⟨Z2651,Z7111,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4071 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5871,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z7261,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4434 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1265 121),Z5413,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,Z6857,Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),Z7443,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2425,Z6965,Z2425,Z2425⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7661,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,(R (R Z5627 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7006 u111 111),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z270,Z3801,Z7836,Z270⟩,⟨(R u28 Z972 28),Z5088,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1842 u52 52),Z5748,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z7160 u111 111),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨Z410,Z4162,Z410,Z410⟩,⟨(R u7 Z1141 7),Z5291,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z6760,Z2059,Z2059⟩,⟨(R u116 Z2923 116),Z7286,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z623,(R (R Z4460 u32 32) u96 96),Z623,Z623⟩,⟨(R u28 Z1346 28),Z5457,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6890,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3352,Z7478,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7707,(R u1 Z39 1)⟩,⟨Z885,Z4964,Z885,Z885⟩,⟨(R u65 Z1694 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z7028 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1009 116),(R (R Z5121 u32 32) u96 96),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1920,Z5816,Z1920,Z1920⟩,⟨(R (R Z2766 u118 118) u125 125),Z7197,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),Z4288,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1177,(R (R Z5341 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6805,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3021 57),Z7342,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R Z4502 u100 100),Z654,Z654⟩,⟨(R Z1390 u92 92),Z5493,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2310,Z6912,Z2310,Z2310⟩,⟨Z3410,Z7535,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z87,Z3666,Z7772,Z87⟩,⟨Z910,(R Z5000 u100 100),Z910,Z910⟩,⟨(R u106 Z1756 106),(R Z5683 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2635 u52 52),Z7064,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,Z5167,Z1060,Z1060⟩,⟨(R (R Z1975 u110 110) u118 118),Z5839,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2848,Z7237,Z2848,Z2848⟩⟩,⟨⟨Z519,(R (R Z4372 u32 32) u96 96),Z519,Z519⟩,⟨Z1224,Z5390,Z1224,Z1224⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6832,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7392 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,Z4624,Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),Z5570,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2406,Z6937,Z2406,Z2406⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3754,Z7802,(R u76 Z181 76)⟩,⟨Z945,Z5036,Z945,Z945⟩,⟨(R Z1813 u100 100),Z5723,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,Z7120,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5240 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6717,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z7266,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4439 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6864,Z2223,Z2223⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7457,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4732,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R Z5602 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u46 Z2455 46),Z6975,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3519,Z7618,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R Z7624 u111 111),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R Z4908 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1571,(R (R Z5607 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2463,Z6984,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,Z7819,(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,Z5043,Z954,Z954⟩,⟨Z1819,Z5729,Z1819,Z1819⟩,⟨(R u116 Z2694 116),Z7139,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4108,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1110 94),(R (R Z5245 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2033,Z6727,Z2033,Z2033⟩,⟨Z2875,Z7272,Z2875,Z2875⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4445 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1282,(R (R Z5436 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2237 u111 111),(R Z6871 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3319,Z7464,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z7674,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1603 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2521 57),Z7015,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z292,Z3818,(R Z7850 u111 111),Z292⟩,⟨(R u28 Z981 28),Z5097,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1895,Z5790,Z1895,Z1895⟩,⟨Z2735,Z7169,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),Z4187,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z6773,Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7295,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z635,(R (R Z4466 u32 32) u96 96),Z635,Z635⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6896,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3372,Z7492,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7715 u111 111),(R u1 Z44 1)⟩,⟨Z894,(R (R Z4980 u32 32) u96 96),Z894,Z894⟩,⟨(R u65 Z1703 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7042,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3841,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,(R (R Z5126 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1925,Z5822,Z1925,Z1925⟩,⟨Z2825,Z7215,Z2825,Z2825⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4316,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1203 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z6811,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7366,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4528,Z663,Z663⟩,⟨(R u28 Z1398 28),(R (R Z5510 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z7552,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,Z7782,(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5009,Z915,Z915⟩,⟨Z1768,(R Z5698 u100 100),Z1768,Z1768⟩,⟨(R u116 Z2643 116),Z7076,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3885,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1073,Z5188,Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z5850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2853,Z7244,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z529 76),Z4420,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1232 u96 96),Z5400,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,Z6848,Z2196,Z2196⟩,⟨(R u116 Z3105 116),Z7425,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4652,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1485,Z1485⟩,⟨Z2413,(R Z6943 u111 111),Z2413,Z2413⟩,⟨Z3475,Z7601,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7637,(R u1 Z14 1)⟩,⟨(R u76 Z795 76),Z4915,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1576 u32 32),(R (R Z5620 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2479 u64 64),Z6988,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,(R Z7824 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z964,Z5056,Z964,Z964⟩,⟨Z1825,Z5734,Z1825,Z1825⟩,⟨(R u116 Z2701 116),(R Z7149 u111 111),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4130,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1119 94),Z5277,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z6748,Z2044,Z2044⟩,⟨Z2888,Z7277,Z2888,Z2888⟩⟩,⟨⟨Z599,(R (R Z4451 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5440 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2241 u111 111),(R Z6878 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3324,Z7469,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R Z7679 u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4954 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7019 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z297,Z3824,Z297,Z297⟩,⟨Z997,Z5111,Z997,Z997⟩,⟨Z1900,Z5795,Z1900,Z1900⟩,⟨(R (R Z2743 u54 54) u61 61),Z7184,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5319,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2080,Z6789,Z2080,Z2080⟩,⟨(R u121 Z2961 121),Z7301,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R Z4472 u100 100),Z646,Z646⟩,⟨Z1381,Z5484,Z1381,Z1381⟩,⟨(R u106 Z2280 106),Z6901,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3378,Z7505,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7720 u111 111),(R u65 Z65 65)⟩,⟨Z902,(R (R Z4985 u32 32) u96 96),Z902,Z902⟩,⟨Z1715,(R Z5655 u100 100),Z1715,Z1715⟩,⟨(R u116 Z2602 116),Z7048,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1047,Z5141,Z1047,Z1047⟩,⟨Z1951,Z5830,Z1951,Z1951⟩,⟨Z2830,Z7221,Z2830,Z2830⟩⟩,⟨⟨(R u106 Z484 106),(R Z4322 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1207 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2164 106),(R Z6815 u111 111),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3046 121),Z7379,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u94 Z684 94),Z4592,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5516 u32 32) u96 96),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6925,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,Z7557,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7787,Z141⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨Z1782,(R Z5704 u100 100),Z1782,Z1782⟩,⟨(R u116 Z2647 116),Z7101,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4059,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5209 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5862,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z7258,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4427 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6852,Z2207,Z2207⟩,⟨Z3231,Z7437,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4671,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2418,Z6953,Z2418,Z2418⟩,⟨Z3498,Z7606,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7656,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4924 u32 32) u96 96),Z811,Z811⟩,⟨Z1590,(R (R Z5624 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7003,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z267,Z3787,(R Z7831 u111 111),Z267⟩,⟨Z969,Z5071,Z969,Z969⟩,⟨Z1833,Z5744,Z1833,Z1833⟩,⟨(R u116 Z2710 116),Z7157,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4140 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z6755,Z2053,Z2053⟩,⟨(R u116 Z2910 116),Z7282,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z615,(R (R Z4456 u32 32) u96 96),Z615,Z615⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5446 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,⟨Z3335,Z7474,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,Z7701,(R u1 Z36 1)⟩,⟨Z877,Z4959,Z877,Z877⟩,⟨(R u1 Z1675 1),(R (R Z5640 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),(R Z7024 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 Z1003 116),(R (R Z5118 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1911,Z5809,Z1911,Z1911⟩,⟨Z2758,Z7194,Z2758,Z2758⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4264 u32 32) u96 96),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1172 71),Z5332,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6799,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨Z651,(R Z4494 u100 100),Z651,Z651⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7769,(R u65 Z69 65)⟩,⟨Z906,(R (R Z4990 u32 32) u96 96),Z906,Z906⟩,⟨Z1744,(R Z5673 u100 100),Z1744,Z1744⟩,⟨Z2632,Z7060,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z3866,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,Z5163,Z1054,Z1054⟩,⟨(R (R Z1971 u110 110) u118 118),Z5835,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2836,Z7227,Z2836,Z2836⟩⟩,⟨⟨(R Z515 u12 12),Z4364,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1215,Z5370,Z1215,Z1215⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6825,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u121 Z3056 121),(R Z7385 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u94 Z692 94),Z4616,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1464,Z5562,Z1464,Z1464⟩,⟨Z2402,Z6931,Z2402,Z2402⟩,⟨Z3446,Z7572,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z164,Z3729,(R Z7795 u111 111),Z164⟩,⟨Z941,Z5033,Z941,Z941⟩,⟨Z1790,Z5717,Z1790,Z1790⟩,⟨Z2652,Z7112,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4072 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5236 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6713,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,(R Z7262 u111 111),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4435 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),Z5417,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,Z6858,Z2214,Z2214⟩,⟨Z3255,Z7454,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z739 71),Z4716,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5599 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2426,(R Z6968 u111 111),Z2426,Z2426⟩,⟨Z3505,Z7613,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7668,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4939 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R (R Z5628 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2507,Z7008,Z2507,Z2507⟩⟩,⟨⟨Z286,Z3803,(R Z7837 u111 111),Z286⟩,⟨Z973,(R (R Z5089 u32 32) u96 96),Z973,Z973⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7162,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4170,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5293,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z6761 u111 111),Z2064,Z2064⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7287 u111 111),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z625,(R (R Z4461 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1347 28),Z5463,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6892,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3353,Z7479,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7708,(R u1 Z40 1)⟩,⟨Z887,Z4965,Z887,Z887⟩,⟨(R u65 Z1695 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7031 u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3835,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u116 Z1012 116),(R (R Z5122 u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1921,Z5817,Z1921,Z1921⟩,⟨(R (R Z2767 u118 118) u125 125),Z7198,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4291,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1182,(R (R Z5343 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6806,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3022 57),Z7347,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4508 u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1391 u92 92),Z5497,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2339,Z6913,Z2339,Z2339⟩,⟨Z3412,Z7540,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,Z7776,(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z5003,Z911,Z911⟩,⟨Z1757,(R Z5684 u100 100),Z1757,Z1757⟩,⟨(R Z2637 u52 52),Z7070,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,Z5170,Z1064,Z1064⟩,⟨(R (R Z1976 u110 110) u118 118),Z5841,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2849,Z7240,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z522 76),(R Z4376 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1227,Z5395,Z1227,Z1227⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7396 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4628,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z5576,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2407,Z6938,Z2407,Z2407⟩,⟨Z3470,(R Z7585 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3756,Z7803,(R u76 Z184 76)⟩,⟨Z947,Z5038,Z947,Z947⟩,⟨(R Z1814 u100 100),Z5725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z7121,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R Z5241 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2869,Z7267,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4440 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7458 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z754 u111 111),Z4904,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1564,(R (R Z5603 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u46 Z2456 46),Z6976,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3521,Z7619,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40594 ok40594)
