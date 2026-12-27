import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s41044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 7453277323980437848090) (lf 57349)) (node (lf 6375612447) (lf 8634112140179386712092) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 8634103147273783115830) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779))) (node (node (lf 79791760605864921497911300) (lf 94567328481320) (lf 7010591500505180471332) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 125351037157416) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 139652607197256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 6125039685380314759180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 125353386082376) (lf 7674737344151785357360) (lf 3288473609)) (node (lf 11611234445) (lf 1117009267363840044) (lf 11611234445) (lf 11611234445)) (node (lf 5302214727) (lf 126458870415446) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 7453205263087864905748) (lf 3318163) (lf 3318163))) (node (node (lf 5972959255) (lf 123155771621404) (lf 5972959255) (lf 5972959255)) (node (lf 101717107957927) (lf 119852807929908) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 7453151213295266594824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3506477) (lf 7969687076654419230742) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335429) (lf 3359079) (lf 7969732118148251156512) (lf 1335429)) (node (lf 14966841503) (lf 100059182432296) (lf 14966841503) (lf 14966841503)) (node (lf 4228259873) (lf 1053944574500208698) (lf 4228259873) (lf 4228259873)) (node (lf 15369789637) (lf 7969849198544423469064) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 16643325963) (lf 7674737337554715590692) (lf 1155085)) (node (lf 22542605918217) (lf 136354743484456) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 8043735291414593568844) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452463) (lf 7305658327697637818380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 139652204494859) (lf 7453376419664914595896) (lf 1204243)) (node (lf 7449600047) (lf 136354475638828) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1144039664308224090) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 7010510426915794632724) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1035913683047710748) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 17047486516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 8191029983444245594120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7674674284960909033504) (lf 4630585349)) (node (lf 3422871587) (lf 1035927976698888232) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 136354475753530) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 6124985642184786214924) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 139649519812619) (lf 7453313359374526644262) (lf 6346382602072256233604)) (node (lf 58827831861283) (lf 139649519878188) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 8634112166567665778764) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7969930265536739541004) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 136354072715354) (lf 7674737351848366751806) (lf 29139004465171)) (node (lf 26941055115281) (lf 123157516566580) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 1117019166726733924) (lf 6107619411) (lf 6107619411)) (node (lf 3162395) (lf 8781442893991406600212) (lf 3162395) (lf 3162395))) (node (node (lf 120409073901723) (lf 123155771883548) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515702) (lf 954863182198407222) (lf 1515702) (lf 1515702)) (node (lf 1826911) (lf 8191075019440519381000) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7305766419586253045782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 774704900767711243) (lf 6789149506826970382372) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 128649974579240) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1026937269984591944) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 6272568601973985820684) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302667) (lf 123157516566539) (lf 7674674290458467172394) (lf 1302667)) (node (lf 8633913991695749628042) (lf 94563771940908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12248998395249496195084) (lf 139653010849876) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16711884985) (lf 6051225691885624573972) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838725143) (lf 136354877718539) (lf 5838725143) (lf 5838725143)) (node (lf 29140480991253) (lf 16643588148) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 6789032397843495747592) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 123155771998236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325083) (lf 8634031089679745056822) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621381278) (lf 6789149491433807593480) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490125) (lf 7010483408616565243930) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 7453313352777456877594) (lf 548869)) (node (lf 4228112407) (lf 1144042958682406940) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1117019163639726134) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772475619) (lf 8781442887394336833544) (lf 15772475619) (lf 15772475619))) (node (node (lf 9195012228) (lf 9060286504) (lf 7674674287159932289060) (lf 9195012228)) (node (lf 88859811120685952419553286) (lf 123159932780584) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126457193447558) (lf 16644833352) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943847) (lf 7305631306099873546252) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 128652189450312) (lf 8781623053369664536624) (lf 5436219409)) (node (lf 11611185293) (lf 1026915279752052780) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 1035953265466703958) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 8781370836397368541204) (lf 3514795) (lf 3514795))) (node (node (lf 2214764553) (lf 139648446038044) (lf 2214764553) (lf 2214764553)) (node (lf 135802505339063) (lf 128649974693940) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 8781316786604770230280) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 6789122477532624715798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3506535) (lf 7305658338692754096160) (lf 1597575)) (node (lf 123705863954589) (lf 5771788328) (lf 123705863954589) (lf 123705863954589)) (node (lf 466977) (lf 1144026468021010490) (lf 466977) (lf 466977)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674757) (lf 837764092583575563) (lf 7969930278730879074340) (lf 42334217674757)) (node (lf 31339370061861) (lf 136355146186792) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101460473106039078920) (lf 981896874993303628) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040730801) (lf 7969759128750899150860) (lf 16040730801) (lf 16040730801))) (node (node (lf 10134659219) (lf 126452897726550) (lf 8781541992974418231352) (lf 10134659219)) (node (lf 16040468655) (lf 1144039661221216300) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010252492816) (lf 1117021365078933594) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3260687) (lf 7674593213570546450452) (lf 3260687) (lf 3260687))) (node (node (lf 50029859659795) (lf 819740898920677404) (lf 50029859659795) (lf 50029859659795)) (node (lf 9076653868811560468630) (lf 139653278367796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 6789095448238279049224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 7969741119849947774998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 7969849211738563002400) (lf 2483200005)) (node (lf 12013838499) (lf 102259413696552) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1144040761672384570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 116553870114827) (lf 8781478932684030279718) (lf 7527046286980775231620)) (node (lf 96218878664867) (lf 819749695953223724) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314768067) (lf 139654621397068) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 6124994653782087483412) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465157) (lf 126458870685798) (lf 8191327250706466537534) (lf 29139004465157)) (node (lf 97318457409680) (lf 102259413696564) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 139654621593700) (lf 14295916739) (lf 14295916739)) (node (lf 3293467) (lf 7674674278363839266836) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539944263818) (lf 139648446300188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644513974) (lf 1053942375476953142) (lf 16644513974) (lf 16644513974)) (node (lf 12913148743045081579550) (lf 6493992579054663139336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408201) (lf 7969876227838769135638) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 7453232293481722200100) (lf 319495)) (node (lf 125905692565637) (lf 1026932871938015272) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 139652204494920) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962059) (lf 7969669056758351577100) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 139650190983179) (lf 7453313364872084783152) (lf 1433735)) (node (lf 24741897609229) (lf 1035922479140896812) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1144039663905570900) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310257855) (lf 7231817312605183361044) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100615985488019) (lf 136355146424426) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 1035940071326974004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118761551708356) (lf 7969624018563054534664) (lf 118761551708356) (lf 118761551708356)) (node (lf 3375401) (lf 7674755343157132083220) (lf 3375401) (lf 3375401))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 1035927976699150390) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025113761) (lf 7453232278088559411208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244369) (lf 7969714100451206758426) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 7969885237237047148570) (lf 548875)) (node (lf 10805829783) (lf 94562832187432) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 139654621216822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 7453313342881852227592) (lf 15772442787) (lf 15772442787))) (node (node (lf 106507) (lf 119855827861544) (lf 7305766427282834440228) (lf 106507)) (node (lf 127005875298467) (lf 136354072313896) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 136354743484488) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 6272631652368769122316) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 112159246434380) (lf 7969849224932702535736) (lf 14026940557)) (node (lf 3288719399) (lf 1008926174841880620) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 136355146186838) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 6789140490831622602772) (lf 3227913) (lf 3227913))) (node (node (lf 5972860937) (lf 1008900885000323100) (lf 5972860937) (lf 5972860937)) (node (lf 105015642841255) (lf 1026940568519524404) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 6124994647185017716744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391797) (lf 7969714098252183502870) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3457387) (lf 6789194540624220913696) (lf 1335443)) (node (lf 123156108132508) (lf 126450682724392) (lf 123156108132508) (lf 123156108132508)) (node (lf 4765294659) (lf 981886979388653626) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7969903241739952013320) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 94563771711499) (lf 7010555472807673069606) (lf 81000834017446539126980612)) (node (lf 10920724719606218145828) (lf 94562832252972) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829979623499) (lf 1117012568046256204) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7231952416195958210572) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 16643702795) (lf 7969930289725995352120) (lf 10403111059)) (node (lf 12819226791) (lf 1117021361991925804) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 136354744500324) (lf 15101206733) (lf 15101206733)) (node (lf 3211543) (lf 6789167512429386874900) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1116992773615435804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825655861) (lf 136355146186804) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 6125039683181291503624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 7969786155846221561878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8191237162221244547104) (lf 11074084997)) (node (lf 15235080355) (lf 139650459451432) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 112155958018120) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 7674512144379207122956) (lf 1892581) (lf 1892581))) (node (node (lf 647199) (lf 125351036878859) (lf 7453376409769309945894) (lf 647199)) (node (lf 102816082649251) (lf 1116992774689177644) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058123378647646346) (lf 136353669627988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130791) (lf 7010438369321756573716) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 16644833419) (lf 7969930296323065118788) (lf 85771907383428)) (node (lf 3557187603) (lf 112155286896692) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 139654621642858) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3473693) (lf 7969849205141493235732) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 1144026466007744540) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8412634131997808754742) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 7305649318299359805448) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195211) (lf 8191246163922941165590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 1026906483658555403) (lf 7305676355290286866468) (lf 1368199)) (node (lf 125355399856260) (lf 116554004594728) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964839556) (lf 128649974693960) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130857656139978) (lf 6789095450437302304780) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 102260353220619) (lf 7231979457584931782704) (lf 1695919)) (node (lf 1351106279510458380) (lf 8486421102795223040044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362968260748) (lf 1117021364676280404) (lf 114362968260748) (lf 114362968260748)) (node (lf 140204243140798) (lf 6051252713483388846100) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100066162565254) (lf 17047683083) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638441930775) (lf 116554004594740) (lf 34638441930775) (lf 34638441930775)) (node (lf 118761551593620) (lf 5903624711100845686792) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195179) (lf 8781587009179482718228) (lf 3195179) (lf 3195179))) (node (node (lf 10805813397) (lf 1035951070067343388) (lf 10805813397) (lf 10805813397)) (node (lf 855786745484361882) (lf 8412697182392592056374) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709957996704) (lf 6494019600652427411464) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424597) (lf 6789149501329412243482) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 1035922479140667432) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 981886979388538938) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 195719848542244) (lf 8781478916191355863048) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155211) (lf 126452897726504) (lf 7674728330355460833316) (lf 1155211)) (node (lf 1035927981531652230) (lf 128657893703720) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 139653412601928) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994831) (lf 7453223273088327909388) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 116554004594699) (lf 7674728341350577111096) (lf 11879587985)) (node (lf 4228243499) (lf 1144034163662995500) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1035951074228093018) (lf 16040714443) (lf 16040714443)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149))) (node (node (lf 5973155873) (lf 85766739230748) (lf 5973155873) (lf 5973155873)) (node (lf 135802505322663) (lf 125359358771252) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644776148) (lf 7231799291609604079624) (lf 16644776148) (lf 16644776148)) (node (lf 3522869) (lf 6493992586751244533782) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3260783) (lf 7010591498306157215776) (lf 1089541)) (node (lf 1335331) (lf 100060390408232) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1117012566838296634) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 5534689831825006821388) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 1035922479140667403) (lf 8781442903887011250214) (lf 112711552868493)) (node (lf 32438747504683) (lf 981879282806980652) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 139653010784332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7969822179145682452492) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 123159933182042) (lf 8781623057767711047736) (lf 14161240211)) (node (lf 1450033) (lf 100060390408244) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 139653413601382) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326231) (lf 7231916391796985692180) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 1116994972638724124) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 1008908583326662710) (lf 3825639465) (lf 3825639465)) (node (lf 122060489244826) (lf 7231844327605877866504) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227973) (lf 7305739397988488773654) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8781541979780278698016) (lf 13221601413)) (node (lf 1351717) (lf 119852807815208) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 139651667558472) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644882660) (lf 5682272791614206427148) (lf 16644882660) (lf 16644882660))) (node (node (lf 1187975) (lf 16644104244) (lf 6789194546121779052586) (lf 1187975)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1026943874570682452) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 7674521155976508391444) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 136354743771236) (lf 7969930297422576746566) (lf 954848892909928580)) (node (lf 12282388627) (lf 15032975412) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 6051162634893771505672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941))) (node (node (lf 10477894764999764770828) (lf 8486457122796149047324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814563866) (lf 954863182332723254) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479630) (lf 8191093033839028895752) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3342667) (lf 6051252716781923729434) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899020805) (lf 136349911965724) (lf 7305703376888051138596) (lf 4899020805)) (node (lf 56627600613411) (lf 136353669611560) (lf 56627600613411) (lf 56627600613411)) (node (lf 56630687899719) (lf 1026940568519524424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 7674539165976971395084) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 136351925231674) (lf 7305793455477668479024) (lf 2214731789)) (node (lf 11879686315) (lf 1008922876306948140) (lf 11879686315) (lf 11879686315)) (node (lf 5436465227) (lf 1026940568519524438) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 6789122476433113088020) (lf 3187075) (lf 3187075))) (node (node (lf 3825393685) (lf 918820090991149084) (lf 3825393685) (lf 3825393685)) (node (lf 65425170161703) (lf 1035944469373550644) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 6789068426640514777096) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326251) (lf 6272586621870053474326) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 12483657884) (lf 1026943872557416502) (lf 12483657884) (lf 12483657884)) (node (lf 7181475939) (lf 7969759126551875895304) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 7453250302382673575962) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 7010591495007622332442) (lf 90117)) (node (lf 2080595991) (lf 1117019161894895644) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1117018064128081974) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 7453277314084833198088) (lf 15772459235) (lf 15772459235))) (node (node (lf 79174032212100) (lf 9060122664) (lf 7231952429390097743908) (lf 79174032212100)) (node (lf 88858040197222780681601030) (lf 126450683002920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 125359358771272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1648378493627121710) (lf 6272613637970259607564) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5435957257) (lf 125353654517832) (lf 7969885249331675054128) (lf 5435957257)) (node (lf 11879686309) (lf 1144030865128063020) (lf 11879686309) (lf 11879686309)) (node (lf 6375989323) (lf 128657893703766) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 7674566191972782178324) (lf 3326211) (lf 3326211))) (node (node (lf 3825393673) (lf 1026906483658653724) (lf 3825393673) (lf 3825393673)) (node (lf 101717107957911) (lf 15033090100) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 7674512142180183867400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597573) (lf 3408231) (lf 8191093047033168429088) (lf 1597573)) (node (lf 1318945) (lf 102258474123304) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 136351924682810) (lf 516145) (lf 516145)) (node (lf 15369789605) (lf 8191210127429340741640) (lf 15369789605) (lf 15369789605))) (node (node (lf 24740957921293) (lf 16644137000) (lf 7969885242734605287460) (lf 24740957921293)) (node (lf 31339370061863) (lf 139653278367784) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101460473106039095364) (lf 8412670172889455689804) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9372022478413690945710) (lf 7969741114352389636108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 119855827861590) (lf 7674737348549831868472) (lf 1543675923)) (node (lf 11879702699) (lf 139653010522156) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 8634112174264247173210) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162383) (lf 7231871355800711905300) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 1053928081825628188) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1035953265466703924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 8781325793804024987656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391803) (lf 6494001593950499291158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 7969822190140798730272) (lf 1409392645)) (node (lf 6644097059) (lf 1053942375476805672) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1117018064396517434) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 6272559594774731063308) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 9060286516) (lf 7674674288259443916838) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 819749695013699628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 1117019165116121164) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 8781623033578455236620) (lf 1728691) (lf 1728691))) (node (node (lf 3557007381) (lf 139652607197195) (lf 7969885257028256448574) (lf 3557007381)) (node (lf 11215841098488869093392) (lf 1026920777309929524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1144040764490956900) (lf 6107586627) (lf 6107586627)) (node (lf 3195163) (lf 7010591491709087449108) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 1026906483658915868) (lf 120409073868947) (lf 120409073868947)) (node (lf 16644513974) (lf 100061330079798) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938767) (lf 8781370829800298774536) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 7969849206241004863510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 85765396856843) (lf 7010510435711887654948) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 16643588136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 1035944469373550664) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 6493929530858903093260) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433739) (lf 1053942377423388726) (lf 7010591507102250238000) (lf 1433739)) (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 8486529211176512684116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905708208312) (lf 6125012668180596998164) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5838921751) (lf 136354878021734) (lf 5838921751) (lf 5838921751)) (node (lf 1387139475112869924) (lf 17046241332) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307530389) (lf 7010393326728413020168) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260711) (lf 7969885233938512265236) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 136349911531548) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824107) (lf 1117009268034928694) (lf 12550824107) (lf 12550824107)) (node (lf 1144036915530023070) (lf 7010510420318724866056) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3539277) (lf 7231844337501482516506) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 7674674281662374150170) (lf 548871)) (node (lf 6375596055) (lf 139654621003804) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 1144040761403949110) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007363) (lf 7010591485112017682440) (lf 15504007363) (lf 15504007363))) (node (node (lf 9664798854) (lf 4832165899) (lf 7969822192339821985828) (lf 9664798854)) (node (lf 88859811120685952352403462) (lf 1026940568519524392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250566) (lf 17047486536) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114718443) (lf 7674566187574735667212) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731940489) (lf 16643588103) (lf 7231979461982978293816) (lf 9731940489)) (node (lf 792728653582860428) (lf 1035922479141011500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 136354743484502) (lf 7449862223) (lf 7449862223)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707))) (node (node (lf 3825475605) (lf 774704901304713244) (lf 3825475605) (lf 3825475605)) (node (lf 101717107859607) (lf 16643702836) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 5682272789415183171592) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 7010483406417541988374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3359083) (lf 7969741125347505913888) (lf 1204363)) (node (lf 123705863938193) (lf 119852807651368) (lf 123705863938193) (lf 123705863938193)) (node (lf 401441) (lf 1008922877246472250) (lf 401441) (lf 401441)) (node (lf 61029808365607) (lf 7969876220142187741192) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 94567060275244) (lf 6494019617145101828134) (lf 42334217805837)) (node (lf 26940786647049) (lf 139653681070120) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1035940071327055948) (lf 1663051) (lf 1663051)) (node (lf 1712305) (lf 6789194529629104635916) (lf 1712305) (lf 1712305))) (node (node (lf 10403094675) (lf 126450683002891) (lf 7674755362948341383224) (lf 10403094675)) (node (lf 11745452199) (lf 8634112148975479734316) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 139654621511770) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293455) (lf 7969741118750436147220) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1008906382558543900) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 1053968763756265524) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 7674539163777948139528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 6494019608349008805910) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 15235063971) (lf 102260353220648) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1117021362931449914) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 9060401204) (lf 7969849215037097885734) (lf 253969)) (node (lf 129204361732267) (lf 1008906383632285740) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 123159530094676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 6272568606372032331796) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 126458870415371) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 1466419) (lf 123157785034804) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1117021365884239974) (lf 14295916691) (lf 14295916691)) (node (lf 3326235) (lf 7969822183543728963604) (lf 3326235) (lf 3326235))) (node (node (lf 8043618171440365453450) (lf 7822338307344378200092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2031801) (lf 136351656247350) (lf 2031801) (lf 2031801)) (node (lf 123710025195727) (lf 6789140484234552836104) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457353) (lf 8191237156723686408214) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 85767678558219) (lf 7969741127546529169444) (lf 581639)) (node (lf 94569074278532) (lf 1035940071326973992) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026932878448541828) (lf 119852807929928) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411962027) (lf 6051225687487578062860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 102259413696523) (lf 7674674293757002055728) (lf 1695879)) (node (lf 26941055082509) (lf 1053936877918814252) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8634112170965712289876) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773386943) (lf 7305604288900155785236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 819742003734659206) (lf 136355146186763) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1387139475112755220) (lf 1053954470104891444) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 118761551708308) (lf 8781280757807751200776) (lf 118761551708308) (lf 118761551708308)) (node (lf 3408169) (lf 8781559987581718446100) (lf 3408169) (lf 3408169))) (node (node (lf 10537361557) (lf 1117012564825030684) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 1053942375477067830) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 7674593206973476683784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342673) (lf 6789140494130157486106) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7969903251635556663322) (lf 286739)) (node (lf 12819112095) (lf 94563771711528) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298414) (lf 918836583665827898) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8634112179769926238370) (lf 7674674271766769500168) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 221195) (lf 15033491496) (lf 7969849213937586257956) (lf 221195)) (node (lf 819750800901554310) (lf 139652607197224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 139653278367816) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 6493992581253686394892) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715081) (lf 1035940071326973963) (lf 8781505964177399201848) (lf 10805715081)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 139653681070166) (lf 16040730831) (lf 16040730831)) (node (lf 3293449) (lf 7010501419716539875348) (lf 3293449) (lf 3293449))) (node (node (lf 5973155861) (lf 8412490002516081475612) (lf 5973155861) (lf 5973155861)) (node (lf 105015642841239) (lf 1035947767908483124) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 6493929528659879837704) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424565) (lf 8191075027137100775446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3539307) (lf 7010555469509138186272) (lf 1597587)) (node (lf 1008894837821505680) (lf 128649974415400) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033730115) (lf 123157785264186) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 7969930263337716285448) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 981879282806915083) (lf 7305703377987562766374) (lf 81000834017453136398098442)) (node (lf 10920724715757726105608) (lf 918828887084269612) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99739700883462732043010058) (lf 1144034165810479180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 7305739392490930634764) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 16644137046) (lf 8191291218610912624696) (lf 12013723795)) (node (lf 16040452263) (lf 1144042959756148780) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 139653279383652) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 7231889370199221420052) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 837755297430192156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825655849) (lf 139653681070132) (lf 3825655849) (lf 3825655849)) (node (lf 122610245001371) (lf 6493974564656153624584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 8781442895090918227990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7674737335355692335136) (lf 13221568645)) (node (lf 12013887651) (lf 112155286896680) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 1026932871938015304) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999717) (lf 7969660049559096819724) (lf 16711999717) (lf 16711999717))) (node (node (lf 647215) (lf 126450682724363) (lf 7674737338654227218470) (lf 647215)) (node (lf 129204361715875) (lf 1144014372453400620) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 8412697198885266473044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 7231799298206673846292) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 17047486471) (lf 8191291225207982391364) (lf 954848892909928580)) (node (lf 3959873587) (lf 116553870278708) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 7305793440084505690132) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 8043735265026314502172) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8633995060882726027318) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 7453223270889304653832) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244363) (lf 7969930271034297679894) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 1035913683047514123) (lf 7969759141945038684196) (lf 1630343)) (node (lf 1026915284114751620) (lf 981901273039798312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 16643702856) (lf 1630279) (lf 1630279)) (node (lf 130857656139946) (lf 7231817308207136849932) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 7305766433879904206896) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 1117004869317263404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713499443340) (lf 1144042962440503380) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203706269886) (lf 6125039689778361270292) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 819742003734659206) (lf 774704900767809564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 981901273039798324) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 6051198663690790535176) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 8191327227616722354196) (lf 3244331) (lf 3244331))) (node (node (lf 10805813389) (lf 1053965468576858140) (lf 10805813389) (lf 10805813389)) (node (lf 1532077) (lf 8634058111277509328950) (lf 1532077) (lf 1532077)) (node (lf 123709555343520) (lf 6789167505832317108232) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473749) (lf 6494019610548032061466) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 7231862355198526914592) (lf 1106053)) (node (lf 14966579355) (lf 1053936877918584872) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 123157785149498) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1603336999258325028) (lf 7231979435594699227144) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 126453166161960) (lf 7969876235535350530084) (lf 1269899)) (node (lf 8486322024707295297670) (lf 16644833320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 136355146186824) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485263) (lf 7969732107153134878732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071633) (lf 981901273039798283) (lf 7969876246530466807864) (lf 14027071633)) (node (lf 7449468971) (lf 1026943871886327852) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1053965472737607770) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 6272640663966070390804) (lf 3244301) (lf 3244301))) (node (node (lf 5973155849) (lf 981870486713958428) (lf 5973155849) (lf 5973155849)) (node (lf 135802505322647) (lf 126458870415412) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644833497) (lf 7305586267904576503816) (lf 16644833497) (lf 16644833497)) (node (lf 3359031) (lf 6789140491931134230550) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7231952427191074488352) (lf 872488965)) (node (lf 2617548835) (lf 981884780365135912) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1144034164602519610) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 5682263784414951669772) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 1053936879865249836) (lf 7010591501604692099110) (lf 112710479093893)) (node (lf 32438613270563) (lf 123156845461548) (lf 32438613270563) (lf 32438613270563)) (node (lf 113813212455107) (lf 8486529206778466173004) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 7969849200743446724620) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1026940571136852058) (lf 7305793463174249873470) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 918834384642424884) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 136355147153514) (lf 1728595) (lf 1728595)) (node (lf 3408153) (lf 7305703368091958116372) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 954848888547246108) (lf 120407060603027) (lf 120407060603027)) (node (lf 466997) (lf 1116994974383554614) (lf 466997) (lf 466997)) (node (lf 122060489179290) (lf 7305631303900850290696) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342661) (lf 7674674279463350894614) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 9060024331) (lf 7969930276531855818784) (lf 11074183301)) (node (lf 29140078370853) (lf 15032975400) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 116554004594760) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 5903633720499123699724) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 16643424267) (lf 7969786166841337839658) (lf 1302673)) (node (lf 8633859947400709554314) (lf 1116994973712465964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1035951073825439828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144050661371723958) (lf 7969669061156398088212) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116558702747780) (lf 136354743484427) (lf 8191291226307494019142) (lf 116558702747780)) (node (lf 12550824099) (lf 125351037042740) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 6124949611188743929864) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3309861) (lf 8191237155624174780436) (lf 3309861) (lf 3309861))) (node (node (lf 1279039888305635348) (lf 8634031075386093895708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 1008922876978036790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 8781388844198808289288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375437) (lf 6125039693076896153626) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751602697) (lf 139648445939723) (lf 7453277329477995986980) (lf 2751602697)) (node (lf 30239724216359) (lf 139652204494888) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883331) (lf 1035947767908483144) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 7969687071156861091852) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 139650459451403) (lf 7674728336952530599984) (lf 3288473613)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 136354072313942) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 7010483405318030360596) (lf 3195139) (lf 3195139))) (node (node (lf 5972877333) (lf 954848888546983964) (lf 5972877333) (lf 5972877333)) (node (lf 93696104730989123407855654) (lf 1053958868151468084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 7010429355525432049672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375405) (lf 6789095455934860443670) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 8634103132980131954716) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1053965470321688630) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 6789194527430081380360) (lf 7181492323) (lf 7181492323)) (node (lf 3408215) (lf 7674611231267590848538) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7231952423892539605018) (lf 155653)) (node (lf 4228112411) (lf 1144040759659118620) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1144039661892304950) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7674638242969750470664) (lf 15369789635) (lf 15369789635))) (node (node (lf 79174032212100) (lf 3489988619) (lf 7305739405685070168100) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 16643702824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263053914246) (lf 126458870415432) (lf 113263053914246) (lf 113263053914246)) (node (lf 1648378493358686254) (lf 6789122472035066576908) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288604689) (lf 126452897726536) (lf 8781541988576371720240) (lf 3288604689)) (node (lf 97318390243469) (lf 981879282807259180) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 16644833366) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 5972877321) (lf 1035913683047612444) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091751) (lf 125351037157428) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178801) (lf 6125039690877872898070) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3424615) (lf 6494001599448057430048) (lf 1204359)) (node (lf 2214846493) (lf 4832264232) (lf 2214846493) (lf 2214846493)) (node (lf 516129) (lf 139650459566138) (lf 516129) (lf 516129)) (node (lf 15369543845) (lf 8781505937789120135176) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 17046790184) (lf 8191246171619522560036) (lf 42333143965709)) (node (lf 26940786663433) (lf 136354877718568) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101424440460528091144) (lf 8486457149184428113996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1958097) (lf 6789167508031340363788) (lf 1958097) (lf 1958097))) (node (node (lf 1812111379) (lf 15033491542) (lf 7969885253729721565240) (lf 1812111379)) (node (lf 11879702695) (lf 8486529189186280128556) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 1117019166055645274) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211535) (lf 7305658332095684329492) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 136349911253020) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 1053967664244621364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 5903651732698609958920) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440955) (lf 6789149499130388987926) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 8191183119025716002848) (lf 2483134469)) (node (lf 11208532131) (lf 136351656099880) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1144039662160740410) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 4832264203) (lf 7969822193439333613606) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1117021364139409484) (lf 129207314784459) (lf 129207314784459)) (node (lf 135255098540210) (lf 5903633724897170210836) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704491029) (lf 139652607598682) (lf 8781541996272953114686) (lf 5704491029)) (node (lf 11879702701) (lf 1053942375476805684) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 1117021365750022244) (lf 6107586579) (lf 6107586579)) (node (lf 3244315) (lf 7231952420594004721684) (lf 3244315) (lf 3244315))) (node (node (lf 6862900449933387776138) (lf 1035913683047874588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16644513974) (lf 123157516714038) (lf 16644513974) (lf 16644513974)) (node (lf 12913148743045081579550) (lf 6125057697579801018376) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 7231871364596804927524) (lf 73735)) (node (lf 88255274378863047984037892) (lf 17046241320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 1053958868151468104) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 6789077436038792790028) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695883) (lf 1053942377691824182) (lf 7231952435987167510576) (lf 1695883)) (node (lf 26941055131685) (lf 123156845625388) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 8634103163766457532500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204310388959) (lf 6493947549655459119124) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 139653412601867) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112869908) (lf 954875276826345524) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 139648446414876) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550824091) (lf 1144030865799151670) (lf 12550824091) (lf 12550824091)) (node (lf 123710025179345) (lf 7231871349203642138632) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178833) (lf 7305631313796454940698) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 7969822186842263846938) (lf 155659)) (node (lf 6375858207) (lf 819749693805658152) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 1117021362663014454) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 7231952413996934955016) (lf 15504007331) (lf 15504007331))) (node (node (lf 9664798852) (lf 116553870016523) (lf 8191183121224739258404) (lf 9664798852)) (node (lf 100617059360931) (lf 1035947767908483112) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035941177349128326) (lf 1035953265466703944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 7969714092754625363980) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 16644104264) (lf 7305766438277950718008) (lf 10805715085)) (node (lf 1433647) (lf 136350985273388) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 136354877718614) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 5972959253) (lf 774704902646890524) (lf 5972959253) (lf 5972959253)) (node (lf 135802102669479) (lf 17046356020) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 5903633718300100444168) (lf 5973401673) (lf 5973401673)) (node (lf 3326257) (lf 7305631311597431685142) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3391851) (lf 6789167519026456641568) (lf 1335435)) (node (lf 88521290514576) (lf 15032811560) (lf 88521290514576) (lf 88521290514576)) (node (lf 1441185969377509408) (lf 8412670162993851039802) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 56631493189671) (lf 7674737322161552801800) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 954857684640038923) (lf 6789167522324991524902) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 17047683112) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081294923) (lf 136353132757068) (lf 50033081294923) (lf 50033081294923)) (node (lf 15973613744) (lf 7969786150348663422988) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013707411) (lf 126453166162006) (lf 7969903268128231079992) (lf 12013707411)) (node (lf 12819226795) (lf 1117019162968637484) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 1035953273654001764) (lf 14027448525) (lf 14027448525)) (node (lf 3326223) (lf 8781397857995132813332) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 8412535038512355262492) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655861) (lf 136354877718580) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287405265141786) (lf 7969687068957837836296) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277119) (lf 6789194535126662774806) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 11476983971) (lf 981886979388424232) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 139654621249594) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 119852807651339) (lf 7305793449980110340134) (lf 647185)) (node (lf 129204227498147) (lf 8412535047308448284716) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 1026937269984608340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 6493929535256949604372) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 16644833415) (lf 7969885260326791331908) (lf 117108525670547)) (node (lf 3691421747) (lf 1035930175722176564) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1144042963648462950) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 7231979442191768993812) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539877081226) (lf 8633995046589074866204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 139650191130678) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 7010501413119470108680) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490121) (lf 7674737329858134196246) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 6789167521225479897124) (lf 1122439)) (node (lf 125355869642914) (lf 136353132675112) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026937276495052932) (lf 15033090120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 102263910105146) (lf 7969822198936891752496) (lf 1433759)) (node (lf 11068262641749675245580) (lf 136350985158700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1117019165652992084) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204243271902) (lf 7674539170375017906196) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86871553228934) (lf 136355146457194) (lf 86871553228934) (lf 86871553228934)) (node (lf 1499191) (lf 136353132675124) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 5534689829625983565832) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3457321) (lf 7969930269934786052116) (lf 3457321) (lf 3457321))) (node (node (lf 10537361549) (lf 1144034162589253660) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 136351656362038) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062288) (lf 7969741112153366380552) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375445) (lf 7453223280784909303834) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 6125057710773940551712) (lf 548883)) (node (lf 14966595743) (lf 981879282806915112) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196298398) (lf 954865381221662778) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876069) (lf 7969822176946659196936) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 15032713227) (lf 7305793448880598712356) (lf 352267)) (node (lf 1035923583015338118) (lf 125359358771240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 1053968763756265544) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718383) (lf 6789140486433576091660) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456905) (lf 136353132675079) (lf 7305793459875714990136) (lf 11879456905)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 17047683158) (lf 13893198023) (lf 13893198023)) (node (lf 3326217) (lf 7231862348601457147924) (lf 3326217) (lf 3326217))) (node (node (lf 3825475593) (lf 8633850931400998748188) (lf 3825475593) (lf 3825475593)) (node (lf 100617327796375) (lf 136354072313908) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034163412) (lf 6789077433839769534472) (lf 15034163412) (lf 15034163412)) (node (lf 3473717) (lf 6125057705276382412822) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3162479) (lf 7305703374689027883040) (lf 1597603)) (node (lf 123156108132496) (lf 16643424296) (lf 123156108132496) (lf 123156108132496)) (node (lf 5033746499) (lf 136351924797498) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 8191327221019652587528) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112709673787525) (lf 123156845395979) (lf 7453277330577507614758) (lf 112709673787525)) (node (lf 10920724719606218129416) (lf 954857684640104492) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99740291179273090748661770) (lf 1035951073288568908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 7453313345080875483148) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 17046355979) (lf 8781587028970692018232) (lf 14161207443)) (node (lf 16040583343) (lf 139654621134892) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1053968771675144294) (lf 14027432081) (lf 14027432081)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1008908581581832220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466999) (lf 17047683124) (lf 466999) (lf 466999)) (node (lf 120410684874907) (lf 6789122469836043321352) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7010591492808599076886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7969885240535582031904) (lf 10000375941)) (node (lf 15235113123) (lf 116553870278696) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 1035940071326974024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040039) (lf 8191020978444014092300) (lf 2040039) (lf 2040039))) (node (node (lf 81605370723245044590002182) (lf 128651921014836) (lf 7969885243834116915238) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 837764093523214380) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1117012568583127124) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 7305586274501646270484) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558702747794) (lf 17047486475) (lf 7969903275824812474438) (lf 116558702747794)) (node (lf 12550856883) (lf 5771952180) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 5682227753418909384712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522845) (lf 7453367392674450538516) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1008922875233206300) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 1117004869988352054) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699612367) (lf 7674584199774221926408) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260747) (lf 8191327228716233981974) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 136349911932956) (lf 6789194542823244169252) (lf 1122313)) (node (lf 125355869642884) (lf 123159530078248) (lf 125355869642884) (lf 125355869642884)) (node (lf 47833655337027) (lf 17046356040) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857655943338) (lf 7305604284502109274124) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 1035930175722176523) (lf 7674701315354766327856) (lf 1187857)) (node (lf 1351106279510409228) (lf 1144026467081486380) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114362968211596) (lf 139654621462612) (lf 114362968211596) (lf 114362968211596)) (node (lf 1148553160883421374) (lf 6272613642368306118676) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214780949) (lf 85765396955164) (lf 2214780949) (lf 2214780949)) (node (lf 34638307680295) (lf 123159530078260) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260715) (lf 5903651740395191353366) (lf 3260715) (lf 3260715))) (node (node (lf 10537312397) (lf 136354475507740) (lf 10537312397) (lf 10537312397)) (node (lf 1532061) (lf 1117012566569861174) (lf 1532061) (lf 1532061)) (node (lf 1859683) (lf 7010528434717234380808) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 6789167515727921758234) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 7305649331493499338784) (lf 1138821)) (node (lf 12819095703) (lf 136350984929320) (lf 12819095703) (lf 12819095703)) (node (lf 4228325425) (lf 1026922976333332538) (lf 4228325425) (lf 4228325425)) (node (lf 1603336999258325028) (lf 7305766411889671651336) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 128652189450280) (lf 8191237164420267802660) (lf 1400971)) (node (lf 26940786663461) (lf 17047486504) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 139653681070152) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 8781388846397831544844) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027202705) (lf 123159530528852) (lf 8191237175415384080440) (lf 14027202705)) (node (lf 4228243495) (lf 1035951071141085228) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 136354476015706) (lf 16040714439) (lf 16040714439)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685))) (node (node (lf 10330573028833030750228) (lf 123155771719708) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 135801968320663) (lf 128657893703732) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007636) (lf 7674521149379438624776) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408183) (lf 7010501420816051503126) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7305739403486046912544) (lf 1409359877)) (node (lf 2885984291) (lf 123157516566568) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1026943872825851962) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 5903624713299868942348) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 136350984929291) (lf 7231952430489609371686) (lf 112711552835717)) (node (lf 58827831877675) (lf 1053936877918650412) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1117018065604477004) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 7305793435686459179020) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1035947767908483083) (lf 7674728344649111994430) (lf 1220629)) (node (lf 3288719405) (lf 954863182198259764) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 139653682036842) (lf 5839167571) (lf 5839167571)) (node (lf 3490073) (lf 7674638249566820237332) (lf 3490073) (lf 3490073))) (node (node (lf 120409073885339) (lf 85767678918684) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639465) (lf 1144016572147777590) (lf 3825639465) (lf 3825639465)) (node (lf 120410617757850) (lf 7674566185375712411656) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162439) (lf 7969822184643240591382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 112159246352395) (lf 8781623044573571514400) (lf 13221666949)) (node (lf 55528357437477) (lf 125351037042728) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 981901273039798344) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 6051207673089068548108) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 16644137012) (lf 7010591503803715354666) (lf 1433745)) (node (lf 8633913991695816810634) (lf 1144016571476688940) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 1053965472334954580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130777) (lf 8191029990041315360788) (lf 16712130777) (lf 16712130777))) (node (node (lf 3691175955) (lf 136354743804004) (lf 3691175955) (lf 3691175955)) (node (lf 12550824083) (lf 126450682888244) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 6272523563778688778248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162407) (lf 8781532965983954173972) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 1117009266290098204) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325107) (lf 8412670160794827784246) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479582) (lf 6272640657369000624136) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440973) (lf 6272613645666841002010) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 94567060045864) (lf 7674638258362913259556) (lf 4899086345)) (node (lf 56628003282983) (lf 119852807929896) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 1053962166686400584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 8191048000041778364428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 116557561364552) (lf 7969876242132420296752) (lf 5435957261)) (node (lf 11611234469) (lf 8486457131592242069548) (lf 11611234469) (lf 11611234469)) (node (lf 6376005711) (lf 139652607197270) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7231844334202947633172) (lf 3227907) (lf 3227907))) (node (node (lf 2214780937) (lf 85767678656540) (lf 2214780937) (lf 2214780937)) (node (lf 93696104730989123407855638) (lf 136353669611572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 7231790284410349322248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3440941) (lf 7010456384819777716246) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 1117018062383251484) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 136354475720758) (lf 4228341815) (lf 4228341815)) (node (lf 6913024067) (lf 7010555456314998652936) (lf 6913024067) (lf 6913024067)) (node (lf 3424599) (lf 8781415875692177211418) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 7305739400187512029210) (lf 286725)) (node (lf 6375596059) (lf 1117021360918183964) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 8634112154473037873206) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 7969786148149640167432) (lf 15369789603) (lf 15369789603))) (node (node (lf 79174032212100) (lf 100059182333963) (lf 7453313358275015016484) (lf 79174032212100)) (node (lf 88859811120682653817520134) (lf 17046356008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 128657893703752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 7231844329804901122060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 126450682888203) (lf 7969930285327948841008) (lf 5436088337)) (node (lf 11879686285) (lf 123156845740076) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 17047486550) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))) (node (node (lf 5973155863) (lf 136349911154716) (lf 5973155863) (lf 5973155863)) (node (lf 105015777091735) (lf 126450683002932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 6493974572352735019030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3457383) (lf 6789149504627947126816) (lf 1335431)) (node (lf 270365) (lf 116553870114856) (lf 270365) (lf 270365)) (node (lf 3825606689) (lf 1117004870256787514) (lf 3825606689) (lf 3825606689)) (node (lf 125909249589412) (lf 7305793433487435923464) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42333143932933) (lf 94561490010123) (lf 8781541981979301953572) (lf 42333143932933)) (node (lf 31338833174537) (lf 139653412601896) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460469257547055112) (lf 1144030867275546700) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958065) (lf 7453250294686092181516) (lf 1958065) (lf 1958065))) (node (node (lf 1812127763) (lf 15033090059) (lf 8191246182614638837816) (lf 1812127763)) (node (lf 12819243183) (lf 1117018063456993324) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252525584) (lf 1144040763819868250) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3244303) (lf 7453232284685629177876) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 139648446136348) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 136354743484468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 6272586614173472079880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 7305658333195195957270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 7305766425083811184672) (lf 4630618117)) (node (lf 11476967587) (lf 139650190983208) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1117019163908161594) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 6789068428839538032652) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 9328721972) (lf 8191183122324250886182) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 7822239236948668891180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 1144042961903632460) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 6051207677487115059220) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 125359359058020) (lf 7969930293024530235454) (lf 5704687637)) (node (lf 11879686289) (lf 139650190983220) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1144042963514245220) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 7305739396888977145876) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 136349911416860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16644513974) (lf 1026920777310076982) (lf 16644513974) (lf 16644513974)) (node (lf 1576312102422429726) (lf 6272631650169745866760) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 85770967253020) (lf 7305658340891777351716) (lf 188423)) (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 136353669611592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630361895557480490) (lf 7305586270103599759372) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302663) (lf 136351656796214) (lf 7305739412282139934768) (lf 1302663)) (node (lf 26941055131661) (lf 1026915279751938092) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1117018066141347924) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204310388927) (lf 6789095454835348815892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546408279781031942) (lf 136355146186759) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363446580124630417428) (lf 123158993141812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307415701) (lf 7305541231908302716936) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326247) (lf 8781541973183208931348) (lf 3326247) (lf 3326247))) (node (node (lf 10805813403) (lf 1008926173768138780) (lf 10805813403) (lf 10805813403)) (node (lf 12550758555) (lf 1026920777310191670) (lf 12550758555) (lf 12550758555)) (node (lf 123710025179297) (lf 7305658325498614562824) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211601) (lf 7674566195271317061658) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8191183115727181119514) (lf 286731)) (node (lf 10805829787) (lf 837764092583575592) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 1144042960427237430) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442819) (lf 7305739390291907379208) (lf 15772442819) (lf 15772442819))) (node (node (lf 1138699) (lf 9060401192) (lf 8781478931584518651940) (lf 1138699)) (node (lf 127005338427555) (lf 1053962166686400552) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453701) (lf 1053967664244621384) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 6125057699778824273932) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456909) (lf 16644137032) (lf 7674701319752812838968) (lf 11879456909)) (node (lf 3288719403) (lf 139649520156716) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 139653412601942) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))) (node (node (lf 3825377289) (lf 7822194192156302082076) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669463) (lf 123159932780596) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 6051207670890045292552) (lf 5973385289) (lf 5973385289)) (node (lf 3375413) (lf 7674566193072293806102) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3441003) (lf 7453250305681208459296) (lf 1597579)) (node (lf 1008894837821505680) (lf 125351036878888) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 1144030866067587130) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7969885227341442498568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 94567060389932) (lf 6789194543922755797030) (lf 81000833945388945089052676)) (node (lf 31339370061833) (lf 819749693805723692) (lf 31339370061833) (lf 31339370061833)) (node (lf 50032947060803) (lf 8486484170782192386124) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 7010591487311040937996) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 16644104278) (lf 8781560007372927746104) (lf 14161191059)) (node (lf 16040452267) (lf 1144040760732860460) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 1053967672163516516) (lf 15101206735) (lf 15101206735)) (node (lf 3162391) (lf 6494019607249497178132) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 8633895967397272535068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 31339772813353) (lf 139653412601908) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066955) (lf 6051252706886319079432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7305703369191469744150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7969876233336327274528) (lf 10000343173)) (node (lf 12013854883) (lf 123157785034792) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 954875276826345544) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 7453151215494289850380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 15033491508) (lf 7969876236634862157862) (lf 385055)) (node (lf 129205167038635) (lf 8633895976193365557292) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 1035944469373567060) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17114800375) (lf 6789077440436839301140) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670533) (lf 16644833291) (lf 8191246189211708604484) (lf 117108525670533)) (node (lf 3959857203) (lf 136351924568116) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 139654621610086) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 7674701299961603538964) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 1117004868243521564) (lf 1286173) (lf 1286173)) (node (lf 34638576115755) (lf 1008918478931460150) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195679) (lf 7231862342004387381256) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 7969885235038023893014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 123155771523083) (lf 7231889378995314442276) (lf 1237127)) (node (lf 1026915284114751620) (lf 139651667558440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 125351037157448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 6272586616372495335436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 954865381221548043) (lf 8781478938181588418608) (lf 1695903)) (node (lf 1351106279510458404) (lf 139649520042028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114362968260804) (lf 1144040763417215060) (lf 114362968260804) (lf 114362968260804)) (node (lf 140204243271870) (lf 7969687075554907602964) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100065692762246) (lf 17047683207) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638441930791) (lf 139651667558452) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112082825364) (lf 5682263782215928414216) (lf 117112082825364) (lf 117112082825364)) (node (lf 3522857) (lf 8191291198819703324692) (lf 3522857) (lf 3522857))) (node (node (lf 88521223348365) (lf 1026943870812586012) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 139650191245366) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958062240) (lf 8781397851398063046664) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391829) (lf 6272640667264605274138) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 6493992592248802672672) (lf 548899)) (node (lf 10671579287) (lf 123156845396008) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196232862) (lf 102260353335354) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 195719848542276) (lf 8191183105831576469512) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 614411) (lf 125351036780555) (lf 7453367401470543560740) (lf 614411)) (node (lf 1035927981061849222) (lf 126458870415400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 136354877718600) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485287) (lf 7305649320498383061004) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940553) (lf 116557292945492) (lf 7453367412465659838520) (lf 14026940553)) (node (lf 3154468903) (lf 1117012565898772524) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1026943874973335642) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 7305649324896429572116) (lf 3178765) (lf 3178765))) (node (node (lf 5972959241) (lf 1144008873821437980) (lf 5972959241) (lf 5972959241)) (node (lf 105015642742935) (lf 139652607197236) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 7010438362724686807048) (lf 136354476007636) (lf 136354476007636)) (node (lf 3506485) (lf 6272631657866327261206) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 17046077480) (lf 123156108116112) (lf 123156108116112)) (node (lf 13356277955) (lf 139650459680826) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 8781623031379431981064) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479126669) (lf 1026915279751708683) (lf 7969786164642314584102) (lf 112710479126669)) (node (lf 1400875) (lf 94563771777068) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 136354475901004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 7674674273965792755724) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 123159932780555) (lf 8191327247407931654200) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 837769590141796404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 136354878718054) (lf 15101206673) (lf 15101206673)) (node (lf 3293463) (lf 7010555462912068419604) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 8486340029205837201436) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655849) (lf 837769591081353270) (lf 3825655849) (lf 3825655849)) (node (lf 122060489244874) (lf 7010483398720960593928) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178821) (lf 7231952421693516349462) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 8191246169420499304480) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 5771952168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 136353132675144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040037) (lf 8781316788803793485836) (lf 2040037) (lf 2040037))) (node (node (lf 1187979) (lf 128652189450292) (lf 7969930279830390702118) (lf 1187979)) (node (lf 129205167022243) (lf 1008908582655574060) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1144034166347350100) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783927) (lf 7453160227091591118868) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558232961156) (lf 1053967666190827620) (lf 8781560015069509140550) (lf 116558232961156)) (node (lf 12282388643) (lf 119852807815220) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 5903588682303826657288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 1144026467752575030) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612319) (lf 7969732104954111623176) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293515) (lf 8781623039076013375510) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751537157) (lf 136349911056395) (lf 7231916400593078714404) (lf 2751537157)) (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 123159932780616) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207784521898) (lf 7453178237092054122508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 136351924568075) (lf 7969849220534656024624) (lf 1140957193)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 123159932780630) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 6493974571253223391252) (lf 3162371) (lf 3162371))) (node (node (lf 1543675913) (lf 85766739132444) (lf 1543675913) (lf 1543675913)) (node (lf 34638307581975) (lf 1026937269984591924) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 6493920521460625080328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309867) (lf 6125012669280108625942) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 139653010391068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1417373) (lf 1144034164334084150) (lf 1417373) (lf 1417373)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 7305676349792728727578) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 7453223284083444187168) (lf 1204357)) (node (lf 14966579351) (lf 139649519812648) (lf 14966579351) (lf 14966579351)) (node (lf 4228325409) (lf 1035930175722291258) (lf 4228325409) (lf 4228325409)) (node (lf 195719848296484) (lf 7674701293364533772296) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1663115) (lf 16644104232) (lf 7453376408669798318116) (lf 1663115)) (node (lf 31338833174565) (lf 1035953265466703912) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 17047683144) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773452495) (lf 6789149493632830849036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252833928) (lf 1035944469373550603) (lf 8781532985775163473976) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1053965469650599980) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1117018066544001114) (lf 16040845519) (lf 16040845519)) (node (lf 3293453) (lf 6789149498030877360148) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028833030733832) (lf 1026906483658752028) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 7010591510958326464662) (lf 16644833332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 7969669054559328321544) (lf 1794139) (lf 1794139)) (node (lf 3473719) (lf 7305649325995941199894) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 7453313356075991760928) (lf 2483101701)) (node (lf 2886000675) (lf 1026920777309929512) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1035951072080609338) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 6051198665889813790732) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 136350985707564) (lf 7305739406784581795878) (lf 112711552966797)) (node (lf 58827831894059) (lf 136350984994860) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 1144039663368699980) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 7969885229540465754124) (lf 1859795) (lf 1859795))) (node (node (lf 5704425491) (lf 136354072313867) (lf 7969876249829001691198) (lf 5704425491)) (node (lf 3288703017) (lf 981884780365135924) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 17047683296) (lf 6107603027) (lf 6107603027)) (node (lf 3522841) (lf 7969786154746709934100) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 981870486714122268) (lf 120407194820755) (lf 120407194820755)) (node (lf 466985) (lf 918834384642572342) (lf 466985) (lf 466985)) (node (lf 999919527894007962) (lf 7969714090555602108424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211591) (lf 8191183113528157863958) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 55528894308389) (lf 126450682888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 123159530078280) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 6124994649384040972300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695889) (lf 17046077451) (lf 7305739408983605051434) (lf 1695889)) (node (lf 8633913990596238000266) (lf 954857684640268332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 136354475966548) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130745) (lf 8781325800401094754324) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691241495) (lf 1053968763756265483) (lf 3691241495) (lf 3691241495)) (node (lf 837769598262853778) (lf 128649974579252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531272257522401300) (lf 6493884492663606050824) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211559) (lf 7453376399873705295892) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 1144030864054321180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325099) (lf 8486457137089800208438) (lf 12819325099) (lf 12819325099)) (node (lf 9371954918371161129118) (lf 6494001586253917896712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457357) (lf 6789122479731647971354) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 94560953106443) (lf 7969786163542802956324) (lf 4899282953)) (node (lf 56628540153895) (lf 15033090088) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 136354072313928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 6051252709085342334988) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 15033491528) (lf 7453376415266868084784) (lf 2214731785)) (node (lf 95119232770189) (lf 8634031084182186917932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 125359358771286) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619))) (node (node (lf 3825475607) (lf 981870486713860124) (lf 3825475607) (lf 3825475607)) (node (lf 105015777091763) (lf 139652204494900) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457325) (lf 7453178242589612261398) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 1144039660147474460) (lf 4228128799) (lf 4228128799)) (node (lf 4228309023) (lf 8486529194683838267446) (lf 4228309023) (lf 4228309023)) (node (lf 6913024035) (lf 7231916385199915925512) (lf 6913024035) (lf 6913024035)) (node (lf 3490135) (lf 6789194537325686030362) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p41044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c11752db8bce08c2246c07309194b6610a85e28e8f06d43a382c6a4db1a2c3794747a4da1d1a96bc2a3054e380a96ac6bb0de11f663d787d8a5a71c5c3a0c8530e814b4604880fb05d6011405652cf8136086c95f52cd848a4b2e19992b780e24ada964c21101e51dc63b882c6a2df02748b752c7865e1a8a394c5110d59035639480d4810701340368082a58b01448c152c380a245f2960c11d0a1e03ca95fc11d257b144407952bba43e02c2046c05301194ae62588a58a56f190414a52b5812a488a90bc7bd0e191c8e06a92170e454ace03280970e024a32958c7430f7d4a2e038928aa55f18c4956c84510454aae3f285288e4b03543e88724a55310d49435221a4420352902c31724094a9e08e92a2a54b1efc3e8c8550fa14a8e04e832301e5133e04f84cea543019406a872310a61c34040800724c54a7e1a380f289a7027c269529d80e20c94079529b893a148a94bc20501264a5a94cc5110bc54a5e093929586ee488a949c03b01611cae06a872b2523203c41e8684a51b13e4032843525194a3e032928d892e11fa393c0d50e4e1c44040528b8c8e122a396c72d01a94a2632a83caa50f197425c46ff80ca1bfa941c72301a9498e903828490af4a0c06a484590ae211435b4765a4c61d92942c05b02a148869108288a5071ca43d6c83b0f594a061718348a423006406a92110df51dde4078776a4ff01bc10f816c8f73213c3dc47c78f5e1f1a90fd21f01a949f602b82ff24f7091c13552798e4a0352909c3d101aa484c0d7527789fa45e606a852922f21c8a93ac10f069149ce122921ca40301bc90052718e221c6a161c3d1058549be04a82c28f47215c3d1526d90761dd2935c65104e149a637083caa4cf1fac3d78720a4cb1ddc931c80f0e3d276e0a1814713b549861928292a4bf1e543b6c8410ed9200e42b8802a4bb1cac06a47ef90ae1fba92dc34f06c949661a783d6a4af14c43565255869e0d8a901c10d2405494e28980f28e0b042c3825251834e491a904c06f043a4822923c34f248d1dc606a92110ee1493e02891aea49b01b408b808aa49708fc317828a8ec3213c3b04711909e1c42044c06d009e0222911c06701aa488c0b35249869e06ac923c36323ca0f5a3d0c8590f4148ae08d85eb04691c669158718a48b1dc4915d22b0685490e42a87188f0b1e141a1520d8d6e483440a524190aa1dc2910d2210ec148d60349234a47f07ec0e9923d81aa02bc90fc72310a61c5a3aec0fb05d60d0a382c099009a0302380c7c701aa1c1439646f98eba1d9437c87010e1a1f1490f47c18e4e035237fc0d50e461c9c37c86ff0e1a1f0490fd21f010148ee42787c0a4731d9440787c4a46f145c2f15235847e0a12919c1ef045948c621a857f090548be028917aa45b1c64915c8550f0d48a60279182a44f027c912c50d01e51cce4278732a4471ccc910c84f0e4d1e2e380878aa43f002423f5203813207bc901472f90a61cba90ec33100e20e14149521b90761d1a907d20f0eb94866429875c8e8721543a152178df248563f285248f7b214c3de52138e86484642a87248393026c0e4476381b60d22041c10b010505ae094816a8e6b1cd441d8762a41f214c386520d90b2210a13ac09d04e9464604f9190a4171c043b2482d90ae20b2904c38702d5481e3b280d50e021caa13ac32d05b909b6136802104e9073604d81cca40b08fc14141cd826207323c2c0d50f0a214c391520380aa0302900c21d02d547fe0388331048a0a528fec02323f700d413551f980a602128fbc09b0399105628d85ec882710540768412a3eb03bc20b51f38d221bba8f2d1e50f4147c612782510d8947be05b84f4a3db069c0ed479190ae1e428f5c6c923d311e42c151e7a32a00da3cdc8590f35479642c878ea3c714fc2ac51e182c60df28efc34d04fe0dea423c8470d6d47763a787f190a21fc2400c80110b21d328edc6cf0ddd4766367873d8d261bba384c7090e79475e2c68e2ea3ab11e48e9c07f1c1d1c2e38588010b4947463f691cf90b220028e6c11906911ff629b85f28e0f160c25887fd0b4a1c1c40251cb8b4e1adc4028851108d47262c187f98fda21643fc51c7a3861b128e2c74f0f2721443c951c3806200cc30951c184aa0cbc16d51bf865a0b628dec32b05b546ee22f84eea373131427751b78b1246d629e8556a367007c0198468a363091c17e82d8a35f01b404451ad825a05428bbc43f22ed46ae04f8515087e134a8d4c12902a1469e0a8803104e146961a191a38eba214c3c251a181b6037c2ed519f81be03bc117448580e612123e1c7c3233b20ec39a4487890e466e31c86430d89466610f85d90dae05ca8cbc0e501d600da8cac24904961b128c9c0730a2a12128c8c51709a5463e108822ca31b147c079518b825e15428c4c511230f08542ed518587e630d28c1c11322f546060948152846f03640738232846308dc06d8230a2ff1b3c371517d80da0454043517b80da021a8bcc8530fc945de04f8515099545c604f843922e145d628785dd80e610dc24345d98bba03bc2ec5173842a17a428885de810b01b408b8084a2e3139c28684caa2df0cbc16e516d849a0b6240bc857102d45ae25885aaa2d304e40e351678a92152c01b516586a60ff41ea5163849a0cac14d51618a8216928afc27f07660ac28aec4790945) (ReplayFast.packedGroup 6 0x252c9d085f104460f649d186f087b30fec4a593a1273624f42dc8093012202540ee83e10e9a23d43d083d892c3252c9d093a90bda16444b053a992964e849d186ed0d261a54378885f011e14dc07982190b724e6c49e53a7845608a407953a5823208b29d1c6cf12c14e8604980970b82173449e892b0b5b15042d6539f8296077a9cec7e30f060bca9cdc093012e16ac2a0892aa7331e843a65397859e19ca3efc7df100d0f6e1a783da92bf091c16d48d3812e025433248b98a2214dc07944e389c6234c45c46658bf2199a271c09501221dfc178833910621f7c04b86650a42138c48985311295199604b80950d5a19ec332895f0d162592469c093012202541fb83f310e623d4469834f07b61e9c3a9814303bd4e5629f85aaa72701a43e2923b24161f040078284a723026408680f2a71f007c135538d886e1212956d2ad0c654e2e02c80c288030f442005389899e134c21c84f4a70f016c138533982364ce290bc47f242e0202712ce251bfa0c847045385842a046c95e47c380ce15fc42687c302cd4e0e30486709c4b0c541898e24a1fb43f4881849f21f143f6249849921f94e0602680c2a6ff085c09881c4a6fb16c48b4537b822a02329bcc62508d54dde095820f03c607129bac43726294dce07e804709ba02c29b8c1c5039204e42db524585ca491241ec30310794dbe08a808aa5cf084411a464b8c224b9a324c6490c961b129b6c6130d894cbe997822ca6d71b5c3764443888611043625213812a0c649094771812a0c641e88770a6d3490416353678a1e12329b2c835100a16929b1c6930dd94d861938348a6bf0c9c8e6535d8232463a907d20f05054d6e97282eea6b3146c246535789fa204a9aac06f043a03ca9a9c5e904694d460188150a07f074c81f534f8cae0f2a9a6c21f02e54d2e34d86eca69307c4116534787ea08b29a2c21d064e0e1c20853438d1619d29a0c3f5082d4b2603792c8a67f03b4116533d8bee187299dc0f10a714ce62f48232a66f0884208533587a208140d75333842608b2998c30724054cbe1fb8348a65b0c9c11092bea31b08848c6532b886211f2994c68d01e54c9e91a93258ece4c8e3d78680a5d3087403792e8a64305b498fc03309094c7621e846ca6370e6c1c986c4a31b0cd48c653198a36122a98bc6030ced4c5628d8484a6270d3c1ea531189ba02ba987c36d08214c3637083c8a61700d413853098a1e1212983c10d04594c1632b826ca6070db41e15301806a11aa97fc8130e5a1c343e3808125fb002423e52fb8afe059a97cc1f501814bbe9778410a5ef4bc492a52f58e220202979c51d0bb94bc6381878ea5df0cd437652e190264b82971c43108fd4b06375833508314aee312846ca5670f3420852a98c4a09b294dc11109da0312941d2830e254916187823d248a0b1221ec43d08761b1294bc20710254a4e0f9822ca51f013c8bd5287823614e238cc71901594a0e3c58342a4c704a4942524b80ae4b8a1d3c1f301810e7e1cf86bd074d48fe04892baa46301a4931522180d248828d3c0f9247d121e0398486a333140495946f980d61be2161c09505852166081929a90ab025c9434853812e4aa2428c31d252d213e035924a909b140c918484b80b6469a043c073010d211e03992c0908313ec947483f81224a4a41ec05b04d520ee03791988103019404041af812606ba141c069050502c604880b0858b025416241b1812606c20dac093036911fe035847e815b024405644b5812e12d223ec06b08f9120e0358482890301ac24041b3812606ca143c069050d0a2e034828a850b01a4142428980d20a220b3c06702cd12ce04b84b2896f025c25b40af812202ba059c09101650b1e04a82c68973025c25c483590a2211a412c8511049206642888188dfb213c37e4759909e1d62409c85325051bde42986f68f9f214c41a47b590a61f3a3d9c7b50f651ea63da87a88f331ed43cc47838f6a1e0a3b7c7b50edd1d563da87548e7f1ed439f4809902620223ffc8130ffd1fd640987f48fc3204c3f047cd90261f323a9c8130ea520c64208830904f210441347df90821f7a3e5c8410f95206e420881a8e072164381482b90b220aa410c85910411ebe3d7883e90231ebc40847eb8f5e1faa3ddc7af0f75203e407883c8eb7203c3ad480d9076203237dc8550df51d5e42a87568d6f213435b484990961ada421c8490d6d1c0e42186b680331c0c00c46fd8dfa006237dc6fb00311bde37b8018a40b01a4902528b8a1e4a2a930c07124c1470604e91c0a37b02748de51bf813a46fa8d6c05b235946c604e91b08997027c26540c981320322062c09901890a4e0388292899b027c26644d1813e134214dc07105350a5e0388296852b01c414a429980e20a62170c09d05c10b6604e82d885b7027416d42dd813a0b728b6c09d22d90b7e04e82de82e301bc0b8417380de05ca045c06d0115030e04c80c28183026406040c78132031a0b7c06f02dd05b6037816ca2d3026c8b441c78136071a0e2c09b0389072e04d81ca891301cc244448b80e6122a8c9c43f23254bb608b922ea5d7014c8c1516380e2458a974c33524a505ae037816aa5cf183c01b52e58f2a1dfe420877ea5c707cc0868099061203028c4c5e923114b863f2852690af17ac118474781261d1a2e1c5c310ae100296fc21525bb)) (q (ReplayFast.packedGroup 6 0x5e46da54f7804a006c0ab54f5a9ea06540be81891d9d53d6a7a8ef903063b12a7ac177031e3e22a79c28b0e6a059aa78c18f02ee3eea822c17d20893c1e0bb817d1e0d53be0be81891db13e3e3708f8ea9db0bdc1a454eb828e496c3cb87f5286953a6a18925a9f1f220c7c754e381ce036411a4f8f8caa195c7c786a50d56536407380d9046a539ca7194e91249538e0368889120a538c31794e11c3153a6a7384791291539e039806f00da53967dc8e0f02fa40f2a71c07100da378485782ab20c1538615282a120e9220e1df83bb11053e3e07380d9046a01bc0368f8f1f76384c0be90409f1f01bc0368f8f1b3a05fc6de4f8f832a060c7c754df88f2114488a54dd80e601b470794db854a439aa6cc01b004e09c2a6bc31124611be637c8284a9ab1afc3618256a9a70b84a68c3f305b5533e10b816ca99b10c4248847ca99708eca64c31f0509531e29192f5a5ea1fa2a62c053235d15b60118029005e00d48b3856ca987147424654c18c8e5032a5fc0ef01be08d2a5ec0df01ba1bac35154bb89d652e621c84caa96f04940ea81b0a96b1b5c37754b3862a03ec3e054b18b6247daa57d1f105251f5e25a8681101e1f5a932c3d105ce52bc0d7800500264992a57c74924361ddc38e82c3000e02b2a56c3f5018152ae2d081b4a4cb0c3c93254a98406049c0b354a780ce082c92e54a5888e1b12992c317051536ae2cf81cf079a069c0e48daa868301ac31780970cba08fc1a0932505090d061a09323858a4c8c3bc4341868250fea1f8680a9470efc1dd8a34a943119402d8626a93f07ac0ad549d8a3219a422384cca9374e9c2f8549990621982a4bc831100d52569c484f0a92720ac3c7549182da0ea2a47d48f0286051c4eb548f933e05145bb548d8052006c2f9948b8a6211aaa44c071052a00b407954878bf217ec65d480190020772a42c69129071b54376548188a2157c3f987f710361e6430e86b306cd51fe228947d8bf2185aa3dc44f0c2d51e62a385e90bd616e49bb939aa8ef084c9e45475898a13caa39c5f70c2e137ca38c7e1103951be30182cb0ce551b62fc93a9a7521982a35c5f9102a20ac330546983c247742ae546784ba0cfc17a546580b2032288fd11f1c32124c89454639bc242f424990bea8c342b4860865d2191517e2fc945d8c3225964b2881ea173197485c506386e2418aa2dc09f013213c2a2cc145286947ce36a91f2a8af097430f54558f4a0f5aa29c09f013616eaa28c3171025513e2298849909251363fa8556a8971fd44244ee79df23b9c0e98e46a847508c3cb54498c32511e40d8794a88b0d340a18364a8870d341b254418a0a1caaa1fc80f24b950f677881d31c7d50ee04f80990a6213c2a1cc09f013617342dd543789621692a17c09f013650ba8f0c6cd23c150d629e858b0ab11fe636681630b1605142c287f90ab150ce1b294318f321fdaa17c5470b7950b631b86c4a857206c30b542984ba4edaa13c5f90c31506e04f809d2685400ea0d9002a84b1e8c3ce54238fea156273cc1d703a239e2a10c68b0d59507e74a81d31fd550760ea8e8ca8373abc0e990388e031c0423e54199e9640340ea8eb8a82f0cac1268294a82b0c94a06541380b20312533ca7714ce113c52a541184a60954362540f812a0c3c92e540d848a0a52a05d3a307ee030a952c501086a120c95284b8a813179c2f054078a0a10d43178482a80b18bc2405403812e140c4095401863a08343e053ff81f604146ab4263854208ec13153fd872605ca9fdc10f05f603129fcc21907da07129fbc11927eb084c07953f382324fc610a80f2a7df3d2424e8f44a7db147424553eb86460bdc9f4c24705b14f9e10993cca7cb049c101806724f21f0491186fb0ec211ec14553e38bf218729f0c4d909ae392a9efc7f1105d4f762fb85fb18014f6e72981851c7100663ec8018a7b3046c0868e50a7af0c4418a8f2ca7ab1684259526585ce49929e9c05b02ad4996056926524dd4f46326829aa79f486c38e80aea79b0c9c20853cba4e202b2341c65d0d054f2604e832d01e54f1e09181271c754f1609b91f6a5a74b4c05653c380be00da9e0c6d90d894efe187823d05ca0b129dec217026205ca9d5c51527554eee10c83ed065a10429dcc10f01894ede2fb8618a76b208440a53b3902e18620adc12b038905560ad801f02a94ec62258556a75f151c2b453ad8b224e6a9d5c43f09194ea630b8471903220ba233c467004611c29d1c11101894e8602c84eb087211a24b2c79906c50f661ec8964a737151c2b5529f8a8e15ba73ec6a50ce13966415877a92c3117c313494ba3ca496a49ec6030ce124ae0498097272a14fc40287f10ab1247e19684169227181c302803690e7151c2db485f8d7616da271c345253d0f661ec84e3100d0f66049809707b214ec42f85ab1279217e4a593a107b21aec376868b0d261a54378885f011e024c04b8091012a15342a7848d125621cc2dd84cd0a6217c410993911cfa39d42bf816d1cb121ce2a786bb0dda1a4c34a86f10b6a086448380f3038a14dc1f685f127223a9a1ecc093012e258448f9395127a0f64439894b2742217c04785b9036e241c9d186ec920f1a5434980f3274e138629b85f087b3258448f894b012e02441ec85210a62241c489844d09c21f743f891b7125523d634a80f287b3) (q (ReplayFast.packedGroup 6 0x1b403184770c5e370c7048ddb03fa03e4188829d209b0bac3c24f738bd23dca7e5c4911c013dce037806d1ee636640c08db89ee701b4039806f0922366c0c08dba9edf17a4039806f00da38bc6cf8dbf03fa3dac6b4809101f21a9471b85092a613dae06c801b28153d76188823b05d63d727b2c0d900364be27aed23f016211dc38d876105093d5e14e94d69eab14c44674f41804a006c1fb81509e73039c06c93490bdd2536467806d129a3ce42f292691c2d3ce6121894d1e723d04247806d24d23c1c7064f41929a01b49348e129e7301b44a68f3380e649a4707494d919e01cc037894d093a124c799915b1f9a179c0be90529e6701cc03785e50bd63f440be9056929b090c4a688ce9e5b410424b903c9e47412c24b904c9e0f159ca7b494d804a006c4a6856702ad2536039806f129a125c8a78fc50bce54f24a6c94d22a63f1c2f3817d209925362f285eb1f9605f482848cf919e253276ec07300e24354a8a90d28af7428c25090a0848715ec121807300da3b746bf457b848601cc0368d7f0af63d842508f631eca01bc76a85e71adf05f477f457b80da01cc1218d7f1eca01bc76a857b0bca06147b1489389da502a2bdc24300da01cc6bf80711e4a1aac4498f3a8487090c249857b046e35ba449c2a5112535be24984971ade3d5a76ec07f112535be6b78f191b0f1894a6c4d6f80e2543c794457b8486126424b857a92b30fd40e3457b80de15ec7b98f6f1dba17ac783457b80de15ec7b685e729de3c0a2bdc06f0bca17a476d817d1e09090e0368d870486233ca83859b1b09090e03680711aea01bc6b68d7901d6018c7918d71030236142f28d832a4613ec24781070dc224bc23c857b0b02090c79689590122025c0498d531b0235bc2d994ba9e5b01b40388d75063e0c446c486a71aed25660fe925d24163cb2121c06d1b0a35e437080711aea08ec1218f271ae62054312861b12b13cb6981828a9e4f090c12087029e47179c2f48f1b9b0a12546c14f0982a20fdc135415d8622018c92e920b02ba0a0a780c093234d3bd63e8875e9dcb05f47d84ed780de3f4c07380d902fa08d482d4ecb8c4a4e1a45dc8bb05420aac86b86ab216d22ee83590a9054a1aac83f47d78f220daa11bc0eb01b214e426a86ab0d4a01c400d802711763c8c7ae8f390a123b2c3eb8f5509d2392c1fa83f3012208dc77a82eb04d63c523ebc0711e4618bc18f850901d6036429c84d501d2009c21a87d70cb61974a688f329d9701c47918f5d0c5e0c7c28484d501d2009c7658f55086a1f5c32d865d05c23cca765c0711e461aac79c82a502023d7418f84d501d2009c2748e4b01223b9416c8f3305ce48d43b2883e9177135435584e709da3b5c45d8f011c9e3dac04885091d953c0676b80970a023b2e77294e31d953b9607380d900c6009417183f7038a08cc77a8ef71c8a3d04772803b063e469a77ac06f00c6040415283110f0a0d0c3c39243107e38f40fe8e389177039c06c807100de018c0128f1d1d923c9c720810127ae140401d88bb05c60fdc91f81c50466080c76fc1fd1fb522ee0388f2d1e4e03a401382d90cea3c6c173865d11753b5e07380d900e201bc03183f507e608cc7658ef31e3a3b247938e4101fe07f49eb80970a0200ec91f91a705ce3b8c1f38f1a9d9701bc7658edf02fa3c22765c06f1d963c040be8ed69d9718bc18f850901d201bc01384350fae196c32e82db1d9605f477a554382fa40eaaa0d1232a7f124c88c52bb8052006c95d54dd80e601c485f86ab29b93f96012801b03d6056273ace751fca07547444e7583ae074473a46af8d6a1abc2c1553d82fa412aa9dc07300de3e340bb8efeaa73131433855378ac2164aa9ac435096554ce1fa91f6aa6301c40368ded00c638dc7c7831f0e55369612f92549aab35546b88d5303a635ba6aacd551aae07546d24d5583ae07446aa552184c2187a4a4c0e701b208d4a7c485d80da024404b885d1ac213ac70848ff863e0c4470c86a71bf5233e07380d900da233c4a486e111fe220ca9082352a62125c2478e0d0ace53e2a98c6e129cd5486039806d0052006ca988e0f2a42549aa98c06d0052006c24b848f2a423832a97d5271c1d54b600b8007242d54ae2fb8616aa5312747e25527892e127488a552580de01b470681791b31548e0399523092e12747a9552380e601b46bf848f1af953e6037806d29f105760af815d2421548632b846caa3f125c893551d828e157a4a4c8ff2a0e233c07380d9046a547403680731c5e249423c865512915476039806f092e3f3ca8dc17d20a954662bb8f94aa2f01cc038806d1bce419e83382ab21655456039807100da12542508de6aa27097ca865511853a0a84703550d92ca4eda7c7c07300da38dc3178e2e919f195c07380d9046a3e3c036801b004e09c446795072a1a543c7198893053a1aac703550f8542224aa86c06f00da3e846eb817d2041542615281911e1d251e6c9817b1aed233e00d802704e2542ca848893119e097c4a3550b80e201bc0368ded1f5205f4815550980e201bc0368dc5030a3e52a83c9250b1a23fa6d1c07300de01b46cd8d8f1b46364ca82c62f053a2262a81c4791131540636986e2a9fb36340c38db4a9f353d4a7c94fd1af253fe0bf8d6ca9fb01bc036818b29f705d46ca54f980de53d40368d8d1ae2) (ReplayFast.packedGroup 6 0x3f340be878720a5224617580b0850308dc0ae824300e63d4c1408891124a1e1c8254925844617042f8489180e601bc7e294e302fa3c8a140c07302ba08dc88a8477107a057411b807300de3f1423b85eb2a7908de03f84970926090c0ae806f046e3dcc7e34237850214c411b42818926057423b8281107b1b842cd428180de3edca719542846f11dc93484970926057423b80eb01b201cc03795411f6e14e40be85eb20750576014801b02ba11ac44882370ca201fca81888e846f11dc41e86e1003600a40ae806d08d2159c448824300de35b42bf892e82bb11dc7838925046e01b40ae85311b05057623b82431122249411b82810afe082c26a850700e235bc6c08da309da13ac7948f3d1ed2025c21a815c9b4739442f58d8982fa38f26c0c50709aa0a041058d6f0a62362479e4d6f9e4a1aac728803b01ee368a140c4d50a0e01bc76c84ed0bd638e4762820105021aac766428180de01b46b680f7007601c476480630036009c15283111eba48fc6c08ec6846f249403688910896090c03782810afe35b411b8ed88503249412188910a0e112c038806f1ade08dc76c8f2904163b5472884eb1ed210d47928f3d012e057618882a50202018c3e080792476057424180130502488a792c0e901b23b5e18383489dab112c11b84d5007603dc6c48f3d1b4701c479480e901b2018c1a486a705c63dc418f923e9b1303dc01d80711e52018c00d8027054a0c447ae923f1e323606171862504dd35be036850700de360c6b68d6f09ce13b41058d811aa601b40388d7500c61a943558d891aee501c91d94b29adf024404b8d5309d63602492c891092e20f40368477048601bc6b6857f0dc224ba448c83d08ee090c0398891124a3d84039806d1afe3b5c370806f1daa082c27e810300e23c940318029003635bc6d187c10e5a1d843f58f3908d613542934f398c4a3c5c150823b1e574c0c1414d6f80e601b46bf806f1daa35bc37085c101ce03642cc85610b723c6e0f3822c9dbb08ec1414ed780e201cc7928311063e3cec3538f669b4703ac0398091012e3934a5d8f5e924b3c1c23b48bb857a4592448c47711223c1c039806d0bd601bc6bf8d6f1da9224623b8f0700e601bc76a806d1afe538c6b7483d848601cc014801b107a249423484e711763d1c7f2807329ba44842e090070b7616844484d7d8fee1e641b548bb80da11dc45d8f071af1248e2dd85a1124522ee45d892529ed22ee41e80290036249423484ed09aa090c038806f00c63b3c78f8e47041600ec07b92bb1e220a847ae88ba924b20f423b8567124a3be4494c5eb29c524960378ecf00da05f46bc48bb8d563cd241ec47700e601b441e8567113335e47a384971e9120f623b883d1e0e3d2241ec83d00da125ca7b8d78907b11dc0398f071e8d15ee2bd8e0f093e44522bdc4990922383223bc2430b8211dc2bd883d117624942f68898924b17042f69506917701cc03685c100de38bc6cd85750bda249241ec07300de20f476e88bb09423f348808575125122ee03985c100de3f3c2f694e32a3520f62e08499092e17b476b457b84861704037857b119e22ec24c883d1e723b6a41ec243117615fc23b857b119e12646be883d12523cfa6bec5c100e23ce479548bb8486233c2e0807300e222ec79c8f249177090c46785c100e601bc45d8f391da922ee1218477119e170403988bb1e723cea45dc57b054a090c46785c1117601cc79c8f6292530a9444748bb8aea223a2bdc2430af6541c039806f00da38bc6cf857f00da01c46f686a51f1e24a432a892e8af7090c2bd883d8b823ce22bdc24300e601bc0368d7f1ada36142bf84911afa233c03680711aea01cc6bf8029003614c4352846b1b1219446d1447788ee1aac039857b107a3d8c2508f60907b126424b8f6c8af701cc0368f1b1afd11de12185c1004e1aac2f6883d0af611dc44c8573124915ee038806f0af6126424b8fd311763dce2bf888e8af701cc76e950f0af5368e31789289acb125c898494d8942448a44cc06f00da367c2bf892488ef01cc037806d1c5e366c2ba89248487090c467894d08ee1aac6b244778486233c4a68d650486253423b8da30932124c03787871132413c0be8fc89eab08fc91848998486253423b8da3093201c4037802711323ec47d48ecb054a3e847a08f651cd20bac43e48998486253423b8da309321e1c44c817d206d2266121894d08ee368c24c87872a16253423b8da3054a3d5444c4f6f84c20dac7b5d4470c3d226624c8029003611ac3528651113218bc0be905c9b47090c467894d1b4635926e1c3172469368e23b894d00de01cc6d18fcf119e090c79c85e92a35368e4678243129a3ce42f494e708ee127c4678243129a3ce42f48da3269e52326d1c5e900e601bc825817d1f8935ae19c82a52a2d359e15b916488ef2534467824308ee35962f98787804a006c0f8815088ef233c121894d1e723d547b7807300da11dc3c38f6b1ace12446b2478780e601c403680290036009c2358f6b1ace356c35586a51d9619446af8d6b2a0a356223bcf6f0bd201c4037806d08ee36440c08db088ef3dbc2f4807300da00a400d80271ee611ac30a84771b7603e476586ab1ba2380411d8045053a0bac188826506861d5c3c34477803600a423585e9004e3b2c35586a50ca2368c2bb89290122)))) (q (q (ReplayFast.packedGroup 6 0x86c7b34d878c76361a48bc32d122d4aee10d937ca38319ac8e0516d865645b2949c4cf099a151c937c4390add48d631786f8a413482406280c901be456c2675233812602541ed52098046015494f84d0a37b037406f82db006a13328d3c51f065e03ca701ce031ba60a9483d4e03853a0a84701518184c20bca8adc1bd1e79454e12282929fd33fa43be514f86aa0e82833c1472869415e12f861890ff097c43f50518d9e412e2c886e29fd3206430c4fe587f652d27ebc32505313f5612e8fd385664edc7e8c8170ed53f3e018801f04e13f261f883f323813b5e0878ed6874f04341d34fc1848a0a5a7d8c1010df13ebe36183a49f4f044406346f9aa5a1be27cfc23b053e0a0a7c7c23f26493dce02d81589ee3114c9f14893912650747f44193832635b27b6cb5b18c2052c4e14f6988a611445294f67827252c27b2c23b063a0a0a7b0c10b27013d7e02791809eaf0bdc7a0c625048e09ba79fc07f15593cf62a385b89e77086c0ad4f398d8a10f430680369e6710dc9844f2b8866135c2594f298c7e530a792c24d23793c1e18e836f2441360683382a51b013b56089808a9d9b084408692329d8f105c9b584109cf704c490444c38c1e130c33849939cf63b1c4c5825f13253b1e12d825d133d39ee4b9898304c225d2733c119265d38d6122829a9b0f1ae435f91f1111f0c9414a47578eae1d7a43ec05901811d966c281831db5098e21884fb09ba011c9b9923f0e36058491d847c8487022c8d780df02bb008c242407d8c5e5322031c0eb01b201c4037815d00fa018c121888f093200f424984971f523f247e982630d5639a47d880f7054a21f429c86a509aa3f5c3178d871f4222443b294ca90fb01bc121806300fa05744478499092e3f4c43e8fd50bd2233e0c48f9090fb17042f7888f093201bc24b8fd309263f240388fa90d563ec415282631cd2039c06c8d871f420bac11683f710f9223e037806d00e2367c6c88495092236746cc86ab1b26233c71a8da10ae6361c6c7829d111d38d6037806d1b3e17a46fbc18d1b191d6638d875904c935ae29f8556929308ec7ab406380c6090e9348242925f1794494c59f0bb5248e2d981c6922f0f7c8d8491184d6189a47fd26f0eee503a465c36d277522be2a886c49127075c0e88e7a80c705740bb815d02f6018a140c3f30691018e036807d02ba04f407380d902ea36fc0318e2b091e38cc11a85e90ae238d42bf8917028e232a091c6bb0d860ea2031c07d00da057409e81751b7e0a0471980e701b208b40e784fb00e201b46f6812301d2039c031802703e6079c1fb83f51ad236b416c8091008603f41018df9062e08fc90993e5261e3882140c06d01ce036447f8e3129c617a471a857f045a079c4918dac848705740368243050205dc0bd8e148503090c03e806f00da365424c8fbc8487057409e94f900da01f403782431b2a125c49494f08487057409e94f900fa039c06c806d02ee0a04121857f1c2e21762f38234850301b40ae813d29f201f4a92848f1252384a121c28100da05740bb813d29f201f407380d91252384c27d88931b96252411685e71c2e082c45784d510ba073c038806d1bc203a4031802703e60fdc1fa8d6105b203f405782431be522be2f3806d01d603a4014801b004e11a42b0891103e6079c1fb83f51ac216e445782d909b2132c1748df69127057409e92bb12921644497428180da05740bb813d29f2010c0248d612496372a03ec15d00e601bc140807d02ee3ee203ec07d02ba0a040bb889291ff00a400d84e722e24e6c234489380e601bc0c88fce84c7036400d889280fb3b540ae828111fe3b3401e807300de24a43708d871ad605dc03e8fcd1f5e3e7c7638fc11cce01bc039807102ee3e9c01e80d900c602441758f07039e050c96f82631fa21d6427e94009e0f08ec1888f250e361d847954ec780de01cc0388fa71b0e3e7c11d831101ce0364783822d06da073c141875f24863c94733cec71ccd3c9617580ac9e0f03a407380d9268e104276ac8ff0502057476a817700e601bca948fcc9dab01cc0378929032205dc7e74ecd81d2039c06c932e9d8f039c06c929291ff057447f813d2a760a026b5cd6b00e6545c6c0c2a120f135be00d802704d523fe140818902b920f60eb80f9015d11de0bd8d9a85030574036807300de366c140817b1c5d0d06073802503ce0f840e2428180da3cca121d4510e2d08de35f856e82bb11dc140883d01d60a0406c8d6f0a7208dc0ae824300e601c4037806d00c635e47078de11b2a3834283820b0afe10c435286ab11fe447c6fd862f09061f1c6c08d6109d238447b28341060237ca6b7c23702ba01cc0368d6f1c1e38342478e129b4736e46de848f1b750a0623b926905013606048831101f61cb2140c281046e057423b807300da383c7068db5091e17ac7094281850208dc0ae824300e601b41008d6f1af2383c7068507091e10c47098da31d8e36046b04ec780da018c04880f911fe1cb26d1c06d00e6383c0378d950afe141c3e384830c5e1a9470c4d819e823d926b7d26908ed1e1e2478d9c850308dc23b807100da49a46f04237846e11dc039806f05021e1c2f58d6f24d205f47dc4d6f80e649a481e478788ee1e1c41e823700e6538c81e4787846e11dc111883d29cd0a06140849d046e01cc7b0806f00e6) (q (ReplayFast.packedGroup 6 0x161c2ac952d0c3155ae2fc9448aacf052c1b594510f2e112c3a984f501420782a38d47104c2526429885ed0b0e52961dd836b29021e5c63a87f520cd52661308a9d07720dac3ca881b27c61144645548787722ab2a38cb230a62287c2f68aef0772097c2c394809e2f052c0e78f169e3350cc8334f17965234cc29885ed192609b455185870772096ca28815523263c5c2478f1888e311c4330546983420fc28eec5310be13dc63fb873f033d25964b28bb29e2b14c42f64ceb8fee1cfc0ce49cd8d860fc24b2c4ab17522e8456085310be22d8c1118451171a14f48db81450fe651a440d883127c60ba433247e38d9e1bb23eec3f30fc6560c3ee955f290a25944e68aff95fe33ac5f08ce5194f09842fb8b25a89232fa4e6d55f139a2c941308ca70f2a32fc78a8be2997f0d341d68362994f17e4ac34b259e2a2c02564c34d075a09841b149cd994e339a4b2c3f30fc6560c3ee8ca716f91f761f987e307ea557ca4287dd164a2b244e68995140226bc4fd845304c217dc1a683ad12ca1872564ccbf028e2b2265fc3f51e2a27f2592c3f51e2a26923eec7e307e632fc59287dc99831394a38861c8fbb12ac0a58f711982114c3ee8f1516613306aaf948517a63304662834d29761b2c2fb94090f321adc84ec53b198d3dc678a8d448fbb02ac3ee4b2587e61f8c65f814b15922c925e8d4990f292b26aaf8bd108a631a43ca87f30aba1ad429e836506d20eb41308ac898d3206ca3e4bd18bf2557ca4284ab17a20984634957d0d9e13343768445088e19ec3628661069620bc3c9836898d32f54661834d075a1b2c1b1878f0e0614f46564bd19e2a2bca592c4ab0fc65214aaf83f3197e052c5e88b250156329c0a595851a82300c2fd86cb069a3dc4a214b25964e2c9484e86cf0bf631a25e8d487197a2f443678c6998d21e5284ed4bb15992f46a5d8bd09ee31e3c3cb87030ea6562265fd485095632fc5b58abd174a2eac22980ab0bee559a65fc4ab197e3dc4229909d0156274284ecf15157d3dc65b68f15aafa50242668445198f0f842dc4cbf974e329eabe86cf28121334222844707ba1b12634c8310dda19ec33049d189ca51c4a3e47e387ea1f8c4ef87e319e61f8c4e88c598cae33d2504c5210cf61ab24f2c057019127463f184ab07e62dfc6538b0319d202ac1308c69089e55ac9f147e387ea1f8c50483f32b060fcc1fa87e3134e265c4e8955b13fe55f41308453099a3dc401a8023087220741399095213a1fd44f2853d0ae6155a3f1c7e318b2195c6a84c5987e61f8c5d984ab198e2ccc0558d4708a61f725b7c44529491f8e1f995830fc612ac1f98b6f0296073cab28c59015655b43ee844d1925316665f82612afa133401a8023087205641398f1508a2316257ac25f142d1f8e5b7956507e62bd40a581cf2ab62ca4229957d099a008c222843902b216e47a98f5b03420f8458785731e9a10948ee47dd829613943ee87e30fe21d542ae9589a73e14ec0d085b8aadb0984229956cab0f206c30c5585875a300a5b7c3f316de560e488957d0999244601a8023122155f607880df2af92dbe1f984ab175217e45b78453158202acab3558181561392abfc11d0691559e27295670fb955f61a494f69223111c21c8910aaf7091cabcc4690c4d219e0318866aaef015c0615575829634dc5fe85fb0d960d341d694430f1e1c0c29e8d04aae71ad42ae55718222030aab7c7f50abd55b67b8956ba8e21392ab4c4470c25559e40c8616a9ef1434a7b55658a9e070c2dc556384be4edaab0c50d0999557e203955d8dae1bc2aadc43f0a2a1332aacd1472286123c89f55578cae34faaaac22d0be1554e29f853d19f1554619a86acaa9f1a943765399a73e4e64919554d89ce14342b485490a8e134aaa5c4d30a1a13d2937c09f006e05449375549804610e4aa25547905e2064a3e55458ade550e09581509ebb03ec7ae55418066008c0ab4ba38bf62e8aa9ec02304e154ee01891f681d700a407584d2aa63138c356552d8fea2072a94c6d50c9d549610b8131038d548e3c887ef06ca1ad42ac53dfa7be1562a8dc3b91afa1562a8bc6e11b6954561dc83ad148d543e2c48b82aa171b3c9b151d18a7e4e548e88556aa0f0424391550587722aa2a81c531271153e631e92c6a9ef146435654f181da08d2a77c3db23ca4952a73c2f90d59538e23c8630a9c317ec3648702a9bb091c31354d988a246daa68c4850c9d276e2f684f50896276aa67c0e9006d53262cc85eca98f195c2cc54bb875a510aa59c05f09e952c6134862693b7161c4ed855ea9571acc1b2548d906a20baa39c20f01e511c62388618a3bb052c2af91dd03b551466be855ea83b093419582e0a817037406d82e100620712a04c6cf0de15016107822ea803040ca635265862649929bcc05f26f1484e10292128ee308143b853ff889e51ca3e1c20b0f85100618c8400a333040c8cc4fc98d823f22973c11925cd22460228890a7ef0a9ca7053e5840e52aa9ebc50928094c4607e9310a7a30c9c9fb47f98a7a1fe29c0c21528110b0e18c82c290ab141442a48538a02214a427c31b109d2136035884c9eaf017c7ab4f2b89f23caa9bec21b124520f6021883ca6d708440b653398262533a997c10127fd4c9619993d0a583088496053038222502a97cc215267120fe07b883e9ecf) (ReplayFast.packedGroup 6 0x8b40a183bb0232076c356874f0ea219ec3c9883129561982a46c0291a6151c62558ba728e22e7c9d4c5f90a624ea42f8547f9e2e4f8a9d4c22d0232043435684f50cf6112c9d45471973e00a6a2784cd006a00a4011926ea89f037c286955497a304f42b74afd8a8e2af602f8a9980b615ba3eeca99157a1f741f98bd119b92af655e865715f942ce7e882b095fb0fcc57e8a990fba2f44859948519c142ce5e884ab216619ec66d85fb0cc220bc40c9432a1672f44abe90b319c150ce66c8af9285229d2697c3550da61b12634cc6905b52fee12d8a76957b1f745fd8abd1a5e557c54c83f317c6339c5808a0184c22804a134d2f953233d25ffc3390d592c7e1aa83f0957b2df454cc7dd17f62ffc55e955f290a1f74a2786cf2a1651fc2698445088e0fcc1fa86c506962e7469794330f2a34d458f8a99103650a2a27cbff157a557c3ee944f07e652345d185f10bda088c2c383f5176230345988d4528e2281aa6ec2612acd526635e83f0a89f2ffc55e955f290a1f74267850d26c61b1ca4685ed0b0e2ec46888d4b181a3514662853d0bee0d34a27548d97fe34eaa3fc7dd14e12ffe3ee8a7117fd51c613083ad2acd5136228947f289a2072a11c53d19f52ffe3ee8bfb17fd4f7e1f9958297ff2af4aaf94850fba12ac1f993df0d9e542c1fa86ed09a619ec22284470d8a0d2ca118bff0bf219844178793286750cc4c98cbf135550ce0a594bb06ca0ee451e4bff97f234b468b8cff0d9a17ec29f8bfea8471b3c376867b290a56329efcb9f157a557ca4283f52aea27d2859c4d3087203ac04f86f30812102c07985350d5a043c27a509d828e1562634c60729b92af63ee8abd14e32e8c1f98a70957b2af41fa89f698030ebc1b14bfb87e62cf25d1c50d17452f7e229855798d21fcc2ab4bdd827a0daa55ec3f3157a1f7469e8bd1aafa29c45d1c531099d29c6abe8a71099d2af61f987dd157a2cf6488957d09a52af657e83f3157a1f7459e853128e234ca59ecb3d14e329c42f84b3d829634cca4c8b2295ff037c078834894e355f42698a712a052af63ee8afd07e62e84abe8abc95fb1f742678ac787e655f255ec4d32a0614c42f88a7180460e9a500d447197d27eea19855e935b25247204965828e55bc40e495784be287a412c4530c2d1f761f98965168a19ec3ee8957135a209432b8cf0904b5214aaf89fb1402209432b8cec904b12ac2fd86cb0cc220bc3c98825197e096c3188a5508f229c2500c657160127ee2558bdf17b22f042fd86c908f2198441788250c6126b64b289570fba557ca4283f315fe2d1433d955f290a12ac4d6940907c216e429d89fb069a2af42388ce30bf6280255ecafb15fa17e4500c6cb17fd27ee2558ac708e22f724d6c4ab135a2c024edc1c108164b542dc49ad99ce11c62fc826108e1255e3ee8965168a19ecaaf948509562dec5bc8b3d0bf61b2c330882f104a2d4ca718b708fbb25943ee83f512ae26b44ed89fb0cae281a4fdd55f0cae052c6068c9b1a2252ec2c4853d2845276e32b8bb0935b26b45a2867b07ea557ca4284ab13b6195c50189b113c617ec365834d0a7a2ffa4edd55f290a195c4cf9574935b195c5cf899f8a6253224cac3e10de1255e4b283f52abe52141f98957133e268c4ca89fb1402329c4d7499f968a19ec1fa84ab133e26b42fc8661105e20645e8947f131926b65a2867b07ea557ca4289f9135a17ec365834d0cc227f44179409213a20d24cfd4850956267c4c589a10bf219844178819285225d24abc9650fba2d1434a83f5097a0fcc2558abd1746276c4ab4b2b8f2a206c9db49db8296557ca4289db28120f842dc853b165609845fd94bb0f2a1e5c40d87f50aba11449db8c9497f72fec29885ed2b122f224edcd3b181a2cc429885ed0be20eb413085870446559a4abc14b2abe255c60094bb1a8a34bc3cb94090a6217c43fa840b2722276a595cb2b159e17dc663c6cb17cf0d3497894ba97472d1433d955f174650241f085b90a762f9a5ffd48d0cc12f9e367814b2abe2f9c2fc8661105e1e4c3f8956d29761574130845115852f9e0a5948517ce52ec3ca879710621fd433085590bf6161c78a8d2c97cf2f9c5ff8bc70bf616249ef866098b30d3436587029747052ca428ba30bf219844178793103252ec5688bd184c2509a5d1cd412b0a300c2fd8bd128852d1637986ed0d76331a55ed55f290a12f42608ba3157a2d145d58bb10d9e50243768409091a2e243538a3305322d7c19f827f08f242ca5d1c3f5290a12ac62c86cf28121bb420583e10cf616e429d958d0a6217b42f88587045a043427a844b0aae1fcc40d883128fa2e8c330558d89562aec5cc8b9b0bf219844178819285228b262cc4bd173e14c42f89485013e12ac55f88d9174e2eb42fc958d0cf61984417881918b156363798cf3a7a21ab262cd429146925964b28c5907ea277a62cc96518b225941f98b7f19e62c0c674826102860eec78b9426ab170d341b14f17a88e0daa4b2c7dd12ca3c5c2989587a98e17b2a52c6d907493c5eaab8964932f508ca2149658fba25941fa89f70a6217b42c383f313fe265c4d38261028e5292599c119267e0d224b2c7dd07e625940a595871e2e2ccc1308d3d0a6217b464e95898b0e0eeca40558787e61f744b28f1728e3052ca38556d86d60da41d586b50dc6))) (q (ReplayFast.packedGroup 6 0x58fe12d82b0ac7b096c92a563b874a58e609a86c4ac6f037406d8416969f2d3c15e8bb0ac6b354415e8c4cac2358a412b9611006d58ce33b868f05b158c669f83a72c5f16642f9562986ae58a2b16d62b0d594a6e02c929aac2358442f1562b81ba037c351562187ee2cd2b0ad6212c2958a61ac8036ac4f144429c562580c62222b11c333052944b6862908b05423852806d131225a431488891251c2a44e4806831f0c5e08148cc50459f7e411470b562185560a746f0561fa2ce00dc0a6856aac3b327c2268cf4ac371b0c1d05487a90e2ed2b0cd11121da10848215617877628da818cf35206206246fd5615a15e4fdc6fd56138db61b12b08c54f0b79583e1dd83b514415836096812f0d89582e1ac83a0ac13084c20b5515aa2a28dab03c34f069a2ee25deccbf17793ffe1e5839e8ee308fc3b84b4d953609fc69b4b3787964822511d0d9215e438c7ff83d1169a288c13f8b36960b2c142c68ae2ac0b153426656038a6217ca7e3cfc70b1e162c63944bb89e24e2425d91909f8f33442c68c669f8b3dac1b14d999f8e366424b8fc4ac0317e4a3d48ab80c622aaaffc0dd01b61062afecb2d04c22eb2afdc26104be2872afcc5ed0be617449d355f7886e1222afac5f90cc157ce6e58f9b02fa4062af8c4b119592436031890cabdf0d34ad955ed880e52d2a40c147290157aea188d6a8a4f499c293470b8e1635aaae0c6cd2b8157a6ada82f4ab8317e4ae055e781be178aaf2d4292b6a519a5efc53d17bd578e2279456abc31b847db55df88121a5437755bd8d9a56f456455dd920e1bb2aedc53f0a823342295c5330a5603caa4bd49722d55716ae28362abb311642b755d780be11ac01a826eabab1ad42d355d382c63e22ae8c3b91521573e25585a4ab9b499c29155cb8f6a1c5aaa3d5472b6d23fe18788feab93042418a8784aadf55bc3c7495784c2255aae3c34d07623c62a96c261089e54b2ae2d44727c554b665f879510365482a2ec6cf0dc60eaca2e47df903e1dbc8af470baa5a4f8a26fc7df09bd161638588148aaf112c2ab40eb86ca03ac2c255c380fe0ad2a25d44b0ab9171606a880d0b895706130834d0e062054a1355bfa81247642ed55bd869a4bc29efc25f27bd56ee1a686cd1069255e4ab8ac0ab73098419f82eeab6f17e433142f384c20bcc972836aab6b1e0c40f55b384c2517a7eac27f1fa956c619791daab5f1e4439d55ad84fe18caad5c5170bb556a628c8b6f09a5569ea4b8660ab4b00d42a855a38962137aad0c2612b15567e3678ac6ab3b54b430f559b8d9e16545635599828e27ea424c6c90a7a2122acbc58f0b1631b2acac0df0bc1564e0778538ab2319ec2e087e2ab1f04d40b7558d8daa1bbaac4c67b07f6476aac2c517099d55d6255844b09dd55be8e785a698030d3412d8c00aadb1704330867b0fc53c660a38f18aad3145c2665555889a46da37bc6f70f6e115aaa5c6bd0ddd552629f916aa78318049e0554587762d82a81c5170bc1538e03188c285a3009c12b82d101e54ea69d48cdea95714d427853a999121624682526f9f7a38540be9042a41305b41cf515b899e429628b85190fc542462cd85689d130e7c36d4d3d8a3e461a653c35b06ba00da645c60704ad2cf6aa584f295eb0c8c16d4ac787821b8a538c0f10bb526568e086c492d3117c4a9c43909991f7612d83628853465413540eb8f221fea051c055018100a601480eb0fb900a63ee8547132a00a42c893ad0bda15a4aa689530ea100a63ee899507e6151c2dc81c12aca456c051809f275200a429885f112d20f9411680dd021a046427a86ad08be118453886a32abe10a45d84a718c7a3ce24cac9950fba151c2dc80a307c2502469e4995814634ea4a9c50d099a0fcc48844299a8a2cc46a58ca71819028e3ee8429014616442f6850d2a9a2e8c2668547087215a2051c7dd014603ae07583f5158e2cf426940a388521f742a385b901461b3c4ca40a38fba151c2dc80a322b65524469cac7099919f61138e8881472e8421486550fba456c4fb84290a8e16e432b83e507c20fccab280a30d8a19f42308a708cfb151c36e856881474eac69985f909aa12acab4824b0042551422584e728fa205440f882b0f06234c33286610cf60c6c35683391a0e322c5918d3912a6482423c82f50cfa429484890a1014608349704a718dba05449cd4a0184c22bd2214c42914e2280259ec445004600cc01a926e94032e7c2148d3f07e62cf4aaf8d31164228045fe548d8066008c0a854718db21834362544f80aa043c06053df84c228529d4c0ef289d2d162a3856927361d4621c847180ba11aa214c47127be11c43ee854708be15bc21483f30ea22e7a214c7dd08e20fcc22f85470ade456c3a889f508be151c2b78751027a16e40d084ab0ca22c849d48b45105e20cc3c9875506d610a40ed4b459a6e17ec3308b451a7d4ea612d8a9aa4132c8c12d8a9c968b19ec5a247518a6217c490184f488e31f748ad83f30a8e55942dc81c128e21d4490484ab22b6151c2dc81c127522c842558d3f168a19ec23852098fba456c2a395650b72070401489f50fba151c8ad95650b72070401487510bf20fcca3884ab164232dc13080ab1982112c904856f046205441138afd1cfd1d463ee915b0a8e55942dc81c128e2068425589fd291a34c429885f10446) (q (ReplayFast.packedGroup 6 0x17ca603d1eb0caa301ab4cc6cf0dda0cd4a0453dd8286496a5f9c6a517e533ce40b861e97e7303436787e30bca2b1a350c6d50d421bba5e9c47922492b3e0a5925a935f017423448038d5e1fbc40185f10b8217345f98d6b0b4a112c22684ab09de2f4a472c5d30be1238e08d92528f6747b48e2925a8d5f5a6435785e7158e3032357c6af17c25a6411188e511c61bb43789363066a0fec10993a7082226bc3d983bf14851ece0a283f317d62b3ca1a87f70f6610b419f8a428d5f5a6447288e30d5e1bb43789363066a084c079811b0bda164460646af97d65a642e085cd17e6150460686550cae301c5e486c927ba11e467986ef0cf618c44118829108a1ffc2c686ae99e717a42e888e511c61bac67956998d9e303247ac69311e955461939550ad2f17449b1569586524fcab49c5cd0be15a463b28f4b1c2a05dc7de568f80b201740fb516d8ce645b4327568d8132027c279568b8136027c2de5689a7564d9c2775137a26e15fc892566b8d761af409d40c582160312932c0fb24c9533e07194ceacb31b0435c83a2aca714fc2ae42d387ee0b4ab27c5470a9647daa78c0dd29e1574602e8156aa770d648fb535ba1760a847054a238c0e3b6a169d48705a5131eae88b9485a7288c69f953b2cb2288c26385871a7e54ec48683f505a64d6aa9dcfc7098d0b4e301953b285e4e6c9d7805d03d607c422e8f3d0be6173c16956358d1e598435642d3ac3e22e4169868f0ce5588615e82eea9f753d46da94fb1af1131e1fa84c726b5587603f84a6a6b72cd45568bb5189a58d419f825b26b658f28fdc5470b7a07ac2b7506f857a58f44b7d4930cc5131e69f8a2320de5964837896f1a7e288ca9d83cb098e11948d78b35155a327c5da8f3f04b618946e544c78a8e50bc1fa86030c4e15bcb108afd24f6493c0f581f1098e593c339506f9a7e0fd451191fb0a6213d4278844b098a33d459a8aad176a3134695825b20dd47eeb29961d2cd647ec59a8aad067e0f2c872566b966a2ab45da833f04b60f2c83a566588f23452b2cc53108be13d2b27cf3d0d1e1a9c352811f0b9e03caa9dc3f50c06593cb2c809d0c4e59aca9d9665127a5904352868f004e4e9c2f885f30ace178c10d81f6ad0f14c427a568588ba5a0e2a4856eaccf1a243395659ac9e4facb33553bacd6595a86dd0d920da0bac7525073aa760b62754c09f2cb13a6e74d90db1d5a0ba483f4e9b9d360b941758ea89d373a6c1739072ad0316ecb3fc5110bc159f606b80e3069159ee19182dcacf3244426956778bc216eab3ac9110999598619183290ce5594e30183f52cc2594c48886a72af219cc010967386460b62b38c2bd07a9564e06d9592acdf422c75c82eb21d959b619f82b48ec703b43b151fb80be47ec234566b8c06189c353893d0ce610e419184cb01be0d22988c047262159a612382deaccf5884b2696658d1a53dc49e47658eca063c0bc8d9eacc7037407885390d5959869f5965f8c0659763538672acb708648fb538f80624e3aaf8ccfb2be23442b2cc439006d595e21c9655a9ee132ab29c93d0c0658cc76dc021006a55e2467c8cf1e0a36140be8edaaca329d413f8cdaac9f180c33986770d1a593648884caac3b587466448cfac96233c6cf564b82ea05dc6df56478d4a17caaf5c10f2c5949f619682e0969f2d3c55f42c58cba0b12837d5eb24a93a2622284ca94470fd4a438a22977b0e941d0821d02d9288e8378e8903ea15bc51186bf0c4d288e93e805704b234fc0f9906f1d1219442b7853b0d761afc36185470a92152c18483cb03da09acb2382450be2170493f95e7074a0314b2686770ce612ac3538a230f1e473c2d28d2a9447104c5119255177941be1fa906eac93385487682a52189579e06d95e6a0df34fc1fb8e892c92189c30286070c060b7c0f681f32c9641ba15dc2bb2421593629884ef232217c2837d64d0be24644277906eac9b14c4837cb35155a2ed467a8c9f199258d412d844d20dd592e35f85b90b7a172c266962f8a6258bab24cd3f07ee015cb23924b2c5d591e29893a2ac8b0cc414a5503aa0616f2b21c3350d4558d6b1a8b34ac6331341fe8c109447288c51b833f15815886301893d0cee091cb195611898213baaedc4c91279440619f915ea1f7381487d849322013cb67968db4a32f153c0dd9197284755a42de51978b6e16e426681bb232d3356aed942319a9504e0db85b8a74353dc26750dd80c658544444e8987ea3a22818c62f15493a263288e88a05b1b64b1486c49d135884171929b00b23a2408780c508be58c2744c6252c420b8c94d8083039e1ab474493ab274213aca7b941312d203d408696370cda07b40fa83cb290e4374816903105ca42246e590851fd63c4403284fb024a484a816cdf3205a06247984e89ac420b8c94d8d3f0d5a01641d385f10a3e07b43128621010602644b794871d124c5cb1586a3018a4634076833308b658441e1961521ba47a652383fd14a13a264b7962105c64a6c02c83a70be6161c2f8851f0b82188404c9641065e00c401a8e8908d202dc07985cf0aa2504436396430ff633d468a8c9f1a9e14f48f4564392de026402c8469016e03cc2e7844b0fde34ac6b58cf49d1300c4a0b845f0ac2504c1e5927f282258dc74450dda1ba420417290e2ac830b7cb19893cac2b58546e593f720c1) (ReplayFast.packedGroup 6 0x2d0e5a18ee6989331241fe8c0a95bb30141fe8c4495a72b4c1fe8adc9d8b3b146df904303063e42762d4fd030a066c7c44e63830a06440cb8ec49cbb036c8bd4ab5956a0ba41728e62956b39741738f98931f0084061830a93172ad44c7814713152ad60a1814515695b5e2a095a6a5eb040c97a96d69db700d41288edb08dd5e3e27d84950a515e362858812af1707142dc57898866135cb6b865d0fce1f4425a578786da213abc2c05d02b15b5e26b96d6af070c6c3414015802a11f24ecc9d9028e2682bc0c147028a269ab3bc2271301177e2ef967701e55dfe09b81c4a9ff0a541d44c2f97ca0ff461754f5986e0ff45f74d8da9ea53eca7f8d7102f23632bbec0212ef700d42364ee38156052c0f0489391263b8abbcc45f2d195dde00e802d04e1569e25895a70b4959de07280e1013e026cb3b577585d20b9c787543da07205f47da4ef7844e050c77b4ee1a87a3b8273fce7f1fb2075477852e5844e050c77841a5ac7a4b94b1041a3834606949084e8183aa3a02bb9d25f24a939c673a8e70aee3026404e8d5d9aba5dc46ac82e51abd5dc617382e91b915dbe07180e108215db604e809b2ed7101c58f4def813e027433b4ddd9bba19746f752b18ace11b26e3c84d25624f926aecd5d1b8e0bac6f857698d16539cb565767a7564d9c2785765806a00cc1af57638a8212c4add882f0cc108de22f823712c15d86019854d2ebf16f4b8185b6aebb027404f9316a9631194a5855b5a82e361c339461d85ea56d430e5759aeb22df2badc40d01e55d662298b6caeaf16cc8c34241847609041b1428784760a841435755945a2e6412e8abaa617017c985846c9403280458d825b15295d4e3598362aea3483430b428586220a12ba7cc5f029627023dbc7bd0f6d13b6276938a98b317dc62c574d848e5b12ba5c2210bdd5d264ee8147134915560258554ae8f18243395745859e0b5c13755ad8d9656b2ba1d25f2c7d5d061a686cb04fe0ebc3ee863310421e3ab9fc2210bb55cf612f83af069a517ab9dc64f2e760e461c886c4ae770cc4a575739881e05b2b9bc4450b5e134ab9ad60d006d5cce1d083a5043a58ec0b657318b7a3cec2db572f9baa1264850530180424c02b96c45f0ad15a5628f9694ae57147c28b9382ae430194033806b1b3503163f1932d23b5013602680c48b0b14fc2fc84530c2e12c42c2566780ba15a28e4d1b50a7a4722a1bc541286d3f7e304966696875c845a181d51fbd5ca617580fb23495c9e095812f0b715c9629884eeae471a249c1572183ae2d0a736c1d703a239b2b0dc6bb2c3548d62849234ae3f03dc040571d83fe041c3964fe3865e0b82782c6cb04fe5a6a779c50f09153a1e2f6811b0bdd39ce73981d503a23a1a739ce7303ae3f8a738ce711c99367e6cf8e409dd7008c8bd4ee39ca63bbc0e98f049d0b3ba40e98efc9ce33bfc0e98eea9b3f3b8c0e98ef296873a140e88e70959b2a8451a826114392abe12d825d174d24264848b4304b62b32484c25f04ba2aba3adc65d12111d6602282eb0eb2224238fc75b0e3d0666b8e8199030205fc70a4199ae3a36540cc8d9eae3b065c0ca817d1f793b96b8e81971dc95c76b8f8d929f435c740cb8fa0ae3f0604703571d9bae06046c7571b85320a541c691f0ae3300bc2355717ac1a0542b8ac12703615c4ea0882d8ae23145c2d994b8ae1f145ca5c570d8ad6152c0b6570b849a4ada7c0c59f038d36b6a0891be9b17362c6d6817d1f015c2631d86c49efb07fc7be570788d600cc0a84d8b832e06046c557058a1a254ab7fc01f2dfd0f5e1a983d6ae07086c0e25701843e05c2a7fc18b044653d4a7f94fa9cdf02540498e6eadff00cc23556fd806a00cc1af843cadf705d40bf8e469f2b3e6c1b78f949cbf397c1b78e648f771eec39056f99356260413f89f0adef09341958292adeb5aec14c813501da05cab79c29901da05c2b78c04f23515bbe0278156addb004400b9230add7089c4fb56e99b0e505431356e7892a148ab72c4392ad15b8e2858686adc313142de56df8b9a16e2b6ec12902dd5b6e1998298adb308740b8528382024a0c04056d789f21492b6ac05f04e55b4e0a2855eada31afc2dc85bd088e55a27b8cf710abd5b3e39f87f6ad9b145c26556cb856e4c4aa7bd4f70d1a19c2b64c68d0ce55b1e26485b6ad8b017c7544fb186223ec2a8ad51507720ecc5a35225841e026c08d9224ad87083c0e256c183ca083c0e2802527215afe08485248e4f019439356bd8cda00a4197866d05f20b72b5dd1f1052d220604e809906162202b5cc6470bb91e3608483430a4a1fac3c654cd89f615dca6652bd822e01b411092bcad6f044c2f956b5813a0cac07956b38a0210d423e425585ba0b6412a8670ad6304c49be52fb84164bea2aac4310922155422a56af8c0619cab56c68b0ce55aae3f787c89f4305f47d056a982020202b53c609272d5a968e281daad4719b426656a1869e1c0ab4fcde10c5e383ab4dc35307fa0deaa84c68b1279510611b8626a4732e8c9c44f5d8dca4b1a326c64d2c4510061028400980f02fc279489181f622425f9c12926d5098e033826297d701ac7ae4be1812e51025e4c2a12a11200e317940724720a22357cc0d2d3616445f08bf30d5e17c45e48beb0a7a161c40187fb0b82301ab4ec05d2366054ab4dcbf30d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c27d806b090203cc9e38e410c5e395c8c684211c914f1e24096b50666390c72b809505ca57223c2c09505ca1e12950d24f1c7d1c8e9058f8e89034f1c24098371ca260ac72680ef093a392c2ee863f2d06395a240d8371ca2120427c8e4f3056464c7264481a78e60e471e8481012638ec10b864c8903120472096831cae1c8c18897fa8e475a0c72b98371ca23bac39184811c8207e495082a52ff560e6c1b8e511dd61c8c2408e4103f23b5410782131aa638ec7248093063a4a8415296831c8a60be3538e569dd7040c083980a8e4718a43918d533056393407780db1dd61232391c62930563934c1b8e510902390403481f901de60bc24693ab086e393c04b93e10e4560be2408e41063a60bac15d8371ca21204720806903f260e471c821d042e087c1088e491c76395471e831d0126041cc158d53092e49dac1dc48f265560e6c1c8e3d02fa4f1ac1cd8371ca213ec2408e411daa083c10a82131aa638ec72a8e49020615fc4285837b06e4f1ac17d82f1c9160deb4198358d4a395ac19c10130631aac722582f842608743268e3cb0475044170581f820a0404c05ce3d1daa354a240c481278f60ac6a944818902084471e80ed032a602c7234481b0561202507c647052912062408e572d06354a240d82301b600848bd84811aa619360be8e38890309141268e43049e120471e820f042638ec1f88e4907a21a9c7218e3f1c8a0c2c1728a0e8903120471c80db01da19346a9917b004201441498e3f0716391c15497b28c9b120471c82111c7a03b4b4181951cae391cc0f838b22a51206076982f06da60ac6a9968302fa01fc72b8e3d303e083c10a8245281a4f1c72a864d0c52393497d857f0a0e1ce43e38480b05f036c0768293004209148bd8d532d06607c72b582d84361bc2c15c0db0115608e07692b6b03f38fc15597faad075a0c72993db032e084471e5683ad06607c71e568381da05f40ca8e391c8e5a0c720980b8716602ab41c0ef304e05f471c81951c8e1b8407f81f900ca08747248321042e38ec04980d5101a4974407821f1caa608cb71865b1caa38ec0fc80ef0b323cf42e385a11c9e134c21c9682b05311042b758238c5218bc2458e4cb03f609c0328211041e08541098e391c763954724981f1c82608c190809303f203bc39688510f5e15fc3428e4d0c52122ac13c5090a0a3934c12d1931c9d607e0be8e3d00ce607cc11c1010206603c72258218afe1202c0fc2131c920c8410a8e550a16083c71d809303f203b406a872d0f5a1ebc34286290532505c1b684011c8560760088e43090618a4a0b581badee0254721581986da0a4ac0bc1030e4d60569ec8d88b02719ccb9b5811a2f6354ac07c6ab1ca160363128270b0170a4c018816eb0130c94a0a82992f8e38fac03c1192591601627c84330969600e0108294b0033b540bf8e3cafff13ecbfec6a51ca15fee3538e44a52318a41958e43064a39141998e5700ce0c34948940eaff30f440da40138412019c1bb94f30f82488c3b08013051553ce006800f29e5468e084830d06620cb47208e432f3a5e8471f8dc323465eb2bfbc30d064a0c9c7208e49047e0ddca54c28b0e6a52a2bfac30b05ca0aac50857f39c725fc61cb8e48ac7304ccb1c57ef822a5fb66a997eb82323622bf4d2c11cad5f9e0be97b6afcb15fcbdb57e384421bac33685bd0bc55f860be8d52afbf196c17057dd8302394abedc01d01ae45eabecc06d022a03cabebc497093239442f28e52afab07fc1898812afa70fcc7f157d1812a0c643e052a786220c5c72292a71c855f3e28986eb0bca1782be6d3d92f9713ec27c84ff1c9a393c72b97c98c7e4eaabe3c2ad0542391c1c58e40a78710f49e157c5883a0824723838b1c7126b6bdf89aca2f304c40b649ada6de391427c810700d6025cb8589ad1caa08048bc49ad935a5f0e0fe81fb1c724ce471d49adae1601ac04b84f9020e204c4d657c1a98a4f824d6c4f9012e493c71f89ad2f8239324d6d3190c52191c4d657c189f21f94a628e4b27c2123c291570b861a0c3c18883151c863904b858e56af7f123ca628e4aaf4b0c4427d806b0212037c28f85191caa393c04b8ed51c7a080440987e52f7e123cbd257bf89f6148c04693e0a2a3082c10391511c715eeebd78e4502120aac01f80810e2a1facbdd57bd9c8a0aac0848315282e0d0c1728e42af7713dc0848528af73044c9ec8d532f5e0aac01f97b0af6f05cc71c57958a0e5e5472a57b5864e084c73357b3a6de3912bd8c10301015ebe24b848f1aa64bac72557ad85ca0a741a147cf82121f3c3f28509092e14a2bd5c65d277e1de43d79782a6470c6c99157a98a2e5cdabd3c4332f4b02347254f55812a3d52bd1d3bb1c755e8614e82a51c7e354cbcfd79d25da3942bced7992f37493c6a9579982120c7c1529797892e48d2b82c4e72e095e5628084fb1c9e394404f92bcaf270c449188949047e38fcbc8c9171c855ac634084d50cb61332a99c20d040a39542d98e3aa6d313540fc93691c9208141048e3b1c7216ccb5881312a654da628b80cb019e07e43759643082e196c33683cd0a4a390c9b487e6a9fb1bac20c542d83f205c28a8d3bd1c753e4631784310a12120a7c4c94b24b138ce31e942c8e5303cc47a872926c538ae7198e2b092e4542719c48f092638ca773c3bb16d9) (q (ReplayFast.packedGroup 6 0x39347288d530c5e5ebc37c82a71c8e0e1ca1644b789ee033472483971c8201a40988e3b0126033c06a925d0e5a486c40787d906ea395c25b85151c9a18bc3b887ad8cb61a023b8c03107be0b822d1c0df1082604225bc1311c76024c06784f7072e390403480d524361cb43ec83751cae1f0491d80df0242007c0188e4f06f20b841e693e51caa146c2888e4d1ca218bc946981086f3393c72b84f70126033c034872d0fb24974407865b127a0de42d08e550a363934317868086f313dc019801f097212dc21984d508d6392a1bac4f7024200c428e851f0a32393472a8e4f0b424f9421a97de819b0e5c7208069026238ec04980cf024200c410280cd04de1f5490d837509ee147428f85190e5a393472a8e4f0fb216849f2843507a23e7c25c4375819a04d40998e330056009424080f30faa486c066826f026238ec10283971c8204840198031107260f41ba8e4f2dc6534c8c88e430b3e5fe21bac033019a60f4a618e4d04de04c471d8093019e08141cb8e4100d204cc09a802b004a120407988390e5a1f643ea87ad2436048401884350ee2534c3518e430dca0f4490984010d8a06d41bc83750bea168c41a874f084a07823b8c0690902196c25c859f30821b143358770b0831b942f1583d819a09bc0988e3b0126033c10283971c8201a401981350056009424080f310721cb43ec87d5243604840188e55307a393c2d093e507a2390ca69865b307f12e421a92beb07b38ecb7197458b72134ab71c0690cb619b43b8c7711c8520e641c8e550a0e4afea618e4c90731204a618e4d09f6394441c85011c9d20e629a85372ad21a2c2f047d5819a09bc0988e3b040a0e5c7208069012604d409980cf01aa1f5427d84f91c9a393c32493aa8fab00cc0998135019a04c471d82050126033c1cb8e4100d209bc06a802b004a120427b80f30faa395472893d9257e38f42108e448fab141c7268649298509be012802b090203d477580f30a263942066c1311c7608141cb8e41019e009401580310902395c13780f51dd603cc728850f0a2214347268e551c9e18bc2d080cd10721f54b7188531f3f196ca698e42819b3bac72885111caa143472785a1019a0dbe40685c684df395c13781311c76024c0678205072e3904034877524ba203c905803306de39547cf862f091239327cfc3971c82033c01884812dc6196ca698e431f1e3c1e1b6817086df0e5c7208069026238ec04980cf040a1dd492e920b00664d64726862f2e8a391c1b78f071f3e5e841538e3f1c8a60069618d52ae8b5c041cb8e410c5e01a40988e3b0126033c102925d241604d4099801f00620db41c78f8f051648843628e4304765e84a698e3f1c8a180cba293ea8eeb14242828e4d2756393a137c48104de1b640b8426f8c52395c0988e3b040a0fec1cb8e4100d2024c09a8133019e0484019801f00621b14304860129a6390c1f8823f07a21dd416182c705c61974727980101aa3d5490d81b504de167c71f919104ba1bd4622580180665efe27f85091ca24c2472647758126033c09087752482486c93c81b50a1214142cf8e4d2356393a1cbc4812f7e0e5c1c58e491c8e107420f8e451cce38f2befc4b9079a5f7a48fc48102e1033e067891f1cad5f8e0188294819f033c186803105260c8472480cf072e0e1471c8e47030660046a957bf80620a4a95bc4972f7e354a48fc0cf061a00c495b40d387e63c941f840cf861a009401580310902390418883171c8a390c06780d309c60b6a069ce41062e390c18e8e49123e0fb4067831f1cae12040698e55254f1bacbf1854f0bc5034e72083171c860c7c72b866d1c9e196c18e8e49123e0fb471d83cd019e00949538e5101a604842d093e50e961f6425c84b7086a4f84c1cd38d1c99247e72083111c8a1204015830d019e5f646a9831d1c9200949e88e3d062e390c18f8e5700620b84208891f06b260e409a864c819f390418e8e49061a12040678417062e390c18e83df1c91033e18f8e570a32393c28f8e55062e390c18e8e4901a6033c186812100621a6c17083cd07da38ec2d093e50e9620442e352a7863e395c2408513254d60e6373866b0d8960de37686b90ce160ae3f183c8b0430834a1683871c916026240816caff705b471c57c7806a122293bc20124ed5f0e32e8e42a9530c7c2bf862f29515e1e7208641282d5cde27f83210f814d7672482091c72081471d81ff1c7a079c9ae56a9854a5aa29e3ceeb00d253147258785091e39544459276a4a70cd40368481022a5f6c20c869301e546761949252802b005410682011c9238f419384811ccd005624b8eeb0a1201ac18d809501aa204c396919d0e1a1f1c9e397370c5e3904a0a8fd71c7e0db401f8081301238e42bf801525f55cde04a831b0a124f1c0358eeb24ba482c39687c7092e120437f98211c726024720978702e14f1e0358eeb0e5a1f1c24b84810c521bfcc108e3902da05c4018801f06b204d4be393c11c7e0c0c13752a1a82e0a547218239058b0c6c16247859daa38f44d68e4f0a2e027c24087851c8a045494e86a71c8218bc72b47858c521e149278e3f053a390404591af01ba600a3c2ced51c7a5f0c950970b0c523b5471e89ad1c9e13ec775806b00da4f1c3c28e432e6e395c31794171c815cde06e85170cda58acb9b86e52d075044a6953c78a2e) (ReplayFast.packedGroup 6 0x38e43148e490c82395c31d857500ce0a1c72685090406033c049925d101e1a1c72181af079a1eb4a0e41af850e393403d8e390126080c09080cf244615dc729857f1caa019c93c8743084206bc71e81cf25b51a1e1438e4d00f638e404982030242033c91185771ca615fc72a806724f21d0c99a81cf08424b6c71e4575850e393472b850900f638e4101809300ce033c090803300620db41618e45303e0a4cb7b927924ba03c47218743101e0f440da859f0ce6134c727865d0d0d0a1e143807b1c72057c03d8e39050e20e472083771c9220346a987750aea18a41b68067019e00cc00f80250056120442a891f1c8a211c728841908223bac36a8ca70c7218fc3628e57027238ec049872a923f033cc0f87750aea18a44068d53054a3d54721807b1c720a1c1bb8e4906da5e4c04997a290ab0c9c1968e451c86607c1528f549073191c2ba480d803e46ba3bac01f0eea1f568d78d528eeb13dc143836d00f638e4012802b006212040be98271c7a395c9928e4106ee392419a97cd01e51d2672493c91c851d1e03d8e39004a00ac240932d023a392494e83771c8115d60198488850f00cc244931f0a36395403d8e3909ee082c2878e511dd6048406785151c9e025c91185751ca6019c92e920b01be007c314917b1aa6060c72386470dc239042cc8f8f05120a1c2a58e43054a38fc2b78f571c89192632480808e6b0a94b548649800e0a0a25bc7351f1d0e5e07997d92fd90dbe6c48d5285870c940189818819b488c043c36d052d01f63a487770e8a1d8411f837705860cfc141407b806601ec72b807d257e033403d8e5706663904043832f1c86007c06e83291c8a0a04902836d123d0a061529810810f033403d8e570666390403481311c760cd4724832f1c860f4411f83291c8a607c14080f10126033c09080330ebe1d8492087430f820b1c0da85010cb60dba03ec07b1cae04d40998e3280f70a0406681311c76024c09a8133019e021c7228325072e01ec03e919b1c9901f672080690a1249e4775980e80f70e5c3af80cd010e39141928e4100d204c471d83231c8608fc1408093019e1dd493c84b71c9a01f49b7807b1aa512de06680f1006612321cbc1311c7603340438e45064e39241918e4307a20c94720823f050203c40678121006649043a182c7036a196c32e836f8b3e134c7274087819a021c72083311c920dbc20e8e4686df0e2c48f4087819a037400f836f054a5e846a980871c990de6c0f862f12925e7c71f436f80665efcc0f8281026238ec04980cf019a03c40198481090a39343178f0724410a0606680f101ba04c471d81350266033c019802500561204065820703f6081472a8e3d1c92463476a93d10662395c6a98e451c820a942438e4d246a5e6424c8e512456394a066c135026600cc14084b706f2395c1b7802b004a120414080f301ea033472483971c8204c471d80cf0c5e14243248e3d03f61f52324c0f51daa4f642e3d7af246a354a1bcc36f00560094240828101e603d40668e49072e390403481311c76024c09a8133019e00cc3a388550cb62a3c727864906f220e4362866b0832390c1b6823f240a1d7c3b092410fa21f0416381ab0b8d0de624080cd06f23922324c481026604d40668e4910aa2a3c72786290c9220347264a8f8cd20de436248558e8e0a040668e49026a04cc7199642901b0dbc015802509020a0407980f5019a39241cb8e41026238ec06785010faa07ec71e8ed527b25ebc37c8d528fab024c910836d2db11d1e1b7802b004a120414080f301ea033472483971c8201a40988e3b012604d409980cf024200cc01886e70dd61b1472a82070b46393c28185a101aa4974396921b24161f649f283cd0b8e0b84721930f2409171e32d8609307d0dbe1408135026600cc1b784b7890e39321b7c02b004a120414080f301ea033472483971c8201a40988e3b0126033c090803306de395c31797a10a123914bec93d1023a354c71e8e51054e07ec72380d524ba46649a2921b101e393c1e681b50b3e1a1c32d84d286df00cc0988133026a0a040158025090203cc1cb8e411c6620e407a80cd1c9201a471d8093019e0de436284b70dd6395410380d5101a0dbc72785a38cd25d1225bc48108321a9c1c38e450546391a1bcc6e7073610621b7c2070b42171a140c0cd1c920e5c7208069026238ec067802b01be13dc3b8836f06f239341408e5725d2147c28c8e511caa393c10392b728064aaa140d7a11c8a4dbc6a982a71c8e0a049a2437986de0e5c7208771096e390c11f84f701be03347248069026238ec04980cf0242146c28a851d1caa393c72b82070b42197439687470fb20f3442a97a71aa60a9c1528e47268a39121b7c3971c821dc425b8e43026238ec09a836f1c9a146c28a851d1caa16fc7278e57040e168432e8379151d0dbe3ea8e51072e39043b884b71c8613dc03481311c76024c06785a31cae147c28c8e551c9e081c2d0836f01a9168e11f84f7026238ec067801f00fa18bc3b38f550f8e081c2d18e55086a210628b8e4e8fab1dc425b8e4309ee037c0668e49072e39040988e3b019e00ac28792e90a22393472b8e550c5e081c7aa47719dd639443b898331aa51dc676a8e3d020a5eca25bc4f7019a39241cb8e41026238ec06784b7040e07ec72a8e3d0a3e146c2888ed51cae))) (q (ReplayFast.packedGroup 6 0x332161c07d1c7604e4019801f004a00ac0188293052a18ec816426f8a3e1bac9c041b98a2e5d5a0d7c0250056120407a8eeb01e614447284011806206bc72081b9066260640d78e4103720cc403d8e3904160a1c726857f00fa38ec09c8137019e048401892fb0e721f1c1379223012a025c0088e431c9e120c1f68629283a0a6c33783990d8909be01882c2837306bc7208031037209bcc0f8e45064a0b0e2ba8629052909be724826f050e3934090807b1c7206e497d87390f8e1ccc0d78e41041615fc03e8e3b026e019c067803124465f440088e4309060cac314829b07461b5c49a426f850e3934090807b1c7206e497d87390f8e1ccc0d78e41041615fc03380cf04de488cbe8981c84df01f471d8139303e3914192971b0c5215d20dcc1af1c820b0c722981f06da01ec71c820b00620a5c9488292835f01ec71c81af06ee0dd472441af835e39141438e4d0372395c317826f00f638e4105857f019e04842ba94f324450dd60d78e45050e39340dc8e570c5e09bc2e0807b1c7212041b683731c8e60ac20c426f850e393403d8e3902420c8c1938e431c920ddc25b92fa837306bc722807b1c72082c1438e4d0afe01f471d80cf02421204194826f036a488c1ba836d06ee38f47248119082206e411641b580fa38ec0198031012a025c72181b51c9d0dd60d78e45065209bc03d8e3904160a1c726857f019e0484911817d06da0ddc6a992531c9106be00f81af0fa90dbe3368fe2858f18bcbd08086835f607c03d8e3904160a1c726857f00fa38ec067803300620a94043862f1cae06bc04a80971c86393c19781b58a3219b417081c309a506be03d8e39019e082c0c18e47050e39342bf812124464f6c09dc36d2619021e9c996ed090501f61438e4d00f638e403380cf0126080c0438e4106ea3914163981f0c5201f472a857f0a0e1cb43e38483002e10c49188e4b054a53146a9407d8276395c1438e4d2ffe04ec72b81af1c921bac01583751c8a01f40128481303e0dbc079807b1c72080c0498067019e048493c8743072e0db420d83cd036a167caf343978126021c720807b1c72080c1ba8e45303e0b1c31489491c7e033c91082a52f3506be1ba8e45010e390403d8e3906ee06ba1bac13b1cae01ec71c802500561204194826f072e0dbe09d8e5700f638e41018093050e393403380cf09ee146428f85130e5a393c72a8e510f8e0dba163c13b1cae01ec71c820301260a1c7268067019e3914c0f83750e5a1f1c16385190a3e144c7278e551ca20dbe21a857f256e11f2163ce45303e01ec71c8203019e024c03383750e5a204493c9241010e39041b783771c920db403e813b1cae4b0472a84b91c86021c720823f050e393403d8e390afe080c0678033090217242cf85a11c9e134c32d92b3058d12e61438e4d00f638e409d8e571c8a0dbc1b680871c820ddc72492c11caa15fcc0f8203019e024c03383750e5a204401985c90b3e1684727866d09a50dd603d8e39010e39041b783771c920db4722807d0276395c1438e4d0902141ca7e8e5486df391403e82871c9a01ec71c8025005612040d78e4906ea13dc27d979506de03ca1bace45035e3924c0f813b1cae021c720807b1c72080c04981a1050e393403380cf02420094015848124ba488c905857f0aee3954729851f231a1baca5e97cf27024a9c728811f1c861e147c741af80fa607c09d8e57010e390403d8e390406024c1438e4d00ce033c01884810b0249e44288687035e1d0c3e8857f0aee390c1e68e551ca60dd4170865b0cda393c21a84b90b3e176c2f3872b884238f22c0c2871c9a01ec71c80250056120427b84fb01e60de6728811706df4f641b7407db03e04ec72b80871c8201ec71c8203050e39340678121006612040788335065e3924721837707a201f434381b50a0e14042cf8e551c9e134c34e85e28277021c720807b1c72080c04982871c9a033c317850902761cac722981f06f216046a9837710aa3922395c13b01e20a1c72680871c8218bc03d8e39040604842408323064e390c724823f2fee0f441bb94a90aee213c2c08e551ca61d7c77587431ca224bc0da413b850e39340438e410c5e01ec71c8121004a00ac240813b0e5603d4775857501e639441bb85110a1a392472a8e4f2566371a395c07b1c72021c72082871c9a142410180cf0126019c92e880f0c5e1a122c0c2871c9a142403d8e390406033c04980670e5a1f1c92e920b010e3904317922105165e8400b823b1c8a11fc71f807f300104ee1438e4d0a12021c720862f00f60684b358e390406024c03380cf02420db41ac83a502760eac29d857524ba1cb4911922124161f1c2c097a10516005c11d8f2708fe1da4ae14575850e393403d8e3902420094015848101ea3bac0798e510a22143472a87c31c9d021e0188575010e607c4478e44810f15d4395803110720cac19883251c86392472280870d0d20e62ba97e28eeb14442f285da8e570a1c726807b1c720094015848109ee142427d8e571ca20ccc47180f3022e0dba2bac0310aea0cc414983850e551dc637595e68e57391c03d8e3903065becc0545758ee218a4724863b0c8215d41438e4d1cae142403d81a12cd638e41018093019e0484019801f004a00ac01892230aee394c3958e4524c20d6481683a322ce1b842cc472b80f6) (q (ReplayFast.packedGroup 6 0x22ca6291af06ea391406e80df1c96008401187c524760c542478295101e1fa4b5f86292d610b0e72683151daa38f427d8eeb05863904bce862f1c7e532c3b387610f5e1e24340834308425eb432d82e31c92390c1ef827486eb13ec04594c5235e03747258021091e10c414a862908fd0b0e76a8e3d0842109c7248e47070a4c32145ce4d01be39041618e3f0516395cbcc808b1aa50b0e188806b1dd613dc06f801109025e7472b85190a3e393c72a8097086a4adc161925d10261f04905870d247611f4bf2836d0c9248bc6a942c3841601f471c428b86220ce428c8e4f0a3e395495b80971dd613dcbd28d53007e5eec39382011c790a1e72b85191c9e147c72a92b7086a025c11c806b1dd613dc008848104ee09141268e3f1c860c3c172828124ba1f0447f877724764efc23e847f0cbe5f942be85790afe4ab471c83cf2fe10a068a8820b041a5fca0ddd7c7141d06d60088481023206be71e97e702cf0654723838b0c9904e6a068e3e819f394c18a981f0932033c72097a12469033e7e0838b27b503363018626819710dc794408786661904a44407d8022602203dc2092ff5005e1009402802704748ce4011806601ec71c82871c9a01f471d81370272004427b85090a0e140427d8e571caa393c72885b309a619a436286e522e638f492697e0802301ec71c8025005612040088e550026021c72b851f01e60de400b80cb1c79005e0b38013010e395c0da80111caa06bc0dd80cd1c820a1c726807b1c72019c067802500563b54b4a97af1aa6391497f80170f8a1f1c905871502be1cd200bc2871c9a033472097af005600940438e5700223954b4a8e4502ce3b546a98fb10c5201ec71c80cf00ce06ec00981af036a4bfc28f807d1c7600ccb59847d1c9e005c2d993690995059e0438e57019a39040088e55004a00ac0658e3d1daa5a546a982a51c89032e03d8e39003e05f43ea408780f638e400f80cb1c8a021c71e817d22fa354a043c0870026004472a802500fa38ec0658e45259e39440dd80cd1c82033c1438e4d0c5e00ac76a93f32f5e354c28b8aff27ae0a8472787c51c7e203c17b97c30d01021e00980111caa009403e8e3b019639149678e51050e39340668e410c5e06bc0dd807b1c72033c04381fd1c7a3b542e340cb850e39340668e410c5e004472a8013035e06ec03d8e39019e009401597a1010e07f471e8ed5270a354cbcc8e50802706ec0668e41050e393403d8e39019e0a04065828b1cae18bc0098e49064e0cb47228e432f42468c6e18e510ece1f1ca038f911c9e45c472540cb81e206ec0668e41002239541438e4d00f638e409080cb1dd6607c7288e450e8e0ca419181671cae390c39b862f0e450a2e0dd80cd1c8201ec71c80cf02420cd41978e491c8608241bb92b4850306ec0668e410022395403e8e3b00f638e406781210b66393c04b82810516395c19a8e4904124a52145c28100fa38ec0088e550b66393c2cf81bb019a39041438e4d00f638e4067862f00264a94724865d065a390a140c0f10376004472a807b1c7204840658eeb303e3944722874706520c8c0b38e571c861cc43e883748377033472080111caa0a1c726807b1c7212042bb8e5303763bacc0f81af1ca2391407885e50e8e0ca419185db1cae390c3178f8f1dea0dd20ddc2871c9a01ec71c85771ca6033472080111caa01f471d802500560a040fe82091c7a392476a85e704de354c72b81bb270a3944bcc8e45297e4fca0ddc5e701ba03c48c381bb28090a060668e41050e39342418e4905020c9c19683351c8a390c72b8095047e18bcbd094d685030a040da82c31cad0a0603d8e39019a3904140836d090639241438e4d0022395403380cf0e5a1ebc14592c10d0a395a145c36d0c5e5fa2140c4831c920a1c726807b1c7215dc72980cd1c82004472a8067019e0094015848105020e5c72b81b52f9e09bc8c6927905163944353847b023e106c9e34483850e393403d8e39019a390403380cf06ee0a041cb8e57036a1f0493c87110ec20a2c23c847b08363d94324979b1c7d106e0668e4100f638e40338121003e09e437d80770fa90a2e03d8e39019e019c3e087612476033472082871c9a48841458017047611fc71f807f2f350e5e14080cd1c82004472a807d1c760a1c726807b1c72019c06780250c5e0b0c3e0922124761d84bd0828b1c8a005c11d92cf08fe38fc728849730010b0e1438e4d019a3904317867b0022395403e8e3b006600940158481012a025c1ec8e431c9e145c2d984d301e6579c33795288503033472080111caa01f471d82871c9a00cc24080f10502025404b8e431c9e0cbc2d984d31cae178c337862f2a520f62140c2c31c8a03740668e4100f638e403380cf003e1f043b083971cae0cbc721828124090e5e1438e4d019e18bcbd082888587033472082871c9a01ec71c8067019e0ca41918e571c8618bc04a92071f1d0336066807b1c720b0c1928e45303e0cc472482092521033616183251c8a0cc472480cd0e550dd603e8e3b050e39342cf85b310a6393a066c2c30656390c04a80cf064a3914c0f807b1c72019c1988e4904121cb43ec83331cae03c40088e5500fa38ec1438e4d019a15dc72985e70372461c727859f10a5033616183251c8a607c03d8e3906623924104832b1c86025406781210062) (ReplayFast.packedGroup 6 0x1424163849900c63d542bf8e531c8639542f285110bc24f248f940cf9c7200540438e4106220b0c6a982a5303e033c72b862f0a120b1c1ec81632441033ebfe807b88e600540438e4106220b0c6a982a5303e1204bcc828b092e13ec72b807b1c86027419780f300de38e4067885b02cf01943e0872725fe1d8400381630505033e10481671c9101ee0438e410586354c00a82a52f32395c239828b002201ec7248335019e059c71c9355013638ec103927f1ca9059e19a8481040607f471d8e3d01360d0407940cf810e390411f809509f60b0c6a98497002a0c44152981f00ca004424087c125fe1d8414181632ff501ee0438e41047e025427d82c31aa6005418882a5303e0194008848100f61f043b08575050501ee008848100f5021e00a808706662ffc067928b1c99033e043832b1c8602541988e490666395c1868015303e0b0c6a980650a12033c0b38e4f2e0a10e427391710cb65abc235953300be497471f8777277d059e043832b1c860ccc72b80cf0a1200540b397ab1c7d059e1228138819f0b0c6a98e4b092606a4043832b1c86005419c80cf1f825fd471f40cf8586354c7258493008206a404383331cae14241958e43012a0cc4724830d002a059c71e81af05560abc71f8e47019e1b842f5859a835f607c1618d532f8a1c9a0d4c0870666395c284832b1c8602541988e49061a0054c0f82c31aa618a431d828f035e393c1408e4b008210c424981a9242d0a067ef9704835f395c721809506720b0c6a984ab0cba10d433c81a914c2124c72581391c7e0c2c1728a1a835318a4284981f0586354c032801109020aac71f81391c96124c23f923b02da1f041048e388273017cc06408780e20054c0f82c31aa6019424080871ca2489c72780970352393409c8501086a0aac15786a51c7e391c72b940d24e6454c1c58381071a0c54314863b1c9238e436282090f8248ec23f884d0932124c72a8e531c965f5c37095368353021c72880710902143c079802f0c8e4d9a09cc0871ca201c424084ab0272395428896b501e6390c3528e570cba1a9433a889c8273021c72882c31aa604e424c8e530586354c0088481245606ba09cc501012e021c7288015303e0b0c6a986a51cae0c5414086ff0e4e18a401f8138810f00541618d530352393427d80870c52190472b83150f9e1a120ddc7150fd614a2043c1a91c9a005419c82c31aa61204a068e3f007e0aac20d87130f165ef414a8287291100567228015010e390419281a98c8e06ea043d8311ca2391400a80730902021c0d484ff09f2395c7278329013e03ca0d4ce45305e39140d482c51c860c5cc188e511dd60b0c6a98065090602543e087611f1e0db4043801500e60044240847b1c9e027c0798327096f12e4724447b9c8a06a41628e43062e60c47288eeb0586354c032847b0907021c1628e43047e391400a807303521204068935d064e03cc3538349013e395c1718e4f0cba4c8a043c2c51c860c5c1618d53010e0a9c72398311ca23bac72280150352019427b851b0a2a147472a8e4f1cae11ecc10820b1c7111ee32e8095287d0b161618d53010e0a8471f84b71c89021ec188e511dd6391400a8073035212040438e4708f64a8c16284f70a36145428e8e3f1caa393c72b823b012e532c18f920b0a4a48c223dc0871c8e60c47288eeb1c8a005403981a90586354c03284811c86025418b8dc30ec2482c241847b01e613dc28d925d1caa1496c1094a71c7111ee721809f113611ec72744839c86025477582c31aa6019419483271cae39249ae973688f718e431f86791cae197444e42c5b0623944722801500e60b0c6a9848125463d5c28a8e4b1c9e010424e92f4810f0b0c6a980110902060cbfd40158d5611ec72681a90586354c2408e511dd6125c27d80151c9e4a3491d87e9010e390c04e929d1c821a9c2928e5727c20c7c2418f57054238fa043c2b7002a393c72682c31aa6394424b847b09020b147208d87010e4a7433c875b1cad0b160d482c31aa64a343df9241047e0c5c8cc86a71cae4d741628327250115d61b684b986ee5eda00ac47b0902027c94e8e411c9a0b0c6a986a71cae394418f8483054238fc25b8e43002a3954181826d23fa5abc31284f52ad112de19194ec89070b0c6a98eeb2f2d11ee7268aff05c606a427b82c31aa61a9c3558e571ca20be41818e431c7e08f400a93231caa1974420441b892e5ec20d4d80f03520c8c17c8348879f5f9c71e41a99dd61a9c72b81a91c8218bc72686292756393c1618d531c860f3cafb8e4a879f141424e97888353603c31494171c8612043538e57063602541929489079e39341618d53282a38fc01f8295047213dc03280111dd6005472a85171c9e10d457f82e325420fcc1fb87730ef249040e286fd0fb249e471d81a910a50f3e19281ba868747c414a42c38586395c1a18e4d06eb3ca401191ae86870b0c72b936f1c8a5c2c9268e511dd63b5471e807d1c7207f403384fb298a493c7258e3f091e0d0c3e0923b06ea0e5c720829d278d0d0e04a888b1c860a74bc342c3a6de391476a8e3d00fa38e41e797dd1c9a493472883431c825e8416143cf879e025cc1243cfa49a394477584ff00fa38e4033936f1c8a5c2c76a8e3d03fa4b84c12924d2f8239421cbc4fb091e4b8a1a1ced51c7a26b472784fb26de)))) (q (q (ReplayFast.packedGroup 6 0x13dc2848db305424092284c2ab053a36c227bd0171b5e0a9480a40f9808e03e40e993cf0361137e1f68f66897f57a430c44b98bb212de11091f289072e445158ab928522e4a240c68b0ddd11ee3479328879f11842b74379856e0f521a0d4470c350cae12f945e862f10e426942c7858e274c0a18b72858f05140a3899a858b027c28b93f085870b0c76c8fbb031e3672161c2c31b06060c7a442c382f205dc7094293843656aa147c21b23ed0a2e1aa953a82bf5a440af828b1d9e06446ca428b830a05ec6bc4289a08a0a247c981831b810a260ca817f1b410a1e35d86c307450a0e715849d1c5d0a0625884df286d021e038808683330664762423f829653a42af41b9844217820dac4c50ced06a606080dd022246e416d4193822203020b3c6c10d720e820afc765030e066c0c9413b89fa083440940d1866a4fd203ec15529f501ee7bd81d31cc9005627e80fd09b216840d8874b24361f6438e84b3001202ba008c4e92746008cab0400f820e4d5a006c4e9018d001e25f9382800701f471c82c31aa63624001801502325c2c722400380065f2c0d44003800e3904001807d1c720b0c6a981831c8e0e141e04007800e38fc11d800d00221c3490c82830006005407a82c31aa601940af800f102500460038e3f0586354c01f800d00fa38e400a80df02fa38f49ec81af083660e47254007801a01f471c801501b20b0c6a9801102fa38f49ec807b0e1a06bc72580070ece1d8490587c701a2025404b8e432e9a393a068c2c31aa6005403e8e3902fa38f49ec81af1c9603d403287c1294e08fc72a93751c9a125c97e841a800f003400a807d1c720b0c6a9817d1c7a4f6403d870d035e392c02f80070306391c9ed813b0505001e1618d53035e392c00a80d901ae004411c8007006e106c21b8e4c80f7000c1618d53001a005407a80652432003c409815f240a5e42007c0950126003c7218e3b11960a0a006c07d1c7200541618d53054a06d2001c07d1c7200541618d53036a000c1618d53001a0aac15281671c7e0914720400d802a03d41618d5300ca01f471c8e49041200343e0876110261c3400180df00f6392c0688e4106ee488439a81a90c5201e420d85dd1c990346001807d1c72392410482c31aa6019400a80f5001a204c386807b1c96037400884812fce38f48a980d11c7d00360018e4900fa38e400a80dd01b2004404a8097001e390c727800d1c7e091cb628e4b02ce01ec38692190372454c72041b986ee0a0a0b3c01501ba0b0c6a982a50526390203dc0150586354c0088481035e4f641e7400d800601f471c8e490586354c155800d1c820ddc443400db036000e03e8e391c9200541618d530006390403d81671c96605400880951c86093404b8e4f002a0364b628e3f012638ec006836d00fa38e406f82c31aa614841408e45023e4f6c068870d0e5e4e3472692fb1caa179c0dc40d1802a037c068428180fa38e4bf7801482cf01f471c80150586354c0b381b5afd639120b3c07b012638ec04b8e4f012a390c03e8e39002a0b0c6a9981502ce1ef4126801501ba505c50781b482cf0b0c6a9849d002a037c38687e5035e0abca0b8e470c761b641c086c52d7e16d426a8e8880f701f471c8209002a03d406e82c31aa6019440987c10e1a48ec0d4807b02ce391472581af055638fca60940d036b39343148396835301f471c83790029059e03e8e3904120b0c6a98065002a03d4409870d01be036406b80110a4201ec722811f0306391c1c0838d010e38fc068d7b92d723932043c245278501ee00a82c3036a354a001c36d00fa38e47248209002a03d406f82c31aa605f471e93d902323914152807b1c964e34726849702ce000c007920f2d5101ee02081af093a1c9c386800f24320a0a00ac0150586354c240807d1c72082c0fe8e551c7a21749ed401583523944068807b1c9a01cc00a80871c820c441618d53054a607c0088481050e390c1408e4b008212740d787270e1a025c00792191c9e0a0c28a836d279212da140c07b1c9a10dc03d8e4d090a034403d8e4d0586354c00a80871c820a94c0f85151c9e025c244862905025e4c724428783523944068807b1c9a00540438e4106220b0c6a982a5303e019404a8f55281e1f04314880f0e2206bc72584372756530c72786831cad06be020849d2f6106a6352807b1c9a0a1c0d48e4f1cae01ec726850f090201cc14481af2792390c32e80871c82034400a83110586354c1529326851306a4727809700f6393428780d100e600540438e4106220b0c6a982a5303e12041448f5505021d22144c07b1c9a0a1e3148ef28503034400a80871c820c441618d53054a607c00884810aea48820d7ce490a1e120410681ff1caa38f498c85e923e617820d4c07b1c9a10fc98440d1b04e395c03d8e4d019f18fc9f6407b8022120403d80d1019d01ee008848105020db4bdb81af0586354c00a80871c820a94188807b1ca206a4c0f86f90902082c0fe8e551c7a5f5c11a415f86da0044240815f2f6d0a060d7807b1ca20b0c6a98015303e021c7208311054a06a43528e570df2124c72582890ece1ebc11f88031c9e1eb4b82423f802212040b097fa835f004424080cf82da033a0d4c62f3069033e03d8e51306a033c31482c31aa600540438e411c72060c03d8e5106220a94c0f8481246a) (q (ReplayFast.packedGroup 6 0x452c812517d938e26944c383b913c636944fe845d0ca212245018479079653148e94f9f87ee3e7c5055173ae1e45c4a5c915d8be2456606f80ef0459452e1fe914b1361454e301860913fa280c8a8c5f728f5452e1fd8a0b20af1b5c2e686f0a04b1e842a3925903425b7c50548e387ee39541fb88e3204a27f2826c40d0d414116395864ea04b0fdc4d283f313720d3c4c3825f1b4a1e543c7881b0f42543482b8a0306f30de450548e3a02e117c4718d6786125a1a471c3f7130e359c22f89e311c6258450186052d120f2c72891d5138d359e1fb8e5494135cb435f8960904311e43648815103a20843e6889b141245721bcc3f7134a0fcc4dc834f0bea17e450383790d2e19cc6b389b09b4b0ee46d2501787ee27d280ac1a724b61e3c3cb87a10ea6496421291ec9c775a9492d43d787ae509471d4fdd817252527e2d4bb23ca0f5a775c1471dd51d76448922d0eb93ec600e97189f5f422c876829d21890de634b94b506f25d1a7aac0fd1ea93eae0a189b29f3f1a2cbb491710ce13e5e109865e9adb06046b64f9381320c2a7c8d551082d105628784149f1f0a54a0b832506153de6bc089df02862dfa7b8c02b02a13da61138e631ae13d96019802302b13d5e15b8fde959f17bc1088f0690a3069c56791c510a13d5626c84f9247d3c9e0ed874f0e9a1e4c8e795d506c93c1e743822d0bdd3c1631c85dc9deb30e492d87970e12067c03f8a909dd753a48f14ec5ae9205140a18b7c87af0ff41eb4e6faefe471c0e24e65869e0caa72bcfdd1ef205f46d34e5587762692729c451047d394604194c5249a13d2727c227136939367a1903902ea3ed2725c2e106150c7618e831921593926a05830a93e7089c4f94e4783a61c621b4d43106d128be1df83bb145d391635e86c33045390e09992008e0f150438347ef82361fba720c5052f0538fe083978e9c7b1304bb04e3b87663c1271cc21526a538b627f96be9b0700c46c14e2b840a4992714c5012a69389e26b98048d0701b43414dc789f660ea6e1c03b2e3d370619396088b0307bc2c045b583c616d26d0c0911cdd073610b81cc89db044427642d186b60b42131c48f04c52fae14e8bea9b3b0d64b1d4d8989fe57226c3c6d129a1360e00f91969aa705ecb2549db8bae276a665c35728e12ffe21b98289767464c79984f0976304349c542938b660a4a5d5c05b23cd2e9619293f2973b05440aa805d275d2e26019816f072a0e742214b7b87ea0fdcb394b7980b210e4275846a96d703ec8264b5f84324f22574c5b323212ad6197866d12bd1c6607d8718951f1aec7d74283850638ac24c8495092238a2141c283151e127c24d8e2c951f452c2508e2685070a0c8a64a69aa5e448a533c5910bd928ce35c86c10af1283e198829893b30ed44a4c3fd129126b636684790bee09fc31a47cb8f962e7237bc3fb23c117fe2fb85ff0ded268e2ea936285230a4412b494986a64782497c5910ad5247e2c8816d025204d42b548ff87420e8ca9280d291c718044b048d580fe36123f7c51301a11f2e3f78bb30f962ec4465c7e30d4a17b23e5c7cb11aa2dea3e5c5870fde2ecca428bab11962dac5af844d1712555423c87f30f96587451948d78cae119a46ac5911761232e5d887ef23ba088c78a85870a622d7c46a88d70b222dec5d9950b28125a6410993a72722268c27a8a33028a112c03f83bf1ee1227602c83a691174aecb8d47ef8fde2ec23fdd42b0fe51fbe32a8b89111616445bd853d16be161c2e08bab23d61fec3f7865729b22e9244dc5f70c61223e05c84ba91172d7c44586571749222e32a8bab171211e498c888b16d614c42f98a330b1a01fc76a8e2e911719545d584790bee113ca3d881d0f9a28cc42ec58d2c390a0e141915890b717343f1424b8496188c9c3485580be214ebbd827290a3052c0ed484f88ce11b402c84f08f871864a2387c2909b50f470548478982116c2794845853a5ca2420c6d707425ce41d24839afa60c2a408d59718be1634665480f83e208c2399c5670e65200e2f592868fab017495847318e622ad47304235823208d23e7d76508851f1e0b1819c8f8b01742b391b302ad1f0e1a783688f5b097c3d647bd94222ac432b865515ce097c57483bd027a1eb6595836a8f17409c7d2817d1bc11e26198829a8f0b08c46c647798962525c33047738ed60aca1bcc3fb06f11da61a988448ecf011c22a87bb015d1d9613088170f225d4c30c4761836a1afcb70475f8c9619da3add06121020ddc7cd4749866a088437593408e8f05f40c08d688e73523430991c30042054235bc5f70d921ada39bc34f1f8906a630181b5019a51d4123805705fe06a239ac6412db51a7e36a85d10d3e1bb218bc517062d1c360e281cb043616da37fc6ff0e1a29a2399c05d2a8211b2398c0a1156a3e5c1758faa8e5f028417390da8e57110c242472386624cda389c0dd267d1c3653386ff089a297237fcf6914cd1bee4ec814502862de237cc14b28a11a1e02c931c8d07044ca3b46818daa1bc232fd2ef0de1193628684ca8c93140c9ea463b81ae038411945c98256071a2e3c0552ae116d6095820f038d1606086857d80aa030a0cec14307620674ad794428af3110c24445758b9e504a1a0c25f06820daa292c6d50d9e196228ec4c52685145634584c5306d142630881b489ef) (ReplayFast.packedGroup 6 0x20cc8ed87e3044217042d28807190620c4b4b866718de0af43648ae726ca138c1a98f772eb62f1a419c01b0962240c33d95a70ef219842e081a7106650244e187a919060fdc4838ae7081e0af48b28bc6a44f323463c868b0fc636cc15b92270d9231ba913c68b0fc61704367848107f6307429f92271ad60f542fa87a70ce22024ae75227869e2d6a6d9d3431b665ab2421c84318ad48868f986910daa182491097229ad720d49b287a509560f5415b9342908731fc6118c911ad6319c29f8453193612c42fc858528fa488c2e08815103619ec37691cf10561b1caa4866707a6210a911c4b128d935ae633868b1ad61b54304972323e648868bb92132e7535ae6488453192e54ac40e87f51f8e35aa90cc45309621614ac8946ca42f00c4ad252138d763a248d9934aa41f051c3e141a9a41e1aec0d4520f898a180c33b83e72dc1452e0a58f7d000544e616a8674a21302d427841b588ca52842b740c98192519402b80cc8353006c1fa975d0c0606a40da846305ae0f8c8d1510580364674b6380368cd3173435f86b90b6e19a47c3498d8c421b123e3c7c7044e263286ec35d02a13e8e36785911f39192e00d864a9f3b006c2e694391fc23e1a7cac6972d4d3e1e2e686ec9ed30a4c3384f1d88121a743774db38c1e5b326b7c5cd0bdd243634b9482920b0fb40e44901a366464cb9d48d9825205b23add63902d90dce3ad83731f2a3e72461c31f229511562188454915718bc89c48839e3a35dc1508f0e81d7124c82940e981560bd206cc163069a03aa037d1cf286d018e25584f08037018c934801a80db364414e8d8e804b13dc772819703023e8414e8d908037006c1fb80248037220c03183ab01d20364037806d069222ac19f8ee50036039e6d98f87030a40da013c2a11f45006e07380d9045a018c1d588ab01d20d24037806d0036009c6b783f5074e0b6444fcd5d1d3606143984867824e219a444c59f0995219e2cf81b0804b018c1d594e301ce0364037806d004a006c433488380c60eacb124365828e0d92433c22d10ce05440a18f69119d0d96ab98364904b206c41240738fe617dca1540718afe383a031c063121a018c46c80630772227a031c063118622241dc8063118601c4031888900e6006c01386550cae2414138890121ba097c35392068bff17fc84240639106018a86ec07100da43727d9cfb3220a15dc8844fcb9bfe3f2c703520d854637226dcc17f1b71481e84290610bff18bc84745fd8bfa17fa902c2ab1bd947ae36283ef2e25479e3668c72a3cb146437651e18ce219dc19797129c8b0cb472245df8a5a14d42ef51d5a0ea1b8483f4f03ae025b64a044ee1880e1202745c4d9107d280650097549cff39fc77041d183a207540e98f0283a3000c0e88e8aa1d3197487451c5813651ca73fce7f03ae074473551b78f065882172c2e51d291ede26e8047091e10c41cb87b708ad39de04880971ced46ce2d785171d111eae27c84d90a46499c0584401a2ce15ba0d9c20508020f443d587430365469e019937ca3471b148cec54f0a9a00da8ccc6ef0bc5455e27d84ff09f2455a8cbc4ff0a513dce0978f72a31717cc10a85eca30f15948c54fe18de217bc3f785ec9efb3dccbc286269eef14dc3564f759d8e1bca76fcedf03f6080c7c24edf9dbe3dda166c611059a19ca7a1c185205508267a1820303fa08247f04f439e8607ec1028f8a9e873df47ba4d7b9e86382c0bc8d7a9e8705dc0c18f4281033b447da818f1b2d00f60408dc3007a000a8bec95907e145ce28c96a2a2a702748d34cbb81264a5a00bc4f9020e005c90a43eb84320facbbf4ca598aa32942288cbaa29703dc91a461b8bee097c30d5063a4fe0ea2570c02910e50dce1b99062958701b4027973492af255c51b825d04be2b023e3cae115862ac43e3898ca1ff183c2648678a1a313fca835025aeea000a80bc6ef2d2a1bc27cfcfbb02ea410272ad25f056926e619f825d097d238e7b38f3b0ad521d6278887d09dd1f6e12f8b2b1b4913960a5853d08a6512a251c589236e5aac251437987ee0fcc4dc89a513c60de44ee8987077253aa1bcc3f7134a0fcc4dc834f10ea21e44f188e3139e13944e383790ade14ec35f85470a92395480b87db14061b247cf89fd0c4e52c41339166a02f273c4f589c713c6281c8be88150f1e0d8c12c86272c0227f21bcc3f711c6273c80b89a507e626e41a789e3027a395492d878f06f2281c8be902513d50de61fb89a507e626e409e8e5524b61e5440d89c711c6273c8a9837905f25ab4505437987ee238c4e789a507e626e409e8e5524b61e5440d89c722a652344f194f7090a0de45018479130e0f2c04491d286f31e3c3d0879510360fdc4e388e3139e19444fe837928f53e7e8a885f724191f6e7ef972305f259521bcc3f706f113961fb89a5130e0ee447189cf202e0fcc4dc834f13c6271c8a589eb22e6139417c87db140e12c48be878f1b4a27f422e86510912280c23c83cb22411f6e9a18a0a89cb0fdc80b88e307e626e48a5917309ca281c7cf97230c061962272c3f711c6273c1f989b9202e452c4f59173138e26944c383b908960d3c4f184b122fa1e3c3ed8da506c613944fe825901421174328830b0912280ca0b847921a20a7487f517d8a82473ca1b85c114165214a708a02a29726948be878f204b))) (q (ReplayFast.packedGroup 6 0x6cb144c7b8036329a638c01b1e71314e00d947698a3006c9514bc780364fca5e1c01b27912d7600d93d089c7006c2714a8f80364e42483c01b274d22e600d8906909f006c45c47f980364632079c01b01e500de00d80368f8f006c8b345598d160b3c5474073933e1b3c0ed80730a62157c2e6855906aa101c8ed84812b525c9421e884e8ab3076c4cf80730abe17041f9853107ea05546388bc70d9e2b1c2c387c70bce15645aa8227077653722acc1450a7a15643fb875507a6215411387f91de2098459c455f803614c436796972bbe1f8c5ae940887a714c427a80a1044e0782039cc71028a076c4cf83f502aa2f1c233807316a231442ba825f14a501ce0a286cf08a6157c203955f23e612042e683d318a614f4039855c8abf05143678ac70b0e157c3fb87991afa1f8ca4293ed18f62d54a5d8bc29afb179c1138efc98f75024b6c8f531eb615fc7694c71978e076c1fa89bd1332051c2ba825f12ed314e63d921919292f1e0ed899f07ea3db45ad83f513861b3c1dd822718de50d478c8c710fee0d346298755178e14c40f084072abe028424085cd097531c6a1a87f70eaa3b8c1f98ae698d720b44114b5da3ba102c3459391005213c2547cdb30dd9267e64881db133e2d8476283f315da09842ba8c72933f0fd40ed4575a0ce0eec6be4515a57229821e9cc5118e248646354365a6720e8a1a9c01b2bf1076e0ed857506a60d941e98a8f18bd0f4e3348c5e83b7076c28a857506ca0d4c1e9899f151f006c36789a30b9a3e743789699290a3bacb6f87ed0a9a153c29891dd16ba4dac10993910dc213d4547980308d93bae10c81c50a9e39ba3f6c5cd2dbe58142dd43d383b614541b283530cd2267a0edc5150aea0d4c1b28c8313861b3c2e6885b0cd23e74a42867b191e31bc2c38c8d0a7a17ec3648227028a15643f987ed0fee20c4381875503b60f4c331457586ca0d4c775857518bd3bae1a983650a2a15d4641899f8caa31b45ac853d183d15d600d86cf13461734a1c86690de25774b4c8bdf043215d4a4d8b5d0b761534ab0435386ca0d4c4cf8c8898ef1a2c262851d2a72095435c832d0901267e2e6899e86a70d4c6334c159f4e031c08786ac8c9f464c327435386a63222272c68b24da1bb435d86b90dae16e49dd96ac86a70d941a985cd290a14546488b61069e315c6398c97138e1b242fb84e49087217c7c343539912210c28a83650b9a50e464883f706a62f7e00d86d70de2103caee435395da31cc5e58c9b0a7a0ff41a9484386ca3224334c68b0b9a3e1c334926d0d761b5cb5693bb2dbd19961c396d88aaf4dc42dd43538bf20af41a94515983a308c1b286651826305460d801b0d9e268c2e685311f3a5a64a04851523ba161c6108213182e4e4429e855709e9199660a8c1b0d9e216c7ce868b0b0e30845ef8c1686cb1994367836518ba305463088431376069c5a9834f14aa097c1dc945f248e3c5c63248fd87f610b2421c65518c60fdc5a98adf1dd629521b2c8fd06ca306c63b89c110862d6251cc3b914713c5e1fd848086cb006c47e86650d9e0d94298969707f2223c3f19699281247745ae868b081e4e44a4a488f803650ec29885d309c61ab4345888f11e92d7636794091f2e477247ec66506ca0fdc47e8c1b19062d6457282610caa2d7260fc34f190a296c5718c6c96bb32142fb920e95c736943cc86b691fb0fdc32a88fd183e39642c38b5d15c631ac5ab8c7b0776098429e86c9069e17dc97b4e59803614c4367969728762b1c2f98f1503e64e9c25d840d09012d7672c8b5c9dd73694a23942886d30da484e4e5987763baa5aec53f0a6219541fb8ab116ba17dc512825d067e50a425f881d01421fd49d884f4983f2d6c1dd94eb18dd23f660e8ad51692307c1dd8261149250a40a38f168ccb319c3328c888e170b847f1832d0ddd1996611836511fa24946488c7f1f8e14c45b08aed1936098415e870b089613d427780a10956460472c8664874f14c478a85f3097604341d3887500464642492c5310d16130c35689250ba2121432c852522db18248b649258d1617c493686ed0dae4f9a47ec3650a62308c1fb8fc718fe14fc5b089c7034e052c8f187ed0fee473c3aa85a7124a47b2428d19322d9210e1dd822710a120d647e942686a70d4c1ea87a523ce20d21b2c3651826210c6274d6ba852097419f88fda36e207a421ca5318a20efca758b509067006cb4b88b92a611de61968255242636b21b2c84306ca3174630883318ca30546b587790caa318a3bcc5f9096248845e08a550ef217042d288050f2636945a94779803617e447e87e3281219ec2078779034e26ec4838c5ea4430d4c365883526ca20bcab64833982a31749108c63106635ae2a08c5a906717dc34587e30b821b3c24083fb10660d3c5a948339ad61b2462d4365908620cc913922d06ca31f42298a5928fa207c3cc8da516ad0d96229921906ca195464a436594c20efca95881d103e1fd43cc83650f9548b660c92191841489e22986cf0d16488424087e307f636cc15b832d244e48c440a922d0f424c4c5ab523188a654ac30f8a5f04be2d72916c53f056e1f8c2e08815239e1e842d285a7262612ac0d3825507ee2662913cc19183e14fca95881d0fea15740a38b489067195400d8c1d18f214fc48186cf191a489c64784b10bf6) (q (ReplayFast.packedGroup 6 0x34a270c4e101e51a1e277868709e125deb33856a924b47342f9450f8a1e1caa481c22101e523f6909925a91db0d54203955f0752174c99c816d07e200c4a6942bb862604ea15cc2b905750da629e814b06d1222e65386c4906b018c64f47c380665b0a3dec4c90ce11de643997050be1193e61283fd179914567e18e2102fa4122039c64f270501beb2391da80c701cc367806300de577c28a84072abe47cc24083f50c5618b41aa84070d9e56fc2a38d2f238605b41d4971b074518b61aa821f0436034c1d4462b86aa101c36785910ba645fc48f83a91116034a28ac06f00e61b3c0318ac70b223c0c1fa8231078228e45e289c0833b089c0ce406f80c601cc316877900de145431587bd0d9e151ca178481100231dc2068dad07f25ab49a186c10c222d1414a86e11082007c0a696ff00351de6039862d0a2a18ac03787790f7b19544768c1a8ef31b3c345941b09021f8c207840d22a518b6031862b00e61b3c316865500de14544a4877912ee28e441a87bc8ef331dc3bc462d8c5601cc28a862d0f86306c51c8925120523b652d883595ca32146b58c868ef3197c34584810822037419396270d5918b6367868b090247143f145158c5601bc03180730d9e16447d188ed22fe174c1d5891f136609b431685151f46164472c83f88a2b01cc8bf83ab0b821954367877912061ef447e825d067e20d43e58c95069e145247ecab11cca2baa3deca6114211de63458779090118b65a48a4915aa09843b287bd067e1dac3d886c32c7e0ad413b807507523e8447e462b990601bc5738a5d067e307403980630b223e8c476865522fe31bc63c8c8d26320eac2a086c904da2d6c75a834f2c7a1e543c7876d0efe1c0cb1f96210c5618b4647868b214d26ce039806310a31644acf47c3a90a47148f9406f80c601cc1fb885100de195460d89c1190a296c3e18b5892ef2d245db8c212e7a29224a4c5d72812086479e47c384be17dc3e1492598da2d642a08c1e918f176c32f406f87ee16447d1917f075601bc44788ed12060f4c463490394b22d5c7328c7c918f0fdc7d185910caa240c47685c1111e01bc8bf83ab118e0d3c28a8a5f0656325228ac5f728ba097c52b8a530d92150428a936491db1f8c3528a66911f1b3c34584810fc6088444748c7834e3e8c2c883f70d9e231c5a88b55133e150411385c10ba6238c44785a7123e456c3e5880b09621d548098f7f02f647b2037d17f07561b3c4768c1718322d245248fab133e097c1b585c10ba60f4c447878f182601bc6104903936627144cc89bd137e25dc1a7854115c5223e1e9868b283612046d9832d10652146641806307ee270c60e890300e616447d1899f22fe31e45ad85c10756069c0a182271e4d200634586d50c122144b9143d38ba2223a039c07319110ed633485cd15c101ce1da8c912a8a20041f98aed00e62d84113814306d61e5c3a981e10156315c52a83d2900355141da806316c2308c113814323c638ea1eac8010b550ed664483d5138e32441fb83b507ea308c6398b6115da56843c7879b12910f564e383f5179632441fb86d7124a308c1ea954515da2d8413092550f2a1dfc64d84232c414886427835287ab308caa28aed16c20d3c13092550f1e1e841ea82bd193524963458669124a486624086ed0ef31de46d947c382861f0a909c1a72add478e0d081a723c631fa907ca8f061520ae40a882b2b6d47de3e3856a9fc33f8437651e7ae4e2e7251cca39076a2ce25e2cc6d178a089cae951e38a8e5b7a8e2c221234729c4208516798460ff45e5507b8d8a56a42b084eea08b1bcc1098ec69f0708440b84d3d9f4234f481081851f053ad612d825d16b534f67d08dae94c329745128a4914c231961a795b281b31b341d880d898bb3174630cc6109b2135c7584c61a22e137475a4c5d9d6e44ac26d911898b73eb47cd82ab1b29313eb2d91f71783174c3784adf8de234f43774a39875a28e23dec56b0ad204f43de8a5588963dba4cfc6cf1fc21f8a42dd16f04ea1bd2039c07316c1157ebb2872a83b71afc361904480e70984576406380e6317c4cf807318c2076c1fa8a5510b614c42af865507e6316c2e085cd18c62b7c62e85f7285220544dc91cf0142018c8b0485b80e629545a989bb18c2076c8b38c650bf2313c2e6885b290a557c1f9867b18c62f04ba08ade989f01cc0ed8c611376459c6328c4f16a6295412f86cf2d2e317426784b123462b7c13680ab067e3a6483d91b7821e031a8d1c3f303b5459e627866922ce195456f8c6314aa17dc8cec0ab1371267e0398c668f5b511c30d407380e6076c4cf919d0b0e45fc32a83ab07ea320c6428a5b13822d640a587ac8fbf0974a14833f0fbd467603981db07ea320c5ac974f18da296c29e825f2a3546361ef8db2a2cf1a2c1678db30fc5454e2ed80df08032bfc394401b8036100284ec01b22a5419e00d91c48bbf006c2ef502d8036468a80bc01b23393f8600d8fe09757006c5d54fa78036405a5d2c01b17491fbe00d87ee96bf006c5af475f80361d7a162c01b05893db600d949a88f7006c23d4f5b80364f0a7a9c01b2d89004e00d801281a3006c068472980361ca279cc01b2059244e00d8912818b006c0624f178036489247ac01b11e93bae00d96949d53006c7544ed38036587a6bec01b2bb914ae00d852a994f) (ReplayFast.packedGroup 6 0x4ddcb6f4f8b8d1648625a2cb4517893c8e11389f49b4758ac7bb431f9b7e40dc82e902b20aa413c9978493063d03ae6d18f23093a03aa77dcc9b18ae12c463f4e4d9c9a065c0c08d969c9b36dc0c28f8a82ff159c0bf4d5d8a3e178a398c73102ee3572039c60900e5066e87c8d6883174eac9528035033505fe7b290b882f339340bc818b02fe3b420bccefb02f23e2a89dd18b045a17ca20ac415091538c689d92a71c6144ee89d8e1b093244fa0c1c1830bd60652953c49f09223872823d04721e6109c886514198860af4593513daab2450489e849522754506248849b228135eea2990170b7121366da884d207502066bd8080837b06f42a684c90b7938862fb863118f34ed430c419b8c1e4a520c3c66d05bd060e0c1818718f1060e7e18e21030644420c3c1870336365a426c4932079065642692a7032a05fc6cb52a79f16060c6db52a5891a530c9d580f104a94a56b198670a40b00cc264975e9c63388424991429bbb1a6c3794d99aa0616e23c3ca691b321e1a151c2a31c6251841578ddca20f189432c51038926428287cd2051d813bfe2b3969c9dd30c94a574c1f983e355262acc55252a124c24e914098ab44f470d849722752efe62a8bbe9d1b39c46aa84931ce6000c74681d31dd13bf624e849721f13a3677e84931dfd35d66b9829d1ae939a6019846c9c0f381c883849722051d1e73487471d194a8e267958526c54a8628d85f0a2db1a248b6529d8e6a1ab2939d27314894a5e3038626983f39fc1508c1ea52b38742478e1e9acb25346b252058942125c75f50d3ad92132a6dcd0d31bc1366e31295d68f0f368c6dc817f0f0e366a874c05f08d543969458c88a1b315a4bbc87c69f533ea486281851f493ea60cd81831f5137966f384911bc91c9ec0b872701ee3ada86bc023091143567ef96af0cb135968928d651c29434e85f8497218542de3398675013e192a835d06b2a22375c152907ea0d742dc902906aa19f375c8548497214542e602e846c9be3119c1414853a10a125c844437d8c4a214a151cdf105460a941be4df19be2436487490ee9be30a9c6f84deba17237ac24a8de6a173126425090d298ab09fc62a4dedac9237b415182a71c0d37b66f682af216d417e82f8deca16b37b486a849721ad42ae87390e5092637ea321c6430e55417e867849321a93f3607891989c6f0abc15682a720bd37566e88dd5091e373a704d46b284d37c696b8e090cba37c2718d0ab217242d26fccdf91c6e19747184de99bfe123c7004ddd9bba37a26ccc1831f9a36626dccdb91b313f3624e84931f994a462c3849f093243f41559094a51b163454252658a2217ba534ca6924ca54fc709528b8b1a34124a6c94d1c261254707494d89322532940d31927da1f8a939c1631509499eb6c97010de1497e92f911aa4cb549c2478e0ca4c3547c899525f9c2a124c8925253ac8a0e9291bc76b056948d622684a2a463545c6df522d8dae3e72913c53107a617c2912d18b260d488e52d86d7244617347c385570a3213343f680330389488e2039056a4271b5c7c3482d902e20b4a3e95752be9480e29884bb1e29478e0318b62836f59d43f685b70d7606da8cbc3330ddd454e8a99440a30f1ac42ae515384d2006a868d60324065a1a6f9c45b08c600da1ffc6bd1fc60fa4377437d9c22386432e8df282cb0ffc0b2837ca14f209c31a50498b66086c91b501387ea30aa7edc45324453ed622d96109f57097cac54fa1a32200a27cbcfd72db61ab20a7c14f029a244a7bfcfd705325b6cb314f27854a438a76dc145028e266275ac713151d3a06113899c9cef089c4f74e6d888215a2316c4050c590f4e2e683d2992304248cb4245848a324272cc5173025168e35f85a2991b041c6464bc18d7a2f021d8c3b12889241610c89049c8b10ec8c34e39823638e26c1c0331b05324e0318c929c87024c73b43e987d2391271dc3931c85367e2a495d88347024c0d148458622211264ac31521a10b4601682d084c703f41314beb808a2faa397c3390e5d041608297d4801f08040074c9180423b6a00ac2070029168e22385a2991f0c94b8d431f863e48d2646c4fb2dcd1d5e3ab826483b71aec0ed4a59804602f402e8b3c94a7294c26680ef02b629625e0c6c317825b7a643c6c5087a15944d74b6b81222daa642cf970de11a8620486a0860b0c149dc4c838342077263ec0ed0bb52f361a68bcc98f33ed40c28e0a98ef087c10e86f098db07042de4c29805216ea610c5fb2ec5307e6cf8e6d1d023f6a60ec5d30de5306606d964e982f0ff46144719808a1c62609c05b006d2f360a589fa978b294c9cd4bc18b9a0fac3784b5b822255da0dbcc4f036e173432f4b57825249fa538c0ed14e12d561e5941885174ce414583a896a3530c9ac86ec9693103434a94b482d30e3c0b4875a95d703b44af4ae78b9e17c2572d4172c4619ca346c68d29712b8e14a962328dd2b5611389f0956338547a581892085298629a852d01e5297e2fd95a694bb470cb064a5b8dae103c5e04287850e0d0a52ccf3d0a2e294a52bc7392e2d2956265803505b1095612a867494a7151cb984a49a7be28aa51cc0db2b2928462a386c4938b103407949c38806101407949bf8a9a153c26696c30b7526f69b5839e82fb3eec0be8e12936713c42db80b5202d0d961aa914f06ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x588c8ed53df8f12224c2488e7080c301843134a2f8c0e099c313456da91a15b20c7c18f145d222e36b862111154f6e3b18aff0bc54f6632b94a2848b5ba4122829488834c649d58489088216da9d1d3ab1de657dc277504b8da6412a8cbc603019a13148cb50d98dae1a2c240932f0dda24f420784071b5a145c2d7c5af0bb531ae63586628cd729842784187a2de19ac0c396409533151c57e8428829f18840a749e1844e2782489c5470c06284486c81b5194d09ce13996d5153101860308912855b0ab414a502594c213d2156d21706850aa615482ac9fcb116c2318ca6911711942b0845d11153cbe75484f09c6f14c4a4a4d778db24e8a512c7a10cf63f94989455ba57647c2253d6cb2d59063ea5183bf07561b4c6bb86e30b2219542c39025144a38dc228952b103a1f343fa8f2f0a7a11e42ad818f094d4f5e1df83bb145548361df83bb12e940961dd8a2692cb2594a954f2f877628a2787c3bf2c2d28961dd8a249c6f0eec5184a4994924f7c12e8ab89bbf2ef48ff940d074603b40b64d77877e0eec51642878da60a1c1cf4d73800640941758f2e855b3c3c1578d7285530aa41568d76853f0a7c71b920d1b890a7e154829f055a377a9ead48d17fd3a1601883571d094f463ad91c302d9367ea468d9e9c43098471053cf8d7e1b0cb994817902e4eda9e4c58f2a394f1e05b83f8a6cb12c49b2834f1769226e228889a9093162442451b58442477244dc4790d9246d48e487f30b82209c44d86eca787015c0c953b986d2282a5d9d193176613ca8a7d0952132125c6ea4ca58dae453a631c615194a114c63153b1a56e353a770c6d71dc23e2a1b2c6d7080e0d929d3c537016e12ea9d1d4a502522ef29c9c4ab10e9226e33d889aa2db5c8c8c9916ca723020c917811709e94b8e52d86d725c54e1e2078a60a70b007485b538381da03bc35151e58d16508424086ed044229828a7c407229d3e4e04e8f92a01f200432c4fbf817652ca162c2c523c93dee7df8f7b0416403a7dfc203040e3efa261c4c30ce60b5c01b5353806a54f290ac4c51789303e298868929ce3f7a3afd43b0a6213148dc84f100b202e418383010d5a1d843af81bf08f520b633d882c8d5f1abc60749c58f6a485234dca5b0dae1a6c37694b50ba227122aec4530ab920ce36b8a5b0d16506c4194f95880e4d4a419cb4910661bb2213cf95084d36ce17c8db280e73f7cb7b8072a6fb113c39b4c63889e318a907cc53241d48162b589772e0e15a22bac1470ae943662a392049f57117c86c43ff84a60ffa306c3af1f550a4630682909cb31afc72c45a38a32168a83dca1120f5138604d84e09367035c4d945df8a62177a93bc10724ed4416a299104a6e3073c16340f983f603e28f3d1e727354db66e5849321094886bb28b6e9afb48846be536997e649fc2f747ab81fa1eaa932d2650be54d7623c8ebea6b7166c9d7439d873a3632346c6030cee1a34b5753578a7a5a829aad1b30ce14d4e36b8480a3eb03c48fa534b88f24d166c08de71ba1053e35f814f0add4d065e2939b275e10e4529533fac1a3df238fc71f253d0a461ab8290a66b582c93f839ea63f47e498f532f8d165aba978c5fb25e14cb68458e15055643b238fd48d14a50996132871f107d4ca6a7a864f08f23122993c08326f60c2a887d10d221e125c7055325843603ca492c6ab2cc22492986c68b26194c8e2b09612a63f4decb16808ca61f2bfc3564c15818e58ac60a530d927a4c1c3568aff29714c1e35291711279434e16c90d2a5ff59ccb2f52fda6b6420297dd1772e4532f66858d1f1a8a50dc65e52f78d4a0a0a967c09920d64b3a977d21723e14b3e74d8880863f59dc18f4fcd8d4e4b3a37ad2ef0d890b7e37a82de90b745bc16e827510b603b47e652f58a564ae454785f2a5df095c3e352e9881e2712971c5e50a56103437852db9daa4b5e92685f29c03261c53680ab1439379e6c08de7053a3802967c6a5023e23d2039c68b0daa01ca3dec68b0f794ad665e8d1f09623512415c82b284d156637486eb10650b3e16792b50ab14afe8ca936c803310d400c8e288d371a7434d80f2860b015c182413f827e1bf2959c0ab0962330287dd4110e1540ae376973f0ddd3bf677e8bed0d92302277ec6cb0d9a34326f4cb0d08f22bb2486cd6f20563e72128c2972dee0944b56469781da0b62213c6972e8e2434ac682cb256503ae6f480eb084e29a26f4d0fb1dfa37a295cc52b09e14adeb328c9e9c4311e4710529599a233b423c8c66a09f413c2f650d3a1a64a52751c68b1d4612028a0d1411a8947163f191c523b5183e35f860f08d615ba8cbc6770ce21a749f44e858dae0e8c93f86f09ce75c0432f47899ce63a14001429b85361e248cb52b58d725ab272dc0031aae05dc72d45c78b02171c2f952b38ba61042958d54f0be14ab68b782750ddd16762ce93a9119d4aae10986f0a37f084c20846f585b246fc07680f10d3a466437a4ec38ce619d430784ca9d83072410c982c9d5b175ca094ea3a66e1bb26b4cec31d5a35a47608ebf2f323a8a20dc03f08353c368128f0c9bbb132cb878ddca54f298427752a594b623d290cc0c1021e368a87cc5311a7d42de017846d2d1940de81b8deea0bb00dc264875e8f7b42dc04e864b0f7a00da827d5e7227518ce2fb8632a06f1afcb45502b8d76) (q (ReplayFast.packedGroup 6 0x1b3c99786d724da145c3458603013e040c13c8247078e1ab4b1a82f7178e47f413596cd00b62bf42e685932752528c1e18ab0878f01ec13c86250c061a2c08184810d9e1b5c93685170d76528c1e183c70bca17a42e9856902e23f1c93743c7ab26176c943935b0b264ea40b8926e84f301ec301868b02061204367932f0dae49b428b86272972175c2e6827918a20f0c08c859b055f05c40cc42a7a112384c8619123226a0a84818427989021b3c8f986d722c60f0c7088a9a834741ac70087468207040c31391f926f61ab2081d2ed25861ab203dd1f3013e556c2e28035006610e422384450c4e040c32b85172b0a59d42d985d70b9a0fcc18484e300f62d24a068b3680f747cc7e0835f02e6528c1e186c517960de437286ad25da4a1c801916728c621341bb807a8207189c40185c5088a00ccaae86f300521a9428c86a7099e0fdc081922f01b65e2a081c65729460f0c0148645020629a48b341038c4e19447e0802905c6195c217864518aa141c5318c9700ca0964157827d054a09e413f82a721e243d48798b3913522edc02084fb0206068c92342afa1620abc1e390ba8a0f191462a86270ca23f0470e8e1f1bc637f428384fb06222efc3c645c58b8a1332401d1fd2cea1716ab485190de5141e26a86451c3a01ac70d8023006a189c3288e230a0e55743798695005209ac71a86a51fc61a9c6f18e1f18aa37d46fe831109ba0fdc04a92771ac636dc08695768a0f388c26a86451c3a01ac70d84450cae189c32882d3101a133c2838d6316b60c144f295771c3e315417f810d2c5637d46db8e25012a49da283ce1b09ba387c3558dfd01f61a9471280910b3e3874711850700d6195c26a85b9193e38c44018db7040217142bf93391b2d203626a80df0a1a55dc70f84dd1ac5191632893aa850b3f5c3228ee882f30ccc320971a827f0c4414e8edc80d304fc03483ca827f088c0448179011646bc06d801f02d901a604480690116088c06d8179101a05b2034d24f00d218a404186e11cc602240458e5d022a0e2c14289c1031a385c75d813f212527060018f37027e3c4a142d0cb031a3c8209fc23b108a0a7414240698dc201a404182230112397499c81f680d31b84034822325ad01a61e086d300d2013c94796f102a20374018812d29fd01a637083c115aa59dc0418e5d07164934a6280691ea23d3c7a6849b138101a60c68ebb219601a413e82790086075c048818d228e44fc26e93110e361c5c007914926321ee489f913d22861154218813e9383089c4e04e63811646bc04480db003e05cc72ece5d02ea06047a84e5d9da206347e14e178dc2022c87b8113031a40ca708c29f2c292166367970110b250225fdcafb17f62dda6fbc21d11b131f67088e170b4236a25bdcd2517ea09fc548418798c24c140c3868b0d120b4c32c418796f6061c12383f505b24facb314c0795fe53da5bdc26d030e3184982824705a6189431183f50d16301c5bd891729ee0b6463e86f2830f061c2988fbf24f5061e982824704da0b4c31183f5122e47f4b209669030e1bcc33496cc918742ec705910d1d5e230c8894da58c861232630c3f52cd1301e1fa84c5180e465a42fc85f1f391eb63d68da497970fcc5dd83c329460de41fb8bcb23263bcc24595f70882122427780df01de2fd40118bd50392069c0618c6120152f2e5f68c09179611e452283c329460fdc6fb865917aa397473190851ce642fca1a84ed1f2d39ce150829d1c1e4dec8734e6397da302423c94a30786291472e9085145e0a5c85f82a1053a383c9b790e69cbb0c0c1848fc10c4a439c75990bf222a0a9426e8e0f25da448a6fbca4518122f2c5f684790786528c32c83f71bee0c0c7e0862521ce42fc9c882a51c1d37de5e58bed0786528c5228651181211e49d18651210a37dc85f8297286a3e5c726c4ed145d37de150829d1c1e439c9bd80830d5613d2416c531105a1ab26f9c2612679157e2af84849b2717ac6c64139a60204e26c8c0dd01b6104242cc21d1ce501866f980608f7f13e426b88588f6f0e5c3df924326e609743db4d6da42e46526a9c16f02e2007c72e4027804e354c6b6829d1bce15dc6c84d6d9ba215dc6c74d539b020aac15295189793084c10a940896a306445e481851d91233e4678e6316a2354c6fb4b519cc635b46b8444388862d42013d4150aee3e640138d928a2b393428a4025804a41aa950c5e72d8616e2395c72b0a1e4a8276cc1910942061476c5445a3b61c8c3f14dffa52250542488dfea8831aa4062543f96de5582a1ed1a12c4d0c7e835831ea86b5bdc7eb830a9cd3007c734543181ba036c20895bea85b045cb5b533b81ba4ceaa15c2830dbe15e2a0cc32723b5381624a8e04a82b379c83c540f941e5b6c8ed525f9aaa074424b8e708af715ec92f4eb19d6635842498eb0a80f4f5424454059b52402c24b9006a8073acc6b084971d6d4fd67a38d7909263d129f6d31927da1bb29f9c48922494396872859b04623c8c8215261a4c2385a9f8c66f06154db69b69082a7cf0d648e353cf8d764f3a9f2c7390d894f6685f8507218d4d767a48f45091e3d1a987c09f013a228c151896ca51b298c5528a851c024a349ae4fe79de6122c9f6930e9ddb0efc5504e798c4218949c58f1512c216620c7d3d9031d07460e88fe703a239e477653e1ac8a) (ReplayFast.packedGroup 6 0x1f4418784571056389a033d0c1012e0434813810f215e01ac66890c30a4e019c6fe90ac80cf0164087810b19a2430c033841b05fe3d0220dcde11c22106c83041af835e019e38a87eb00cd06be66890c309fa149c07a81af0a51019e2938cd1218613f403341af821a042c0358cd1218613f407a87e51c46043c8578315061e4324856866d035e0c048de41af821e42bc18790ad062a43240858de119a206bc861400b99a2430c86384fd001612d4860843f120a3a7c085810f1bc242bc18a830f1bea432485687e922e61c440d7c0b909d62ad485e8e11035d24168638cd1218613f448287210fd637d2482d0c7001612d4860843f01ae24146f08115022642bc8138315061e432485691730cda13548d58891107a418478f9727048e304a482c4b52182334486184fd1c6a42bc08c9027120a062478f4e35887e149c18a830f1bea432485687e922e61c4426a8dc3067620fa712c1d31fe1241603a80db120912d666890c309fa036c71287e90fce1c443dc87d1248612d4857810f0232045474f902709b220f478f890591b21e2a25accd121860c4c18a830f217643248568e351d3e12d479593110b3e16840e789051fe138d60858de12192149c66890c3019642f402084d7035e10cc7138457055620aa712c52719a2430c07a852309b2135c74f90bd021e42bc18a8e248017334486190c709fa002c74f810b021a37d46f0806519a2430c27e80f50fca388e65d8e310f1537d62938cd12186019e07a85288017334486190c709fa149c07a80df0122002c7d280670416204c3f2852309ba37d2005ccd12186431c27e80f501be037406b800b204e044cc038de1215e01947118cbb1c634ce47f84e2581964322711c52719a2430c07a87e50a46324426e90c9096b032c85e413b9bc200ec03290af0122334486184fd0a4e03d406e84d90f56148ca0082e305ce1f9470890ad197604ec9f48ff107da42ea005c09119a2430c86384fd0a4e037471187b5001e0194000800b1bc204548579193218213643d584b505c60bac173865b20c2257c8564e238a4e334486180f50fca148c26c8e1fa32643026f8cf1f12464302293cdf1019e37c406f90c90a4e37d69c690bc8a4f334486184ff01ea12746f08115021642bc74f84dd0a4e35026f8ccd1218636e485f848f1a9f531485e4d4b887245cc266846b215a196c31293bf20c13506448924f20c1248e0e781d31fe204ac4914d37956a42b2692c61500c5343646c8fa499db1e2c0c48b571e3d334608b811b1987036c6f09027192f1e2c0c488d91e3d311e7f893391f4905ae8138de10f1606240b58f1e98131b3c3f193370ddd2f9e36b906328112eb615b95b8944f42cca14497b92f6050c5134b2d89764574a4a4019812e0062552c5bd1407535480b47f599a230d411f8b8a8e132f0c84e91988c330c1c95c453f981a0ff462544cf8a7e052c5f341e1899e18645018bad02862eb45968df10fea33b45d68b2d0c32280c70f836b0f2a1e5c40d877f0ea607846618aa50b0e1c22552cd37175a2cb455290d10ae1078605580e908560782552c44b08be54846a047098e1218645018e1f192e089c0cf807f15491fd66a78d37175a2cb430c8a031812089c30c8a031c3e0dac3cb87f50ea63b8c0f08cc3014214c4b4395670896161cb298f150b9a3492604cbad1be22cb230ccdf50c32133e2678d368c332a946a78bad1c3e30246a095fd24aa1e543bf881b165a0694adc8d4b056e1864b564c09965a353c5d6834f1c3e2a940d287dd1a961e3c345932f0f420adc989916507f652d460444cf87e6388c68683fb12c6311c1fe8c091a9e415c34586932aba296c6928d4b07a6138c1fb8cc3099e280c0e484b1034e108c8004e239a1a0fec1f98c4707fa3024a5a8d4e9a1b0fcc7118ced175a311c70f94eb1a19388e70f83f3188e2eb41fb8a031c461e3c9ee4e238f4249640d081a71a4a151cb6f8d4e9c3f0efc5524e1d9a9e0d141f98c4712c60fdc5d68a031c3a138c52d85d318121bcc37682190d7616e469281a702863f1270ec0ef0ba23dd260ec40b1839386e0e1905c9c2f1fd48c34dfd861e49da6fac3f5188d18662fa86189be3096c5524deb9be2018a6f1c65700c52d4e9c18da3045926ee1e58f4a933326ec4cc814516a526ee76d814313753726013906a9b6f29b45b6825b15e5365e2d996cc9aff10cc26d86492b9602ba481c511120535ce2b395d09ac715842364d5f8e6235cc7864d5b80424d426accd591ab636f424a8dbe9ab7125c24c905a9ab3414c6dd84a120a931d66f590b48bb3167c2ec4acd82aa3de47a54aafa0d64a32550cacd15422abcafd8abe95432a845578b2698e709fc1d68c01067e5d0a4b7c2bd12de496a0d2c33f034931be6398c750cae31ba63ac61500c631d20d2c25b03493156867972f094212546e84477892a11dc6bf4bbf8a921b0c35d850f090a146c53394be976f372483c849920fd2d6e34f8a5b209a03ca59cc1f107f12ac6b8791710bd927066ac8d5f053a356a4d4c07b101b195c64f48038be24b247ff478d993e19161e58a688a0f244428342f78d4e0bdcb5745c5a21642ec8868e0b21c601041888493054a4a0a283d57d0995111e1348267006d11161e086d307950dc672f837106ee3a7a1e3cc7b07e109e63629195026e3d4a03dc07b0902))) (q (ReplayFast.packedGroup 6 0x44c81381d7009e3c7a00bccd12186002486384fd000a1b0435e86c30a4e03d403a80650076605c7aa923f1c22430426e82792179002e66890c30012431c27e80050a4e03d41f68e9f0122002c8138113023237848578065007607ec0928fa501aa5c547f8801703fa02b485d82bb0e2d035601d806501221d1490d87110e3a03546e1833b015907f60898de1000a0fac0f181771e3d07ee00490c7000a081c105820d1fe23e9485d8393277906f67d2812582664daa005c00501b6088c09290bb00163e940ba8f1f01121e2a0d8c4dd024f573498841258446001406d8421215e0454082c78b026605b2005c13327f9002608281250012409c00280db02163a7c00581d303ae3fc478f977f009f013c86e400b801642f466890c302163a7c26e8115215e04940028009204e06c429393110e2e1c843a087eb1c5a43240938e3b07d61dc47d288671fe1049e08a90af001207ea092c00b217a0024813852719a2430c0e78105022a042c8578e9f09ba4c4439087eb1c5a43243a481bc801700240928de1024e431408a800503fa38ec00541fda15e07ee81381bd884242ea0d8c1ff03fa42ec71d8fa4824f002481380050d821af406d81810eb63e92092c075020b330c004c0050d821af406d81131bc2002485e875b1f4a3ea40bb85e71e3e159c2ca400980123fc406d80dd01be2a3c74f8cd12186137404881131bc2019406b8bc7215e001436086bd0d86149c3ad8fa51f5205dc10185e71e3e32548d0812d219209bc85d8313020a0b8c17582e720c242b41248bab235a0b640de8c60820b334486184dd0a4e02440328c952192001435e80db0d821d6c7d2803b04c63d5485f97c92181002606d80dd01be2a3c74f8cd12186137406b8bc7215e044c6f08005002e20fc38b80090f6a179c8d082930b3e0412004d0c500123ea200bc0050d821af436180dd05c60b9c00b41059e56430200bd1eb2159002e7d294c5000a37840bb8f1f025a35ca004c191277a3c7c1aa9376800b00246f08005218a3ea40c88f1f01b62362004c00b0a4e334486180f501b6042c0898e9f204e005c85e84dd0012073c0eb81d31e3e3fc449185c92182167c27c89c51e5500260858e9f19a2430c00b90bd09ba002485f8115215e149c98887210fd638b41ba90c8802f002485f80df086e3692004c10b1d3e044c8138005218a002c66890c3002e42f400484d509b2430421c970f1b2e167c7f881d303f604140d88121024e49fc7d241058e961fac71f400999a2430c27d8113204e042c74f8005218a002c29380db191a1fa43f3923b0fa2490c41e8f1f020a002423e85771a1904160858e9f0226409c41e8f1f01ea036c05784b3039e074c2cf80f98b923fc200bc113204e042c74f852719a2430c07a84dd008e32343f487e724761ee492194cd08aa15540578fa50aa63c7c0e78f5e800b002c00b90bf07da3a7c1cb841b217a334486184dd022a42bc2938005219238b43f392431a8100160358cd1218613ec26e80f9217600143b840f98226409c08a90af0122041438b8d40800b011c66890c309ba10c427d806b0a4e167c07c8ff10b66430479587d30f720014692845681f3011c66890c309ba044c8138115215e149c07a81d31e0203e43b38313024204942a990bb1e3e1d240278152883753141cb40058226409c66890c309f6149c07a80db2bce167c29187e70e861f4492184b31c5220f400290c11e3e16cc4918b571fe23b7c0d8439787da3a7c66890c3002e42fc005852701be037406b8de10a52409c5e3864308360e5c3bb90bc872f096406b80df01ba409c5e390af19a2430c01d852708621eac38d872124761ee43f58dc7072e115c71686c90c664ed49db47ab8bce00ec07a80af039e08c220dd0af20c2106c93888908eef189403193808c87135400583ed1d3e334486184d92182137485e96e501ae037c06e8529204e2f1ca1093808a53088c09d44b381ea036c41e80af1c5237c21f6c00b0216043409d42ff8c4a384209dd02719da378200bc00b01be190c98c400b99a2430c86384fd0a4e002c85f80171d3e0fb4813811302323784857803b05fe430426c813b0f560ceca0042ff8226378401d8119215e0bfc66890c309fa149c07a84b30a4650043f38e11248620fc17182e71a6d12ce08c90af012201ac66890c309fa03d406f80db09aa137438a90bd215a10e418784cd0cb612cc920877724f2529c1038fa522f23fc2259c439277e4de483043ed85fe02440358cd1218613f429380f501be08041f6800f24f21f9429492410a46378426a84d909ba045486090bd215e014c6a543ed85fe334486184fd0a4e14a46f08115215e0c4c18790bb215a37d43f487e724761f4492187bf218210d426c96b30c9212cc2bf8ff10b3e3e941f681cc8f7f334486180f501ba19b438a889120c2091c4af836f05c60fb471280b28e2b135426e9173087242f2294c0750446036c64b44d79ae642f217fd0c905fe12d685781150232330a17fc09100d6334486184fd0a4e03d418a8c910fca204c65d81af8416311a033d1951ea5005e00590bf00d6431c2938cd12186043c08690af204e06bc8608097002e432418a9276802f430421a810d204e043c857810b1bc201ac66890c3218e149c33d801700ce42f200bc4fd00821efc26b94010fd21f9c00b82ab0f72) (q (ReplayFast.packedGroup 6 0x135427481010626430421985030e4a1922005c00100820014813822d0016020c00b90bf000a409c1088fa5042a431c2bf85211b7231ba020c00b000a07cc81340178016020c0058521000a409c6f0801700823c7c8c984ef0b0101066f08017217a001481381771f4a0844092936b00664ce47f88171279e12748c993210912430428d93c1218e16fc03185a11901005e0058005204e000400b8f1f02ee3e941088126802f07bc11680ef2719002e05890bd002e03bc9c6800b00823e940029027002e08548638521217e36e42bf8c6e808302c46a74017816242f40058fa5000a409c00094c51bc205dc00ad3491e3d002e05980b1217a3a7c07e8521000a409c000821117e605c40b693391e3e0db4018802b02423fc4021804103aa04ec85f806b002e37846dc819118de43140a9859b0bce431c00a8207218203fc0b0839b0dae42ec005832313920fd406a4161ac161bb49a38dc082a708440b68033003e05c436e8d9d25ce188448f846c802f0014813821102da007c00b413b800a409c5f98f1f1d3e4ce47f881d5042205b409080b1217a4dd48c990c7002a430207fc3290a324b22059c001016242f40468521000a409c07f8fa5042202cc6dc8127886e04942448171279e466a059c0b3039e3a7c00080b1217a02346f0803b215e049c8308e1125a249c4bd84127816602c485e8625020b0fdc13640ff8166000405890bd011a3784002902702ee07c478f40f9825235ca059c001016242f40468de1000a409c059918f1f5102ce00080b1217a02346f08005204e02cc708862502fe3c7c0bb918f1f4902ce002902700024b7c86384fd016242f40468de100ca42bc74f80fd012214840598db90196432418a80f91b122dac97082e320c213546cd40f9840e06ba059c03b01fa06ecbd8404f81fa013a058c001016212740458de081633a7c0029027016202cc07080e31ccd02ce00290270082137407e80b305c657349b940b3800a409c02084dd01fa02cc0e781268167001459990268163003c6f08e9f215e02cc3dc800f1bc242bc74f80b10167137438d87d30fd220fc4488e2d05c60b9c83090c9215a091c55a832f05b6430432d9804816342bc6f0806509ba011c0488005204e48ec3888dc31c220aac0588f1f00b602cc07c90bf17e601947d280ff192a033c86440ff82c231ba07ccf1f000a409c21884fb08fe11546e384570d92154c2fb815317e64ecc0f18fa510463fc41018c950c6502ce78f806500660484094812b1f4a3fc41018c9521923ca485f843109f611fc6e384570d9217f463c86328163001481381771f4a02c485f812526d600cc09a919b091102c621884570c2a3f3c9b540af8e76067a020c4ff09fa432477590c6802f00048bd4005800a3784007c00101150016111807503121e2c78f8129000a003c0b7816d1aee03bc245400f800a01d41118197218a04ec86381891e3e1e2c09480ff217e005c7f880af001e05542a985671e7a42f4a31804108620544a4680551d3e074c6bf876709ba430426a864d2185003e10e83f5025201d46b990bd28c605bc1b6961b0742504c3698599217e10c402081cf043a42ec07780ed1fe24f64863820101fe01942a981f51d3e003c6bf876707ee002c86084d514a902be03a8223192d005e03a822326721e2a002c0750446065c862813b218e062478f878b025203fc35e86c1000a3a7c01d80af06da0e4c1aa83571ae642f405880b3217e4f6407c8e310076431c10080ff03a635fc00b90c081f303b43ad4017834242ec01d90c700ca005c06a800ba15a0c7400540d581220b641b782e3219202b4190921e81674ce47f881d31afe387a058c1291ae642f401d807528c612748c990c326124ce4860948d1fe2073c6bf40af80ea088c0c48f1f2dba1e2a00bc4d7001f3fc485d803b0122431c0328d7f2656430491d97d10f8242b41898321215e5af4864400580ea088c0cb90c50276062478f878b01fe019408296dd042e3fc4049821d217603b402a8099218e0804094836d06aa0d5c653815102ae10bc0e78d7b0ace0014856831d07a2002c61885a1218210fc85f93d928c61c02005c3d10126170c0d94005a1760b6417d8421215d000600083ed1d3d000600490c7000a409c66890c309fa149c07a8091002e148c3f387e52486002c0578001008a00ec00790611bc24b0c857833d0165002e0588f1f000a409c00580db039e074c07c401799a2430c26e8017217902c666890c30012431c002902709fa149c07a804303ae06c485e8017009f573405740178016334486180df09aa1364a5c90c0800b005c78f81131bc200140bb81bc802f036c06e80df151e3a7c0898de10076002c00490c7000a1af4361852719a2430c06b812d0b6a3fc41038017009e09245d5842f04e209ac30a862505c642f426e93730f76115a027c0db01ba037c5478e9f0122044c6f0803b023242bc66890c30012431c27e852701ea38448308dc30e4e0bac3878315061e490c86490ad1d1602c438a90c0802f046485780db01ba037c5478e9f022637842938cd12186016c02e8e1120c242f46e182eb24e24dca005c009000a1b0c2cf85b90016073c00280db026e07141aa80171d3e042c086816a802f12d4002800b039e04dc06d81c507de42b404a83eb21760c7400490c7041a0ce417380171bc2) (ReplayFast.packedGroup 6 0x2d402a8193845a05261e08d8c8283091c15480190052130457484bd07e60fd413c80ed0b9e276c110821f042a1d8c58f83f10d7a1b041ad81490d5a1a8c32a94a307862a840a087052be5052612382a9003200a42608ae904422c7c1f886bd06b61b041f983f504f21d8c10a821f13b6173c27483c12a2a05060a089931fd6420483690751c563a520a0cb4314022b0caf94019848e09e400c81410a6a03b40e08275120616ea0a0c0190a6229840a086a10caa34fa0a0c01914c214c4137968107ca0fcc12380190a62298413781412d020fd435286ab0cb20f8419b8149052e5aec010854703264c7427941498a625a041f083f50a6a08cc0e1814907461b849268b9d119d052699c968082831aecb3f85b68033091c1f983f509e221d406e810f0d5a0aec34880191f2e0a5412784070dae55742ad83f080330fcc12382a907ea13c443a810d021e0aec35686912d2619ec27780cb01ea016422587050142167c26a8aa503860bec95d86e50dd60f9421e86c5006e17d411c82ff06260c7427b934500d639dc00c87cb2a8e51b404a85011c521f64112872d061e09f418c90b0803301ac14f825f068205240a080191c0641a218eca95145a285c18e8a7e86270c4c4b9898312fa25d418ec6c91c42018a189c4f71cee26e44c842ff952e2c744dc8d2c857713c41f9824705520fd443a810f0d5a098c32082bb05f716dca6a89b2857713c42778059048e0fcc15483f510ea043c35682630c822a940e1863d25760f9463842a9898a40dc3b085090cea386c0e0868f08f629848844279803a50bc85b427583822734636426389e257ac43a42499d362c82123c3f507c6091c26280292f520fcc26084bd013a0924131832315ea1aac5e381bb0ec649d4018941109ea045429285e10be61f542c8816d07963632131c4c5097a5ea413c82630d5a139c13a4279a38238cc3628525258d09d6b438569253e4d6c32a86dd27c9098e26284e909d61ab42b491c11c6641ec36e865884930f8c12384c500525ea41f98f25098212f412480ed01b6087c10a876305b65044010848708da45ec13a86591996098a13ac6dd0dbe0662124c247098a00a4bd483f3098212f41248323065e1ab4298967f04df1494aef4263a9460f0c5508e1126da298a124c09d05b60084a0882490dca53e2124c0f314c21ab4087846d09e9091e1ef83e70b7a151c2a6824709e213cc298852d08da0084124424787e60fd41f383df048e030443a80210a6214b4124c6a50b7a1afc35d85bb2a721bbca6980ed0bc1091e1f385bd0a8e1aec1f185350d0d08be1cc8342842f4ea47a5420d8a424ffa105c3b71459081e8d38d9683d3015409581e902a1080e203835522f9080635281fd96921ab49c394b483f709fc00041b3969252d420792a682d357dca62946503661c4c59982d92e364d1431081691abe37a20d9ca0b276257dca628227203a36ec31082a10d8a0e3481441b1abee5314a3280310c0e06c42b0859b0d8a0e341c78257036617ac35581bd03f313dc9a281ef844e075e4f18479138d06f65428a631c02261c23c867c83675314a3281b325425d7c2f897111416307c92f8a628367072c0d98b33155a2cd45058cc9256e02ac6f38e96836717c4af381bb036613dc7008e5a83772bfc3b18c50836706cc0018e01183e282a0d9c1891aaa282a0d8d465273615ac0d8904f1a7d06c6355930703623a6c59a41b19e4a0b7413a80ed02da048a0d7c3bf2c1d05fe70c82a521dd05ae0b58b7482e35a7c70c416b82d605c466c416b94ea337c0b58af90caa336c1f987db185505c632b8cde82d7337c53a833f02d62f6c0b882e30cae195466c8cdb2ca20974859943282e30ecc53a416b82d633740b88c2b1f2a33820b8c18f05c6337c53a8b75069e1f743ca881b0caa195ca198cda82d7337c0b58a750cae195466c8d6b19b505ae32d90131856337c53a833f19c22754113823114ea1b4c48e8407281252d462f8b7502aa18b447a807f02863bdc08a8d7082c32764a1288ba82a73d0c6d8413b8caa503a098c49f094241dc8ba907c825f28a412e8ab6824f528c54d8d3b164231040d28b9e824b241c080c5cd1f0e0cd437840ff85321b54a5740fd8c020b8c07e80ff0c02180c0588a9b146a0db435c88a307ea3f844c3858724e6067207fc6b929461afc1b696bb0d8247041e18001146a0d340f086cb0bea0fc437881a10b822a6c2e68a8516f615048e540fd86da0f0c35c94a30d7e18041b696bb000228d40f086cb0bea0fd43768987153617345428b7b0a82133c3108cc717a229e206acec501670aa47888f35055635e2058c51f0dd6590a056c66d22dd013e2cf84d2808704c49b5403b89f61374247804e802f0fdc7b040158b3e45c2007c1d31afd002e32c86ab05fd0016310960c800300040029027001e37840058fa9042243140c8801480170014813800b218617ac11881cf002e3a7c0078de1007603dc03280910016430c00290270d4a1aac86490af062a010c0568717245638e40fc978d218d010e17182e705d642b40c39060808305540a8812f0ad1005e002902703e6002c8618005204e00040418de1002e08bc2f590c51f5206447668f1e802f020c6f080650016430c27690bd000a409c0fc820f042a084c1088ff1218e42ec7d2809302ee3c7c9988581215e)))) (q (q (ReplayFast.packedGroup 6 0x159c1e585b303ee2d0c00081bd03ae39cc2ff427d8d4e5abc17b927a849f091c12786570c06598435586a7272e473449285f1236606d42cc42638c4e07844f189dd0896075c8e4424f80421a9c97f82f92d5d091e353893c83f7180c26594b912220bdc31341ef803e00cc9c7957883a7104c2e28a690c9d0706352817083533c9c705410388be1962058c0dd01b602d4812403783c22a1423c8a6280330fcc00c83f504da06a40588029006d02c600c83f307ea09b405880378c4a00dc27740b1816200641f9826d035247f404f84bd15d25ea431186510cae03f41aa86c50dae28e42f08aeb00c103f6a518fc101ab2a6c1e181e103f62ff2058c3f3003209b40d491fd01620354574802881ab0fcc00c83f504da06a461485cd019714c4312865109ea015c90c40b18c4a5c92030c9c3163d00de9e184f2803300640d4801907ea19441f9803700c2070c1f0865729460f0c05880290b6e1aec37882630a624392058c6510cae07841e194a30b6602c454d8bfd04fe000414b8f970196008404240cb87863f5c14b860712c23df406a40b18a6217341314061803200dc1fa865107e630a432b94a307860784030807501961afc35c860501625aec9ac8001032618845228a63143a29a407e85311539032e3288c290cae07841e194a312c2189c225845b08c64d640658103032600048b18299141e038c1e34193854217fa081c44b148a2aa45318a3514f217ec1a688491509032e03a86a50e6a1a9c00093f7148a298c4c38a3514f225345e640618032194401b8c290cae07841e194a307ea0fcc065806125f2516c7da93591f2e040c313846325d6227463d817125820f1c27884bd2f523d743624103816218840b8808309e9032e328865703c2151c22f89611ca216f48c9929701620a5c0b840619852006401b83f50ca2528c1e181e100c211040c98019108e00dc1e194a30ca2032c313846302064c7c8fc92c10d2a1b94a2d84f1078e5ea4b4141939b6a36a46b08e0f03a6075a065c65107e61afc35c96bb0c4213d4b4386ab2752164cb378faf1439018600c865100c20782058d2c11f9101861f9801907ea1c146da8651088207bc707403780320fd432883f300c200dc0588263269e3292058c019006e032c231845f1f6a516c0308355031e0fd432883f3097a00a457497a90326195c310931f0d8a0704058838907361ab49af807c83830f1c96386ad15ea1d8c0188b3683270d5420386d70dde26541e340cb80323ed4a2d865107e613bc313929709ea12f40148ae90d7218b406580dd2bd60b6cbb540cb938603cc7e48b1f06461ab201bc061003214b429a80372d1a189c4e1934f02cd00de1aa80192e0a116c23180cb2d1616f41f381c3191600da065c0192e0a116c23180cb0a6a14b429883f30d761afc2d8862d05a259fc0c98b4905b5032ea2995650b7616dc01b83e729a9018600c83f50ca20fcca0b80cb0326026c0e081c3048e16dc439955f0d7e3df4131862714c24a6c8fc828d00c1091e04d86570ca24aec12380dd169243e443a424794c20d0c36b8262832700641fa865107e616ec58f84070442100c2ef82628197505c488802915d25ea458f8403045d006612382a907ea09e400c84bd098200a457497a90196064c1278355163e0e642019709045d093e01497a904fa0a441428735049e13a43564291a5f22e9494e427d84fa1af43688a0f07e109f632a96ba8327032c1f98193154204ec0a0426f921228845068261147d032e12382a9003200a41f980cb04de1734500426f87e605040654193848e0aa400c802909822ba41f98b1f080e05064ab8aa31652096c5d440cb848e0aa41f983f5003212f4260802915d25ea40a080cb163e101c0c982790806409413789c30a6a0d5432c8e330d5a4dec9af8d3f031e17cc3ea83cb2032372c0c48f1084df0d543698d2f0caa184c010931d1b321ce449740cb8282091c1548019005212f413c80cb0a62298435286ab066e10242f0424fa9460f0c148941f2031032e0c98141048e0aa400c802909822ba425583f504f213d412792c107e20f1c1ae805d00a609bc06594a307860a447f58e9503aa3c42065c0cb0d4e4b0433d865504fa018c0b98c550dc238441b98a431c1228fa13ed62b269a4b7462a8c6f1b922992137d34d0291093e0c984f5048e0aa400c802909822ba40a097a9097a0fcc1fa82790d5a4dec127826f023209d437483dd0d8a3c1413e82af0faa39fc1488655238605cc6c64291934a281c4fe89b12e7a261a13ec3c30dc231540314275aa960fc2137c0f326c25264aef424f8d5a0fcc12795ff26c1093e0c984f50d5a4dec0a082470552006401484c115d20fcc1fa827907e20f1c1ae805d049e046473f83c1269a4834137424f8d7a0d2c27a86ad26f64d3412783ab29461b8c96e8e7f2419093e13783c3049e1954370976718aa324a137cf9b1b9605dc788424f87861954370976718aa09ba0c9c141048e0aa400c802909822ba41f984e9049e064c13a86ad021e52b400f817284eb4b041f8835d02e5093e00c84e9048e0aa401484c115d212f413c8355163e101c4e195eb016a043c14886d9205a18dc356419387e60fd43828141049e043ca27819284df2bbc8f195b31939093e1f9824705520fd4382801909d2050401484c115d209e435692c1078e) (q (ReplayFast.packedGroup 6 0xfdc47c88dd117e25b40d288a280e319440218695294601c429b810d02260f2c0598627252e5a1ca4e829518ba384453640b38ca2010c038810d01b61a4c0128621016638dc4b085cd0b323c1a059c65125e601c429b83cb0226528c01280c10f96326c5038aa90286359477f80b28183009432880430d26254c97980710a6e0f2c08980db01ae078434a867b294617ec06085c10bce17346b28c6f18ae5b5c63f40c18ca207842fd83cb29463c1c2cc88730b32158444580ff000238445bd8a85146a2914bb18a6c80e319440f080430d261a5433d94a3004a419c11685d314b6084c1e286f10d761ae4b6f8627011a1a9439a8e792712000470884f116f62aa45428a35148a30845364043804a0b4c5a940258cb60094298804301821ab4a10865705a63b540df825308be227431284f10cda01c489d80f529460f2c0aa8ec5050901c6012807104a50a1679880b31e6a4914788425380860094301862703f7492cb4341bf8086009429880c10cae508430194f70ebe4b6478a859908be359c4b040c1837e010c01286030a6258d48e640438086180c01285312c6a3b5c06041bf8c060be4b2e40c1804a14c42f9968700e3117ca634043804a180c02189610cae58ba021c0250cae14c4a1082d323ba18948dc96870612015caf380c0804b180c012807100be195c12981fb0ca20144a7b848b00861a94a51878c808706fc012865703f619440f0860300e2017c12982d300a2016c02b8043004653dc24596af127a1ab4265852115fa032413e8e8d07ce0fe213ec9dd13c6273c0eb923484a701c4997868b127a245c03d41bf8c0607eca7b81bf265e508434585370bd2314c37941bf8c060094038805f00a2016c02b80430cae07ec32894f709160b4c0df85eb0ae203249468fc71d8a23520dfc603004a01c432b805103f61944a7b848b0362327a038c043004a195c01081fb0ca2180ca7b848b0c4e2b94029805908ca01c4a1082d31f8e16645574071804a180c313805900ba014c32b81fb0ca207840108ae50086007ca7b848b0d4a4c1cb5781bf00e219a4169407180e208bc1f38697038906fe30186270d4a24f4b578537004a119402c805d00a6195c0fd865103c20084572804329ee122c2f48c5324da0b4c129807105aa06fa129c71305b107be6e48d148087009432b8023003e00840fd86510c0653dc245826907ee52c4571862707e626bc029805906f207bcb818043045e17a4a1041ef83f6009413486030c4e016418582cb0cae0de4a51805308960fdca58865103c2008c4d783f300422b8c00f94f7091607bc29086a5127a06fc2f785870fea08bc9fc89a908f24d142518a78845f307c01b8e70837f528c2f58f17037d07be01286032962561a021c1fb004a09a4301862700b20c2c165865706f2014c01194b1135e0fcc1fb801f0ca253dc245975d2e0607bc2e78215260e497c02141efa94603cc427811f270206fe7e38b54804b46bc01240c998ae2bb44e380ab18ce07bc8a58b60804b094c012865703f6194430181bf28420b4c064822f135219dca0b927b14c6315c5768b61138e02ac12d89c11d1e0a94749422f84a6195c0fd81bf28420b4c06486ad004a180ca7b975d045e07bc7be94c928421fe408f9381133255147e389ba845f195c0fd942105a6032435686032c6a1944a7b975d04fa08843fc85e3023e151c9c093af2bfe0f2c5328625045e384213ec1fb2842180cb1a94f70be258241ef83e1262e3cf4b2641bf804a180c0fd94f72eba14dc35296af127a26a419681be84a700940fd860329ee5d7402185370d4a5abc49e946f135206fe481828482d3271c6118b6124a231fa021c1fb28422032012c025008617940b481fb0ca2180ca7b848b0cae06c20b4c65703f6009402185e528420b4c35685e70ca2180cbae8627269e05a4064811f08f6173c3469417037905a69a7865703f619443018025008617942f394f709160de4a5182271e5901c64c381d72689010e012865703f6194430194f7091605a434586a505a617c42cc94a30362189c5d88eff0ac206fc2dc85b7008619b41e5830b24c2500c44c8e010e6201fc62d8071161906fe30186270d1619443469417079606f67088aac8363528c312864482d307ec30194f72d5e24f4356827d2d5e05a417e927a82d3009430195db2af23cf499c96af07ce189c2b385470cae07ec32881e129ee24f47bb828524da0b4c35685eb2606505c245975d0362441409b81bf264603cc1cf946f02d206f20d8c6030c4e159c0f096af282e161c12982cd264606c41cf428596be245c313965708723cf42344025804a07ec30194f72eba0a7c74385ed0d4a5abc1489067050a576c2dc8f3d2af6405a148c29f0bda1a9449e802528de141ca3796af05aa576ca3c846905210a7e012865703f6194430194f7091617a4a51824787963592012c65703f617bc2f986a5127a091c03d82d30049091e1108246804b07ec32885f30d4a5abca0b893d0a6e4c0c2f786570c0653dc245975d050a13242e780f328de0a44312846927364a3446c80248523180c93d8626850b1a9449e96af0c0609f698384cb0c4e0bf4488424f879615ea123c60329ee5abc7bb8bc283f7091c8c986032cc2093c32b86510d561a9cada94a32d5e4fec13e862703c210e423482f9239a2bfc49285f103f6) (ReplayFast.packedGroup 6 0x1c1a063c1670152195c3289319004e010c29b85e501461a945e583c32946031c0f09129000209fc01b40a98cae059c01385c100e20094a5181d30ba607ec34a88f50dca1bac07a80a915222c5c6588b951a52069412d833f18720fd44f580e90efa1e4c0d540a98ca207840128071044a1b242a080a914da2db46628af31b6e17ec0d2833f184e0fd44e780cb0357050c1b540cb8f2a1e3c3bf91cf0e060bbc2d3834b056e51a2054c02500e219440f082250a82297c3e5896b12ce2aa4598825b067e08dc8b085a7095a12bc0d082450f2a1dfc07482ef05ea281c26c84db01520fd406581ab035a0ae2122c0250f96096cac5963d06c61abc625834b01a623b211bc25b004a201440387930efe58f40748c4b07ea281a112d5f1195a33ec5428b8b1a222c3452f85fb0d6a1984a4987dc83f7528c0138071004a56140fd95f1079644ba0fdc0710b82009c0e9865103c2528c0fd85fb044a5b5c5488b17172a0694ba08c392bda2fd2112c5fb14da2db457981a52e82309caf68bd483f7194498c8025004e0784a518c9b03df11e41e5912883a7009401393db0ca22ab498c8d150362087c9c186ad0bca3ecc19f8b348363357494c86ac82cf195c328801d005a059cb3e826b020d059e32b86510b82010c0d840278cae009c071802d01ca03842f18651052a059cbb683c311ce528c000896304fe228a0b3c02703a659f401386510b82010c0b341d3804e194400e802d0b82010c32b810704d606c61f98167a94600bc07284850132026c4b189411266243c46e837911f2150423c8e7511f9041e071802d052a00bc072848501ae00748bd89631266228c9a5890e804f4d3c013865702ce19440f08071004a56140219319036217442e984e3294617cc083862f00025ba47cb832511160912083d4a30cf619440f0807100860094891903d2242455c083809703a60fd4b3d90df063619747208b4f12ce34a45548c4b16621ebc12d971d24921cb20e9c097020e46dc75984d9198a24544e7867f044a4b820d8c65126324d3c013865703c201c40129585193e345423c93db05f2528c86f91210cba35420d1c3250489059e35580268197312c6138c35050230e2042c38b119d009e33d86ad0bca14bc32886571eee01c401295850086528c01383c303c202142e98ef3018e000431790e7207a4484210910d1786437c32e8aa904fe1aba063c651052e0084018917b02e60662042c67b0cae194401383c329461ab42978c9f0bc6179407682991de62ab4926800b0af5009e33d86570d5a17942978651004a028c169802707e6178c0768221043e02147ff940d052a393418540859de6507417082fd004202140f78aac804f19ec35680a30a5e009c07685e2804f19ec7bb80710cae1ab405182d3018e179429786510086009407989030436087c77983f9163e0304634895f263e068c55680271a29028e2e98b49109d01c602180250a624774b018071244e5a4c32b80a323761662051c911232101c632b82d300e2010cb0186510a62009406595eb02ce028c11b859882cf009429880710ca2032caf580432c06477498c858728760b8c1f983070106528c356851f0d461fe419981670896117c1bc8169989a33d411f8bb482cf189c0b483cb02cd05a6a5183c303a5032eb43845f008658ba038c0710c4a5a1a038c0250612032a021c0710c4a07ec02140b39846326c5768b6114c617ec83740438cae528c02186a50d5617a42f585370a5e01c496286250ca2195c01280b302d247f49b381b1049e327a0d8cc1d0de6101c8ff840907864c3c0794169808601c496280b30bd6195c1fc822903e20f2c9c7816d02bd02ce02183f302d200945d1956107ee1f0c059416987e601c402186a50bd217ac96286250ca2195c12c83f71de606c437686f310be1b5c1fd83c30af605a20d8c0430ca23bcc03885eb258a189432b83cb0af62032021c6510cae0a1435680430cae01c40d883f3050a1ab434a830907ee0a441e580cf0cae528c03892c5053f189414f4291804a4e8403d9223237d06c603882850d5a4b143128657004a0a4434994a323fa59d49258f29079606c462e8c5685230a1435686510cae010a142c28500e2189496286a7060a0c0c57f935f0cae0a4437794a323fa1114242829f98ba29a462b429180e20c0c32b82d316650a16038802506062bfcb3a40718cae01c2129c5fb18d618c20dfc1830b8200942f180e501e22bfc28b83f30c3235442fd8d15199234ac626854126c9060e3648d1481ff181431340b38bd214bc2988c29137e16e2038c3cb01661aac03840b380e2046405997b501fe4564389822d1666419c10a818322763cf42cc41838de6038404594a30ca2009418383f32276122c71b81e106f2060c40196e90f8a327c0ded403280a075444c41839fae58c4153817125fa443424b88c281ff01c408c808b2f6a528c328802505a60fdc0f881f303ce1bcc37794b515fe179c98c85cd0d763f5c91c856b1f8e4032059c6a700e301c435685eb0bd2493405983f505a60fdc59c83cb0dda1b5c7c1815e816701c43568531249a17a42978f770ca20094389822d20ce084c10886f3079602cc60a8bb107e6189cb2c9631030502ce38983cb016606f4060c299282e2c7a059c3f9061650740de40718ca2010c34986952946009403883f5120e))) (q (ReplayFast.packedGroup 6 0x67c2c68c328203097c19f8765246d03de227825f1ed61832065ca4f1696310432a8c3f1772581c1d795128193097c40b40c7818e1734a4240c78192031c3529692819317347c386bb0b6e1f8c0639693019603246b785990cd2477494940cb8b9a143428988428193173427280c70b9a477406480c72d2603dc7c3851301961fb207bd6930b9a1aec2db948d2ac1032e06385cd0de2040406540c981921aec0f596de8193031cb498f870a2604042e686f10192032e10c84e08193031cb498f870a26173433491dd0fd9031ea1c85cd018e032411581e32dbe16ec35d8101058a0492064c5cd018e5c9c06480cb190a243435d92a08197031c1da8154819317340638a5b2abe056c79e8154818f1734063955f14b650e436b80cb024a2f0482b8101151e2d74064816926fe5b0c01880f682d31734aaf8a5b0aae2f0482b92130dae5b7c2d1854f0eb60f2c07b8bbd1bbe093418583f881ef0f2c92940cb818e1a4c909403d81ee4f2c01e40c9818e484c34580c7245a50e47d192130dae17340048bdf254a2f04911810d2d0e1b8498e8e69177a00849f040c78b9a19a406386cf2a1650245e4865f00320f843f640c78cd21734063821301923e1c35d85b72dbe00a46c88f1a8193031c1098669287217343498335117223d45ae84110226528c1e283b518520a640008ec526720322063c669001250e42e686f10de6031c35d867b0d261a542db96df20ce3c5c48384ab00524eac0d08113021a502ca5183c507f20c2c1bc806304b222640658e0902862e9a063c1190b9a1bc437986bb065216dc28c80c6820f079475a40d192d24a7a064cf351af23b3c1529272818f50e42e6906701a24b54b6f40a980323e82038cd2f080e0d54091813517cd010ea0382311d021b8481e402783d65b82012c6a50fc5002e01088388013010c00481ab0cae002c6b780270b31002e0d5800900e20094054800b07e6031c9a085e5020e1c7a005c0a90a5e0024005802500e206acb3a85b70b7a17940639341273625dc0e181508153194405486570012002c0d6968b035601c402185f10be62b9c06485cb064a323cb7483432fb23bfc1ce40c98012010c2f885cb15ce02a432880251b461ab41999488815302a4063c657101a01c40d58a0b2946031c1f98cc919ea113468a858902d1031ea518aad199233d45da844d166a096c68a85890df102a640686570ca20784b3286510012110432b81ab00e2009405483f3290e1c7c1e58f3f263e383a054c0250cae01c46648aad001206ac32881e11416110460a8b3501563a8413f8c11031e4d3c759400b8cae06ac50580090ca2195c36180430d761cac00586bf0a9a151c03880a92af2189c02c8025263e01740d5822f257616642f740a98012151c0d580711ee602a418489e48153002432b85470b321894361804300121aec39585470a9a153c35f86510cae07840d580710bde17cc95d852125da031c22380c91d1a09f2005c6c30086002435d872b0a8e15342a786bf0ca2195c0f081ab00e200940d1800b1b461ab4290852f036217bc2e792bb2912038c0da8c15030618947be80a90191060e03881ab004a194435f80090a9e15342a381a300161ab42978da3008606c42f785cf2912038c0da8c152576170432b81e1030655e4313805d1f8e224c13141b5888e288c7c784ed0c4d06c60048547298d06ae0d5865705a506ae004802500e2360c1fb83f500865a4c2e694390a5e2f7c0db41078012010c0128778804f00240388043004a5a4c2e68ae110e65c1438f400b8ca24b3451196228013002402185ef0cae16643288657004e002402185f11de61aac00594a3079640f470790e7084244340c48f471bee5392005c6570796195c02180090ca2041c0d582d30be2002c779802703c2528c0eb8c9f044e21320d6c6db2d7506ae2f886a525621bcc36b8a0e820f002c00480430bde17c435586a5004a2e8c3288657004e041c1e481ab03c200dc0d6856303621bcca51891700020a8c13f8c0c8363194432b862305a61b6c8d686c4835b010c32b83c9004e15bcac78d8c8357384401b41078016002402185f10d5619447798657004e041c00e81ab0c4e078401b814f03f106ae08386570c4606b40da41078016195c08381ab005a00ac784856f035b0f2c9e741ab820e188c0c7800b0012010c2f886ab0d4a00945d186511de6195c013934f00024f3c2248ca72e661b5c0f08037193e05c415290aa820f002402185f10d56194432b8027006e0f2c708400b8012010c2f785f10d56194432b80270c4a041c01b81ab001613dc1e4888b05a6089c50541ab88ca002402185f10ca2195c31281e10d56041c2f7856108ba188435281ab0d7a06b49918a0f0de506b632b888b256d06ae3628ca72d75059e1c1816e81971f2c29f92471895031e04c890f1d1a21e2054d3df04f9009e0048043249a17c2004c025004e02a432b8651263200242e99383018e179435694a31c3a327c0f78d14818f195c00485d3004a088402186512706087c98c8027018e34547d993b120b210848a240c780121aac8c540098012357405486510362195c0df8e1c8013194432b80a902ce01c402180250ba2138c06386ad11ea1b94375800907963a14b1193348013528c2e083c32db600245bd81e11dfa2f2c2f9827f0b0e29b45548a85006e) (q (ReplayFast.packedGroup 6 0x19047e789bd0185029602383f7291a5a149a9408787ee08c40368591008e4b142f385eb24961c4c8ac83f30426582476386e7045a10440638ec101ae2cb49c480a5010e52342a48bff0ade10f41bf82dc810f121404340a58a9600241ac8e3327cd021ea5184470796018c8748a6880db011c1fb8713046201b405285710ad61aec361854b05a617b489d904f25d649fc06b808702be070c091415f8ad6152c2f6927f02bd0b4e11885e923f23c1c07082110426021c1d4815f8782057a052c04707ee08c4004884a80db011c1fb83f326824e6c9d7845f1095011e1fb871322b208c41f982d9008e50bc79e85cf178e179c547830b27360b840188b9c808f0fdc1f991590e260b64118804700da0b4c59693891c860bec2c894a306f20294182811905fe008c242808b0c890bfe08c822d01c208c42c894a322b2460c187801b291a0bfa187d4a3006200d40a88485079606f2182c2310b22528c8ac871306160b84010803523060bfe242864485f70b4c036804707ee1c4c11883f32276010408c80211c950b4e036804707ee1c4c11885eb008200841f982e105e901b602383f70e2608c403685eb0bd23c1c108821323f20fcc1fb82d3283a0bd6355830a85a71aac18582e1004200c40a8856b03fe1aec0918ac683ff0f2c0af406d87ee4bac02383f322b21c4c16c823127122cb49c682dd07961644169904f22761b3c08c820b061624bca0e81ff00da41aa052c90b19362d846118c5718fe050c05242dd87ee2cb41f982f729460de417a82dc85ef1644828904e85eb35942c88567037a0de216ecefb184631fc0d39008808f0fdc389915904620fcc04c810d151e4b24109821505ba528c1e580471b3e02f476a848509a60bd422f84ed0bda158406196591e72040a061c835221e58c43408658808f043404c857d2716030c7b08571008e008c2f5848514d220d217ac3f72e4a08c216ec3f70462164453384ed0ae2010452c858085b3419cb6081191c910b4e1088bf32e190b4612d8b08858b496c06542c18ba64aac47242bf91ea03cc37783270d5905ee926811b119d01b61558b51057e05ec03642ab910635d415582a51e150afe5a88946857b18fc98a87e285770ca4a0c42b983c605520a9c1531f090abe8108daf03223bc2154c29d1b9d0a9e36788c685231a9c8ed83271811079687e8fca820f041c0f29158850b00b400e826a804f16449d68547004e48520fcc5310b22299c32a81f884fb429426642638bee183412f9448849f0cfc12e8a26808301042b8424d98aa04e4a154245a6a6122211bc14b04be0dac1a08e170f2d08be12f8cf2828b25ec0a2814712e90896a47844f08a2272c0a18b6483ff07fc0d686bb0d8616441e08713044a036c8c58211041e1aac1d4865501820a54a069417131e0fe2112c54722b22efc35d86c30b22247c783919907524be496c864105064f84004930083ff06b42c881ff0ad215c4044822504262efc78392f9050508962c881ff0ae2010400e85690d761b8c9d785f30bde088494c80a3078107fe2c894c503fe1aec49781d50d9e1b4c36f819904261c4c20c41ff8b221b8c3328591041615ac35f939b15621b8ca6281ff035a233c5d897b504260f043899159177e3c1c116836d070a4be496c80d701ea1dc463a8071044a381c6b48311045e017c62a813f05d64692117cc750a921b0c35f87c708d608e430a8625127a315437a82dd05c604fc0228756844b163476c847714fa36ac525420b80ba52340a8800508e107fe4ba8979035a16440048655240a260c4c2940712fa14ec2a4844f0d9211e42fb858d2ea2453423881391ec60d8485141fb96922b1a0fcd6030e2645642989381042a178c5e3913b25ea13146d14107841e041a054c0a911a506961dc81a483df10ec6b141df9f8250d20ebc0c7189d059e063888e801b044400641338266059a003c699000d0756094936883a7027496741c38ba615620dfcddd09a106de301860e836b017c1be41658d9a0592023ca2f22a500ee023803a83631a94a1e86ec835b29946f18a6281f72d345fe40a7973e010c32a8b9a80872e845ac8b9f01f606b41fb899d014e2e3c3678629170611e40d88b99036a05ac1f980cb034e28b402183d7168106d6a87889a8087063c74082311ca2010c03f858d1b7d06c632b8b9e835b2e7c5b3865716b228b45cc8b830bee51ec40e87cd089e11e442e41ab881e138a0d1c6a509e9060e4298dca81f72e7c32b8b9901f62e6c55d8a2d2852207c3b78a0103062d6419f95c2834341d49b78dca8307063c1058b4081f719545cf40a78caa2e6c5ac8a2d014e1b84728807f1706110423c91d6814f029c0c78a2d16b219545cd8b83088211e472891d2814f28b432a8b9b168204ec13f80a7076e0002053ca2d0caa2e6c5a0827f0d962d6432b8b990032032c1d5969b0f3e209c4d68b82814b12c40d387b31f12496c0ff87950f1e1e5c41891cf0f421d4c8b585a907b6077c35885430a8a0afc16080a7014a19842859210809709842fc834f057a4954a7795c50f2a1e3c025877f10621e848c096210cc6199c98980fb03aa136c1908505040a48f20b4c2bd031e496c4b78a250f1d056e12d8e550fb9049612f861f288e0d9a065cc410cae306c61e8b4b0196063c527825f00fe040456b83f7136a393c0a187d70e76) (ReplayFast.packedGroup 6 0xc7f681e9020e4b92001c08f00061c1419e800d012202545bc93ab066e324c0a182f2839b0cf40498091012a0d9c17687810ea607321b3c33f0012225219ec00310c60cf4047800310c2042c04880950012195443883d9230209842fb8fe8811f000c047886f011e0d9c49b808f0126025c048836f124d0cf6001886e811f042c1ba86cf06ce000c0478093012e0df42c8905107e63f841d585c10706202c2d4886d119a23cc0a1833c87070fcc001809301221d543d48383246607344314383812602440e6886486fb024c04b837d0e9a473c3d08383272a16ac2a0891887070d9c466923307e623ca1bec3670006024c048837d10da23349cf891a86fb000c0498091039a218c43481471256162c4354375800621ec1b389430126025c048893506df150411383d486cf0dbc1b383f311f50dbe1b380c707e6032a1b3c00306ce21ec063886e86cf042c1b3836f12aa4eb409e88df01260cf47e2818f11d10dbe04980c7014e0dbc19e8fc5031e23821b7c0c70286029a1b3c09301220d9c06380a7273205aa1b3c921126a0d9c3d287f128b10d9e91988de86c323441adc009014d095632a810b929e0954001887701260244085880b0eaa073611381dc8217024c04b85ab0a8224c2001c00302161dec3d081cd07ea23da085c00307ee22f408580910012256ca3388a084ab24fc0638970839b48cc46d410b929e000e1ad83f512aa0fdc3678255214a000c0e694090fc65a641b0810b24421a2cba284d30a8e05ac05388e12b8e249a085c40f02150d8633692ac8217023c079818f012602546d08ff5151e042c1c38e56839b000c12a83f70d9e024c04a81cd1b420d848ed84812f5200441b3818f1fea020c6d391db1b421a5493a809501263fcc7fd86552e364eac7f78ff7054a125c0d64367a442368404783670bae55a405b88f486cf56a4bb2919086c3000c1fb8255039a36841b080110dd6088485286cf011e176c1b396d1016e0afa1b3ce59012602543628367031e0dfc7fa4367812a024c7fe97650e463fbc6c383d9275618bc7fb436184aa0fdc00181cd0dd602540498ffd0ce6024c04a86090c220f649d58ff70c5e59147f741cda14a1b3c956866d23b608842d78dac8007095436783f700064ab433687e323b6137c6d6400384aa07b4048809506c216cc0e6828f1cc204ac001436181220254a049699043210440c78ea51cf639840f5800383ce000c0ba8e8284ab0fdc1b081ed06ce0fdc3678093012e02547fc92ad065a095404b8093012a3fe41fb86cf0d164ab21b3c3f70d9e024c04b809506ce3fe424092ac86cf0fdc0f683618d9e025c04880951d4e390c95683612812476c7b391c123c10d863678091012e025475392ad1c8636b4196821909be1a2c763435b87ee0d6a1aec0c722b50d6e1ad88a701220024468865507b217dc4dc888486b70d841fa807906b6051c19e88eb0b1e0d721adc3f500f20d6c1ba836706de23c42c688ea86eb023c0498097116222a4919833d0f4e04f440493ad0ad622cc35d85ad0b823f84460436f86ce19541fa88eb11e2024c04883d9082a11e475f81ed20210d9e049809529de098412d8009112d0d862c3859107ea0d741ad88c886bb024c04b835d118a0024468845123a2233406388de86bb01e40a3892b067a23cc06388fa86b7024c04a88ad11de0eeca77825b11190cf64a5923282ef3cd47d681771bf50cee00e8f70835f159c2334079831e06ba03bc07900ee06b2162c2c5014d0a7662a8c75053a0a848358e0526890cde8a78dd5093a440a197c3f704610ca67628ef88647007c018926a8643029c18ed25501950c6e873910d084240f20c9c19302e10c6614a940d252d0c4e6cf84d2861f12544494305870a3592059c0b303c10c0ea47898b04ba051217fd1af05050bee95d89772a8615aa17bc07f0b1a361216ec6cf08850b6622693c885a3428c84d848f21510aae22f820a831b5314044857082a341ac0c682aa824b054435a8124825f0b440978b8485a3097c16842d39f9e4f4a14fc27f075e00020e1d05f1bca127c24c90cc82bf343c6058cef19322a9c29e8589075e265a0a8c4532b3a1572043ca05029633ba013c02702be48a41fb823122b2034404385910e2605445e486cf281208b454785e901ae4ae4105828282a30fdc096c231010e009c0af806d00120fdc096805d0b220fcc5e2904f291a522a096c59107ee0fcc5e2904f0ad21afc73e402782be0fdca46823122b2021c2c88027042a462c8f385310995009e0af83f704624564043859100da1c4c1f9822d151e046c08c812d05ee009c0048b44825b027c2c883f307ee054482780270a8e2d145ce89770c0600c4096844520590546a4680c70d9e132c27a805d02a200c4b068ecb27e1057e1fb8231010e01b40b383f7046224bc35f85910ae24eb4036904f22e239f2068d3d50909021e03680872e460fdc11880c380121962043c3f70462002404340a596ba3e9a043c06d07ee456411883f3010e19b417c86590d5a303c2f594791d124812043c06d0cb21a2486a406d87ee456411883f3008e01b42f380870a8e2bf49508f3d10e600c409580d104e1021e04383f7046201b42c88047258a17ac9259159165a4e2405284850796030ca51829e818708c48ac83cb090a1964a5192c50bce17ac18183f30d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2048cc1f1ce235544498499035901ee02d8428801b003400480b108be4364986932f2a1201ec9dd832d1e7a024499b40b1801a5424488932f0c065d743138c07030e49ec02d8afd09960fe41e782d501621aec1a491e4801b531c00490d90d16195c1e1932f0ca2458ca5180012a124eac0f093a90019012e92794c50c4d000e001804a872f000c92e439380061bf20dcc51f0dd606e21c7c25f03590c96192839e871b401c80284931b510e2623087c68707533c14a40e79dca039a1bec387119d0dd62e88708824b114c12f80790249056e0ad81e085df194417781e086cf050c80a42ef97162a141738d0b0fb64612173c0091a0908de3148a0f02b5080e5da8d15277233d20d9c0091a7d04c60d38eee80171854005826d0caa292411b8a8d001608dc50a81312cfa51043b18aff053e06cc19c86cf0c2a17dc06293b71476207c0c78b490f061e64bec82ef24aa0adc52692811f2a080c19b8e690a964f9a11bc131001659f4a20876315fe0a7c0d986cf250208dc15f8115077a060a11bd4410d9e1b8415f811518a906ce0988339053e2e4c9db881f0ede28ac8af8b3f031e570a098c00b053e185432a8237157206cc59f818f04da29242418a2b103e0cfc3b78131056906ce0058a49001608dc55c81b3276e207c3b79101145508de173800b149206cc11b93b7103e1e6430a826d27ae0f04ad09075067e28ea173c29f046e063c173831d0b1a29f218ec07f02010c4e19f847920f10b9e14f8655001629240d98237031e4a0430a826d23aa0c4c17390a28627002c30a826d031e29248ea829f0caa06cc11b92810dc24214173c479067e29f211bc00b160a08dc0058a15077e292414f948115ee1644588423780162c1450a83bf14921854136829f00fe52046eb818d15ed06ce32a8b9300160a7c30a8b1504c209b454683b902020cfc098c07520ea1b848ea8131176d04ee3648e20818b0984592401b896e5212005c00b012a1b3c49c80c500361a2c24082210fc5006e00583f7012a279c00582e707ee025449c80c51792036c32a829f003657dc2768079011a089c79686e11ab1006e00583f7012a24e432a823705ce0c2418080bd018a03bc36786151b3e134c2778a570ade006ca6a813b0d4a06ca11bc00b012a0a7c03c816b08a2029c11b8a8885cf002c1fb80951272031410c8bc901de0a7c173831313ce0c743c4845102d50c761fb83131eca2cf2189c31309e5086610c821b28110b9e00580951272031407794952882195468d844b28fa0a7c68c8cf70b1a2082062c00b018a14b436780f101be1ca4852830709e1042e3708a68818b1b3c271810b23ca0312085c0950d9e577c5a482a6818b29847ee80f2812b1b3cb4b922707a6059c04a943b17925a64079400b86ea0314005824d02160a7a126ca5b0781042e30a8655008f059c1fb86cf25024f44370810b050637ac09c820b008e233a085c6e125b5031617395bf06ea002c1e0837f0caa029c1e0810b27ae0a7c30a92811512097c18e80c528421b849b7824c85cf0a7c36782e71512002c9eb83c106ce029c085825f018a0c7640f879906390b86c11921705c10dd6005861507820094a1e80a3013a0264bbb82f486cb14e4b13950a801745fc00586a523b61f8c110877480171b3c14f86150016036c1b3807906ea0d94110840b0fc60a4432a86cf07ee022c9408a6926024e2cb7e90e910710d9614f86550d9e002c5e480db28124c6410f83f701160d943c343758caa103c12a436781da1204167840f1d45002e005868b284236cc3f1400b8c2a01e48ad800b053e18542338655250229a40418c5d19523284a6f8cae80170a7c32a86cf00f245fc2c883f727a24a041188367068e1ab41ba8a690106493c00591ae86eb082c1b7d4c51b190d9e0458a6906cb082c6c640c5a76e03142278cae818b4f8c9db8d228027004c06243618dc238ba19ec58f2b310ca603c948085e342249268dca85db01fc254822f0f910ba640d9562853f07e414f806285cf12e4a42429f8cae31fa12ac6cf0de23a149f0933483f307e464042178012166a0fccd2b0caa2a4c03f86571a422a4c69381f917ee0edc5cb827f0192097c3b941f98cae34845498b9704be2e5c10b8b190cae34845498d27128a09543ca881b0c3645442288cb319ae0fdc67e93a313da07e47288479044e08c46dd4255831e495461d836b07ea050c4f642178cae34845498d2704ba50a440f876f042e2fdc0c7966c842f0edc7ea41e9828e548a0eec2e705d641c20ecd0db0e5e0ba483a41cd8b2e085a0adcbed17160a7c542410b8da6101caaf8f950c5a56fa083c511264902b603f815a812f35240638d30812b14dc7ee409387960d92048d32f2a120f7c03d408f82aa08c47918328801b22ac8924003811e000c4538003011e22d4001808f001222dc19e80930122089c03c814303b21d3c3c9887f06d5000e19e8227067a024c04881dd0e9e1e4c0068003110e0cf41d88884801b024404a833f012e00341784097844e0cf2006c33d0f021d4c049809103b9000e085865700060034130825b112d000e001800d0c2a0d82006c885012209541ec95e511a1000e08581cd0caa023c1368093012e024404a83d900063a4474c8e6b282e3a3c0068e9d0c5e4eac74b400d87ce02b2001c08f04da063c19e8093012e) (q (ReplayFast.packedGroup 6 0x189412c8009173e34ec2fd82e70d92032c190834f0f1e1c0c29e854102d61c7c68e40d98086195c00482fd265e34fa022c04507e60364347946e81b3010c31280450c4646c418481a30ce502c63558200808b0fcc1ad86570012310432b80432946096492a878f069e19440f0804507ee1894311826704d2002469d85fb05ce02c436480d92d42150468e40d99c7a4d6cb468ca704061b5c81640b18b0e3eac9d440458012194432b80fd00870fcc32b81b3006f02c401b86570086085c504800901624ea41e194a309aa194430a82e303be3ae402280d9068e044c6c8961881b30b8c30a804309aa195ca5180b10786085c5048009275219440ef8eb9008a023411b8a2f019a1ae427a870b05e9011684580010476011470a912d04c900de32b8043042e282400493a90786528c1fb86510172020c06c80ed01de0a64245912d006e449206cc3c329463854119904302aa06240e640b18cae00242cd80431ca2010c07f86d70ca24fb432b94a301b202c412381ac81b3010c07f945b0cae002450493a90dae19449f68b492946135430a89a301b203240d686a725ee31547038fe50c42118c81682390eb2066c05c8729081e175caae40ff8d561a947c981fc81b31b5c4d18b4928b60324353906b265a505c1c2830b2aba02e42eb8728819352d40d586ac8163195c021800914124ea45a486d70ca20ab483586a70d560be418386ed265e12ea021c3f70162194432b81e10012036406486d7169252d41f993ed090219ec35382ef0d92010c54d8c89019634ec23c834f0bf6094c95782b70a760c2c1a180832689036600486571a7e036432b80b10012101c092815b01fe32220adc6d72eba542434589132e1e1bb207fc1250c4202c420386d70ca2036407f8489031e00240ad8a530ace159464381b121f60dfc9938d6482b7194432b81e106f20b9c23c812501b203fc24480b10012056c0b4809b02bd05a6232888b23ed057e04c863b1ce1056e328865703c20de41738479024a1884058840f080e1b5c06c80ff0912063c004802d00620d5c44581c5142206c454d815b264e0c1412b415ba82e0c0417c8e71053a467c3414125873603660048657024d02c632b83c9001219447bf80090cae194405840c98012555a043c143033d011e02380c91a11011e0f08047199e2e1c5418147024a32ac68780871a02028e0638094808f343c06c8615010e24b46808a5b0b2241444cf83d30146011c63740d99a02343c04380c703c2036404a8caa81b32fa45c38c6f01ee2a0a043c0c91a122c2c5c380871506040403f8c6e8193002468040b380f25dcc1594087831e0eb45f4407b810e057a001c00302d101362fb86cb01921e74411804d2b1256b202bc34d00f2510c06c878f0b821e6c37b86f0809b01e48ef403f8786056a01ec65703fe2d2400486d700a24ea4328807b00ae0924142826b01be00f43118625271e47f43628551009a00fc93a84f5030d013606f8535030d00fe36b803d0ca21894124800d043a4fb40c780b30d5900f600686d7043a4ab403d805700122d2402893a90ca2092414282d504d6037c9f6804d14c200f418c828320d606b201ec07b00122d2402893a90ca20924142826b01be013410e93c700f600245a480512752194402b8249050a09ac06f86d7009a118c3108a61001a087495682d503fa4fb47e6803d2cf213c201ec00d0dae4ab474d86c5031e13c481683f916725ea412b81cf0de20e1470a908b265a3ae46b2803f00790b5613580df16921b5c35386ab24ea1bb402684f109ea39644c64285805a0a1414a82d484935f6c041807b001a1b5c10e92ad001201449d4826b022a012c311824880af1b0402580090ca21b5c5a486c3068601ec02893a905fe09ac06f83130c4a10a402b83990d4e1aac37684f5030e176a1ccc6d7001219449f683130c4a0e640d686c300a24ea410e8b49068600340c78ded06fe02cca5a43998dae063c97b857b06fe1bba189c07b001201449d486c30d82194436b8b4906860bfc13580df0c4e3f9402642ff850a0b56b3e81d284d72d2436b840101e501ee36b80090ca201449d48b4901b6103ca5a955d0d4e175c10a821f055a0ea409186c1046e09ac03d88ce84d700248358a9a846f48bc0468626843b002436b800d2eda557c203862d296a23d434991a10032061a0ffc00900a2165a0c3c65100a2002432b93ed2946164c9d481870a720afc2eb86f1081e08741e18fbd03c244dc11b418780a2002432b859301b601349c7924f030d02ce33d92f70165061e9e9816d03fd049ea5183cb011d013606d80dd00a2002432b93a90b2619440068a23052a0b6c54d8127009a5f641244127a752164ca51906b225a1a9c1e195ed024d03fe22e80fe80a30e6432b82d5030e00243288fe706260e7454c81b10d5a322402880210b360bfa028c26b00a2166c97b439d86260e6e32b80090c4e1afc84843138cae0e643288fe7220e002464481e116422a6c0538d0504b60c4a10bc657042d0e6632b82d5030e003400486a72b0659f457f87630dde1bb42ed83270a8e16f41f0949f08224244445856a85ab195c22f818700120b5427790910a5a00242a386a520550b5622f8187001a002484885472f524d8cb3c418780121aec367818708be42420c3c6d50dae1b3c0048f7f01f70f0c058d4a301f6) (ReplayFast.packedGroup 6 0x1f2009c167018e1b3c009917f0d56093432b86552d2e02542718fb127da018c00e917b0505004e0b3802f01ca03bc2e880130be20fdc8ac402f80c61644052801d005e5f6c242943b08d201e408585e50d521f8a052c2bb0d9e03cc052944111c9059e36796971f2607ec367830b02ce08747f085912d321bc40638247081601d4170421d818e174c1ba416782ce50b429b816703f60874129830b0476018c20a828284a7059c0fd8533043a13d20b3c59101ba07ec18580c70d9e0fcc0b3424982aa233a0b3c16705c1091e0798bc32b6108ee031869f018e1b3c141863f25f618e432391db03b60fa436241fb83f6020c7c986cf07ee08ec05c8247058208b42f885d10b221b841248b5b25d20952124c0790d9e499c03e424780f2164436785eb25c6499c1e0807c847707ec03c806301061644367865708ce19549f6810b0bca17ac95841fb87ee07ea11cc021003e008c0ae835f115d070e0e1906b268a37fc9488491055107ee7c9899f0ba2174c11c811101e61b3c0fd4239a44a17ca10ec3f32b3e531406386cf14b617b42e8830b0e12047cacf85ed0ba2031c3678a5b0e1203740b3806d05c1054e0fb828f1ece24bc73440e78a2a34f4073842102a62fac3a384991aad080e28a80e7084241547c681851b75080619d820b0a5617ca0ffc5490c165cea0fcc7e30ba2476c11096af17860f7c6c8419f989a2ed46a48b3518ca35420cad0231fb2168480f415d8042008c30940758d161bb2034c0692071015e8f4819480771224afb8e6c8017002c01d819f172100ee11c815c801701e40ae81f9001600ec0ff819f00ae01e40ae81f9001600ec68b885102b9015e0ae81f900161b3c14f8cd3028e163c67c955300ad00ee0ae865700760804589403b85c6057436980750cae24ec545826d04b607e414f8d171692296c6be86e100fe00ea0aec15d04030fdc03a415d972a057461c82031a3e2c5c130820119620a7c22784c70e6d085e22780628407002468e420182ba347461c81f900f201d41fb8b1719f62e544a080091a3e098492a87950f1e206c3cd93b713b207845fa948502d22d6a0aec3f500e90346228806280eb018c03c807501a205740a18227040233ec2c683f31de9080603a819f1a3e057403c8b17063a2a420cfc0090475057603a8b9481a327ac03ac0750cae08e44f4407580ea08ec0ae80d1125e152c32b81df0caa067a0efd27f159d067e068815d00ea08ec0cf818d119e456449786bb0dc60f0436185710286077c96c800b19f20bdc54541df8e263c1c78a8213260253fa068c1df0da6057403a823b031a0cec6ad81d503f2296c0058b492d2e267c0048655109e03cc67c80d11516212c14a85f3023237220efc075078245fc0fc415d82aa067c0a180750476195c0ef807f02ba163c11c8cd283bf195c0cf807914e62a2c2c783291ca629241f98a4c82bb4b6c6c2407580ea089c11d85910b0e067c4bf89d30402077a03ac079047616440aa819f042e1b8477c915910ae01d46bc92eb230605749ae407580ea4fbc9c68898833f08ec4cd82271702080c2c88b7328b21fdc39f821d033d080e5c0899b044e28ac03f820316e6067cb6794588407080ca808a2b00fe2e042c6899b044e01e40c6923122b203441b084790caa2e4a101cb810b1a266c113823b167e058c12385910405091e03c8b7326e233aca2c42039702163403c8a2b078201fc101818d1c29067e03c8b7326e2163c0cf423b9a3a195c68b8d1d0473002c0fc4037806e0142112c35511fd087603f8a2a8407055403f82c70405085e0a1814713a5080e6bc8243298a49349ae420184be0ca20ffc65717e1077e32b89e883b301e412e966c839b3e5404941b18c2200c401082cd09860fe20d6c49b00c506ae08d8c5280c7018c0d581b11bc63262031c1ab0cae018c5b181cd035a018c03c8c932ac61f6c40f8c250f320fd41b58143139107361c78c928367482c1cb41b18caa06ae41a80091911068637080cf113100ee6e582f10106531412180891daa3a54841908525ca00ea0cdc15521060894788418794ee01e4031819b07ee2bec5fd826d067e01fc0d08ce70dc2061a0cdcb7713ae05ac063806319a629dc03c81870b0e523c03f82270f66067c616873b0f220dac1f98bfa830f05ac0938ce700c6031c669865519c633349f68479030e02540b38ca306ba3394258858d22a9061e23c8bfb04da16348514169818e4e9c7ca88010185057e03980c2824f1b3c36a80c3008902ce2fb85fb1a89011602286cf173d01160af8045001a1b3c36a81e10dae2f8c53c827f0d8e010c6788b010bf630043ca9295214d01160af86cf0daa078436b86c7024e00340218045153609fc0b48c3518de2c3412d807f016505a61a6853d02d22b6c62592f1180105a629e827f18e62bb459884790bf61da44118634808b29145f6804517750036021800c808b01e460680430bf62b44022878f2c79049e1fa86cf024d057e367815f02d2339c0c383f30d9e1b5c601834d1a162a841b483f513f9061e36780791a1653ac621416982d21b3c54d86cf0daa098c0f041698d9e1b5c5fe415f8d9e4ea20add2ef05350496361977f2eca508a07fd0db03b20b9475540fd94020c8206cd0470636107420f9034808b1b249ab404387e60fdc06c86570ca2078402280432946))) (q (ReplayFast.packedGroup 6 0x8401190d2812f195c696404b9a92039c5d3804b13fa050c1138eed012e002c3d981cd1885039e5d3804b13fa300c6858163033a01ae2c680628097012c1fb895d1a6201ac04a8c03164e0f346858161201e351204ac6d717be296c5a4969702d203ca035cb271a622e9c1a783cd012e257403586d717be3b845a4885b2d2e1704ac28d4522824ad44838cbd205e202c21287a92ce101ae6018d0b07fa2c9c1e68ba702c227646a2879d1f161e8c35c84a680970fd4621402f80c6112c11787c90ed647e4017852104be01e4176807f0b1a0ad425282b31b5e012c94585311959012e8fc833f00961a9432a85311bb618bc655404b84620fdc583402f80f2018c12f844f0c3e207c02f881d0f9a1484254858709aa1e643f08615005e19640258467012a1634035409597ba4e6a035c521001645c4ad197231a2100be031825f089e017c017804ba49a373a017c06304be113c30f881d0f9a148402f84a90b0e01e440f876f056a0acc18884a500d6135402587990c2a47e42338fb11b961b7c1b58363048204f41a58351273610f48b8846b1ba600e421584230a0210d46d78dcd07261fbc41b802f0d0a376a02fc07f00c5012e290806308e63bcc79984a50d56191c83b82a520c900be03c8ddb1ba218bc7e9402580c60b6419e87f30d66209200ed11d222e1684802401380be018c012802f0026029402f859101ce4c54aa085d30ba24c8400985e70dc23632009c0e70ba2174cbed801305765f62009c05f010600bc00e80e70bce174c01280630b22004c06386e1249e090c0258079011646bc04480ff01ba00849ae809505b60334181819a812b020c0fb83f520e5012e02f86e100be020c01780e70bce00940318591002601e48d7808926ba007c4c5809503ed00be02f801d0b22235a00ec0250026007406e802f009621f4278804b005e00740738013018e1b3c18b8f1d07f100be017804b80be009403184ef09ea464c04180a4805f00bc0fa801d01ba017c012945b01ce17442f3808d00964ba45ad86e104a9012e7818148805f017c07385e707ea007406e8591004a516c06386cf09e212ec21c869d0d3600bc0fc8152803b017c2c8802528b6039c2f385d10ba6031c36780f3003a02dc8f783f509e212ec21c802f03ee054c9e28f670c061b12017d0b91ae6180cb06401d803a017c37080e7004a018c2c880131ca200bc32a9318805f09b403c815503060c0c44c401d8212017c07385910bce1884017804b0039042602f80e7004a018c00984f50ca61c1498c80a481cf017c08487e30d9e00940318591002601e409994c501ce2154399846728b60b041e080cf0342060c45c830281cf031c02f85910d9e0424329815b026657dca6280791e061f8c012806307821a9c31286211c22039c44c8d8d028a0fd4642413380be01e4099410980be1b8408496990fc6017c2c880c70d9e070c09f862102f104fe08486c100be16444208e6902f1042602f86cf0fc6033caaf8a5b031e5a6401285910026031c01780e702f21b840c7836d00c653140da86a72e4249840c181c3074a00049e28f7b058605dc27e8109062206cc09f41c38c820ab20bcc05f031e04ce01280630fc6033c0858ed50be1039e03195412c1a3ca4ae896ef02150096012805e814709841b5406f83a20c3c738405fab3e028c02f95f7086e0af202fd17f0146296c367805f123e05b43ad8133003e188498e405f80de070c0e991db281245fc0518a5b00261b3c11680d700be0e04320962302f210f4a0b802125760f1c1fc405f83a6476c35394090bd2039c05194c500be075a0e1c0e703a6476ca0480a3298a296c02f806f0bd21a9c11581c303af0a7403141c3a3b6476432081c280df074c03740e783a650242e091db22fe028ca628a5b0896017c00980c700161b3c0eb88cf00ba39140bc828b07520824360835906ae0d5475482df0be6148494d86a900c6227c10191e11426286c14080e683af195c0e991db0146075c06e822b23b650240518013018e195434583a707f218ac23341d794b623d4a1d8fb083a7075c3f1917f070a103405194c514b6017c00980630cae07742f981d326be0a720eec5311f62213a0e9d17f0d9e004c02f80a30cca10341c2840703ae1f8c03185d1298a296c1b685f326be2a3ca1081d3255a163444f8a1283a753140318c5518ea174470381d3027e0d4c0ee8a8f108a35a20eec201119d075e37588ca83874f8414694888147018c96d805f22fe1b3c1e08a5b16921954b4b928102ce4bdc355853723b603cc0f2802d013a026490e81d303862204bb88499093e077475e4095818e1b3c10c895903ad01f6168807d21321244850407d892a126c84a405fa60a004e009805f0cae3f3c10e87e323b60884063809523121b3c03e935302da028c8748fcf26a608ec02d85710aa20fdc0fd423b84e235b41fb8040843b1a9404a41fb8ad2092204ac09500be004c0fd9353262a17b20fdc6532501025603e801300be031c0b38625012a04e20b3c28300c501f6009805f258a4bb42f9405f8026493c02f80258bca009202fc05f2502194c009805f25021a7c9a9848480bf004c1848013018e1b3c2c88d6d00c601f402f80a580f2042a02fc46700be39a4797407d8026018c03c8625021500be3678f0314b61d6a009c167068e004a00ec0790dc2) (q (ReplayFast.packedGroup 6 0x3ea029c65900371a4402986d523e6521400d97230c12240200dc0530d22006c328806d0caa1ab4a4280032c4e044403183f32946012c28886d500e6096418590fb283a076a039ccb7173e4df4065406d800601b4944801b0d22014c8f99485000601cc356807fa6764af2039c655154209b400194a31b96018c03f8a9a80370ce400d948500c6025432880a10baa138c32a80a910023e5403940a980a6012ca518aa1000602cc65b844f27c6207c3c18799173e2c8492a80e901960fd44fa40a18016521432880530b82000c32a804b01425cac0b280a928fa20548e781788153012c03180530006113c65b40a18006521400d85da812b000c036c65512a1014e8f9806d064e014c00d948500060284328809501ca145c3354095812a138a050c65523e601b41938651154209b4029957f06920454a51806317660f2c0c1406d8d22194400d86ad0a5a5214001806d14c202569c2942f0bb501b6348865500361ab429691f30a6a2f0c7ef81650ca2012c02986d51692577ca5183c300da48bc07f830b157e28747328ada80db1a4432a8b4923e60f0ca51833101c6006c356852d0a6a2f0c32880530daa01b400b830b03b64d4c1918bab033901b613680ff1c222872029d1f300361a4400180990caa020c02981fd0d5a29842748331065a5c8c1e1816505462a6a029d1f3064e3b5a001c063018e002c009800300a62e2c2a08095035e161c29881650012012ca268b7d00da5a1c2788e370976116405480f10d2641148ee406d8012004c02980b506720254025816500da2afc2fc80a1154212fa05ac01300a6039c5c5405380da004c05a8053161a02540b280090096039c19c80630206112ca3e881f0ede2a84ae18a1c8207000c298943b00125a1c08785252d2e0b0415f40e7800602540098009009605942fc882d24ae208c33d869103c21b2431880c388f2018a05ac0132945014e0098009009602540b2809318ca014a049c2612ad6028a029c053012a004c0b280090096050caf7801317760fd44d84053802600240258261000650ec063809502ca063c36b8b4914b65a5c0798e37016a043c92b867b0d22517c704834b09565c94081931c800701b40098009009602540b285f900a6031c005891516da2bcc6568093184e030c0c7800281871504ae08bd48127031c005801300a632b42a0806d15e62db4004804b012a05942fc95bd01262f52036c3f7018e004c0368053139e3b9c5b6800b07e60d9c613406d812a004c91383d3002e01b409386f0812b1a2c04a80c324ae0fcc91383d3068a4112061c0130012012c04a8833084e07842fb83f700a6031c0058b6d195a0b3c4e78bd50a82309c1a695bb034e0ff4a2a40958d16014c063800b00260024025809516da32b47708af30a822f5413080c32d2e12047c583df1d85030e00986d503c231643c78cbe812b0254009815e812b004c7ca809507f1014e00980e7018e002c00981650962014c66a812702c61bb42e085a5100a2064004804b0b0a509c0618b7c82c7004c063800b02ca014c33d84b10012012cafa882f10321354a3e94271fb65d64061c25f14f1014e063800b0026002402580530cf61a4434581e102ca12c4afa882f1032454403140538026014c073816480a7196c0d0801302c6004c06186ef09aa196c06392a32d2e002c00980090096018c22784b109aa09b4550909727c64e3440e81ff213e1f8423595a300a6125c6e941a1818e002c009816509621354004804b07ee0de41f981b325461bbc760801700c6113c4e894a3079606820d9c01302c71b5406140e789aa0024025868b01ce20cc213816303c21ae4338806309560834bb440e78d16135406380e700ea1bbc8c68f8a81cf13540638ee10d16002402586b90daa5ab433881e1095645dca5183c900c64ffc29094212c6a4dbc534843908d606fc1ef80e682c7031c16788331d465a5c0b141af9e2a580c90183d303e60e9a0d5c25d1559068681f9008833b48046c640d5a946101c06a4017802e084c1a28e66802f0f2c00b419b9c1212c465b4017802e0cba0adc41308221a54356401782b6005c1f982131f221ab419a811304261a4c917920e802f056c089852f0a6206ac91780170615056e1fb815b0a6e4cca0adc21307ee0fcca5180091f221ab40639421066a1a4c37386eb03922a3c0ad85ed06f2018c0678a69035e06f20bccd05286e32da0b2cd51016734ec3e59505033602cc20386d702f2031c1e58224816734ec3e58c0d069a54140cd896712da031c0058d110a821b3400483f300962cc413095bd159202cc3c781e1239e1e6c34f86d5290a47cc348801b02ca577c2e083fb01e62aa41e1826d0b4a0dec07a908f04f62f820cdc7cb189605e45038d3b018e0d9c00541799a7600241fb8b3107ea312c3e5804b0776098492a878f0f321e6c0cd822b02f1066e0cd8cc507ea312c3e583bb07ee2cc4025826124aa1e3c3cd8799018e47749d3817883370fd462587cb07760fdc598804b04c249543ca881b00c6578c5544179818e002c3e58c4b069e25b4688854113b21adc6068b5b03c105de2a3800a82d30d54362416385961a3c761406d80da47720b0cd47165231140d28ba8812b50ec04a415bad2e031c298943b1c6e0fe405c82be82a72af4138413fa53e002a099c5b70015042679e800a81cf) (ReplayFast.packedGroup 6 0x13bc550819a8093010c028805300220124031400d801a014c03686cf0dc22b1a036c0530785003603780530022010c0018071001a1a2c240806d04ea476c35d86b9008a0b5c33882730a2e176c10f807480e301bc02180530022000c03886bd008a1b3c1f880d314e201444af82db006220ec03acaa106e62ff2038c06f00a60044377867b0d4a3f2403880db18ee085403f807d00ea4cfc11b8d8c80fb006c03e407f8d4a19ec021801b00a201d403ed281015245fa03ac00b0086000c0b2804b1542066c9c98e0880e31cf400185da80df010c00d8003043601c40378075006e195c0288079011d01d6038806f0436172495d95250136000c02286e514e2468408382331b1a1ab49bd856e80e3000c34584810d723da2037c0710436006c01b86e500dd01c60298657078501be02991db0785014e021803d00360fe432c955f06aa101c03886a500a6010c01e8b490dae006c001928100de1b8465280d325760d0a038c043296a101c1fc406f80c609b432c823100ea5314382808b235e022403e80db0042007c0ae8993259601c40e2806e80eb09b45008c5480a7010c7ca83f88087006c029809901663bcc029868b013a01d4a0d8099016602c403f8003090250f47ca80a5016a5cc4021866f072101fe35f93548087014c04c8f95013a01d405a8f3b014a0bf4059941b0162000c240943d00c62d2448181110a224a1c03f86ab031e1a2c166804305c65cc43a8866f2c1a1b143de837f007238441c6911f109a3ac485583151c8d02d6029809d0902506c04c80b300ea14440588003250e01fc34580b50ce246cc362931b06fe363205ac0a500a60264059941b0162000c04e8075090250f428892871692240c03f8f9500361afc360866f2ebe16f400f937f036e0d0c00183a50b3a1b840bd40a580a60264059941b0162000c04e8075090250f40318b4912060444288928700fe1aac7ca818f0d16010c00d96ad06164d0c87f86bf04b250348748207049615bc74680a50cb102ce04e807528361a2ca1080c905f2145c9a140a5814a26dc4d089f918c61cda052c46700c6063c05286e106f902960b8884d03124fd2029c053013b1b5c04c405380a602661f9801080a7010c029809d07e6006c9f6800300c6063c0218231014e032c1a780a50166026467f832b14fd02ce73b832b2ced029654b8e65012d02760c7801b0006059403193ed046227cc69a8d030133163423c8095a07a1b8482a407381320274bbb830a8093006c0f0804b000617ec30b8b9f1642207c09d81cd0f322b245f64037838e45a409b91c6802300dc36780030022471434982a71792006c32b809500e608e4a1880a500c64a048bd86a500924bdc37080ea8153018c32b86e10d4a01e4045806714d102863e7848c812b004401b86cf0006025456f8bc92346197a04ac003006e0044a18807300361b3c94080630cae0f048bf940f00f22164052808b1b1a158c52e8d73012a4db44268e112cee0fdc5004095a6a63f3c95f919506bd01ce00880370d9e000c03940678e660dba024d6fd08d9004601b86cf158e00dc02491db2ede019c36780111346000c6c88365057d01260338037012a004402486cf1346195c00d86950142151ca1785bd01e639bc35286a723f6079c0f694c5023d0286001859480cf00dc04a8011009208642eb85ba80931b3c910827c802300dc32b827900921a9401b80490a6a510403383f90036028404a865700061f8c6049445061a09b400880a92f52280c7b384f31c725a3a054d3a31c72175c1fc80a9277a0a4ca4f84f3011a0522054c06303ee16f4b82928f04da073c03c83c11d6203fc708936d0e3242aa008c1ed002202ec552404980ce00dc32b826d0036503ca2d80a107f201245e482191d5a280cb4780bb09e9012603383f9039e00dc32b80a504da006c36786ad01521a54a2d80630142268c2cf80f302b6197c07a91ef016e01e433585b3158e0f047288733221e2264a02940301fe060c102804925a652da052c291006d019e05280370d9e028404a89a30cae000c05a945b01661a5435380c701e6197c05c866b204a0c2cbd48fcf00cd031e4a4959a816b00dc05a83450d52302205ac0a5006e0fdc367801b0142025432b8003281e1a943f18c090bae038c05a830b017a13a45018e6f154902d6367959b0a8e46540a940a5806e1b3c00d80a5016a1f3c9b340b5814a000c05a80370cae018c1b284672676045c604859525ed029605a80370d9e006c05980a9014902d604a80370d9e195c00d83f70a8e252473796d10b72049450840a98f9e530a052c0370cae119c03180b3014a493c05440b3806e1ab41a28c08815301e405440a5806e195c2338063014202cc04180a502cd02ce01b830b068a1a9c60440a1812a00dc36786570036027487d92ad07fe1c2c2a6854705ba008416480a123b650242eb97a9060219ac23786a500f2018c8d780a982164bda050c095006e1b3c87d8547255a1c2c16480210a9a195c60480a1060211b40d140a1812a00dc36790fb00064ab438582c9181206e49dd854d04fa16ea04ac0370d9e01d42eb84812836268c04a8d91048d025601b86cf00ea175c24093cd006e1b3c28e8481000650846c8836480e73a8c538807480db006c12840378036000c03696db141e3f043778045006e1492036c01b0006)))) (q (q (ReplayFast.packedGroup 6 0x44022802102ee1afc35d971707e615c42258231119e4ce40068d0700d6032c053804b028604c2025c98113de1eb44f8404587e6001c35d801104621b8c0bb800d158e1f1c2a586c30d7e01fc022804b119e0e2c3ad80db2b26059c9c58f5b012227da025c56500b601540b38f8f2676564c20b88d90245011600680110f8e1afc1c480bd09e615c40b3954d00b61a943558ae50032009e0358d06803308c418f4011800e1644009812d2c06004200bc1a71b1647b2008c3f30022001c00985910caa195c90293012dfe1aec36181770f8e3d6c563805903be3e3c09196372666056a008c00707e616442b880410ad215b40b38d5b03aa171c02d86bb0d7e05dc0628655158e1a943558f8f0ce20c2c93e81228013026c04f4007817200345da800d0096001c66482170022054c00c804b002e00341fa8007141600246644017801a0fcc59a4011a9460352004c0ab042e0984a51814305e60324a3f8148800f0044003800d07e6005c05f800900a62ed46cf83cb294614c400483790286009cb0191dd262a3d1c89185672d0e020c08540178a62005c8da8044800f00340038165294602fc0258bb5166a03ac049400781ea006400680070096528c05f800d03c217dc07480a2817f00345da801107ea00341dd83f702ba2a8492a8795103602fc003800d033d038e29884f12c0647742b3904903ed02fe07d804a80a7004400c815f29460034025813b0032014c07194a302be02fcb43844b01a9057e029815d87ea054a071c05307ea00346268019069e012c07a82612946038ca2f816481c700349d88019009603d413094a324aa1e543bf8fdf175a2ab2029d4a3001a2ed4029804b01c604ee664821701ab00340258aad01aa1cda071c15f00a600345058b35199202ac0048d15009606ac10b80e302ee04ec0b285f927c6330430e881d095610ac3a98c8300e904ee0258217001a06ac055813b03c217dc30e833f155904ee055813a81c7012c10b800d035602ac07181650186078409dd7231fbe12ac15b939d2b01014e029800d166a014c09d800d141605940258bb50286024a09dc00d0022345409d80078a621a24b918609000e58d492b806f0ec647340ae4053801a012c5da815f27622ab40298165181e34fa0afc00d07e631320aec08f0be1056eba580f6801300440ae815b001a2ed40048aa1001a15d468a415d801a33d20adc00d19ea0fcc00c8153069e00341dd8f191a29054e0068c4c829307847ab81648277030c0f041338ac6078c07281328273042c07f4137815a414a093d2311b7a02d46dd412581ca31f40588117a24e401c2d091208217042c70680b12229042e05b80a91c1d03ce0798f44820f442c059910c820711c42b441019f7644c40c281811c2648a482040ffa232384c059912281fb10f42b640fba76e078204fc09f00e903de2f79265011d03d60068b3481cb039489540a384c2512405140f39af202cc7a340eb976a03a60a18a0a81cf3adc87582eb2111039689985a12015038e2fc8b35035633249598a0a81ab012c12f8bb481a705dc2b540c98146511c6f940c7842a24a2062c50d111102ee6c080ad20d502e60048010805301bc014406388ea018a05bc48f00c502d624a80628167124c03140b1892e018a056c49900c502a624e8062814b127c031409d8b1e018a04cc49100c5025e2508062811f167c2f1407f8b3e072a005c5b9001501f62dd800a80eb16f400540718b7e002a037c4c5001501b63128138804f009c031405380f23992028c079049d013603c82b48093061c6744045801a3e42021c3bb068100fe1dd8100807b01e40d440398006368a01bc0792659006e03c92fc803300345da4011801a34fa007cdef08f50036006800f0022018c32b800d0036000c0c780a707ea0fdc0658a0101fa0d3c3ca881b00322c6c54a833f015900669db8b1d063a2a5a008c01b0006078400c8011006e00f4025818f173e2c841308b2b064100de1fb800c80330fd4006400f87ea0042006c00d00c601e402980110086006c00181e10cb20f0c02881272bbe0a6401f93ed0b264ea45e9400d801a003c02180530036000c32b80a717f2025c6398b1a801b003c0298011001a0064021801b0c2a196401b8039008a2bc40268ac4808b003c00d804300a600440068019006e00e412f807900061d9419f876b05622f3c13f8cb480732da459d87df156500de031800f00a6010c00180a7089e01e412f80f70c3e207c3cc83630d662b2c8ce89aa801f000c05380031536003c02980430006195c51e8a950bee031450b400f80a6004400680190086006c0f0865714d628645208a9f146254b4031400d8036000c0078a970006029c001801b0086003c58e8003003600341fd8045001e025c03c87650f620cfc56a842c801f011400d86cf27da006c02286cf0cae014c008800d0816012434580370dd600a435280430016000c03686e1001e018c1368079298a28040c1400f8dc2018c1368a01066e1c1476a808b235e065403c80f50072420c8438feb211a003c74a406d808a1b3c0298ac6809301e402286570086000c50080450d9e1bb400d9319008a010c32b826d0036014ca0783c1240d011600d800300a600440068a0f01a90036005804300a60044001800d24da1bc4a0480290de601140b2867b0d4a014402580490896) (q (ReplayFast.packedGroup 6 0x27c8fc8062808303fc35c8133006e350c0128baf0206302cb9e8d4d29ee01fc30687950eda097c78790ed01f6013201bc133004a3c3c04c80cf01e203740998f0f004a0ccc029807f01fe02b40819257052e3f04980802122f6010401b40cf81aa04cc0128f0f0133000413f809902663c3c0128053249a03fc056810317de2d1c60280c304be1ab406785ed210a4b0496280d8813304cc787810d0d4a0262086c133004a3844787810100a60912080c00102fe05c431794da81ab054c14c40b19c220092056c133004d02660278062811b023404bc10101fd023609980ff0206026487680970d4a033c0319125009e02dc88d808d25d657fc8218421222102663558063009e04549bd917b2236008c05b93f2812f03fc08181330132025c0124099a49a1ab204bcded1f8200da042d3ab0bba13ba037c355082d013e037804f2bee04ec892406f80de06b404b8e0c80df446c0548e14809f02d40588e148083010470780a52229010604c80ad1c1900b688680b5222100a6086804105ae008401680310c9600a406f803500b2123403780530cee0214352816716f2047a020c04f0052043401a805901b603740168021001a014c1fa962b0d5a29842358040810b00c401680210c960b5c339404f80a65df406f803500b21234037810d02ce00343fe83f5006200840ac8111009e03544fb404f80de043402c8053001a1ff41fa804f01fe00c4010815907e609b406e83e7021e53540428298821f04341fa80df006a016424680532efa059c1f9806f0d4a00343fe804f022200a48f8826d10220062027c44500f22044566402981be00d402c848d023a059c087810d00de036c06e802d0be6003402983f50d4e1784980866b0362013c014410d821a04640069637020603fc010803102ae01bc0428021006a00b4653810301b600c4a484119804200d4016810d194e040c02c806f01b600c408c8003026a58dc07b83a902ee039208cc00d004d044e60b8bd6821b01bc06d803102e60f040cc4007824e025c058800680df037c01a84850236044c0b3806f00a65df2037c05300b2046c0898167001a043408c80df01b6037401a802108d652ac35686a300de023c0afc143004d04de6de813720b505760068024812b30bc0688adc800f02540034127824e001a0add04b000d054ea808006829f0a1c0034149abc2001a0a1ca67000d04d648f8006826745fc00341299a5e001a090c6dd000d040e369800682031b4400340ff8dc6001a073c591000d03968f88382818f004c4eb407d87ea104a03bc1770206034a032ca2915020984509406380f2050c03182c3020201948c980ff000b35cc39980070dba0012032c00700f204a4820806302860b0c08080650b22179c15c80e500f9019603c81292082018c0a182c30202165411894bf0ac604cc0f180c700e9018e00380790252410410881431c2601dc02f806526722fcc0b68f831e9200c40158033024204d41ac86d303221b1489881490b2208c4a5f94f1046a073c1fa8485151e43ac8918eb707ee053c13997132112039c87092d1142608f438d80630725052600386d300f20d6436281292082050c2ca85e7001603948c980ff0c4239a2094c0790286384c0cb818902fa44c47a480f9025204e493f91932672236407280ef02125504242414380f23b5404491af01163d2400f80db02da3e7a09fc0070b0e1b8404a9231016640ea07dc0ad21cd021e22282aa80db1e543b6805f009900960298aa300da28dc787802480db001c32b8a37154603ec4c4806d14f601e4068809d010d03ee1fa83f7000e29441a7807912ae0d8c3c7879b0f2a206c50f8a8713b2291c36995b3276e2aac8b68aa680db009c07d8007004e16440c68a8700d6185403c83f507ee29441368a1f12ae0d3c6eb87372b6602cc55590a30caa062a012ca6f004a29ec543806b004e001c2c8818d150e29bc10b88a50caa2a9c01d80c3229a01b4851895707ee0042012c2170049021e11f86f914a20fcc4ab4027800e195c6998027042e32e468380a7153a394402f803f164619541fb8d3927465bac11880c31b75009e00380a70776195c6998027153a08bc09f805f0e76032c1fa89f72dd6021a09fc0070cae34cc3d686551a7104ee04b8e0e826301ac023412da98a022409f40fb800e164401cc0070a62462c78a96030caa44ec09693a5007102be8ac8215011d004e0b58007002629ec00380af00262f945bf86570caa03ec02440af815e03d60068a7a815f089c003816b0cae004c0c780f500923de4003801316fe097c3eb806b00be02ba096c215000e45643898013045a023c06b806f25e9045e08b800681eb03d400386570091045e009816a81eb001c0b580f500262dfc53d8f7904be0dac32a879505d233ba07ac18f01e903ee1318cee81eb2f641d68b7081d757dc7798f4501523d2205fc0bf01d35314926808b235e3d147a480df004602dc2468f468193420c2258dcb019202a47799088803b007403e40d58f1239c40598d548193421484180b31b9502fe02f8d78817b123409c40939af202c47a3401d8126007205cc14703d202ba055c0b12219028e3298006813f382c88880ad014a4434afb910a81375df409c409398fa02cc08b407f800e1954245405b940234f202cc655000d014e32b8006808b001c32b80070caa) (ReplayFast.packedGroup 6 0x740318ed500b2009c01280e70bda462c033803b026a023c2b591f50a3e145c35f812304ee505c33c807d1a9a017c028407d81ce01f4098805f1bf101f62a086c9018617ec31a88290ffe01ac2c1407b803a018c01180591a0e039c2f6918b00ce04d4047856b23ea147c28b86bf0246505c33c8025186e2e3468981a507ee2c3a038c5c102bd018e031807080f3018c01340718bb2057a037c10903d6550a034c12b03d61c32033c05900760224010800480cb083cb27406381ce17ca02bc12f00c90146061806b1c5d013e6e2862f1ba1001e03c80068003021c000404d80f202e2020c079058900f603c89fa806f01e47b7403587160002019c445000100c603c836a805b0e1c000402180a60082011c231015e050a010c02103e200e440740218aca07c4902401f913e287a00ec3c10001006e9348000801f36bc81080a52035002e6e885730aee376493f8d8e800b0004934816680030034002818f004e056c0298059003e006c000800b01e6055416983f702820322005c0010036009c002802d00b2007c029815b031e1ccc23380930a62018a000c01b000a009c02c801f00a6056c09e8001028a0fdc0058e69001e1d8c0b680371b19003e0138053000a056c00d800b08ce50ec2988e690002051409e8059003e040c01a8bbd0042495c3608031003a003c34782291eda49fc6c6401d800a016402981032706590c9e8839e8037016424584891466008c5c48030801700b401380050002016400f805302b6063c09c85eb0a6204fc37f81891c190006002818f004e00b402c801f020600cc99c8001007a006ca0b83950af204e42f286a50a6214bc00e8b6f287e222433986bf0015006e000803d000a063c0138059003e014c0ad8e1126a609b4244801b07ee1a9408086fa807b009c0028059003e014c0ad930b007900060198027000a016400f805302b6063c35580010ec63f9c0b68e690271000600280270d5600cc0c78059003e014c0ad810307ee0d1437d8001072a0a542bc809a8003001435580630d4e063c02c801f0002042c2458a3300610006002818f0002009c02c801f00a6056cafb930b032500ce09e8033000a009c0ad83f71ef100ce0118027000a00b402c801f00a6056c0c7826d006617ac09c8037007b00d47084037800a4d7c19291cc8047001402c81030916008c2bc403580a65df423392cb24ad00ce02c801f1b1900c60028103006205a407791f50eb60e7a018d3cf0009008e1aa8022803b00140c7801c8047001407891f5029d00860028103177a0d5406d96372411007e0028103011646bc06e80db0042007c14a816d177a01bc1cf4005800a354c011805900a600340b796f31f9e1aac058402380f2001402c8023000a00b46a98063277a5c04ac7805900a6042c07c81212dea00047c1803300622de45a185f12df100ce031810b03ee002c5bc81248063049403840238912122c01980ef02e5001602c800d004a010402981050009006e09c94c30d5900160028023008201e400d8053006200b4708803507ee1d8c11a8066806b00140208023003601e402980311c221aac0168121027200d41fb8afe806b0fd4050403185320a5c078933b006a4c0405e401b808213540118079001a014c1fb83f504da104c01880631f2e00f457f8085003647a40558e0a80370034353801a806300342098053004601e4016804d04ee0a5c0108031006a0484072936703de00dc8f48c4915a6014456e404d801a014c136802300f21aac01ec0010826010470891e921c64204188875d1d5e07cc02b402381120134020804f00a6003492680630106531403c91af0042008c14b808b01be57fc1fb848d007a09bc84280b7210501360208ed50099013e0298104809b014c9268083298a07dc27a804d298a01e407486ff1f6e05d481d404da98a0fd42b78c19011501060028041046201e402c804d0106022404591af025a037406d801f1f020a645a196f90001013602c802d008201e4002823100a601346ad948d0ace212c14b8489027204fc06480012cee2b5415081c0809b00143c2401b8826006a020c079008100f6000827f005a0dcc01e837706e205243db8fb880830164002800d1ef201040aa80be8083055411881452cee3be2002c059005a039c002815500063de403c80e91af203ac001802d01ce00147bc815500f203a40498d9300c500f688580b7221900160018079000a493476a80830116531404485f103ee13d4aff83f5209231740898068800b0fd40024037820e382a002c037005a01e40738003007a17942f58005008253d402f8d8d05123654aa0857f2612383a020c003082600b4705910b0166443498481210f9d001601685eb000a363201ec03700f200f402c8003082657dc02f8e0f2652382a01ec02d00c601e408580030826039c09087cf0abe122498a80f101de028c32385f11cce000401e809500be3832002c005005900de01b804100c500de01b802d000617ac1fa8056808300dc016807900060fd48f48e0b010202a4002910a806f000c03e401b8002006c0c98c48805b04cc787808d005a00dc3558062806f025c01681331e1e06b405a804f022a4dec8bd90d7222900b604b8053026600dc5d78f0f004a350c07f86bb0d72040c605973d1a9a53dc03f8041067e2cbc1fb83f300f6104c6248569005a))) (q (ReplayFast.packedGroup 5 0x2e000800d16fe0344560805f28ae3f440ec400987ee269a003c0010026277a002c2270099000e08b80018036002c00680050002000c08d806701a60fd401140038036001400080db0016001c00188d9001215a41fa8024801300740028001001a001c0018a3901b6006c0088029003e002c1aa80330aca017421e8ed3002a057a003c01b0022001400080db006615ac35f875b119d001600d80590075000600583f5001600741aa8033002e356c0008059266608b4389821129fd000600b8d5b001600741aa801100360004016803503aa4ce446c91a924c60fc41f980ed00ba01540dd94d3000a0334352801900d6278402b800e8003005c09e801d0022006c0058021001200ac00280070896159400080a72cee39dc09485f5008500ae0108009002e0054012c54b250a002c008801b00a60fcc02d4015803a0034b3f80631ab600cc0058355003603f400f81290ad21884105801509da016433586a52272184a004c01d001a006c89d8f0701ee0bec0bb800900e9008600b8d5b001600741aa803301da10141d480590529005e008801b002e00841079339119d0086005801d002e101407683550066008402c821101820ea2010c01b0ae2002c00e801707e64aa443e801f01de01840dd856b0a960044010803503be02440298993055e0544b3b40218016007420280ed06aa00cc1d480590181005e00d856b0a9600440b68016803f002c008801b0056035c07083f502da0cec00bc22d119d000e001801b0066002c06e80db01be3a1c04781770ad200841fa82008023006c0c64007800e04da005c00d00de0144926801b00ca002c2b4856b12ee112c799813d003e0fdc19d91a90022032c053804100021e5c02c8753002e012a00fc01b001615a40288f330ad60084037801d249a040c355929b25520fe40a6805300b21a9403885d90a22023c93f80e301da4c04b898295003e372405d804700ae013c6ed400b803a014492681030d86143c022811b004e002c11680e100220fe2005c3f7003a040c02886c30a1e0114013806f044615242a586bf0036014c352853104da07c406285710ce2002c0128b8d005e0582005c0530282014c136924d0016017c0124045803a040c02886c30a1e006c926806900a61aac1fc8073008901a6028854b00360fdc038927f0036014c1368141249a34f2032c01b00de014403480651ece01c62f7802680d3006c2b4856b002a01a2037c01d00a205dc00d806301a6002403a81eb11c5002e0058dd6801305dc00d89770ad20024081843909ce329c4c6807680a3014403c406382ee006c4bb806f01a50146028801b00ce034a028c07b00e2) (q (ReplayFast.packedGroup 3 0xfdc1fa800b069e00f2005c003001200dc56c40078006350a000c00119dd001600080050016119c0048155001e004c06880010026052c04e8006801f000c00680591409001600689ff0002031c0018009000a016454f400b801a009c00d8038800f006c7ac400380a60034005800700060fdc4ff400b8002073c009815d0012001604e805f0009001e0008003001205740068053165201240a08147067e01b4018400380020024005800f000e0fdc0018b0300be00fa007c00101e9001e006800680170024068809d12c900260ae800d00a62ea4000800d00b22dfc5d780d10bee002c04e87fb000200345bf96d30011) (ReplayFast.packedGroup 0 0x5300b2000c002800d00010016006800701a20014004809d028e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41044 : (runProg 6 (evenMask 217) (s41044,get4 s41044 0) p41044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h84 h90 h94 h96 h100 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s41044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7347,(R u1 Z3 1)⟩,⟨(R u7 Z714 7),Z5047,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u63 63),Z5495,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z164,(R Z4124 u84 84),Z7522,Z164⟩,⟨Z932,(R (R Z5159 u84 84) u107 107),Z932,Z932⟩,⟨Z1790,(R (R Z5686 u63 63) u100 100),Z1790,Z1790⟩,⟨(R Z2848 u56 56),Z6933,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4490 u100 100),Z7713,(R u7 Z340 7)⟩,⟨(R u94 Z1110 94),(R Z5275 u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1990 7),(R (R Z5797 u48 48) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7076,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4914 u48 48) u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1369,(R (R Z5382 u90 90) u107 107),Z1369,Z1369⟩,⟨Z2209,Z6742,Z2209,Z2209⟩,⟨Z3533,Z7184,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3784,Z7407,(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R (R Z5073 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1614 32),(R Z5528 u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u116 Z2589 116),Z6852,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,(R (R Z4183 u60 60) u84 84),Z7547,Z247⟩,⟨Z973,(R (R Z5181 u60 60) u84 84),Z973,Z973⟩,⟨Z1836,Z5709,Z1836,Z1836⟩,⟨Z2869,Z6964,Z2869,Z2869⟩⟩,⟨⟨Z387,(R Z4587 u63 63),Z7748,Z387⟩,⟨(R u7 Z1149 7),(R (R Z5296 u48 48) u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5827 u63 63),Z2030,Z2030⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4947 u90 90),Z599,Z599⟩,⟨Z1389,(R (R (R Z5402 u48 48) u63 63) u90 90),Z1389,Z1389⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3589,Z7211,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7448,(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R Z5097 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R Z5570 u48 48) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z6888,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z294,(R Z4251 u63 63),Z7591,Z294⟩,⟨Z1041,(R (R Z5207 u63 63) u90 90),Z1041,Z1041⟩,⟨Z1902,Z5743,Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7027,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,(R Z4644 u60 60),Z7777,Z446⟩,⟨Z1194,(R (R Z5320 u48 48) u90 90),Z1194,Z1194⟩,⟨(R u57 Z2095 57),(R Z5855 u60 60),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3441,Z7127,Z3441,Z3441⟩⟩,⟨⟨Z641,(R (R Z4995 u48 48) u100 100),Z641,Z641⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5444 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,Z4055,Z7491,Z87⟩,⟨Z882,(R (R Z5134 u84 84) u100 100),Z882,Z882⟩,⟨Z1756,(R Z5666 u100 100),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6905,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4343 u48 48),Z7647,(R u71 Z324 71)⟩,⟨Z1075,(R (R Z5249 u100 100) u107 107),Z1075,Z1075⟩,⟨(R Z1946 u46 46),(R (R Z5773 u48 48) u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z3117 116),Z7054,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4703 u60 60),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1296,(R (R (R Z5361 u60 60) u90 90) u100 100),Z1296,Z1296⟩,⟨Z2164,Z6721,Z2164,Z2164⟩,⟨Z3501,Z7153,Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5022 u48 48) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),Z5469,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2452 u107 107),Z6808,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7356,(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R Z5053 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R Z5501 u60 60),Z1594,Z1594⟩,⟨(R u121 Z2544 121),Z6838,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4142 u84 84) u100 100),Z7526,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z942,(R (R Z5165 u48 48) u84 84),Z942,Z942⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5691 u48 48) u60 60) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2852 120),Z6939,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4500 u100 100),Z7729,(R u7 Z344 7)⟩,⟨(R u94 Z1119 94),(R Z5279 u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1996 7),(R Z5802 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z7081,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4920 u63 63) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1374,(R (R Z5386 u90 90) u107 107),Z1374,Z1374⟩,⟨Z2244,Z6747,Z2244,Z2244⟩,⟨Z3547,Z7192,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3791,Z7416,(R u65 Z27 65)⟩,⟨Z788,(R (R (R Z5079 u84 84) u90 90) u107 107),Z788,Z788⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5541 u63 63),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2613,Z6858,Z2613,Z2613⟩⟩,⟨⟨Z266,Z4199,Z7557,Z266⟩,⟨Z981,(R (R Z5188 u60 60) u84 84),Z981,Z981⟩,⟨(R Z1844 u52 52),(R Z5717 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2914 120),Z6978,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4602 u107 107),Z7753,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5302 u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5833 u60 60),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3386,Z7102,Z3386,Z3386⟩⟩,⟨⟨Z612,(R Z4954 u100 100),Z612,Z612⟩,⟨Z1393,(R (R Z5407 u63 63) u90 90),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),Z6769,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,Z7223,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z7457,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z5103 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5580 u63 63),Z1706,Z1706⟩,⟨Z2651,Z6892,Z2651,Z2651⟩⟩,⟨⟨Z298,(R Z4275 u90 90),Z7596,Z298⟩,⟨Z1050,(R Z5213 u107 107),Z1050,Z1050⟩,⟨Z1914,(R (R Z5752 u60 60) u63 63),Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7040,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z457,(R Z4654 u48 48),Z7791,Z457⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5328 u90 90) u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),(R (R Z5862 u60 60) u63 63),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3447,Z7132,Z3447,Z3447⟩⟩,⟨⟨Z649,(R (R Z5001 u63 63) u100 100),Z649,Z649⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5450 u100 100),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2427 u63 63),Z6795,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3653,Z7268,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,Z7495,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z5142 u84 84),Z909,Z909⟩,⟨(R Z1760 u100 100),(R (R Z5671 u63 63) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2757,Z6913,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4367 u63 63),Z7691,(R u71 Z328 71)⟩,⟨Z1082,(R Z5253 u100 100),Z1082,Z1082⟩,⟨Z1954,(R Z5778 u63 63),Z1954,Z1954⟩,⟨Z3256,Z7060,Z3256,Z3256⟩⟩,⟨⟨Z531,(R Z4714 u60 60),Z531,Z531⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5368 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6727,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3508,Z7158,Z3508,Z3508⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨Z1484,(R Z5476 u107 107),Z1484,Z1484⟩,⟨Z2489,Z6812,Z2489,Z2489⟩,⟨Z3691,Z7303,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7379,(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R (R Z5061 u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),(R (R Z5508 u60 60) u63 63),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2551 121),Z6842,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4158 u84 84),Z7532,(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R (R Z5170 u60 60) u84 84),Z958,Z958⟩,⟨Z1820,(R (R Z5696 u60 60) u100 100),Z1820,Z1820⟩,⟨(R u120 Z2856 120),Z6947,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4518 u107 107),Z7737,(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5285 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z5812 u60 60) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z7085,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z561 12),(R Z4930 u48 48),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1378,(R Z5391 u90 90),Z1378,Z1378⟩,⟨Z2280,Z6751,Z2280,Z2280⟩,⟨Z3564,Z7198,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7434,(R u65 Z31 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z5083 u84 84) u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u1 Z1663 1),(R Z5551 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z6870,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,(R Z4219 u107 107),Z7579,Z270⟩,⟨(R Z992 u52 52),(R (R Z5196 u90 90) u100 100),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1879,(R Z5730 u60 60),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6993,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4615 u60 60) u107 107),Z7759,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5308 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2070 120),(R (R Z5841 u48 48) u60 60),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3424,Z7108,Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4964 u60 60),Z621,Z621⟩,⟨(R u12 Z1397 12),(R (R Z5413 u60 60) u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2334,Z6780,Z2334,Z2334⟩,⟨Z3615,Z7244,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7465,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R Z5114 u63 63) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,(R (R Z5654 u100 100) u107 107),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6896,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4291 u90 90),Z7612,(R u7 Z315 7)⟩,⟨Z1060,(R Z5220 u60 60),Z1060,Z1060⟩,⟨Z1922,(R (R Z5759 u60 60) u107 107),Z1922,Z1922⟩,⟨(R u121 Z3046 121),Z7044,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4668 u48 48) u60 60),Z7808,(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1245 57),(R (R Z5352 u90 90) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),(R (R Z5871 u60 60) u63 63),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3455,Z7141,Z3455,Z3455⟩⟩,⟨⟨Z653,(R Z5011 u63 63),Z653,Z653⟩,⟨Z1461,Z5458,Z1461,Z1461⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,⟨Z3663,Z7275,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,Z7505,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5148 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1764 u100 100),(R (R Z5676 u100 100) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6922,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u107 107),Z7697,(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5263,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5784 u60 60),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7068,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4731 u60 60) u63 63),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1347,(R (R Z5373 u90 90) u107 107),Z1347,Z1347⟩,⟨(R (R Z2188 u110 110) u122 122),Z6733,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3519,Z7166,Z3519,Z3519⟩⟩,⟨⟨(R u94 Z690 94),(R Z5037 u48 48),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1499 u125 125),Z5482,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6818,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3710,Z7322,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z7401,(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z5068 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u96 96),(R Z5524 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6847,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4170 u84 84),Z7541,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5174 u48 48) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R (R Z5701 u63 63) u100 100),Z1827,Z1827⟩,⟨Z2863,Z6953,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),(R Z4555 u107 107),Z7743,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5291 u63 63),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5818 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4940 u90 90) u100 100),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1385,(R (R Z5397 u48 48) u90 90),Z1385,Z1385⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6756,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3570,Z7204,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3822,Z7444,Z35⟩,⟨Z811,(R (R Z5090 u84 84) u100 100),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5564 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z6884,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,Z4235,Z7587,Z289⟩,⟨Z1025,(R Z5200 u90 90),Z1025,Z1025⟩,⟨Z1897,(R (R Z5737 u48 48) u63 63),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6997,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4624 u48 48),Z7765,(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5315 u90 90) u100 100),Z1182,Z1182⟩,⟨(R Z2078 u100 100),(R (R Z5846 u48 48) u63 63),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3430,Z7120,Z3430,Z3430⟩⟩,⟨⟨Z631,(R Z4977 u60 60),Z631,Z631⟩,⟨(R u32 Z1405 32),(R Z5424 u48 48),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6785,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3635,Z7250,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7473,(R u65 Z68 65)⟩,⟨Z864,(R (R Z5130 u84 84) u100 100),Z864,Z864⟩,⟨Z1743,(R (R Z5662 u63 63) u100 100),Z1743,Z1743⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6901,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4306 u60 60) u90 90),Z7633,(R u71 Z319 71)⟩,⟨Z1070,Z5230,Z1070,Z1070⟩,⟨Z1928,(R Z5768 u48 48),Z1928,Z1928⟩,⟨(R u121 Z3059 121),Z7048,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4686 u60 60),Z7823,(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R (R (R Z5356 u48 48) u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6717,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩,⟨⟨(R Z673 u30 30),Z5016,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5464 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),Z6803,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3670,Z7293,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4116 u60 60),Z7515,(R u12 Z156 12)⟩,⟨Z921,(R (R Z5155 u60 60) u84 84),Z921,Z921⟩,⟨Z1773,(R Z5681 u100 100),Z1773,Z1773⟩,⟨(R Z2771 u125 125),Z6927,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u60 60),Z7705,(R u7 Z336 7)⟩,⟨(R u94 Z1104 94),(R Z5270 u48 48),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1981 7),(R Z5790 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7072,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z549 12),(R Z4910 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1359,(R Z5377 u90 90),Z1359,Z1359⟩,⟨Z2200,Z6738,Z2200,Z2200⟩,⟨Z3525,Z7176,Z3525,Z3525⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R Z5488 u48 48),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u57 Z2512 57),Z6825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,Z7337,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7353,(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z5049 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5497 u60 60),Z1590,Z1590⟩,⟨(R u121 Z2538 121),Z6833,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4126 u84 84) u90 90),Z7523,(R (R Z188 u76 76) u84 84)⟩,⟨Z938,(R (R Z5160 u84 84) u107 107),Z938,Z938⟩,⟨Z1791,(R (R Z5687 u48 48) u100 100),Z1791,Z1791⟩,⟨(R (R Z2849 u56 56) u63 63),Z6934,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4492 u100 100),Z7714,(R u7 Z341 7)⟩,⟨(R u94 Z1113 94),(R Z5276 u63 63),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1992 7),(R (R Z5798 u48 48) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,Z7077,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z554 12),(R Z4915 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1370,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1370,Z1370⟩,⟨Z2210,Z6743,Z2210,Z2210⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,Z7408,(R u65 Z23 65)⟩,⟨Z758,(R (R Z5074 u84 84) u90 90),Z758,Z758⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5530 u60 60) u100 100),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u116 Z2590 116),Z6853,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z261,(R (R Z4184 u60 60) u84 84),Z7548,Z261⟩,⟨Z975,(R (R Z5182 u63 63) u84 84),Z975,Z975⟩,⟨(R Z1839 u52 52),Z5711,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2877,Z6967,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R Z4590 u107 107),Z7749,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5297 u48 48) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u48 48),Z5828,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3382,Z7099,Z3382,Z3382⟩⟩,⟨⟨Z602,(R Z4948 u90 90),Z602,Z602⟩,⟨Z1390,(R Z5403 u90 90),Z1390,Z1390⟩,⟨Z2313,Z6763,Z2313,Z2313⟩,⟨Z3591,Z7216,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z7449,(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R Z5098 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5575 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z6889,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z295,(R (R Z4266 u90 90) u100 100),Z7592,Z295⟩,⟨Z1044,(R Z5210 u100 100),Z1044,Z1044⟩,⟨Z1903,(R Z5745 u60 60),Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z7033,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4647 u63 63),Z7778,(R u12 Z452 12)⟩,⟨(R Z1205 u56 56),(R Z5321 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),(R Z5856 u63 63),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3443,Z7128,Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z4996 u100 100),Z644,Z644⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5445 u100 100) u107 107),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2412,Z6792,Z2412,Z2412⟩,⟨Z3647,Z7261,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4059 u90 90),Z7492,Z88⟩,⟨Z885,(R (R (R Z5136 u60 60) u84 84) u100 100),Z885,Z885⟩,⟨Z1757,(R Z5667 u100 100),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z6906,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4354,Z7688,(R u71 Z325 71)⟩,⟨Z1076,(R Z5250 u100 100),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z5774,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7055,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4704 u60 60),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5362 u63 63) u90 90) u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2166,Z6722,Z2166,Z2166⟩,⟨Z3503,Z7154,Z3503,Z3503⟩⟩,⟨⟨Z679,(R (R Z5027 u60 60) u107 107),Z679,Z679⟩,⟨(R u94 Z1478 94),(R Z5471 u60 60),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2453 u107 107),Z6809,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3679,Z7299,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7357,(R u1 Z11 1)⟩,⟨(R u7 Z723 7),(R (R Z5056 u60 60) u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R Z5502 u63 63),Z1595,Z1595⟩,⟨(R u121 Z2547 121),Z6839,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4143 u84 84) u100 100),Z7527,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z943,(R Z5166 u84 84),Z943,Z943⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5692 u48 48) u63 63) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 Z2853 120),Z6941,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4505 u60 60) u100 100),Z7733,(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),(R Z5280 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5805 u60 60) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z558 12),(R Z4921 u90 90),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1375,(R (R (R Z5388 u60 60) u90 90) u107 107),Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z6748,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,Z7193,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7419,(R u65 Z28 65)⟩,⟨Z799,(R (R Z5080 u84 84) u90 90),Z799,Z799⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5544 u48 48),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2626,Z6859,Z2626,Z2626⟩⟩,⟨⟨Z267,(R Z4206 u100 100),Z7567,Z267⟩,⟨Z982,(R (R Z5189 u63 63) u84 84),Z982,Z982⟩,⟨Z1871,(R Z5720 u107 107),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6982,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4603 u107 107),Z7754,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5303,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R (R Z5837 u60 60) u63 63),Z2058,Z2058⟩,⟨Z3388,Z7103,Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4959 u48 48),Z615,Z615⟩,⟨Z1394,(R Z5408 u90 90),Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),Z6774,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,Z7227,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7461,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5106 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5582 u60 60),Z1712,Z1712⟩,⟨Z2656,Z6893,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4278 u90 90) u107 107),Z7601,(R u7 Z304 7)⟩,⟨Z1053,(R Z5215 u48 48),Z1053,Z1053⟩,⟨Z1919,(R (R Z5754 u48 48) u107 107),Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z7041,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R Z4655 u48 48),Z7798,Z459⟩,⟨Z1235,(R (R Z5333 u48 48) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5864 u60 60),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3449,Z7133,Z3449,Z3449⟩⟩,⟨⟨Z650,Z5002,Z650,Z650⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5452 u60 60) u100 100),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2429,Z6796,Z2429,Z2429⟩,⟨Z3656,Z7269,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u107 107),Z7497,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5143 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),(R (R Z5672 u100 100) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2758,Z6918,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4375 u100 100),Z7692,(R u71 Z329 71)⟩,⟨Z1088,(R Z5254 u100 100),Z1088,Z1088⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨Z3257,Z7061,Z3257,Z3257⟩⟩,⟨⟨(R Z540 u76 76),(R Z4715 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5369 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6730,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3509,Z7162,Z3509,Z3509⟩⟩,⟨⟨(R u94 Z684 94),(R Z5034 u60 60),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1485,(R Z5477 u107 107),Z1485,Z1485⟩,⟨Z2498,Z6813,Z2498,Z2498⟩,⟨Z3696,Z7310,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7384,(R u1 Z15 1)⟩,⟨(R u71 Z739 71),(R (R Z5064 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u96 96),(R Z5521 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2556,Z6843,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4162 u48 48) u84 84),Z7535,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5171 u63 63) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R (R Z5697 u63 63) u100 100),Z1822,Z1822⟩,⟨(R u120 Z2859 120),Z6948,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4535,Z7740,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z5813 u63 63) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z562 12),Z4931,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1379,(R Z5392 u90 90),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),Z6753,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3566,Z7199,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,Z7435,(R u65 Z32 65)⟩,⟨(R Z808 u96 96),(R (R Z5084 u84 84) u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1666 1),(R (R Z5552 u48 48) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z6874,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,Z4223,Z7581,Z271⟩,⟨(R Z994 u52 52),(R Z5197 u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1893,(R Z5731 u63 63),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6994,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4616 u60 60) u107 107),Z7760,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5309 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R (R Z5842 u48 48) u63 63),Z2071,Z2071⟩,⟨Z3425,Z7110,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4967 u100 100),Z623,Z623⟩,⟨(R u32 Z1399 32),(R (R Z5414 u63 63) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨Z3619,Z7247,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7469,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R Z5127 u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5657 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2694 116),Z6897,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4295 u90 90),Z7613,(R u7 Z316 7)⟩,⟨Z1062,(R Z5221 u63 63),Z1062,Z1062⟩,⟨Z1923,Z5762,Z1923,Z1923⟩,⟨(R u121 Z3048 121),Z7045,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4669 u48 48) u63 63),Z7809,(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5353 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨Z3456,Z7145,Z3456,Z3456⟩⟩,⟨⟨Z654,Z5013,Z654,Z654⟩,⟨Z1464,Z5460,Z1464,Z1464⟩,⟨Z2437,Z6800,Z2437,Z2437⟩,⟨Z3665,Z7283,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,Z7508,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),(R Z5149 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R (R (R Z5678 u60 60) u100 100) u107 107),Z1765,Z1765⟩,⟨(R (R Z2767 u118 118) u125 125),Z6924,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,Z7698,(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5266 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5785 u63 63),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7069,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4904 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1349,(R Z5374 u90 90),Z1349,Z1349⟩,⟨Z2194,Z6734,Z2194,Z2194⟩,⟨Z3521,Z7167,Z3521,Z3521⟩⟩,⟨⟨(R u94 Z692 94),(R Z5038 u48 48),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5484,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6819,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3712,Z7332,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,Z7403,(R u65 Z19 65)⟩,⟨(R u71 Z746 71),(R Z5069 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,(R (R Z5525 u48 48) u100 100),Z1605,Z1605⟩,⟨(R (R Z2584 u52 52) u58 58),Z6848,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),Z7542,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R (R Z5176 u48 48) u60 60) u84 84),Z969,Z969⟩,⟨Z1829,(R (R Z5703 u60 60) u100 100),Z1829,Z1829⟩,⟨Z2865,Z6955,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z369 71),Z4559,Z7744,(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5292 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5819 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,Z7095,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z566 12),(R Z4944 u90 90),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1386,(R (R Z5398 u48 48) u90 90),Z1386,Z1386⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6757,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3572,Z7205,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7445,(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5094 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5565 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z6885,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,Z4238,Z7588,Z291⟩,⟨Z1028,(R (R Z5201 u48 48) u90 90),Z1028,Z1028⟩,⟨Z1898,Z5738,Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z7005,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4628,Z7769,Z436⟩,⟨Z1183,(R Z5316 u90 90),Z1183,Z1183⟩,⟨Z2083,(R (R Z5848 u48 48) u60 60),Z2083,Z2083⟩,⟨Z3433,Z7121,Z3433,Z3433⟩⟩,⟨⟨Z632,(R Z4992 u100 100),Z632,Z632⟩,⟨(R u32 (R u12 Z1406 12) 32),(R Z5429 u60 60),(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6786,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3641,Z7252,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3903 u84 84),Z7479,(R u65 Z69 65)⟩,⟨Z875,(R (R (R Z5131 u48 48) u84 84) u100 100),Z875,Z875⟩,⟨Z1744,(R (R Z5663 u100 100) u107 107),Z1744,Z1744⟩,⟨Z2719,Z6902,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4307 u60 60) u90 90),Z7639,(R u71 Z320 71)⟩,⟨Z1072,(R Z5233 u60 60),Z1072,Z1072⟩,⟨Z1931,(R Z5769 u48 48),Z1931,Z1931⟩,⟨(R Z3069 u107 107),Z7049,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4687 u60 60),Z7824,(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5357 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u58 58),Z6718,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3495,Z7149,Z3495,Z3495⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5017,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5466 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6805,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3671,Z7294,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4119 u63 63),Z7516,(R u12 Z158 12)⟩,⟨Z922,(R (R Z5156 u63 63) u84 84),Z922,Z922⟩,⟨Z1779,(R Z5682 u100 100),Z1779,Z1779⟩,⟨Z2825,Z6928,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4419 u63 63),Z7707,(R u7 Z337 7)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R (R Z5794 u60 60) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z550 12),(R Z4911 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1363,(R Z5378 u90 90),Z1363,Z1363⟩,⟨Z2204,Z6739,Z2204,Z2204⟩,⟨Z3527,Z7178,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),Z5043,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5490 u48 48),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6829,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3718,Z7338,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7354,(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z5050 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5498 u63 63),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6834,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4127 u84 84) u90 90),Z7524,(R (R Z189 u76 76) u100 100)⟩,⟨Z940,(R (R (R Z5163 u60 60) u84 84) u107 107),Z940,Z940⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5688 u48 48) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6936,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4494 u100 100),Z7717,(R u7 Z342 7)⟩,⟨Z1114,(R Z5277 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R (R Z5800 u48 48) u60 60) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z7078,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z555 12),(R Z4916 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1372,(R (R Z5384 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,⟨Z3545,Z7189,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7412,(R u65 Z25 65)⟩,⟨(R u32 Z761 32),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5531 u63 63) u100 100),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u116 Z2602 116),Z6855,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z262,(R (R Z4188 u63 63) u84 84),Z7549,Z262⟩,⟨Z976,(R (R Z5185 u60 60) u84 84),Z976,Z976⟩,⟨(R Z1841 u52 52),Z5712,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6972,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4594 u48 48) u107 107),Z7750,(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5298,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),(R Z5830 u60 60),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3384,Z7100,Z3384,Z3384⟩⟩,⟨⟨Z605,(R (R Z4950 u60 60) u90 90),Z605,Z605⟩,⟨Z1391,(R Z5404 u90 90),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6764,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z7450,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R Z5100 u60 60) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5576 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),Z6890,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z296,(R (R Z4267 u90 90) u100 100),Z7593,Z296⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨Z1905,(R Z5748 u60 60),Z1905,Z1905⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7038,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4648 u63 63),Z7781,(R u12 Z453 12)⟩,⟨(R u120 Z1212 120),(R Z5323 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),(R Z5858 u60 60),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3445,Z7129,Z3445,Z3445⟩⟩,⟨⟨Z646,(R Z4997 u100 100),Z646,Z646⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5447 u48 48) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2423 u48 48),Z6793,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,Z7493,(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,(R (R (R Z5137 u63 63) u84 84) u100 100),Z887,Z887⟩,⟨Z1758,(R Z5668 u100 100),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6907,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4356,Z7689,(R u71 Z326 71)⟩,⟨Z1077,(R (R Z5251 u48 48) u100 100),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z5775,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3254,Z7057,Z3254,Z3254⟩⟩,⟨⟨Z512,(R Z4707 u63 63),Z512,Z512⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5363 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩,⟨⟨Z680,(R (R Z5028 u63 63) u107 107),Z680,Z680⟩,⟨(R u94 Z1479 94),(R Z5472 u63 63),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2485,Z6810,Z2485,Z2485⟩,⟨Z3689,Z7300,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z7358,(R u1 Z12 1)⟩,⟨(R u7 Z725 7),(R Z5058 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R Z5504 u60 60),Z1597,Z1597⟩,⟨(R u121 Z2548 121),Z6840,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4151 u84 84),Z7528,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z954,(R Z5167 u84 84),Z954,Z954⟩,⟨(R Z1817 u107 107),(R Z5693 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2854 120),Z6942,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4506 u60 60) u100 100),Z7734,(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5283 u60 60) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R Z5809 u60 60) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z559 12),(R Z4925 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1376,(R (R (R Z5389 u63 63) u90 90) u107 107),Z1376,Z1376⟩,⟨(R u12 Z2251 12),Z6749,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3551,Z7195,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7424,(R u65 Z29 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5081 u48 48) u84 84) u90 90),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5545,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2629,Z6864,Z2629,Z2629⟩⟩,⟨⟨Z268,Z4215,Z7568,Z268⟩,⟨Z984,(R (R (R Z5192 u60 60) u63 63) u84 84),Z984,Z984⟩,⟨Z1873,(R (R Z5723 u60 60) u107 107),Z1873,Z1873⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6988,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4604 u107 107),Z7755,(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5305 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),(R Z5838 u48 48),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3390,Z7106,Z3390,Z3390⟩⟩,⟨⟨Z618,Z4960,Z618,Z618⟩,⟨(R u32 Z1395 32),(R (R Z5410 u60 60) u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2321 u61 61),Z6775,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3610,Z7238,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,Z7463,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z5107 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R (R Z5586 u60 60) u63 63),Z1723,Z1723⟩,⟨Z2658,Z6894,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z4283 u90 90),Z7605,(R u7 Z306 7)⟩,⟨Z1056,Z5216,Z1056,Z1056⟩,⟨Z1920,(R Z5755 u107 107),Z1920,Z1920⟩,⟨(R u57 Z3034 57),Z7042,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,(R (R Z4666 u48 48) u60 60),Z7799,Z473⟩,⟨(R u57 Z1239 57),(R Z5335 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z5865 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,Z7137,Z3451,Z3451⟩⟩,⟨⟨Z651,Z5008,Z651,Z651⟩,⟨Z1447,(R (R Z5453 u63 63) u100 100),Z1447,Z1447⟩,⟨Z2430,Z6797,Z2430,Z2430⟩,⟨Z3658,Z7273,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,Z7502,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5146 u60 60) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1762 u100 100),(R (R (R Z5673 u48 48) u100 100) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R Z4376 u100 100),Z7693,(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R (R Z5256 u60 60) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,(R Z5781 u60 60),Z1963,Z1963⟩,⟨(R (R Z3258 u125 125) u128 128),Z7063,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4716 u60 60),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1341,(R (R Z5371 u60 60) u90 90),Z1341,Z1341⟩,⟨(R Z2186 u122 122),Z6731,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3512,Z7163,Z3512,Z3512⟩⟩,⟨⟨(R u94 Z686 94),(R Z5035 u63 63),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1487,(R (R Z5479 u60 60) u107 107),Z1487,Z1487⟩,⟨(R (R Z2501 u110 110) u128 128),Z6814,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3707,Z7314,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7398,(R u1 Z16 1)⟩,⟨(R u71 Z740 71),(R Z5065 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u96 96),(R Z5522 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2560,Z6844,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4163 u48 48) u84 84),Z7539,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5172 u48 48) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1823,(R Z5698 u100 100),Z1823,Z1823⟩,⟨(R u120 Z2860 120),Z6949,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4545 u60 60),Z7741,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5816 u60 60) u63 63) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z563 12),Z4933,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1381,(R (R Z5395 u60 60) u90 90),Z1381,Z1381⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6754,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3568,Z7202,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,Z7437,(R u65 Z33 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5086 u60 60) u84 84) u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u1 Z1672 1),(R (R Z5557 u60 60) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z6878,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z286,(R Z4227 u48 48),Z7582,Z286⟩,⟨(R Z996 u52 52),(R Z5198 u90 90),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1894,(R Z5733 u48 48),Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6995,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4619 u63 63) u107 107),Z7762,(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5312 u60 60) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),(R Z5843 u48 48),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3427,Z7118,Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4972 u48 48),Z625,Z625⟩,⟨(R u32 (R u12 Z1400 12) 32),(R (R (R Z5417 u60 60) u63 63) u90 90),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨Z2339,Z6783,Z2339,Z2339⟩,⟨Z3620,Z7248,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7470,(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z5128 u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,(R Z5658 u100 100),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6898,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4298 u90 90),Z7614,(R u7 Z317 7)⟩,⟨Z1064,(R Z5223 u100 100),Z1064,Z1064⟩,⟨Z1924,(R Z5766 u60 60),Z1924,Z1924⟩,⟨(R u121 Z3055 121),Z7046,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4671 u48 48) u63 63),Z7819,(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1274 121),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6715,Z2151,Z2151⟩,⟨Z3458,Z7146,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z5014 u48 48),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5462 u60 60),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2441,Z6801,Z2441,Z2441⟩,⟨Z3666,Z7287,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4114 u60 60),Z7512,Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5150 u48 48) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1767,(R (R (R Z5679 u63 63) u100 100) u107 107),Z1767,Z1767⟩,⟨(R (R Z2769 u118 118) u125 125),Z6925,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4403,Z7700,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5267 u63 63),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5788 u60 60) u63 63),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z3263 u125 125),Z7070,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4905 u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1352,(R (R Z5375 u48 48) u90 90),Z1352,Z1352⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨Z3522,Z7173,Z3522,Z3522⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z5040 u48 48) u60 60),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5486 u60 60),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2507,Z6820,Z2507,Z2507⟩,⟨Z3713,Z7333,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,Z7404,(R u65 Z20 65)⟩,⟨(R u71 Z748 71),(R (R Z5071 u60 60) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 Z1611 32),(R Z5526 u100 100),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6849,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4176 u84 84),Z7543,(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,(R (R (R Z5177 u48 48) u63 63) u84 84),Z971,Z971⟩,⟨Z1831,(R (R Z5704 u63 63) u100 100),Z1831,Z1831⟩,⟨Z2866,Z6958,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z370 71),(R Z4564 u48 48),Z7745,(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5293 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R Z5821 u48 48) u60 60),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4945 u48 48) u90 90),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1387,(R (R Z5399 u48 48) u90 90),Z1387,Z1387⟩,⟨(R (R Z2294 u76 76) u100 100),Z6759,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3574,Z7206,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7446,(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5095 u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5566 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),Z6886,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z292,(R Z4247 u60 60),Z7589,Z292⟩,⟨Z1032,(R Z5204 u90 90),Z1032,Z1032⟩,⟨Z1899,(R Z5741 u60 60),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7009,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4631,Z7771,Z440⟩,⟨(R u32 Z1184 32),(R Z5317 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2086 57),(R (R Z5849 u48 48) u63 63),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3437,Z7123,Z3437,Z3437⟩⟩,⟨⟨Z635,(R (R Z4993 u100 100) u107 107),Z635,Z635⟩,⟨(R u12 Z1408 12),(R Z5430 u63 63),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6788,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3642,Z7253,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,Z7485,(R u65 Z70 65)⟩,⟨Z877,(R (R Z5132 u84 84) u100 100),Z877,Z877⟩,⟨Z1746,(R Z5664 u100 100),Z1746,Z1746⟩,⟨Z2735,Z6903,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4308 u60 60) u90 90),Z7643,(R u71 Z321 71)⟩,⟨Z1073,(R Z5234 u63 63),Z1073,Z1073⟩,⟨Z1937,(R Z5770 u48 48),Z1937,Z1937⟩,⟨(R u116 Z3105 116),Z7050,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4688 u60 60),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u121 Z1280 121),(R (R Z5358 u90 90) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6719,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5019 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1474 94),Z5467,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2450 u107 107),Z6806,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3674,Z7295,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4122 u84 84),Z7517,(R u12 Z159 12)⟩,⟨Z924,(R (R Z5157 u84 84) u107 107),Z924,Z924⟩,⟨Z1787,(R Z5683 u100 100),Z1787,Z1787⟩,⟨Z2837,Z6929,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u100 100),Z7708,(R u7 Z338 7)⟩,⟨(R u94 Z1107 94),Z5272,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1986 7),(R (R Z5795 u63 63) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7074,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4912 u84 84) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1364,(R (R Z5380 u60 60) u90 90),Z1364,Z1364⟩,⟨Z2206,Z6740,Z2206,Z2206⟩,⟨Z3530,Z7179,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),(R Z5045 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1554 32),(R (R Z5492 u48 48) u60 60),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2521 57),Z6830,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3719,Z7342,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7355,(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R Z5052 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z5499,Z1592,Z1592⟩,⟨(R u121 Z2542 121),Z6835,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4131 u84 84),Z7525,(R (R Z190 u84 84) u100 100)⟩,⟨Z941,(R (R (R Z5164 u63 63) u84 84) u107 107),Z941,Z941⟩,⟨(R Z1814 u100 100),(R (R Z5689 u48 48) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2851 u63 63),Z6938,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4495 u100 100),Z7723,(R u7 Z343 7)⟩,⟨(R u94 Z1116 94),(R (R Z5278 u48 48) u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1995 7),(R (R (R Z5801 u48 48) u63 63) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4919 u60 60) u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1373,(R (R Z5385 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3546,Z7191,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7413,(R u65 Z26 65)⟩,⟨(R u32 (R u12 Z770 12) 32),(R (R Z5078 u84 84) u90 90),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u32 Z1623 32),(R Z5540 u60 60),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6856,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z265,(R Z4191 u90 90),Z7551,Z265⟩,⟨Z978,(R (R Z5186 u63 63) u84 84),Z978,Z978⟩,⟨(R Z1842 u52 52),(R Z5716 u63 63),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6976,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4595 u48 48) u107 107),Z7751,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5301 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5831 u63 63),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3385,Z7101,Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z4951 u63 63) u90 90),Z609,Z609⟩,⟨Z1392,(R (R Z5406 u60 60) u90 90),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6767,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,Z7220,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,Z7454,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z5101 u63 63) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5579 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z6891,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z297,(R (R Z4268 u90 90) u100 100),Z7594,Z297⟩,⟨Z1049,Z5212,Z1049,Z1049⟩,⟨Z1911,(R Z5749 u63 63),Z1911,Z1911⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z456 12),(R Z4650 u48 48),Z7787,(R u12 Z456 12)⟩,⟨(R u120 Z1224 120),(R (R Z5326 u63 63) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),(R Z5859 u63 63),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,Z7130,Z3446,Z3446⟩⟩,⟨⟨Z647,(R (R Z5000 u60 60) u100 100),Z647,Z647⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5448 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6794,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3651,Z7267,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u100 100),Z7494,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨(R Z1759 u100 100),(R (R Z5670 u60 60) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6910,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4364 u60 60),Z7690,(R u71 Z327 71)⟩,⟨Z1079,(R Z5252 u100 100),Z1079,Z1079⟩,⟨Z1951,(R Z5777 u60 60),Z1951,Z1951⟩,⟨Z3255,Z7058,Z3255,Z3255⟩⟩,⟨⟨Z519,(R Z4713 u60 60),Z519,Z519⟩,⟨(R Z1312 u58 58),(R (R Z5366 u48 48) u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2177,Z6724,Z2177,Z2177⟩,⟨Z3506,Z7157,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z681 94),(R Z5029 u48 48),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1481 94),(R Z5475 u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2487,Z6811,Z2487,Z2487⟩,⟨Z3690,Z7302,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7359,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),(R Z5059 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,(R Z5505 u63 63),Z1598,Z1598⟩,⟨(R u121 Z2550 121),Z6841,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z194,(R (R Z4154 u84 84) u107 107),Z7530,Z194⟩,⟨Z956,(R Z5168 u84 84),Z956,Z956⟩,⟨Z1819,(R Z5694 u100 100),Z1819,Z1819⟩,⟨(R u120 Z2855 120),Z6946,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4508 u60 60) u100 100),Z7736,(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R (R Z5284 u63 63) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R Z5810 u63 63) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z560 12),Z4927,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1377,(R (R Z5390 u48 48) u90 90),Z1377,Z1377⟩,⟨(R u12 Z2257 12),Z6750,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3563,Z7197,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7428,(R u65 Z30 65)⟩,⟨(R Z806 u76 76),(R (R Z5082 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,(R Z5550 u63 63),Z1659,Z1659⟩,⟨Z2632,Z6865,Z2632,Z2632⟩⟩,⟨⟨Z269,(R Z4218 u107 107),Z7578,Z269⟩,⟨Z987,(R Z5193 u90 90),Z987,Z987⟩,⟨Z1876,Z5727,Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z6992,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4614 u60 60) u107 107),Z7758,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5306 u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2064 120),(R Z5839 u48 48),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3422,Z7107,Z3422,Z3422⟩⟩,⟨⟨Z620,Z4962,Z620,Z620⟩,⟨Z1396,(R (R Z5411 u63 63) u90 90),Z1396,Z1396⟩,⟨Z2332,Z6779,Z2332,Z2332⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7464,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z5108 u48 48) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R Z5653 u100 100),Z1724,Z1724⟩,⟨Z2665,Z6895,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4286 u48 48) u90 90),Z7608,(R u7 Z314 7)⟩,⟨Z1058,Z5218,Z1058,Z1058⟩,⟨Z1921,(R Z5756 u107 107),Z1921,Z1921⟩,⟨(R u121 Z3045 121),Z7043,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z484,(R (R Z4667 u48 48) u60 60),Z7800,Z484⟩,⟨(R u57 Z1242 57),(R (R Z5338 u60 60) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R (R Z5868 u60 60) u63 63),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7140,Z3454,Z3454⟩⟩,⟨⟨Z652,(R Z5010 u60 60),Z652,Z652⟩,⟨Z1458,(R Z5457 u48 48),Z1458,Z1458⟩,⟨Z2431,Z6798,Z2431,Z2431⟩,⟨Z3661,Z7274,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4095 u48 48),Z7504,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5147 u63 63) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,(R (R Z5674 u100 100) u107 107),Z1763,Z1763⟩,⟨Z2764,Z6920,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4383,Z7696,(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5257 u63 63) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5782 u63 63),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7064,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4730 u60 60) u63 63),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1346,(R (R Z5372 u63 63) u90 90),Z1346,Z1346⟩,⟨(R (R Z2187 u110 110) u122 122),Z6732,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3515,Z7164,Z3515,Z3515⟩⟩,⟨⟨Z689,(R Z5036 u48 48),Z689,Z689⟩,⟨Z1490,(R (R Z5480 u63 63) u107 107),Z1490,Z1490⟩,⟨(R (R Z2503 u110 110) u128 128),Z6817,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3708,Z7320,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7400,(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R (R Z5066 u48 48) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u96 96),(R (R Z5523 u100 100) u107 107),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6845,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4167 u84 84),Z7540,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5173 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,(R (R Z5700 u60 60) u100 100),Z1825,Z1825⟩,⟨Z2862,Z6952,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z367 71),(R Z4554 u107 107),Z7742,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5290 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5817 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,Z7088,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z564 12),(R Z4936 u63 63),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1384,(R (R Z5396 u63 63) u90 90),Z1384,Z1384⟩,⟨(R (R Z2291 u76 76) u107 107),Z6755,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3569,Z7203,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,Z7440,(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5087 u63 63) u84 84) u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5558 u63 63) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z6880,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z288,Z4231,Z7584,Z288⟩,⟨Z1023,(R (R Z5199 u90 90) u107 107),Z1023,Z1023⟩,⟨Z1895,(R (R Z5736 u48 48) u60 60),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6996,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4623 u48 48),Z7763,(R u65 Z430 65)⟩,⟨Z1177,(R Z5313 u90 90),Z1177,Z1177⟩,⟨(R u120 Z2076 120),(R (R Z5845 u48 48) u60 60),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3428,Z7119,Z3428,Z3428⟩⟩,⟨⟨Z629,Z4974,Z629,Z629⟩,⟨(R u12 Z1402 12),(R Z5419 u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6784,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3632,Z7249,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7471,(R u65 Z67 65)⟩,⟨Z859,(R (R (R Z5129 u84 84) u100 100) u107 107),Z859,Z859⟩,⟨Z1735,(R (R Z5661 u60 60) u100 100),Z1735,Z1735⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6900,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4300 u90 90),Z7623,(R u71 Z318 71)⟩,⟨Z1067,(R Z5228 u48 48),Z1067,Z1067⟩,⟨Z1925,(R Z5767 u63 63),Z1925,Z1925⟩,⟨(R u121 Z3057 121),Z7047,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4678,Z7822,(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),(R (R Z5355 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6716,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5463 u63 63),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2443,Z6802,Z2443,Z2443⟩,⟨Z3668,Z7289,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4115 u60 60),Z7514,(R u12 Z155 12)⟩,⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨Z1771,(R (R Z5680 u48 48) u100 100),Z1771,Z1771⟩,⟨(R (R Z2770 u118 118) u125 125),Z6926,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u60 60),Z7701,(R u7 Z335 7)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z1977,(R (R Z5789 u48 48) u107 107),Z1977,Z1977⟩,⟨Z3317,Z7071,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4909 u84 84) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1358,(R Z5376 u90 90),Z1358,Z1358⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨Z3524,Z7175,Z3524,Z3524⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5041 u48 48) u63 63),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5487 u63 63),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,Z7336,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,Z7405,(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R (R Z5072 u63 63) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1612 32),(R Z5527 u100 100),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6851,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4182 u60 60) u84 84),Z7546,(R u71 (R u65 Z233 65) 71)⟩,⟨Z972,(R Z5178 u84 84),Z972,Z972⟩,⟨Z1833,(R (R (R Z5707 u60 60) u63 63) u100 100),Z1833,Z1833⟩,⟨Z2868,Z6961,Z2868,Z2868⟩⟩,⟨⟨Z386,Z4571,Z7747,Z386⟩,⟨(R u7 Z1148 7),(R Z5294 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5826 u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3378,Z7097,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z572 12),(R Z4946 u90 90),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1388,(R (R (R Z5401 u48 48) u60 60) u90 90),Z1388,Z1388⟩,⟨Z2295,Z6760,Z2295,Z2295⟩,⟨Z3577,Z7208,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7447,(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z5096 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5567 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z6887,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z293,(R Z4248 u60 60),Z7590,Z293⟩,⟨Z1038,(R (R Z5206 u60 60) u90 90),Z1038,Z1038⟩,⟨Z1900,(R Z5742 u63 63),Z1900,Z1900⟩,⟨(R u121 Z2961 121),Z7018,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4643 u60 60),Z7772,(R u12 Z444 12)⟩,⟨(R u32 Z1193 32),(R Z5319 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2089 57),(R (R (R Z5852 u48 48) u60 60) u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3439,Z7124,Z3439,Z3439⟩⟩,⟨⟨Z638,(R Z4994 u100 100),Z638,Z638⟩,⟨(R u32 (R u12 Z1411 12) 32),(R Z5443 u100 100),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨(R Z2347 u125 125),Z6789,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3644,Z7254,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,Z7490,(R u65 Z71 65)⟩,⟨Z879,(R (R Z5133 u84 84) u100 100),Z879,Z879⟩,⟨Z1755,(R (R Z5665 u48 48) u100 100),Z1755,Z1755⟩,⟨Z2738,Z6904,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4311 u63 63) u90 90),Z7645,(R u71 Z322 71)⟩,⟨Z1074,(R Z5248 u100 100),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5772 u48 48) u60 60),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z3106 116),Z7052,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z499 12),Z4695,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1282 u90 90),(R (R Z5359 u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6720,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5020 u63 63),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z5468,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2451,Z6807,Z2451,Z2451⟩,⟨Z3675,Z7297,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4123 u84 84),Z7518,(R u12 Z161 12)⟩,⟨Z926,(R (R (R Z5158 u48 48) u84 84) u107 107),Z926,Z926⟩,⟨Z1788,(R (R Z5685 u60 60) u100 100),Z1788,Z1788⟩,⟨Z2838,Z6932,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4486 u48 48) u100 100),Z7712,(R u7 Z339 7)⟩,⟨Z1108,Z5273,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5796 u48 48) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z552 12),(R Z4913 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1368,(R (R Z5381 u63 63) u90 90),Z1368,Z1368⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨Z3531,Z7182,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R Z5046 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1559 32),Z5494,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 Z2522 57),Z6831,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3722,Z7343,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41044 ok41044)
